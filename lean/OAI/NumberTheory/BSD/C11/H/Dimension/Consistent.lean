module
public import OAI.NumberTheory.BSD.C11.H.Dimension.Gap
public import OAI.NumberTheory.BSD.C11.H.Dimension.Attain
public import OAI.NumberTheory.BSD.Prob.Label.RV
import OAI.NumberTheory.BSD.C08.Slot.Canonical
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C08.Slot.Label
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Consistency of the measurable Grams

Naturality for permutations and the left block entails consistency
for arbitrary embedded minors. With a common tag this gives exactly
the laws needed for the drift argument, hence a positive chart.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11.TapeLabels
variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol]

/- Cache expensive common instance searches; definitionally the default instances. -/
namespace Fast
@[expose] public section
@[reducible] scoped instance : MeasurableSpace Tag := inferInstance
@[reducible] scoped instance : TopologicalSpace Tag := inferInstance
scoped instance : BorelSpace Tag := inferInstance
variable {ι : Type} [Finite ι]
@[reducible] scoped instance : MeasurableSpace (Gram ι) := inferInstance
@[reducible] scoped instance : MeasurableSpace (Tape ι) := inferInstance
@[reducible] scoped instance : TopologicalSpace (Gram ι) := inferInstance
@[reducible] scoped instance : TopologicalSpace (Tape ι) := inferInstance
scoped instance : BorelSpace (Gram ι) := inferInstance
scoped instance : BorelSpace (Tape ι) := inferInstance
end
end Fast
open scoped Fast

open Slot
variable {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
variable {X A : C.Obj} {x : TapeLabels X}

public theorem carry {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    {w : Label X.Cut Ω} {y : Label X.Cut α} {f : Ω → α}
    (h : w.Has y f) (p : Slot X A) : (p.label w).Has (p.label y) f :=
  h.push (p.label_spec _) (p.label_spec _)

namespace Consistent
variable (hc : x.Consistent)

private abbrev g (x : TapeLabels X) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :=
  (x ι).map Tape.gram

private abbrev natural (x : TapeLabels X) (f : ι → κ) : Prop :=
  ∀ {A : C.Obj} (p : Slot (tapeObj X ι) A) (q : Slot (tapeObj X κ) A),
    (∀ i, p.comp (single _ i) = q.comp (single _ (f i))) →
    (q.label (g x κ)).Has (p.label (g x ι)) (fun w => w.minor f)

private theorem init {f : ι → κ} (p : Slot (tapeObj X ι) A) (e : tapeObj X κ ≅ₒ A)
    (he : ∀ i, p.comp (single _ i) = (iso e).comp (single _ (f i)))
    (h : ((x κ).iso e).map (fun w => w.gram.minor f) = p.label (g x ι)) :
    natural x f := by
  have hh : ((iso e).label (g x κ)).Has (p.label (g x ι)) (fun w => w.minor f) := by
    refine ⟨(Gram.continuous_minor f).measurable.aemeasurable, ?_⟩
    rw [g, ← map_label _ _ Tape.continuous_gram.measurable, iso_label,
        Label.map_map _ (Gram.continuous_minor f).measurable Tape.continuous_gram.measurable]
    exact h
  intro B r s hr
  have hs := carry hh (s.comp (iso e.symm))
  rw [← comp_label, ← comp_label, comp_assoc, iso_symm_comp, comp_id] at hs
  have er : (s.comp (iso e.symm)).comp p = r := by
    apply ext_single
    intro i
    rw [comp_assoc, he, comp_assoc, iso_symm_comp_assoc, hr]
  rwa [er] at hs

/- compose with equivalence directly -/
include hc

private theorem equiv (e : ι ≃ κ) : natural x e := by
  apply init (iso (tensorEquiv e (fun _ => X))) (.refl _)
  · intro i
    simp
  · simp only [Gram.minor_equiv, Label.iso_refl, iso_label]
    exact (hc.perm _ _ e).symm

private theorem inl : natural x (Sum.inl : ι → ι ⊕ κ) := by
  apply init (Slot.left ..) (tensorSum (fun _ => X))
  · intro i
    exact (iso_tensorSum_comp_single_inl (fun _ : ι ⊕ κ => X) i).symm
  · simp only [Gram.minor_inl, Slot.left_label]
    exact hc.left ..

private theorem extend (e : ι ⊕ κ ≃ ρ) :
    natural x (e ∘ Sum.inl) := by
  intro A p q hp
  let r := q.comp (iso (tensorEquiv e (fun _ => X)))
  have hr (i) : r.comp (single _ i) = q.comp (single _ (e i)) := by
    rw [show r = q.comp _ from rfl, comp_assoc, iso_tensorEquiv_comp_single]
  have h₁ := hc.inl p r (fun i => (hp i).trans (hr _).symm)
  have h₂ := hc.equiv e r q hr
  simpa only [Gram.minor_minor] using h₂.trans h₁

private theorem embed (f : ι → κ) (hf : Function.Injective f) :
    natural x f := by
  classical
  by_cases hs : Function.Surjective f
  · exact hc.equiv (Equiv.ofBijective f ⟨hf,hs⟩)
  have : Nonempty ↥(Set.range f)ᶜ := by
    obtain ⟨y,hy⟩ := not_forall.mp hs
    exact ⟨⟨y,hy⟩⟩
  let e := (Equiv.sumCongr (Equiv.ofInjective f hf)
    (Equiv.refl ↥(Set.range f)ᶜ)).trans (Equiv.Set.sumCompl (Set.range f))
  exact hc.extend e

public theorem minor (p : Slot (tapeObj X ι) A) (q : Slot (tapeObj X κ) A)
    (f : ι → κ) (hf : Function.Injective f)
    (hp : ∀ i, p.comp (single _ i) = q.comp (single _ (f i))) :
    (q.label (x κ)).Has (p.label ((x ι).map Tape.gram)) (fun w => w.gram.minor f) :=
  (carry ((x κ).has_map Tape.continuous_gram.measurable) q).trans (hc.embed f hf p q hp)

omit [C.TensorVol] in
public theorem add_left : (x.add ι κ).Has (((x ι).map Tape.gram).left (tapeObj X κ))
    (fun w => w.gram.left) :=
  ⟨(Gram.continuous_left.comp Tape.continuous_gram).measurable.aemeasurable, hc.left ..⟩

public theorem add_right : (x.add ι κ).Has (((x κ).map Tape.gram).right (tapeObj X ι))
    (fun w => w.gram.right) := by
  have h := hc.minor (Slot.right ..) (iso (tensorSum (fun _ : ι ⊕ κ => X)))
    Sum.inr Sum.inr_injective (fun i => (iso_tensorSum_comp_single_inr (fun _ : ι ⊕ κ => X) i).symm)
  simpa only [iso_label,Gram.minor_inr,right_label,add] using h

variable {t : Label X.Cut Tag}

omit hc in
private theorem row (ht : x.HasTags t) (p : Slot (tapeObj X ι) A) (i : ι) :
    (p.label (x ι)).Has ((p.comp (single _ i)).label t) (fun w => w.2 i) := by
  rw [comp_label]
  exact carry ⟨by fun_prop, ht ι i⟩ p

private def stats (f : ι → κ) (w : Tape κ) : Tape.Stats :=
  (∑ i, w.2 (f i), (w.gram.minor f).summary)

private theorem minor_stats (ht : x.HasTags t) (p : Slot (tapeObj X ι) A)
    (q : Slot (tapeObj X κ) A) (f : ι → κ) (hf : Function.Injective f)
    (hp : ∀ i, p.comp (single _ i) = q.comp (single _ (f i))) :
    (q.label (x κ)).Has (p.label ((x ι).map Tape.stats)) (stats f) := by
  have hr i := row ht q (f i)
  simp_rw [← hp] at hr
  have m : Measurable (fun v : (ι → Tag) × Gram ι => (∑ i, v.1 i, v.2.summary)) :=
    (by fun_prop : Continuous (fun v : (ι → Tag) × Gram ι => ∑ i, v.1 i)).measurable.prodMk
      (Gram.continuous_summary.measurable.comp measurable_snd)
  have h := ((Label.has_joint (row ht p)).pair
    (carry ((x ι).has_map Tape.continuous_gram.measurable) p)).map m
  rw [(carry ((x ι).has_map Tape.continuous_stats.measurable) p).unique h]
  exact ((Label.has_joint hr).pair (hc.minor p q f hf hp)).map m

end Consistent

/-- Mass of a pair of labels in disjoint factors (for identical copies).
Kept abstract here, supplied by the label tensor calculus in the final step. -/
@[expose] public def ProductLaw (C : Stage) [C.Full] [C.Tensor] : Prop :=
  ∀ {X : C.Obj} {α : Type} [MeasurableSpace α] [StandardBorelSpace α] (y : Label X.Cut α),
    ((y.left X).pair (y.right X)).mass = y.mass.prod y.mass

omit [C.Full] [DecidableEq ι] [Nonempty ι] in
private theorem vol (hx : X.vol = 1) : (tapeObj X ι).vol = 1 := by
  simp [tapeObj,hx]

namespace Consistent
variable (hc : x.Consistent) {t : Label X.Cut Tag}
include hc

private theorem sub (hx : X.vol = 1) (e : ι ↪ κ) :
    (x κ).mass.map (fun w => w.gram.minor e) = (x ι).mass.map Tape.gram := by
  let p := inject (fun _ => X) e
  have h := hc.minor p (Slot.id _) e e.injective (fun i => by simp [p])
  rw [id_label] at h
  have hp : p.aux.vol = 1 := by
    have h := p.backed_aux.vol
    rw [show (Obj.tensor fun _ : κ => X).vol = 1 from vol hx,
      show (Obj.tensor fun _ : ι => X).vol = 1 from vol hx, one_mul] at h
    exact h.symm
  rw [h.mass.map_eq, mass_label, hp, ENNReal.ofReal_one, one_smul,
    Label.mass_map _ Tape.continuous_gram.measurable]

private theorem pair (hp : ProductLaw C) :
    (x (ι ⊕ ι)).mass.map (fun w => (w.gram.left,w.gram.right)) =
      ((x ι).mass.map Tape.gram).prod ((x ι).mass.map Tape.gram) := by
  have h := ((hc.add_left (ι := ι) (κ := ι)).pair hc.add_right).mass.map_eq
  rwa [add,Label.mass_iso,hp,Label.mass_map _ Tape.continuous_gram.measurable] at h

private theorem double (hp : ProductLaw C) (ht : x.HasTags t) :
    (x (ι ⊕ ι)).mass.map Tape.stats =
      ((x ι).mass.prod (x ι).mass).map (fun w => w.1.stats + w.2.stats) := by
  let s := tensorSum (fun _ : ι ⊕ ι => X)
  have hl := hc.minor_stats ht (Slot.left ..) (iso s) Sum.inl Sum.inl_injective
    (fun i => (iso_tensorSum_comp_single_inl (fun _ : ι ⊕ ι => X) i).symm)
  have hr := hc.minor_stats ht (Slot.right ..) (iso s) Sum.inr Sum.inr_injective
    (fun i => (iso_tensorSum_comp_single_inr (fun _ : ι ⊕ ι => X) i).symm)
  have h := ((hl.pair hr).map measurable_add).mass.map_eq
  have m : Measurable (Tape.stats (ι := ι)) := Tape.continuous_stats.measurable
  rw [iso_label,Label.mass_iso,left_label,right_label,Label.mass_map _ measurable_add,
    hp, Label.mass_map _ m, Measure.map_prod_map _ _ m m,
    Measure.map_map measurable_add (m.prodMap m)] at h
  have e : Tape.stats = (fun w : Tape (ι ⊕ ι) => stats Sum.inl w + stats Sum.inr w) := by
    funext w
    simp [Tape.stats,Tape.tag,stats,w.gram.split_summary,Gram.minor_inl,Gram.minor_inr]
  rw [e]
  exact h

public theorem chart (hp : ProductLaw C) (hx : X.vol = 1) (ht : x.HasTags t)
    {a : ℕ} [Nonempty (BasisRow a)] (hq : x.Quality a) :
    ∃ c : Gram.Chart (BasisRow a) a, 0 < (x _).mass (Tape.gram ⁻¹' c.U) := by
  have h : Tape.Calibrated a (fun ι => (x ι).mass) := {
    prob := by
      intro ι _ _ _
      constructor
      rw [Label.mass_univ, HeckeWeil.AR.total, len_top, vol hx, ENNReal.ofReal_one]
    quality := hq
    sub e := hc.sub hx e
    pair _ := hc.pair hp
    double _ := hc.double hp ht
  }
  exact h.chart

end Consistent

end OAI.NumberTheory.BSD.C11.TapeLabels
