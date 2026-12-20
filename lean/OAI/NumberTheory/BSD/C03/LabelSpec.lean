module

public import OAI.NumberTheory.BSD.Central.Point.LabelSpec
public import OAI.NumberTheory.BSD.C03.LocalStage

/-!
# Specializing labels at a place

`x.Specializes v B` requires that each yes/no pair specializes to a pair
with zero intersection at every duration. This is equivalent to
regularity of all event projections. Under torsion completeness we may
talk of local labels: `x.spec v t B` is the resulting label in `v.L`.

Also: closedness of regularity for arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj MeasureTheory HeckeWeil.AR
open AC

variable {A : AC} [A.Tensor]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace AC.Place

variable (v : A.Place)

private theorem continuous_sup {S : Stage} [S.Strict] {X : S.Obj} (U : X.Cut) :
    Continuous (· ⊔ U) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ => by
    rw [NNReal.coe_one, one_mul]
    exact d1_sup_right_le ..).continuous

theorem exists_sync_iff_L (t : ℝ) (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) :
    (∃ g, v.Sync t B D f g) ↔
      v.specL t (B ×ᵦ D) f.graph ⊔ v.specL t (B ×ᵦ D) (B.fiber.fst D.fiber).ker =
      v.specL t (B ×ᵦ D) (f.graph ⊔ (B.fiber.fst D.fiber).ker) := by
  unfold specL
  rw [exists_sync_iff, ← map_sup, (v.wrapR t (B ×ᵦ D)).injective.eq_iff]

theorem isClosed_exists_sync (t : ℝ) (B D : A.Bundle) :
    IsClosed {f | ∃ g, v.Sync t B D f g} := by
  simp only [exists_sync_iff_L]
  have c := v.continuous_specL t (B ×ᵦ D)
  exact isClosed_eq
    ((continuous_sup _).comp (c.comp Hom.continuous_graph))
    (c.comp ((continuous_sup _).comp Hom.continuous_graph))

theorem isClosed_regular (B D : A.Bundle) : IsClosed {f | v.Regular B D f} := by
  unfold Regular
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun t => v.isClosed_exists_sync t B D

variable (t : ℝ) (B : A.Bundle)

open SyncChart in
private theorem isCompl_spec_iff_inf (p : Cell B.Cut) :
    IsCompl (v.spec t B p.yes) (v.spec t B p.no) ↔
      v.spec t B p.yes ⊓ v.spec t B p.no = ⊥ := by
  let Q := v.chart t
  refine ⟨fun h => h.inf_eq_bot, fun h =>
    ⟨disjoint_iff.mpr h, codisjoint_iff.mpr (Q.eq_of_wt B (Q.link B) le_top ?_)⟩⟩
  change Q.wt (Q.spec B p.yes ⊔ Q.spec B p.no) = Q.wt (⊤ : (Q.obj B).Cut)
  change Q.spec B p.yes ⊓ Q.spec B p.no = ⊥ at h
  have e := wt_mod (Q := Q) (Q.spec B p.yes) (Q.spec B p.no)
  rw [h, SyncChart.wt_bot, add_zero, wt_spec, wt_spec, ← mul_add, p.len_add] at e
  exact e.trans (wt_total (Q := Q) B).symm

theorem sync_proj_iff (p : Cell B.Cut) (q : v.R t B ⟶ₒ v.R t B) :
    v.Sync t B B p.proj q ↔ q.IsProj (v.spec t B p.yes) ∧ q.ker = v.spec t B p.no :=
  (v.chart t).sync_proj_iff p

theorem exists_sync_proj_iff (p : Cell B.Cut) :
    (∃ g, v.Sync t B B p.proj g) ↔ v.spec t B p.yes ⊓ v.spec t B p.no = ⊥ :=
  ((v.chart t).exists_sync_proj_iff p).trans (v.isCompl_spec_iff_inf ..)

theorem regular_proj_iff (p : Cell B.Cut) :
    v.Regular B B p.proj ↔ ∀ s, v.spec s B p.yes ⊓ v.spec s B p.no = ⊥ :=
  forall_congr' fun _ => v.exists_sync_proj_iff ..

theorem closed_regular_proj :
    Cell.Closed (fun p : Cell B.Cut => v.Regular B B p.proj) where
  top := by rw [Cell.proj_top]; exact v.regular_id B
  compl := by
    intro p hp
    rw [Cell.proj_compl]
    exact (v.regular_id B).sub hp
  meet := by
    intro p q h hp hq
    rw [h.proj_meet]
    exact hp.comp hq
  isClosed := (v.isClosed_regular B B).preimage Cell.continuous_proj

variable [A.TorsionComplete]

theorem specL_grade : ShaFiniteness.Grade (max t 0) (v.specL t B) where
  nonneg := le_max_right ..
  top := v.specL_top t B
  mono := v.specL_mono t B
  len_eq := v.len_specL t B

theorem adapted_iff (p : Cell B.Cut) :
    p.Adapted (v.specL t B) ↔ v.spec t B p.yes ⊓ v.spec t B p.no = ⊥ := by
  rw [(v.specL_grade t B).adapted_iff_inf, specL, specL, ← map_inf,
    ← map_bot (v.wrapR t B), (v.wrapR t B).injective.eq_iff]

theorem sync_proj (p : Cell B.Cut) (h : p.Adapted (v.specL t B)) :
    v.Sync t B B p.proj ((v.wrapRHom t B t B).symm (p.push (v.specL t B)).proj) := by
  let p' := p.push (v.specL t B)
  rw [v.sync_proj_iff, Hom.IsProj.iff]
  have hfix := Hom.IsProj.iff.mp p'.isProj
  have hy : p'.yes = v.specL t B p.yes := h.yes
  rw [hy] at hfix
  exact ⟨hfix, (v.wrapR t B).injective (p'.ker_proj.trans h.no)⟩

end AC.Place

namespace Label

def Specializes (v : A.Place) (B : A.Bundle) (x : Label B.Cut α) : Prop :=
  ∀ t s, MeasurableSet s → v.spec t B (x.cell s).yes ⊓ v.spec t B (x.cell s).no = ⊥

variable {v : A.Place} {B D : A.Bundle} {x : Label B.Cut α}

theorem specializes_iff_regular :
    x.Specializes v B ↔ ∀ s, v.Regular B B (x.proj s) := by
  constructor
  · intro h
    exact all_of_meas (x := x) (P := fun p : Cell B.Cut => v.Regular B B p.proj)
      (fun s hs => (v.regular_proj_iff B _).mpr fun t => h t s hs)
  · exact fun h t s _ => (v.regular_proj_iff B _).mp (h s) t

theorem specializes_iff_all :
    x.Specializes v B ↔ x.All (fun p => v.Regular B B p.proj) :=
  specializes_iff_regular

theorem specializes_of_generateFrom {S : Set (Set α)}
    (hg : ‹MeasurableSpace α› = MeasurableSpace.generateFrom S)
    (h : ∀ s ∈ S, v.Regular B B (x.proj s)) :
    x.Specializes v B :=
  specializes_iff_all.mpr (all_of_generateFrom hg (v.closed_regular_proj B) h)

@[simp] theorem specializes_const (v : A.Place) (B : A.Bundle) (a : α) :
    (const a).Specializes v B :=
  specializes_iff_all.mpr (const_all a (v.closed_regular_proj B))

namespace Specializes

variable (h : x.Specializes v B)

include h

theorem all : x.All (fun p => v.Regular B B p.proj) :=
  specializes_iff_all.mp h

theorem regular (s) : v.Regular B B (x.proj s) :=
  h.all s

theorem isCompl (t s) :
    IsCompl (v.spec t B (x.cell s).yes) (v.spec t B (x.cell s).no) :=
  (v.isCompl_spec_iff_inf ..).mpr ((v.regular_proj_iff B _).mp (h.all s) t)

theorem isProj_rhom (t s) :
    (v.rhom t B B (x.proj s)).IsProj (v.spec t B (x.ev s)) :=
  ((v.sync_proj_iff ..).mp ((h.regular s).sync t)).1

theorem ker_rhom (t s) :
    (v.rhom t B B (x.proj s)).ker = v.spec t B (x.cell s).no :=
  ((v.sync_proj_iff ..).mp ((h.regular s).sync t)).2

theorem map' {f : α → β} (hf : AEMeasurable f x.mass) :
    (x.map f).Specializes v B :=
  specializes_iff_all.mpr (h.all.map' hf)

theorem map {f : α → β} (hf : Measurable f) : (x.map f).Specializes v B :=
  h.map' hf.aemeasurable

end Specializes

theorem _root_.OAI.NumberTheory.BSD.AC.Point.Good.atPoint {P : A.Point} {ι : Type*} {w : ι → A.Place}
    (h : P.Good w) (hx : ∀ i, x.Specializes (w i) B) : x.AtPoint P B :=
  atPoint_iff_regular.mpr fun s => h.regular (fun i => (hx i).regular s)

/-! ### Local label -/

variable [A.TorsionComplete]

def spec (v : A.Place) (t : ℝ) (B : A.Bundle) (x : Label B.Cut α) :
    Label (v.RL t B).Cut α :=
  (v.specL_grade t B).label x

namespace Specializes

variable (h : x.Specializes v B) (t : ℝ)

include h

theorem adapted : x.All (Cell.Adapted (v.specL t B)) :=
  fun s => (v.adapted_iff ..).mpr (h.isCompl t s).inf_eq_bot

theorem push : x.Push (v.specL t B) (x.spec v t B) :=
  (v.specL_grade t B).push_label (h.adapted t)

theorem ev (s) : (x.spec v t B).ev s = v.specL t B (x.ev s) := (h.push t).ev s

theorem sync_proj (s) :
    v.Sync t B B (x.proj s) ((v.wrapRHom t B t B).symm ((x.spec v t B).proj s)) := by
  rw [Label.proj, Label.proj, (h.push t).cell]
  exact v.sync_proj t B _ (h.adapted t s)

theorem proj (s) :
    (x.spec v t B).proj s = v.wrapRHom t B t B (v.rhom t B B (x.proj s)) := by
  rw [(h.sync_proj t s).rhom_eq]
  rfl

theorem mass :
    (x.spec v t B).mass = ENNReal.ofReal t • x.mass := by
  simpa using (h.push t).mass_grade (v.specL_grade t B)

theorem comm {y : Label B.Cut β} (hy : y.Specializes v B) (hc : x.Comm y) :
    (x.spec v t B).Comm (y.spec v t B) :=
  (h.push t).comm_grade (v.specL_grade t B) (hy.push t) hc

theorem preserves {U : B.Cut} (hu : x.Preserves U) :
    (x.spec v t B).Preserves (v.specL t B U) :=
  (h.push t).preserves_grade (v.specL_grade t B) hu

theorem specL_inf_ev {U : B.Cut} (hu : x.Preserves U) (s) :
    v.specL t B (U ⊓ x.ev s) = v.specL t B U ⊓ (x.spec v t B).ev s :=
  (h.push t).inf_ev_grade (v.specL_grade t B) hu s

variable {t}

theorem intertwines {y : Label D.Cut α} (hy : y.Specializes v D)
    {f : B.fiber ⟶ₒ D.fiber} {g : v.R t B ⟶ₒ v.R t D}
    (hf : v.Sync t B D f g) (hi : x.Intertwines f y) :
    (x.spec v t B).Intertwines (v.wrapRHom t B t D g) (y.spec v t D) := by
  intro s hs
  rw [h.ev, hy.ev]
  exact hf.respect (hi s hs)

theorem intertwines_shorterL {u} (le : u ≤ t) :
    (x.spec v t B).Intertwines (v.shorterL le B.obj) (x.spec v u B) := by
  intro s hs
  rw [h.ev, h.ev, v.shorterL_specL]

variable (t) {f : α → β}

theorem spec_map' (hf : AEMeasurable f x.mass) :
    (x.map f).spec v t B = (x.spec v t B).map f :=
  ((h.map' hf).push t).unique ((h.push t).map' hf)

theorem spec_map (hf : Measurable f) :
    (x.map f).spec v t B = (x.spec v t B).map f :=
  h.spec_map' t hf.aemeasurable

end Specializes

@[simp] theorem spec_const (v : A.Place) (t : ℝ) (B : A.Bundle) (a : α) :
    (const a).spec v t B = const a := by
  refine ((specializes_const v B a).push t).unique fun s hs => ?_
  classical
  rw [ev_const hs, ev_const hs]
  split <;> simp

end Label
end OAI.NumberTheory.BSD
