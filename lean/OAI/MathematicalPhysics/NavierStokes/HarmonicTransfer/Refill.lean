module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapCollar
public import OAI.Analysis.AsymptoticField.OpenImage
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Vacuum with an adjustable cut

We establish open tubes, then show how to refill the vacuum:
move the cut to a new graph (`Cut`: periodic, nearly internal,
stays within the collar) and retain both branches. Also some
operations on these fields.

## Elementary geometry of the tube
-/

open OAI.Analysis.AsymptoticField SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap

open Analysis.AsymptoticField Set Filter
open scoped Topology

variable [Scale]

@[simp] theorem label_coord (z h) : label (coord z h) = z := rfl
@[simp] theorem coord_height (z h) : coord z h 2 = h := rfl
@[simp] theorem coord_label (x) : coord (label x) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

theorem regular_label : Regular label := by unfold label; fun_prop

theorem regular_coord : Regular (fun p : Label × 𝓡 => coord p.1 p.2) := by
  apply RegularOn.pi
  intro j
  fin_cases j
  · exact RegularOn.id.fst.fst
  · exact RegularOn.id.fst.snd
  · exact RegularOn.id.snd

theorem cd_coord {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {x d : E} {f : E → Label} {h : E → 𝓡} {a b}
    (hf : HasRegularDerivAlongAt x d f a) (hh : HasRegularDerivAlongAt x d h b) :
    HasRegularDerivAlongAt x d (fun y => coord (f y) (h y)) (coord a b) :=
  hf.fst.vecCons (hf.snd.vecCons (hh.vecCons .vecEmpty))

def stripe (p : 𝓡) : Set Label := Icc 0 p ×ˢ Icc 0 (2 * cpi)

theorem stripe_compact (p : 𝓡) : KSet (stripe p) :=
  kSet_Icc.prod kSet_Icc

theorem stripe_like {p : 𝓡} (hp : 0 < p) (z : Label) :
    ∃ w ∈ stripe p, Like p z w := by
  obtain ⟨x, hx, ex⟩ := exists_period_lift hp z.1
  obtain ⟨a, ha, ea⟩ := exists_period_lift two_mul_cpi_pos z.2
  exact ⟨(x, a), ⟨hx, ha⟩, ex, ea⟩

section Compare
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {f g : X → 𝓡} {S : Set X}

private theorem op_lt (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) (hs : OpenRep S) :
    OpenRep {x | x ∈ S ∧ f x < g x} := by
  simp only [← sub_pos (a := g _) (b := f _)]
  exact hs.inter_preimage (hg.sub hf) (OpenRep.Ioi 0)

theorem open_abs_lt (hs : OpenRep S) (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    OpenRep {x | x ∈ S ∧ |f x| < g x} := by
  simpa only [abs_lt, ofPred_and, ofPred_mem_eq, ← inter_assoc, inter_self, inter_right_comm S _ S]
    using (op_lt hg.neg hf hs).inter (op_lt hf hg hs)
end Compare

namespace Collar

variable {C : Collar} {l r : Height}

theorem Level.on_spot (h : C.Level l) {U : Set Spot} (hu : ∀ s ∈ U, s.1 ∈ C.base) :
    NearlyInternalOn (fun s => l (s.1, label s.2)) U :=
  h.ni.comp (NearlyInternalOn.id.fst.prod
    (regular_label.ni.after NearlyInternalOn.id.snd)) fun s hs =>
    ⟨hu s hs, trivial⟩

theorem Valid.open_tube (h : C.Valid) : OpenRep C.tube := by
  have : OpenRep {s : Spot | s.1 ∈ C.base} := h.open_base.preimage NearlyInternalOn.id.fst
  exact open_abs_lt this
    ((NearlyInternalOn.id.snd.apply 2).sub (h.center.toLevel.on_spot fun _ => id))
    (h.width.on_spot fun _ => id)

theorem Valid.open_half (h : C.Valid) (hl : C.Level l) (i : Side) :
    OpenRep {s | s ∈ C.tube ∧ onSide i (l (s.1, label s.2)) (s.2 2)} := by
  have hn := hl.on_spot (U := C.tube) fun _ hs => hs.1
  cases i
  · exact op_lt (NearlyInternalOn.id.snd.apply 2) hn h.open_tube
  · exact op_lt hn (NearlyInternalOn.id.snd.apply 2) h.open_tube

theorem Cut.mem_tube (hl : C.Cut l) {p} (hp : p ∈ C.base) (z) :
    (p, coord z (l (p, z))) ∈ C.tube :=
  ⟨hp, hl.near hp z⟩

theorem Cut.between (hl : C.Cut l) (hr : C.Cut r) {p z a} (hp : p ∈ C.base)
    (ha : a ∈ uIcc (l (p, z)) (r (p, z))) :
    (p, coord z a) ∈ C.tube := by
  have h {x y R : 𝓡} : |x - y| < R ↔ x ∈ Ioo (-R + y) (R + y) := by
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]; rfl
  exact ⟨hp, h.mpr (ordConnected_Ioo.uIcc_subset (h.mp (hl.near hp z)) (h.mp (hr.near hp z)) ha)⟩

theorem Valid.move_outside_iff (h : C.Valid) (hl : C.Cut l) {s} (hs : s ∈ C.tube) :
    C.move s ∈ C.outside l ↔ s.2 2 ≠ l (s.1, label s.2) := by
  constructor
  · intro hm e
    apply hm.2 (label s.2)
    change C.chart (s.1, coord _ (l (s.1, _))) = C.chart s
    rw [← e, coord_label]
  · refine fun hm => ⟨hs.1, fun z e => ?_⟩
    obtain ⟨hw, ea⟩ := (h.chart_eq_iff (hl.mem_tube hs.1 z) hs).mp e
    exact hm (ea.symm.trans (hl.per hs.1 hw))

/-- Relative complement of a band (band includes height endpoints). -/
def beyond (C : Collar) (l r : Height) : Set Spot :=
  {s | s.1 ∈ C.base ∧ ∀ z, ∀ a ∈ uIcc (l (s.1, z)) (r (s.1, z)),
    C.chart (s.1, coord z a) ≠ s.2}

private def between (l r : Height) (p : Panel) (u : Label × 𝓡) : Spot :=
  (p, coord u.1 ((1 - u.2) * l (p, u.1) + u.2 * r (p, u.1)))

private theorem weight_between (l r : Height) (p) {u : Label × 𝓡} (hu : u.2 ∈ Icc 0 1) :
    (1 - u.2) * l (p, u.1) + u.2 * r (p, u.1) ∈ uIcc (l (p, u.1)) (r (p, u.1)) := by
  rw [← segment_eq_uIcc, segment_eq_image]
  exact ⟨_, hu, rfl⟩

private theorem beyond_iff (h : C.Valid) (hl : C.Cut l) (hr : C.Cut r) (s : Spot) :
    s ∈ C.beyond l r ↔ s.1 ∈ C.base ∧
      ∀ u ∈ stripe C.per ×ˢ Icc (0 : 𝓡) 1,
        (s.1 ∈ C.base ∧ between l r s.1 u ∈ C.tube) ∧
        C.chart (between l r s.1 u) - s.2 ≠ 0 := by
  simp only [sub_ne_zero]
  constructor
  · refine fun hs => ⟨hs.1, fun u hu => ?_⟩
    have hu' := weight_between l r s.1 (u := u) hu.2
    exact ⟨⟨hs.1, hl.between hr hs.1 hu'⟩, hs.2 _ _ hu'⟩
  · rintro ⟨hp, he⟩
    refine ⟨hp, fun z a ha e => ?_⟩
    obtain ⟨w, hw, ew⟩ := stripe_like h.per_pos z
    have ht := hl.between hr hp ha
    rw [hl.per hp ew, hr.per hp ew, ← segment_eq_uIcc, segment_eq_image] at ha

    obtain ⟨t, ht', rfl⟩ := ha
    obtain ⟨⟨-, hw'⟩, ne⟩ := he (w, t) ⟨hw, ht'⟩
    apply ne
    exact ((h.chart_eq_iff ht hw').mpr ⟨ew, rfl⟩).symm.trans e

private theorem ni_between (hl : C.Cut l) (hr : C.Cut r) :
    NearlyInternalOn (Function.uncurry (between l r)) (C.base ×ˢ univ) := by
  let U := C.base ×ˢ (univ : Set (Label × 𝓡))
  have hi := NearlyInternalOn.id (S := U)
  have hz := hi.fst.prod hi.snd.fst
  have hz' : MapsTo (fun p => (p.1, p.2.1)) U (C.base ×ˢ univ) := fun _ hp => ⟨hp.1, trivial⟩
  have hv := hi.snd.snd
  exact hi.fst.prod (regular_coord.ni.after (hi.snd.fst.prod
    ((((NearlyInternalOn.const 1).sub hv).mul (hl.ni.comp hz hz')).add (hv.mul (hr.ni.comp hz hz')))))

theorem Valid.open_beyond (h : C.Valid) (hl : C.Cut l) (hr : C.Cut r) :
    OpenRep (C.beyond l r) := by
  change OpenRep {s | s ∈ C.beyond l r}
  simp only [beyond_iff h hl hr]
  apply (h.open_base.preimage NearlyInternalOn.id.fst).inter
  apply OpenRep.forall_compact ((stripe_compact _).prod kSet_Icc)
  let U := {p : Spot × (Label × 𝓡) | p.1.1 ∈ C.base}
  have ho : OpenRep U := h.open_base.preimage NearlyInternalOn.id.fst.fst
  have hb : NearlyInternalOn (fun p => between l r p.1.1 p.2) U :=
    (ni_between hl hr).comp
      (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd) fun _ hp => ⟨hp, trivial⟩
  exact (ho.inter_preimage hb h.open_tube).inter_preimage
    ((h.reg.ni.comp (hb.mono inter_subset_left) (fun _ hp => hp.2)).sub NearlyInternalOn.id.fst.snd)
    (OpenRep.compl_singleton 0)

theorem Valid.eventually_beyond (h : C.Valid) (hl : C.Cut l) (hr : C.Cut r)
    {p} (hp : p ∈ C.base) :
    ∀ᶠ x in Bornology.cobounded AsymptoticVector3, (p, x) ∈ C.beyond l r := by
  let U := stripe C.per ×ˢ Icc (0 : 𝓡) 1
  have hn : NearlyInternalOn (between l r p) U :=
    (ni_between hl hr).comp
      ((NearlyInternalOn.const p).prod NearlyInternalOn.id) fun _ _ => ⟨hp, trivial⟩
  have hm : MapsTo (between l r p) U C.tube :=
    fun _ hu => hl.between hr hp (weight_between _ _ _ hu.2)
  have hk := ((stripe_compact _).prod kSet_Icc).image (h.reg.ni.comp hn hm)
  filter_upwards [hk.isBounded] with x hx
  exact (beyond_iff h hl hr _).mpr
    ⟨hp, fun u hu => ⟨⟨hp, hm hu⟩, sub_ne_zero.mpr fun e => hx ⟨u, hu, e⟩⟩⟩

theorem beyond_same : C.beyond l l = C.outside l := by simp [beyond, outside]

theorem Valid.open_outside (h : C.Valid) (hl : C.Cut l) :
    OpenRep (C.outside l) :=
  beyond_same ▸ h.open_beyond hl hl

theorem Valid.reg_move (h : C.Valid) : RegularOn C.move C.tube :=
  RegularOn.id.fst.prod h.reg

theorem Valid.move_bij (h : C.Valid) (s) (hs : s ∈ C.tube) :
    Function.Bijective (fderiv 𝓡 C.move s) := by
  exact bijective_fderiv_fiber (p := slice C.chart)
    (h.reg.diff.differentiableAt (h.open_tube.isOpen.mem_nhds hs))
    (h.nonsing hs)

theorem Valid.open_image (h : C.Valid) {U} (ho : OpenRep U) (hu : U ⊆ C.tube) :
    OpenRep (C.move '' U) :=
  OpenRep.image_of_reg ho (h.reg_move.mono hu) fun s hs => h.move_bij s (hu hs)

theorem Valid.descend (h : C.Valid) {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {U} (ho : OpenRep U) (hu : U ⊆ C.tube)
    {f : Spot → E} (hf : RegularOn (f ∘ C.move) U) : RegularOn f (C.move '' U) :=
  (h.reg_move.mono hu).descend hf ho fun s hs => h.move_bij s (hu hs)

end Collar

/-!
## Descending harmonicity through vacuum charts
-/

end HarmonicTransfer.Gap

namespace HarmonicTransfer.LayerPotential

open Analysis.AsymptoticField Set Filter
open scoped Topology

variable [Scale] {E : Type}

/-- Stack of vacuum fields (equations with parameters fixed). -/
def HarmonicOn (P : E × AsymptoticVector3 → AsymptoticVector3)
    (φ : E × AsymptoticVector3 → 𝓡) (v : E × AsymptoticVector3 → AsymptoticVector3)
    (S : Set (E × AsymptoticVector3)) : Prop :=
  ∀ x ∈ S, HarmonicAt (fun y => P (x.1, y)) (fun y => φ (x.1, y)) (fun y => v (x.1, y)) x.2

variable {P : E × AsymptoticVector3 → AsymptoticVector3}
  {φ : E × AsymptoticVector3 → 𝓡} {v : E × AsymptoticVector3 → AsymptoticVector3}
variable [TopologicalSpace E] {S : Set (E × AsymptoticVector3)}

lemma HarmonicOn.congr (h : HarmonicOn P φ v S) (hs : IsOpen S) {φ' v'}
    (he : EqOn φ' φ S) (he' : EqOn v' v S) :
    HarmonicOn P φ' v' S := by
  intro x hx
  have hd : ∀ᶠ y in 𝓝 x.2, (x.1, y) ∈ S :=
    ((continuous_const.prodMk continuous_id).tendsto _).eventually (hs.mem_nhds hx)
  have eφ : (fun y => φ' (x.1, y)) =ᶠ[𝓝 x.2] (fun y => φ (x.1, y)) :=
    hd.mono fun _ hy => he hy
  have ev : (fun y => v' (x.1, y)) =ᶠ[𝓝 x.2] (fun y => v (x.1, y)) :=
    hd.mono fun _ hy => he' hy
  constructor
  · simpa only [dirDerivWithin_congr_near eφ, ev.eq_of_nhds] using (h x hx).grad
  · simpa only [dirDerivWithin_congr_near ev] using (h x hx).symm
  · simpa only [dirDerivWithin_congr_near ev] using (h x hx).cyclic

end HarmonicTransfer.LayerPotential

namespace HarmonicTransfer.Gap
open Analysis.AsymptoticField Set Filter
open scoped Topology
variable [Scale]

section
variable {X : Spot → AsymptoticVector3} {S U : Set Spot} {v w : Water}

theorem Fluid.mono (h : Fluid X S v) (hu : U ⊆ S) : Fluid X U v :=
  ⟨h.reg.mono hu, fun hx => h.harm (hu hx)⟩

theorem Fluid.union (h : Fluid X S v) (g : Fluid X U v)
    (hs : OpenRep S) (hu : OpenRep U) : Fluid X (S ∪ U) v :=
  ⟨h.reg.union g.reg hs hu, fun hx => Or.elim hx h.harm g.harm⟩

theorem Fluid.congr (h : Fluid X S v) (hs : IsOpen S) (e : EqOn w v S) : Fluid X S w := by
  refine ⟨h.reg.congr e, ?_⟩
  have hh : LayerPotential.HarmonicOn X (fun s => (v s).1) (fun s => (v s).2) S :=
    fun _ hx => h.harm hx
  have := hh.congr hs (φ' := fun s => (w s).1) (v' := fun s => (w s).2)
    (fun _ hx => congrArg Prod.fst (e hx)) (fun _ hx => congrArg Prod.snd (e hx))
  intro p x hx; exact this _ hx

private theorem of_pull {X : AsymptoticVector3 → AsymptoticVector3}
    {f : AsymptoticVector3 → 𝓡} {g : AsymptoticVector3 → AsymptoticVector3} {x}
    (h : LayerPotential.HarmonicAt X (fun w => f (X w)) (fun w => g (X w)) x)
    (hf : RegularAt f (X x)) (hg : RegularAt g (X x))
    (hd : RegularAt X x) (hi : Function.Surjective (fderiv 𝓡 X x)) :
    LayerPotential.HarmonicAt id f g (X x) := by
  have e : Function.Surjective (fun a => dirDerivWithin univ a X x) := by simpa [dirDerivWithin_univ]
  have i (a) : dirDerivWithin univ a id (X x) = a := dirDerivWithin_id_univ _
  constructor
  · intro a; obtain ⟨u, rfl⟩ := e a
    simpa only [hf.cdr.dirDerivWithin_after hd.cdr, i] using h.grad u
  · intro a b; obtain ⟨u, rfl⟩ := e a; obtain ⟨v, rfl⟩ := e b
    simpa only [hg.cdr.dirDerivWithin_after hd.cdr, i] using h.symm u v
  · intro a b c
    obtain ⟨u, rfl⟩ := e a; obtain ⟨v, rfl⟩ := e b; obtain ⟨w, rfl⟩ := e c
    simpa only [hg.cdr.dirDerivWithin_after hd.cdr, i] using h.cyclic u v w

private theorem reg_slice {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : Spot → E} {p x} (hf : RegularOn f S) (o : IsOpen S) (hx : (p, x) ∈ S) :
    RegularAt (fun y => f (p, y)) x :=
  (hf.regAt (o.mem_nhds hx)).comp ((RegularAt.const p).prod .id)

theorem Collar.Valid.fluid {C : Collar} (h : C.Valid) (ho : OpenRep S) (hs : S ⊆ C.tube)
    (g : Fluid C.chart S (v ∘ C.move)) : Fluid Prod.snd (C.move '' S) v := by
  have hr := h.descend ho hs g.reg
  refine ⟨hr, ?_⟩
  rintro p y hy
  obtain ⟨⟨p, x⟩, hx, e⟩ := hy
  cases e
  have hv := reg_slice hr (h.open_image ho hs).isOpen (mem_image_of_mem C.move hx)
  have hd := reg_slice h.reg h.open_tube.isOpen (hs hx)
  exact of_pull (X := slice C.chart p) (g.harm hx) hv.fst hv.snd hd (h.nonsing (hs hx)).2

end

/-!
## Vacuum collars: refilling to an adjusted cut

Geometric ingredient in the spacing problem A4.9 and the quiet
passage to the terminal calculation.
-/

namespace Collar

variable {C : Collar}

def half (C : Collar) (l : Height) (i : Side) : Set Spot :=
  {s | s ∈ C.tube ∧ onSide i (l (s.1, label s.2)) (s.2 2)}

variable {V : Vacuum} {l : Height}

private theorem onSide_shift {i} {l r a : 𝓡} (h : a ∉ uIcc r l) (ha : onSide i l a) :
    onSide i r a := by
  cases i
  · exact lt_of_not_ge fun e => h (mem_uIcc_of_le e (le_of_lt ha))
  · rw [uIcc_comm] at h
    exact lt_of_not_ge fun e => h (mem_uIcc_of_le (le_of_lt ha) e)

private theorem same_side {i j} {l a : 𝓡} (h : onSide i l a) (g : onSide j l a) : i = j := by
  cases i <;> cases j <;> first | rfl | exact (lt_asymm h g).elim

theorem half_shift {r : Height} {i s}
    (hb : C.move s ∈ C.beyond r l) (hs : s ∈ C.half l i) :
    s ∈ C.half r i := by
  refine ⟨hs.1, onSide_shift ?_ hs.2⟩
  intro he
  apply hb.2 (label s.2) _ he
  rw [coord_label]
  rfl

/-- The physical spot determines side and collar coordinates up to periods. -/
theorem Valid.half_fiber (h : C.Valid) (hl : C.Cut l)
    {i j s t} (hs : s ∈ C.half l i) (ht : t ∈ C.half l j) (e : C.move s = C.move t) :
    i = j ∧ s.1 = t.1 ∧ Like C.per (label s.2) (label t.2) ∧ s.2 2 = t.2 2 := by
  rcases s with ⟨p, x⟩
  rcases t with ⟨q, y⟩
  have ep : p = q := congrArg Prod.fst e
  subst q
  obtain ⟨hw, ea⟩ := (h.chart_eq_iff hs.1 ht.1).mp (congrArg Prod.snd e)
  refine ⟨same_side hs.2 ?_, rfl, hw, ea⟩
  dsimp
  rw [hl.per hs.1.1 hw, ea]
  exact ht.2

theorem Valid.exists_half (h : C.Valid) (hl : C.Cut l)
    {s} (hs : s ∈ C.tube) (hx : C.move s ∈ C.outside l) :
    ∃ i, s ∈ C.half l i := by
  rcases ((h.move_outside_iff hl hs).mp hx).lt_or_gt with he | he
  · exact ⟨.inner, hs, he⟩
  · exact ⟨.outer, hs, he⟩

theorem covered (h : C.Valid) (hl : C.Cut l) :
    C.outside l ⊆ C.beyond C.center l ∪
      (C.move '' C.half l .inner ∪ C.move '' C.half l .outer) := by
  intro x hx
  by_cases ht : x ∈ C.move '' C.tube
  · obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨i, hi⟩ := h.exists_half hl hs hx
    cases i
    · exact Or.inr (Or.inl ⟨s, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, hi, rfl⟩)
  exact Or.inl ⟨hx.1, fun z a ha e =>
    ht ⟨_, h.center.between hl hx.1 ha, Prod.ext rfl e⟩⟩

private theorem agree_beyond (h : C.Valid) (g : C.Good V) (hl : C.Cut l)
    {v : Water} (hf : EqOn v V.1 (C.move '' C.tube)ᶜ)
    (hc : ∀ i, ∀ s ∈ C.half l i, v (C.move s) = V.2 i s) :
    EqOn v V.1 (C.beyond C.center l) := by
  intro x hx
  by_cases ht : x ∈ C.move '' C.tube
  · obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨i, hi⟩ := h.exists_half hl hs ⟨hx.1, fun a => hx.2 a _ right_mem_uIcc⟩
    exact (hc i s hi).trans (g.agree hs (half_shift hx hi).2).symm
  exact hf ht

theorem Valid.eq_beyond (h : C.Valid) (g : C.Good V) (hl : C.Cut l)
    {v} (hv : C.Refilled V l v) :
    EqOn v V.1 (C.beyond C.center l) :=
  agree_beyond h g hl hv.far (fun _ _ hs => hv.good.agree hs.1 hs.2)

theorem Valid.refill (h : C.Valid) (g : C.Good V) (hl : C.Cut l) :
    ∃ v, C.Refilled V l v := by
  -- Consistency: select the branch determined by the spot where possible.
  have aux (x : Spot) : ∃ z, (x ∉ C.move '' C.tube → z = V.1 x) ∧
      ∀ i, ∀ s ∈ C.half l i, C.move s = x → z = V.2 i s := by
    by_cases hx : ∃ i, x ∈ C.move '' C.half l i
    · obtain ⟨i, ⟨p, y⟩, hs, rfl⟩ := hx
      refine ⟨V.2 i (p, y), fun hf => (hf ⟨_, hs.1, rfl⟩).elim, ?_⟩
      rintro j ⟨q, w⟩ ht e
      obtain ⟨rfl, ep, like, eq⟩ := h.half_fiber hl hs ht e.symm
      change p = q at ep
      subst q
      exact g.per i hs.1 ht.1 like eq
    exact ⟨V.1 x, fun _ => rfl, fun i s hs e => (hx ⟨i, s, hs, e⟩).elim⟩
  choose v hv hw using aux
  have hf : EqOn v V.1 (C.move '' C.tube)ᶜ := fun _ => hv _
  have hc i s (hs : s ∈ C.half l i) := hw _ i s hs rfl
  refine ⟨v, ⟨?_, g.branch, g.per, fun hs he => hc _ _ ⟨hs, he⟩⟩, hf⟩
  -- Patch nearly-internal fields from beyond and the two halves.
  have ob := h.open_beyond h.center hl
  have oh (i) : OpenRep (C.half l i) := h.open_half hl.toLevel i
  have sub (i) : C.half l i ⊆ C.tube := fun _ hx => hx.1
  have oi (i) := h.open_image (oh i) (sub i)
  have fb : Fluid Prod.snd (C.beyond C.center l) v :=
    (g.physical.mono fun _ hx => ⟨hx.1, fun z => hx.2 z _ left_mem_uIcc⟩).congr ob.isOpen
      (agree_beyond h g hl hf hc)
  have fi (i) : Fluid Prod.snd (C.move '' C.half l i) v :=
    h.fluid (oh i) (sub i) (((g.branch i).mono (sub i)).congr (oh i).isOpen (fun _ => hc i _))
  exact (fb.union ((fi _).union (fi _) (oi _) (oi _)) ob ((oi _).union (oi _))).mono (covered h hl)

end Collar

/-!
## Combining vacuum data

Operations on joint vacuum families for assembling across
stages of Paper II A14–A16.
-/

def pullWater (π : Panel → Panel) (v : Water) : Water := fun s => v (π s.1, s.2)

def pullVac (π : Panel → Panel) (V : Vacuum) : Vacuum :=
  (pullWater π V.1, fun i => pullWater π (V.2 i))

def scaleWater (c : Panel → 𝓡) (v : Water) : Water := fun s => c s.1 • v s

def scaleVac (c : Panel → 𝓡) (V : Vacuum) : Vacuum :=
  (scaleWater c V.1, fun i => scaleWater c (V.2 i))

def Collar.over (C : Collar) (B : Set Panel) : Collar :=
  {C with base := B}

def Collar.pull (C : Collar) (π : Panel → Panel) (B : Set Panel) : Collar where
  base := B
  per := C.per
  center := fun s => C.center (π s.1, s.2)
  width := fun s => C.width (π s.1, s.2)
  chart := fun s => C.chart (π s.1, s.2)

end HarmonicTransfer.Gap

end

/-!
## Combining vacuum data (proofs)
-/

namespace HarmonicTransfer.Gap
open Analysis.AsymptoticField Set

variable [Scale]

private theorem fluid_pull {π : Panel → Panel} {S T : Set Spot} {B}
    {X : Spot → AsymptoticVector3} {v}
    (f : Fluid X S v)
    (r : RegularOn π B) (b : MapsTo Prod.fst T B)
    (m : MapsTo (fun s => (π s.1, s.2)) T S) :
    Fluid (fun s => X (π s.1, s.2)) T (pullWater π v) where
  reg := f.reg.comp ((r.comp (.fst .id) b).prod (.snd .id)) m
  harm hs := f.harm (m hs)

public theorem Collar.Good.pull {C : Collar} {π B V}
    (h : MapsTo π B C.base) (r : RegularOn π B) (g : C.Good V) :
    (C.pull π B).Good (pullVac π V) := by
  have mt : MapsTo (fun s => (π s.1, s.2)) (C.pull π B).tube C.tube :=
    fun _ hs => ⟨h hs.1, hs.2⟩
  exact {
    physical := fluid_pull g.physical r (fun _ hs => hs.1)
      (fun _ hs => ⟨h hs.1, hs.2⟩)
    branch i := fluid_pull (g.branch i) r (fun _ hs => hs.1) mt
    per i {_ _ _} hs ht := g.per i (mt hs) (mt ht)
    agree hs e := g.agree (mt hs) e
  }

public theorem Fluid.add {X S v w} (f : Fluid X S v) (g : Fluid X S w) (o : IsOpen S) :
    Fluid X S (v + w) := by
  refine ⟨f.reg.add g.reg, ?_⟩
  intro p x hx
  have rv := reg_slice f.reg o hx
  have rw := reg_slice g.reg o hx
  have hv := f.harm hx
  have hw := g.harm hx
  change LayerPotential.HarmonicAt _ (fun y => (v (p, y)).1 + (w (p, y)).1)
    (fun y => (v (p, y)).2 + (w (p, y)).2) _
  constructor
  · intro d
    rw [rv.fst.cdr.dirDerivWithin_add rw.fst.cdr, hv.grad, hw.grad, add_dotProduct]
  · intro d e
    simp only [rv.snd.cdr.dirDerivWithin_add rw.snd.cdr, add_dotProduct]
    rw [hv.symm, hw.symm]
  · intro d e l
    simp only [rv.snd.cdr.dirDerivWithin_add rw.snd.cdr, add_dotProduct]
    have h := congrArg₂ (· + ·) (hv.cyclic d e l) (hw.cyclic d e l)
    rw [add_zero] at h
    exact Eq.trans (by ac_rfl) h

private theorem cover {A B : Set Panel} {X S v}
    (a : OpenRep A) (b : OpenRep B) (o : OpenRep S) (m : MapsTo Prod.fst S (A ∪ B))
    (f : Fluid X (S ∩ (A ×ˢ univ)) v) (g : Fluid X (S ∩ (B ×ˢ univ)) v) :
    Fluid X S v :=
  (f.union g (o.inter (a.prod .univ)) (o.inter (b.prod .univ))).mono
    fun _ hx => Or.imp (fun i => ⟨hx, i, trivial⟩) (fun i => ⟨hx, i, trivial⟩) (m hx)

public theorem Collar.Good.glue {C : Collar} {A B V} (h : C.Valid) (a : OpenRep A) (b : OpenRep B)
    (e : C.base = A ∪ B) (f : (C.over A).Good V) (g : (C.over B).Good V) :
    C.Good V := by
  constructor
  · refine cover a b (h.open_outside h.center) (fun _ hx => e ▸ hx.1)
      (f.physical.mono ?_) (g.physical.mono ?_) <;>
      exact fun _ hx => ⟨hx.2.1, hx.1.2⟩
  · intro i
    exact cover a b h.open_tube (fun _ hx => e ▸ hx.1)
      ((f.branch i).mono fun _ hx => ⟨hx.2.1, hx.1.2⟩)
      ((g.branch i).mono fun _ hx => ⟨hx.2.1, hx.1.2⟩)
  · intro i p x y hx hy
    rcases (e ▸ hx.1 : p ∈ A ∪ B) with hp | hp
    · exact f.per i ⟨hp, hx.2⟩ ⟨hp, hy.2⟩
    · exact g.per i ⟨hp, hx.2⟩ ⟨hp, hy.2⟩
  · intro i s hs
    rcases (e ▸ hs.1 : s.1 ∈ A ∪ B) with hp | hp
    · exact f.agree ⟨hp, hs.2⟩
    · exact g.agree ⟨hp, hs.2⟩

private theorem fluid_scale {X S v} {c : Panel → 𝓡} {B}
    (f : Fluid X S v) (o : IsOpen S) (r : RegularOn c B) (m : MapsTo Prod.fst S B) :
    Fluid X S (scaleWater c v) := by
  refine ⟨(r.comp (.fst .id) m).smul f.reg, ?_⟩
  intro p x hx
  have rv := reg_slice f.reg o hx
  change LayerPotential.HarmonicAt _ (fun y => c p • (v (p, y)).1) (fun y => c p • (v (p, y)).2) _
  have h := f.harm hx
  constructor
  · intro d
    rw [rv.fst.cdr.dirDerivWithin_const_smul, h.grad, smul_dotProduct]
  · intro d e
    rw [rv.snd.cdr.dirDerivWithin_const_smul, rv.snd.cdr.dirDerivWithin_const_smul,
      smul_dotProduct, h.symm, smul_dotProduct]
  · intro d e l
    simp only [rv.snd.cdr.dirDerivWithin_const_smul, smul_dotProduct, ← smul_add, h.cyclic, smul_zero]

variable {C : Collar} {V W : Vacuum}

public theorem Collar.Good.restrict {B} (g : C.Good V) (m : B ⊆ C.base) :
    (C.over B).Good V :=
  pull (π := id) m .id g

public theorem Collar.Good.add (h : C.Valid) (f : C.Good V) (g : C.Good W) :
    C.Good (V + W) := by
  constructor
  · exact Fluid.add f.physical g.physical (h.open_outside h.center).isOpen
  · exact fun i => Fluid.add (f.branch i) (g.branch i) h.open_tube.isOpen
  · intro i _ _ _ hx hy he eq
    exact congrArg₂ (· + ·) (f.per i hx hy he eq) (g.per i hx hy he eq)
  · intro i s hs hi
    exact congrArg₂ (· + ·) (f.agree hs hi) (g.agree hs hi)

public theorem Collar.Good.scale {c : Panel → 𝓡}
    (h : C.Valid) (f : C.Good V) (r : RegularOn c C.base) : C.Good (scaleVac c V) := by
  constructor
  · exact fluid_scale f.physical (h.open_outside h.center).isOpen r (fun _ hx => hx.1)
  · exact fun i => fluid_scale (f.branch i) h.open_tube.isOpen r (fun _ hx => hx.1)
  · intro i _ _ _ hx hy he eq
    exact congrArg (_ • ·) (f.per i hx hy he eq)
  · intro i s hs hi
    exact congrArg (_ • ·) (f.agree hs hi)

public theorem Collar.Good.congr (h : C.Valid) (f : C.Good V)
    (he : EqOn W.1 V.1 (C.outside C.center)) (hb : ∀ i, EqOn (W.2 i) (V.2 i) C.tube) :
    C.Good W := by
  constructor
  · exact f.physical.congr (h.open_outside h.center).isOpen he
  · exact fun i => (f.branch i).congr h.open_tube.isOpen (hb i)
  · intro i _ _ _ hx hy
    rw [hb i hx, hb i hy]
    exact f.per i hx hy
  · intro i s hs hi
    rw [hb i hs, he ((h.move_outside_iff h.center hs).mpr _), f.agree hs hi]
    cases i
    · exact ne_of_lt hi
    · exact ne_of_gt hi

end HarmonicTransfer.Gap

end OAI.MathematicalPhysics.NavierStokes
