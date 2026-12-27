module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Reflect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Rank transposition with constraints
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

lemma cyl_fmap (U : A.C) (S : Subobject X) :
    (⊤ : Subobject U).tensor S = S.fmap (tensorLeft U) := top_tensor_image ..

lemma cyl_inf (U : A.C) [Bundle U] (S T : Subobject X) :
    (⊤ : Subobject U).tensor (S ⊓ T) = Subobject.tensor ⊤ S ⊓ Subobject.tensor ⊤ T := by
  rw [cyl_fmap, Subobject.fmap_inf, cyl_fmap, cyl_fmap]

section
variable (U : A.C) [Neutral U]

def Knot.after (k : Knot F X) : Knot F (U ⊗ X) :=
  { k with Y := U ⊗ k.Y, neutral := inferInstance, f := U ◁ k.f }

lemma Knot.place_after [Shifts A] (k : Knot F X) (y : TimeAxis) :
    (k.after U).place y = (⊤ : Subobject U).tensor (k.place y) := by
  simp only [place, after]
  let d := wind A F k.v k.s y
  have t : (d.down k.Y).fmap (tensorLeft U) = d.down (U ⊗ k.Y) := by
    rw [← cyl_fmap, top_tensor_kernel]
    exact d.kernel_whiskerLeft_π ..
  rw [cyl_fmap, Subobject.fmap_pull]
  exact congrArg (Subobject.pull (U ◁ k.f)) t.symm

lemma patch_after [Shifts A] [DecidableEq (Knot F (U ⊗ X))]
    (K : Finset (Knot F X)) (y : TimeAxis) :
    patch (K.image (Knot.after U)) y = (⊤ : Subobject U).tensor (patch K y) := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | insert k K _ ih => rw [Finset.image_insert, patch_insert, patch_insert,
      ih, k.place_after U, cyl_inf]

omit [Neutral U] in
lemma doubleBack_naturality (Z : A.C) (f : X ⟶ Y) :
    (doubleBack U Z X).hom ≫ Z ◁ U ◁ f =
      U ◁ Z ◁ f ≫ (doubleBack U Z Y).hom := by
  simp only [doubleBack, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
    ← associator_naturality_right]
  rw [← whisker_exchange_assoc,
    Iso.inv_comp_eq, ← associator_naturality_right_assoc, Iso.hom_inv_id_assoc]

omit [Neutral U] in
lemma pull_doubleBack_cylL (s : Cut Z) (Y : A.C) :
    pullCut (doubleBack U Z Y).hom (cylL s (U ⊗ Y)) = cylR U (cylL s Y) := by
  change pullCut ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ Y ≫ (α_ _ _ _).hom) _ = _
  rw [pullCut_comp, pullCut_comp, cylL, ← tensorCut_top_top U Y,
    pullCut_associator, pullCut_whiskerRight, pullCut_braiding, pullCut_associator_inv]
  rfl

variable (T : Tape A)

lemma Knot.pin_after (k : Knot F X) (w : ℝ) :
    pullCut (doubleBack U _ _).hom ((k.after U).pin T w) = cylR U (k.pin T w) := by
  simp only [pin, after]
  rw [← pullCut_comp, doubleBack_naturality, pullCut_comp,
    pull_doubleBack_cylL, cylR, pullCut_whiskerLeft]
  rfl

lemma braid_after [DecidableEq (Knot F (U ⊗ X))]
    (K : Finset (Knot F X)) (w : ℝ) :
    pushCut (doubleBack U _ _).hom (cylR U (T.braid K w)) =
      T.braid (K.image (Knot.after U)) w := by
  suffices pullCut (doubleBack U _ _).hom (T.braid (K.image (Knot.after U)) w) =
      cylR U (T.braid K w) by rw [← this, pushCut_pullCut_of_epi]
  classical
  induction K using Finset.induction with
  | empty => simp [cylR]
  | insert k K _ ih =>
    rw [Finset.image_insert, braid_insert, braid_insert, pullCut_inf,
      ih, k.pin_after U]
    simp [cylR, tensorCut_inf]

end

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] [T.Detection]
  [Neutral X] {s : Cut X}

lemma braid_transpose (hs : T.Core F s) (rs : Rational s)
    (K : Finset (Knot F X)) (w v : ℝ) {m : Profile} (hm : m.Regular F) :
    Hcut (T.Γ w s ⊓ T.braid K w ⊓ cylL (T.kernel w m) X) v =
      H0 ((sat (T.kernel v m.transpose) : A.C) ⊗
        ((sat s ⊓ patch K 1 : Subobject X) : A.C)) w := by
  classical
  have k := T.core_kernel w hm.nonneg hm.atLevel
  have t := T.core_kernel v hm.transpose.nonneg hm.transpose.atLevel
  have c := (k.cylL X).inf (T.core_clear F (hs.clear_Γ w))
  have b := T.core_clear F (T.clear_braid K w)
  have r := T.rational_kernel (w := v) hm.transpose.nonneg hm.transpose.compact hm.transpose.bv
  rw [inf_right_comm, inf_comm (T.Γ w s), ← (c.inf b).size_Γ,
    ← size_pushCut_mono (doubleBack _ _ _).hom,
    c.Γ_inf b, T.Γ_of_clear (T.clear_braid K w), pushCut_inf, braid_after, reflect hs hm,
    (t.tensor hs).size_braid (r.tensor rs),
    patch_after, r.sat_tensor rs, r.saturated.tensor_eq_inf, inf_assoc, ← cyl_inf,
    ← r.saturated.tensor_eq_inf]
  exact H0_iso (asIso (Subobject.tensorπ _ _)).symm w

private lemma slope_match {f : ℝ → ℝ} {a b c d e : ℝ}
    (h : Tendsto (fun v => f v - v*a) atTop (𝓝 b))
    (k : ∀ᶠ v in atTop, f v ∈ Set.Icc (v*c + d) (v*c + e)) :
    a = c := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨v, ⟨l,_⟩, hi, big⟩ := (k.and ((h.eventually
      (gt_mem_nhds (lt_add_one b))).and
      (eventually_gt_atTop ((b+1-d)/(c-a))))).exists
    change _ < b+1 at hi
    linarith only [l, hi, (div_lt_iff₀ (sub_pos.mpr lt)).mp big]
  · obtain ⟨v, ⟨_,u⟩, lo, big⟩ := (k.and ((h.eventually
      (lt_mem_nhds (sub_one_lt b))).and
      (eventually_gt_atTop ((e-(b-1))/(a-c))))).exists
    change b-1 < _ at lo
    linarith only [u, lo, (div_lt_iff₀ (sub_pos.mpr gt)).mp big]

lemma Core.size_braid_wall {s : Cut X} (hs : T.Core F s) (rs : Rational s)
    (K : Finset (Knot F X)) (w : ℝ) {m : Profile} (hm : m.Regular F) :
    size (T.Γ w s ⊓ T.braid K w ⊓ H.cylL (T.kernel w m) X) =
      H0 ((sat s ⊓ patch K 1 : Subobject X) : A.C) (w - m.mu) := by
  have := tensorSlope_good A
  let L := sat s ⊓ patch K 1
  let b := H0 (L : A.C) (w-m.mu)
  let e := -m.transpose.mu * b
  have g := T.rational_kernel (w := w) hm.nonneg hm.compact hm.bv
  refine slope_match
    (d := e - m.transpose.energy * mass (L : A.C)) (e := e)
    ((((hs.clear_Γ w).inf (T.clear_braid K w)).rational.inf
      (g.tensor (rational_top X))).lim_Hcut) ?_
  filter_upwards [eventually_gt_atTop m.transpose.mu] with v hv
  let J := sat (T.kernel v m.transpose)
  have r := T.rational_kernel (w := v) hm.transpose.nonneg hm.transpose.compact hm.transpose.bv
  have h0 : H0 (J : A.C) m.mu = 0 := by
    rw [show J = _ from rfl, r.H0_sat, ← Profile.nu_transpose]
    exact T.Hcut_kernel_zero _ hm.transpose.lsc
  have mJ : mass (J : A.C) = v-m.transpose.mu := by
    rw [show J = _ from rfl, r.mass_sat, T.size_kernel _ hm.transpose.nonneg,
      posPart_eq_self.mpr (sub_nonneg.mpr hv.le)]
  have h1 : H1 (J : A.C) m.mu = m.transpose.energy := by
    rw [H1, h0, chi, mJ]
    have h := T.cutDeg_kernel hm.transpose.nonneg hm.transpose.compact hm.transpose.bv hv
    rw [Profile.nu_transpose] at h
    change -deg (J : A.C) = _ at h
    linarith
  rw [← H.cylL, braid_transpose hs rs K w v hm]
  have l := le_H0_tensor (J : A.C) (L : A.C) m.mu (w-m.mu)
  have h := H0_tensor_le (J : A.C) (L : A.C) m.mu (w-m.mu)
  rw [h0, mJ, add_sub_cancel] at h
  rw [mJ, h1, add_sub_cancel] at l
  constructor
  · unfold e b
    linear_combination l
  · unfold e b
    linear_combination h

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
