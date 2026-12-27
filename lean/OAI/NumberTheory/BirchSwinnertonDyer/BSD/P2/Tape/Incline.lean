module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Audience
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

private lemma half_slope (f : X ⟶ Y) {g : ℝ} (hg : 0 ≤ g) :
    g * size (pushCut f ⊤) ≤ H1 X 0 + H0 Y (2*g) := by
  have low : g * dirDist ⊤ (geCut X (-g)) ≤ H1 X 0 := by
    have s := H0_support_ge X (-g) 0
    rw [neg_neg] at s
    have t := chi_le_H0 X g
    have u := H0_sub_H1 X 0
    rw [dirDist, top_inf_eq, size_cut_top]
    unfold chi at t u
    linarith
  have high : g * size (geCut Y (-g)) ≤ H0 Y (2*g) := by
    have s := H0_support_ge Y (-g) (2*g)
    rw [neg_neg] at s
    linarith only [s, H0_nonneg Y g]
  have r : size (pushCut f ⊤) ≤
      dirDist ⊤ (geCut X (-g)) + size (geCut Y (-g)) :=
    (size_le_dirDist_add_size _ (pushCut f (geCut X (-g)))).trans
      (add_le_add (dirDist_pushCut_le ..) (size_mono (push_geCut_le ..)))
  apply (mul_le_mul_of_nonneg_left r hg).trans
  rw [mul_add]
  exact add_le_add low high

private lemma low_shift [Neutral X] {W : Cut X} (h : Clear W) {e g : ℝ}
    {f : X ⟶ Y} {M : Subobject Y}
    (k : GapLE ((sat W).push f) M e) (hg : 0 ≤ g) :
    g * size (pushCut f W) ≤ e + H0 (M : A.C) (2*g) := by
  let V := sat W ⊓ M.pull f
  rw [gapLE_push_iff] at k
  have vw : liftCut V = W := by
    rw [liftCut_inf, inf_of_le_left k.lift, h.rational.liftCut_sat]
  have lo : H1 (V : A.C) 0 ≤ e := by
    have d := k.le
    rw [dgap_eq, subdeg_sat, h.2] at d
    change 0 - deg (V : A.C) ≤ e at d
    have u := H0_sub_H1 (V : A.C) 0
    rw [chi] at u
    have b := H0_sub_le V 0
    rw [H0_neutral X, max_self, zero_mul] at b
    linarith
  have p : V.push f ≤ M := Subobject.push_le_iff_le_pull.mpr inf_le_right
  refine le_trans ?_ ((half_slope (Subobject.subRestrict f p) hg).trans (add_le_add_left lo _))
  exact mul_le_mul_of_nonneg_left (by
    rw [← vw, ← pushCut_arrow_top, ← pushCut_comp, ← Subobject.subRestrict_arrow f p, pushCut_comp]
    exact size_pushCut_le ..) hg

lemma tensor_down (d : Depth A) (X Y : A.C) [Bundle X] :
    Subobject.tensor (⊤ : Subobject X) (d.down Y) = d.down (X ⊗ Y) := by
  rw [top_tensor_image]
  change (d.down Y).fmap (tensorLeft X) = _
  rw [← d.kernel_π Y, Subobject.fmap_kernel]
  exact d.kernel_whiskerLeft_π X Y

lemma down_tensor (d : Depth A) (X Y : A.C) [Bundle Y] :
    (d.down X).tensor (⊤ : Subobject Y) = d.down (X ⊗ Y) := by
  rw [tensor_top_image]
  change (d.down X).fmap (tensorRight Y) = _
  rw [← d.kernel_π X, Subobject.fmap_kernel]
  exact d.kernel_π_whiskerRight X Y

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] [Neutral X] {d : Depth A}
  {a : ℝ} {W : Cut (T.obj a ⊗ X)}

lemma Reads.bot_below (h : T.Reads F W (d.down X)) (ha : 0 < a) (hd : a < d.cost) :
    W = ⊥ := by
  let J := Classical.ofNonempty (α := Concert F)
  rw [← size_eq_zero]
  suffices size W ≤ a * 0 from le_antisymm (this.trans_eq (mul_zero _)) (size_nonneg _)
  refine J.audience h.clear ha.le fun ε hε ↦ ?_
  let g := (d.cost-a)/2
  have hg : 0 < g := half_pos (sub_pos.mpr hd)
  have me := mass_nonneg X
  let r := (g*ε)/(1+mass X)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [J.little T ha hr, h.leak J r hr] with n hn en
  rw [Bleed, tensor_down] at en
  rw [zero_add]
  apply le_of_mul_le_mul_left _ hg
  refine (low_shift h.clear en hg.le).trans ?_
  rw [Depth.H0_down, show 2*g-d.cost = -a+0 by unfold g; ring]
  let := tensorSlope_good A
  apply (add_le_add (le_refl _) (H0_tensor_le ..)).trans
  rw [H0_neutral X, max_self, zero_mul, mul_zero, add_zero]
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hn me)).trans
  apply le_of_eq
  have eq : r * (1+mass X) = g*ε := div_mul_cancel₀ _ (by positivity)
  linear_combination (J.m n)*eq

lemma Reads.ceiling (h : T.Reads F W (d.down X)) (r : Nat.Primes)
    (off : ∀ D, d.Coprm (A.shiftP r D)) :
    size W ≤ (a-d.cost)⁺ * mass X := by
  have base := size_mono (le_top (a := W))
  rw [size_cut_top, mass_tensor, mass_obj] at base
  rcases le_or_gt a 0 with ha|ha
  · simpa only [posPart_of_nonpos ha,
      posPart_of_nonpos (sub_nonpos.mpr (ha.trans d.cost_nonneg))] using base
  rcases d.cost_nonneg.eq_or_lt with hd|hd
  · simpa only [← hd, sub_zero] using base
  rcases lt_or_ge a d.cost with had|had
  · rw [h.bot_below ha had, size_bot]
    exact mul_nonneg (posPart_nonneg _) (mass_nonneg _)
  rw [posPart_of_nonneg (sub_nonneg.mpr had)]
  have u := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio d.cost)
    (show Tendsto id (𝓝 d.cost) _ from tendsto_id))
  apply ge_of_tendsto (((tendsto_const_nhds (x := a)).sub u).mul_const (mass X))
  filter_upwards [self_mem_nhdsWithin, u.eventually (lt_mem_nhds hd)] with b hb hb0
  change b < _ at hb
  change 0 < b at hb0
  let f := T.radix r b a ▷ X
  have p := (h.pull_radix r (hb.le.trans had) off le_rfl).bot_below hb0 hb
  have k := dirDist_pushCut f ⊤ W
  rw [dirDist_eq_size_sup_sub, p, dirDist_bot, size_cut_top, mass_tensor, mass_obj,
    posPart_of_nonneg hb0.le] at k
  have g := size_mono (le_top (a := pushCut f ⊤ ⊔ W))
  rw [size_cut_top, mass_tensor, mass_obj, posPart_of_nonneg ha.le] at g
  rw [id_eq]
  linarith only [k,g]

lemma Reads.ceiling_greatest (h : T.Reads F W (d.down X)) (r : Nat.Primes)
    (off : ∀ D, d.Coprm (A.shiftP r D)) (rank : size W = (a-d.cost)⁺ * mass X) :
    IsGreatest {V | T.Reads F V (d.down X)} W := by
  refine ⟨h, fun V k ↦ ?_⟩
  have u := h.sup k
  rw [sup_idem] at u
  have j := (u.ceiling r off).trans_eq rank.symm
  apply dirDist_eq_zero.mp
  refine le_antisymm ?_ (dirDist_nonneg _ _)
  rw [dirDist_eq_size_sup_sub, sup_comm]
  exact sub_nonpos.mpr j

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
