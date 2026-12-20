module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Fit
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.WidthMean
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackSign

/-!
# Width and dispersion compatibility
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet OAI.NumberTheory.HeckeWeil.AR PermCharge CAL
open scoped BigOperators

variable {C : Sheet} [C.Length] [C.Complete] [C.Linear KB] [C.Tensor] [C.Rectangle]
  {A : StageA C} {β : Beta} {K γ ε : ℝ}

namespace StageA.Valid

variable (h : A.Valid β K γ ε)
include h

lemma color_inc {f g : A.Λ → KB} {l} (he : f l = g l) :
    (A.paper.letter.color f).arr ⊚ A.P.X.inc l =
      (A.paper.letter.color g).arr ⊚ A.P.X.inc l := by
  let m := A.paper.letter.lane {l}
  have hi : m.arr ⊚ A.P.X.inc l = A.P.X.inc l := by
    rw [show m.arr = _ from h.grid_lane l, Arr.comp_assoc, Stack.pr_inc]
    simp
  rw [← hi, ← Arr.comp_assoc, ← Arr.comp_assoc, ← Ob.Hom.arr_mul, ← Ob.Hom.arr_mul]
  unfold m
  rw [Grid.lane_apply, ← map_mul, ← map_mul]
  have he' : f * ({l} : Set _).indicator 1 = g * ({l} : Set _).indicator 1 := by
    funext i
    by_cases i = l <;> simp [*]
  rw [he']

lemma lane_arr (s) :
    (A.paper.letter.lane s).arr = A.P.X.diagInd s := by
  classical
  refine A.P.X.inc_ext (Ob.Hom.on _) (A.P.X.diagInd_on _) fun l => ?_
  rw [Grid.lane_apply, Stack.diagInd_inc]
  split
  · rw [h.color_inc (g := 1) (by simp [*])]
    simp
  · rw [h.color_inc (g := 0) (by simp [*])]
    simp

lemma lane_cut (s) :
    A.paper.letter.lane.cut s = A.P.X.mask s := by
  change (A.paper.letter.lane s).arr.im = _
  rw [h.lane_arr, Stack.im_diagInd]

lemma charge_cut (a : A.Λ → ℝ) (t) :
    cut (A.P.X.chargeFlag a) t = (A.paper.letter.tint {l | t ≤ a l}).space :=
  Subtype.ext <| (A.P.X.atCut_chargeFlag a t).trans
    ((A.paper.letter.tint_space _).trans (h.lane_cut _)).symm

end StageA.Valid

namespace CAL.Pencil

private def bit : Bool ≃ ZMod 2 where
  toFun b := cond b 1 0
  invFun i := decide (i ≠ 0)
  left_inv := by decide
  right_inv := by decide

private def bits (I) : Bits I ≃ Signs I :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl I) bit)
    (Equiv.arrowCongr (Equiv.refl I) bit)

private def nz (i : ZMod 2) : KB := if i = 0 then 1 else -1

private lemma nz_add (i j) : nz (i+j) = nz i * nz j := by
  obtain ⟨i, rfl⟩ := bit.surjective i
  obtain ⟨j, rfl⟩ := bit.surjective j
  cases i <;> cases j <;> simp [nz, bit, show (1:ZMod 2)+1 = 0 from rfl]

private lemma probe_sign {I Λ : Type} [Fintype I] (π : Λ → Equiv.Perm I) (b : Bits I) (l) :
    Probe.signVal π b l = nz (PermCharge.parity (π l) (bits I b)) := by
  classical
  unfold Probe.signVal PermCharge.parity
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [nz]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, nz_add, ih]
    congr 1
    change _ = nz (bit (b.1 i) * bit (b.2 (π l i)))
    cases b.1 i <;> cases b.2 (π l i) <;> rfl

variable (h : A.Valid β K γ ε) (c : Chart A.W.columnShell ℝ)
include h

private lemma disp (y : A.W.Flag) : (spool A c).dispersion y = (P A y).dispersion := by
  refine Fintype.expect_equiv (bits A.I) _ _ fun b => ?_
  let p := (spool A c).P.sign A.P.π b
  let a (l) := PermCharge.parity (A.P.π l) (bits A.I b)
  have ea : p.arr = A.P.X.diagSign a := by
    refine A.P.X.inc_ext p.on (A.P.X.diagSign_on _) fun l => ?_
    rw [Stack.diagSign_inc]
    change (A.paper.letter.color (Probe.signVal A.P.π b)).arr ⊚ _ = _
    have ps : Probe.signVal A.P.π b l = nz (a l) := probe_sign ..
    split
    · rw [h.color_inc (g := 1) (by simp [nz, *])]
      simp
    · rw [h.color_inc (g := -1) (by simp [nz, *])]
      simp [Arr.neg_comp]
  change dist y (actF p y) ^ 2 =
    dist y (A.W.ofCuts (fun t => (A.P.X.diagSign a).map (y.atCut t))) ^ 2
  have ef : actF p y = A.W.ofCuts (fun t => p.arr.map (y.atCut t)) := by
    conv_lhs => rw [← Cut.ofCuts_atCut (actF p y)]
    apply congrArg
    funext t
    exact congrArg Subtype.val (cut_actF ((spool A c).P.sign_unit _ _) y t)
  rw [ef, ea]

private def a (A : StageA C) (z : Fin A.n → Signs A.I) (l : A.Λ) :=
  pooled (A.P.π l) z

omit h [C.Rectangle] in
private lemma w (x : A.W.Flag) :
    W A x = (𝔼 z, A.P.X.width x (a A z)) / A.n := rfl

lemma cover : Cover A where
  disp := disp h
  lip y z := by
    have hn : 0 < (A.n : ℝ) := by exact_mod_cast h.n
    rw [← sub_le_iff_le_add', w, w, ← sub_div, div_le_iff₀ hn,
      ← Finset.expect_sub_distrib, dist_comm]
    calc
      _ ≤ 𝔼 b, 2 * dist z y * size (A.P.X.chargeFlag (a A b)) := by
        refine Finset.expect_le_expect fun b _ => ?_
        exact (le_abs_self _).trans (A.P.X.width_dist z y _)
      _ ≤ 2 * dist z y * (Real.sqrt A.P.X.total.rk * Real.sqrt A.n) := by
        rw [← Finset.mul_expect]
        exact mul_le_mul_of_nonneg_left (A.P.X.expect_size_chargeFlag_le _
          (fun l => expect_pooled_sq_le (A.P.π l))) (by positivity)
      _ = _ := by
        rw [h.raw.rk, Real.sqrt_one, one_mul]
        field_simp
        rw [Real.sq_sqrt hn.le]
  charges c' o i x hx := by
    intro f
    have keeps (s) : f.Keeps (A.paper.letter.tint s).p :=
      ((spool A c').beam o).keeps_B i _
    have pairEq (d : A.Λ → ℝ) :
        pair (f.outF false x) (A.P.X.chargeFlag d) +
          pair (f.outF true x) (A.P.X.chargeFlag d) =
          2 * pair x (A.P.X.chargeFlag d) := by
      have hy : StableF f.m.p (A.P.X.chargeFlag d) := by
        intro t
        rw [h.charge_cut]
        exact Mask.stable_space _ (keeps _).mask
      have fixed (b) : f.outF b (A.P.X.chargeFlag d) = A.P.X.chargeFlag d := by
        refine cut_ext fun t => ?_
        rw [Fork.cut_outF, h.charge_cut, f.fixed (keeps _)]
      simpa only [fixed] using f.pair_outF hx hy
    rw [w, w, w, ← add_div, ← mul_div_assoc, Finset.mul_expect,
      ← Finset.expect_add_distrib]
    congr 1
    refine Finset.expect_congr rfl fun z _ => ?_
    unfold Stack.width
    linear_combination -pairEq (a A z) - pairEq (-a A z)

end CAL.Pencil
end OAI.NumberTheory.BSD.RADCOM.C11
