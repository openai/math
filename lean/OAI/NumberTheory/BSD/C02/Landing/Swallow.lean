module

public import OAI.NumberTheory.BSD.C02.Landing.High
public import OAI.NumberTheory.BSD.C02.Assign.Core
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Square wing and fork relations

Shaped into copy slots. Matrix algebra for `GraphData`; in particular,
fork addition uses the rational shear on the outer slot.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Landing HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K}
variable {A B C : Row I}

namespace Landing

abbrev Twins (A : Row I) := RowWeb.duo.row * A

abbrev tie (A : Row I) : Row.Iso (A+A) (Twins A) := Row.duoIso A

abbrev Tail (A : Row I) : Row I := A + (A+A)

/-- Source + three targets, reshaped. -/
def tieFour (A : Row I) : Row.Iso (A + Tail A) (Twins (Twins A)) :=
  (Row.sumAssoc A A (A+A)).symm.trans (((tie A).sum (tie A)).trans (tie (Twins A)))

def twirl (A : Row I) : Row.Iso (Twins (Twins A)) (Twins (Twins A)) :=
  fun _ => {
    toFun := fun (i,j,x) => (j,i,x)
    invFun := fun (i,j,x) => (j,i,x)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

def back (e : A.Iso A) : Row.Iso (Twins A) (Twins A) :=
  Row.copyIso _ _ (.refl _) (fun | false => .refl A | true => e)

def stretch (e : Row.Iso (A*B) C) : Row.Iso (Twins A * B) (Twins C) :=
  (Row.prodAssoc _ _ _).trans (.prod (.refl _) e)

def pairT (M N : Mat a B A) : Mat a (Twins B) A :=
  Mat.perm a (tie B) * M.pair N

def tail (M N : Mat a A A) : Mat a (Tail A) A :=
  M.pair (Mat.pair (1 : Mat a A A) N)

theorem integral_tail {M N : Mat a A A} (hm : M.Integral) (hn : N.Integral) :
    (tail M N).Integral := hm.pair (Mat.integral_one.pair hn)

private theorem pairT_apply (M N : Mat a B A) (i : I) (b : Bool) (j : B i) (k : A i) :
    pairT M N i (b, j) k = Bool.rec M N b i j k := by
  rw [pairT, Mat.perm_mul_apply]; cases b <;> rfl

private theorem pairT_add (M N P Q : Mat a B A) :
    pairT M N + pairT P Q = pairT (M + P) (N + Q) := by
  ext i ⟨j,k⟩ l
  rw [Mat.add_apply, Matrix.add_apply]
  rw [pairT_apply, pairT_apply, pairT_apply]; cases j <;> rfl

private theorem twirl_pairT (M N P Q : Mat a B A) :
    Mat.perm a (twirl B) * pairT (pairT M N) (pairT P Q) =
      pairT (pairT M P) (pairT N Q) := by
  ext i ⟨j,k,f⟩ l
  rw [Mat.perm_mul_apply]
  change pairT (pairT M N) (pairT P Q) i (k,j,f) l = _
  rw [pairT_apply, pairT_apply]
  cases j <;> cases k <;> dsimp only [Bool.rec] <;> rw [pairT_apply, pairT_apply]

private theorem tie_tail (M N : Mat a A A) :
    Mat.perm a (tieFour A) * Mat.pair (1 : Mat a A A) (tail M N) =
      pairT (pairT 1 M) (pairT 1 N) := by
  ext i ⟨j,k,f⟩ l
  rw [Mat.perm_mul_apply]
  rw [pairT_apply]; cases j <;> dsimp only [Bool.rec] <;> rw [pairT_apply] <;> cases k <;> rfl

/-- Lower shear in two copies. -/
def leanTwo (A : Row I) : Change a (Twins A) (Twins A) :=
  (Change.perm a (tie A)).symm.trans
    ((Change.lower (1 : Mat a A A)).trans (.perm _ (tie A)))

theorem integral_leanTwo (A : Row I) :
    (leanTwo (a := a) A).Integral :=
  (Change.integral_perm _).symm.trans
    ((Change.integral_lower Mat.integral_one).trans (Change.integral_perm _))

private theorem lean_pairT (M N : Mat a B A) :
    (leanTwo (a := a) B).hom * pairT M N = pairT M (M+N) := by
  rw [leanTwo, pairT, pairT, ← Change.perm_hom, Change.trans_hom,
    Change.symm_hom, Mat.mul_assoc, Change.inv_hom_cancel_left,
    Change.trans_hom, Mat.mul_assoc, Change.lower_hom, Mat.pair_mul,
    Mat.fst_mul_pair, Mat.copair_mul_pair, Mat.one_mul, Mat.one_mul]

end Landing

namespace WOps
variable [CharZero K] [a.Air] {D : Catalog S}
variable (W : WOps a D) {R : Rack D}

def twin (x y : W R A) : W R (Twins A) :=
  W.perm (tie A) (W.sum (.refl A) x y)

def swallow (R : Rack D) (M : Mat a A A) (s : ℝ) : W R (Twins A) :=
  W.perm (tie A) (W.wing R M s)

def forked (R : Rack D) (M N : Mat a A A) (s : ℝ) : W R (Twins (Twins A)) :=
  W.perm (tieFour A) (W.wing R (tail M N) s)

variable [WCore W]

theorem swallow_zero (A : Row I) (s : ℝ) :
    W.swallow R (0 : Mat a A A) s = W.twin (shift 0 s) 0 := by
  rw [swallow, twin, W.wing_shift _ (.refl A), Change.lower_zero, W.act_refl]

theorem swallow_one (A : Row I) (s : ℝ) :
    W.swallow R (1 : Mat a A A) s = W.act (leanTwo A) (W.twin (shift 0 s) 0) := by
  rw [swallow, twin, W.wing_shift _ (.refl A), leanTwo, perm,
    W.act_trans, W.symm_act, W.act_trans]

theorem swallow_back {M : Mat a A A} (e : A.Iso A) (he : M = Mat.perm a e) (s : ℝ) :
    W.perm (back e) (W.swallow R 1 s) = W.swallow R M s := by
  classical
  have hp : (tie A).trans (back e) =
      ((Row.Iso.refl A).sum e).trans (tie A) := by
    funext i; exact Equiv.ext (by rintro (_|_) <;> rfl)
  rw [swallow, swallow, ← W.perm_trans, hp, W.perm_trans]
  congr 1
  apply W.wing_permuted
  intro i j l
  rw [he, Mat.one_apply, Mat.perm_apply, Matrix.one_apply]
  exact if_congr (e i).injective.eq_iff.symm rfl rfl

theorem swallow_stretch {M : Mat a A A} {N : Mat a C C} (e : Row.Iso (A*B) C)
    (he : ∀ i j l, M.kron (1 : Mat a B B) i j l = N i (e i j) (e i l)) (s : ℝ) :
    W.perm (stretch e)
      (W.via (.leftUnit R) (W.ten (W.swallow 1 M s) (W.o R B))) =
      W.swallow R N s := by
  have hp : ((tie A).prod (.refl B)).trans (stretch e) =
      (Row.sumProd A A B).trans ((e.sum e).trans (tie C)) := by
    funext i; exact Equiv.ext (by rintro ⟨_|_, _⟩ <;> rfl)
  rw [swallow, ← W.via_perm, ← W.perm_refl (W.o R B), ← W.perm_ten, ← W.perm_trans,
    hp, W.perm_trans, W.perm_trans, W.wing_passive, W.wing_permuted _ e e he,
    W.via_perm, W.wing_via]
  rfl

/-! ## Fork inclusions -/

variable {s : ℝ}

private theorem High.twin {W : WOps a D} [WCore W]
    {x y : W R B} {M N : Mat a B A}
    (hx : W.High x M s) (hy : W.High y N s) :
    W.High (W.twin x y) (pairT M N) s :=
  (hx.sum hy (.refl _)).perm _

private theorem high_swallow {M : Mat a A A} (hm : M.Integral) (hs : 0 ≤ s) (L : Mat a A B) :
    W.High (W.swallow R M s) (pairT L (M*L)) s :=
  (W.high_wing hm L hs).perm _

private theorem high_swallow_top {M : Mat a A A} (hm : M.Integral) (hs : 0 ≤ s) :
    W.High (W.swallow R M s) (pairT 1 M) s := by
  simpa only [Mat.mul_one] using W.high_swallow (R := R) hm hs (1 : Mat a A A)

variable (R) {M N P : Mat a A A}

theorem forked_thin (hm : M.Integral) (hn : N.Integral) (hs : 0 ≤ s) :
    W.forked R M N s ≤ W.twin (W.swallow R M s) (W.swallow R N s) := by
  apply act_wing_le (integral_tail hm hn) (Change.integral_perm (tieFour A))
  rw [Change.perm_hom, tie_tail]
  exact (W.high_swallow_top hm hs).twin (W.high_swallow_top hn hs)

variable {R}

private theorem twirl_le (hm : M.Integral) (hn : N.Integral)
    {x y : W R (Twins A)} (hx : W.High x (pairT (1 : Mat a A A) 1) s)
    (hy : W.High y (pairT M N) s) :
    W.perm (twirl A) (W.forked R M N s) ≤ W.twin x y := by
  rw [forked, ← W.perm_trans]
  apply act_wing_le (integral_tail hm hn) (Change.integral_perm _)
  rw [Change.perm_trans, Change.trans_hom, Change.perm_hom, Change.perm_hom,
    Mat.mul_assoc, tie_tail, twirl_pairT]
  exact hx.twin hy

variable (R)

theorem forked_diag (hm : M.Integral) (hn : N.Integral) (hs : 0 ≤ s) :
    W.perm (twirl A) (W.forked R M N s) ≤
      W.twin (W.swallow R 1 s) (shift 0 s) :=
  W.twirl_le hm hn (W.high_swallow_top Mat.integral_one hs) (W.high_shift _ hs)

theorem forked_mul (hm : M.Integral) (hn : N.Integral) (hp : P.Integral)
    (he : N = P * M) (hs : 0 ≤ s) :
    W.perm (twirl A) (W.forked R M N s) ≤
      W.twin (shift 0 s) (W.swallow R P s) := by
  apply W.twirl_le hm hn (W.high_shift _ hs)
  rw [he]
  exact W.high_swallow hp hs M

theorem forked_add (hm : M.Integral) (hn : N.Integral) (hp : P.Integral)
    (he : M + N = P + P) (hs : 0 ≤ s) :
    W.act (leanTwo (Twins A)) (W.forked R M N s) ≤
      W.twin (shift 0 s) (W.swallow R P s) := by
  rw [forked, perm, ← W.act_trans]
  apply act_wing_le (integral_tail hm hn)
    ((Change.integral_perm _).trans (integral_leanTwo _))
  rw [Change.trans_hom, Change.perm_hom, Mat.mul_assoc, tie_tail, lean_pairT, pairT_add, he]
  apply (W.high_shift _ hs).twin
  simpa only [Mat.mul_add, Mat.mul_one] using W.high_swallow (R := R) hp hs
    (1 + 1 : Mat a A A)

theorem swallow_shape (hm : M.Integral) (hs : 0 ≤ s) :
    let x := W.swallow R M s
    0 ≤ x ∧ x ≤ shift 0 s ∧ len x = (1/2) * s ∧ dist 0 x ^ 2 = (1/2) * s^2 := by
  rw [swallow, wing, perm, ← W.showcase_trans]
  apply W.showcase_wing R
    ((Change.integral_lower hm).trans (Change.integral_perm _)) hs
  intro i
  rw [div_eq_iff (by positivity)]
  ring

theorem tail_ratio (A : Row I) (i : I) :
    (Fintype.card (A i) : ℝ) /
      (Fintype.card (A i) + Fintype.card (Tail A i)) = 1/4 := by
  rw [div_eq_iff (by positivity)]
  simp only [Tail, Pi.add_apply, Slot.card_add, Nat.cast_add]
  ring

theorem forked_shape (hm : M.Integral) (hn : N.Integral) (hs : 0 ≤ s) :
    let x := W.forked R M N s
    0 ≤ x ∧ x ≤ shift 0 s ∧ len x = (1/4) * s ∧ dist 0 x ^ 2 = (1/4) * s^2 := by
  rw [forked, wing, perm, ← W.showcase_trans]
  exact W.showcase_wing R
    ((Change.integral_lower (integral_tail hm hn)).trans (Change.integral_perm _)) hs
    (tail_ratio A)

theorem swallow_target (hm : M.Integral) (hs : 0 ≤ s) :
    W.swallow R M s ⊔ W.twin 0 (shift 0 s) = shift 0 s := by
  have h := W.wing_sup_target R hm hs
  rw [W.steps_sum R (.refl A), W.steps_zero, W.steps_const] at h
  rw [swallow, twin, ← W.perm_sup, h, W.perm_shift, W.perm_zero]

theorem swallow_flat (h : M.Weigh (-s)) :
    W.swallow R M s = W.twin (shift 0 s) 0 := by
  rw [← W.swallow_zero, swallow, swallow, W.wing_flat R M h]

theorem swallow_source (M : Mat a A A) (s : ℝ) :
    len (W.swallow R M s ⊔ W.twin (shift 0 s) 0) =
      len (W.wing R M s ⊔ W.wing R (0 : Mat a A A) s) := by
  rw [← W.swallow_zero, swallow, swallow, ← W.perm_sup, perm, WCore.len_act,
    ← perm, W.perm_zero, len_zero, add_zero]

end WOps

end OAI.NumberTheory.BSD.C02
