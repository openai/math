module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Central

/-!
# Central action on the category of local torsion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) [v.Central] {X Y : R.C} {a b c : ℝ}

/-- Central action (for nonnegative widths) on a local object. -/
def param (a : ℝ) (hx : v.IsLocal X) : Mor X X :=
  v.raise a X ≫ₐ (v.triv a hx).hom

@[simp] theorem param_zero (hx : v.IsLocal X) : v.param 0 hx = aid X := by simp [param]

theorem param_nat (a : ℝ) (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : Mor X Y) :
    v.param a hx ≫ₐ f = f ≫ₐ v.param a hy := by
  rw [param, param, raₐ% (v.raise_nat a f), v.triv_nat _ hx, Mor.seq_assoc]

theorem param_tensor (a : ℝ) (Y : R.C) (hx : v.IsLocal X) :
    v.param a (hx.tensor_left Y) = Y ◁ₐ v.param a hx := by
  rw [param, param, v.triv_tensor _ _ hx]
  rw (transparency := .instances) [wl_seq, ← Mor.seq_assoc, v.raise_tensor]

/-- The other order of applying the two trivializations. -/
theorem triv_mul' (h : a + b = c) (hx : v.IsLocal X) :
    (v.shiftMul h X).hom ≫ₐ (v.triv c hx).hom =
      (v.triv b (hx.shift a)).hom ≫ₐ (v.triv a hx).hom := by
  rw [v.triv_mul, v.triv_nat _ (hx.shift a)]

theorem triv_param (h : a + b = c) (hb : 0 ≤ b) (hx : v.IsLocal X) :
    (v.triv a hx).hom ≫ₐ v.param b hx = v.trans a c X ≫ₐ (v.triv c hx).hom := by
  rw [param, raₐ% (v.raise_nat b (v.triv a hx).hom),
    ← v.triv_mul h, ← Mor.seq_assoc, v.raise_shift h hb]

theorem triv_param_lower (ha : 0 ≤ a) (hx : v.IsLocal X) :
    (v.triv (-a) hx).hom ≫ₐ v.param a hx = v.lower (-a) X := by
  rw [v.triv_param (neg_add_cancel a) ha, v.triv_zero, lower]

theorem param_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : v.IsLocal X) :
    v.param (a + b) hx = v.param a hx ≫ₐ v.param b hx := by
  rw [param, param, Mor.seq_assoc, v.triv_param rfl hb, ← Mor.seq_assoc,
    v.raise_trans ha (le_add_of_nonneg_right hb)]

instance : Tau v.Tors where
  tau t X := v.torsSub.liftMor (v.param (max t 0) (v.forget_local X))
  tau_nonpos ht X := by
    rw [max_eq_right ht]
    exact v.param_zero _
  tau_add hs ht X := by
    rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
    exact v.param_add hs ht _
  tau_nat t {X Y} f := v.param_nat _ (v.forget_local X) (v.forget_local Y) (v.forget.map f)

theorem forget_tau_max (t : ℝ) (X : v.Tors) :
    v.forget.map (tau t X) = v.param (max t 0) (v.forget_local X) := rfl

theorem forget_tau {t : ℝ} (ht : 0 ≤ t) (X : v.Tors) :
    v.forget.map (tau t X) = v.param t (v.forget_local X) := by rw [v.forget_tau_max, max_eq_left ht]

theorem tau_tensor (t : ℝ) (X Y : v.Tors) :
    tau t (X ⊗ₒ Y) = X ◁ₐ tau t Y :=
  v.param_tensor _ (v.forget X) (v.forget_local Y)

def trivT (t : ℝ) (X : v.Tors) : IsoA (v.shiftT t X) X :=
  v.torsSub.liftIso (v.triv t (v.forget_local X))

instance : TauDepth v.Tors where
  tau_range t X := by
    have h : (v.trivT (-max t 0) X).hom ≫ₐ tau t X = v.lowerT (-max t 0) X :=
      v.triv_param_lower (le_max_right ..) (v.forget_local X)
    rw [← (v.trivT (-max t 0) X).hom_epic.range_seq, h]
    rfl
  tau_ker t X :=
    (v.trivT (max t 0) X).hom_monic.ker_seq (v.raiseT (max t 0) X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
