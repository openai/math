module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Fold
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Single
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.Analysis.Langlands.Turns
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
import OAI.Analysis.Langlands.TurnsIntegral

/-!
# Degree and rate of a fold
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Analysis.Langlands

open LatticeModifications Digit Fr Sheet MeasureTheory Matrix.GeneralLinearGroup

variable {p : ℕ} [Fact p.Prime]
local notation "R" => FrameC p
local notation "P" => logP p
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [API p]

public lemma ord_betaU (n : ℤ) : ord (betaU p n).val = 1 := by
  have h : (betaU p n).val - algebraMap ℚ_[p] R p ∈ ideal p (bite p n) := by
    rw [map_natCast]
    exact beta_contact p n
  have g := Witt.Frame.red_eq_zero (div_pos (bite_pos p n) (logP_pos p)) h
  rw [map_sub, sub_eq_zero] at g
  calc
    _ = ord (algebraMap ℚ_[p] R p) := by rw [ord, g]; rfl
    _ = _ := (ord_padic _).trans Padic.valuation_p

private lemma ord_mul' (x y : Rˣ) : ord (x*y).val = ord x.val + ord y.val :=
  ord_mul x.isUnit y.isUnit

private lemma ord_one : ord (1 : Rˣ).val = 0 := by
  simpa using (ord_mul' (1 : Rˣ) 1).symm

private lemma ord_pow (x : Rˣ) (n : ℕ) :
    ord (x ^ n).val = n * ord x.val := by
  induction n with
  | zero => rw [pow_zero, ord_one, Nat.cast_zero, zero_mul]
  | succ n ih => rw [pow_succ, ord_mul', ih, Nat.cast_succ, add_mul, one_mul]

private lemma ord_prod {J : Type} (s : Finset J) (x : J → Rˣ) :
    ord (∏ j ∈ s, x j).val = ∑ j ∈ s, ord (x j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, ord_one]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ord_mul', ih]

public lemma deg_twist (U : Fr p ι) (g : GL ι ℚ_[p]) (a : ι → Rˣ) :
    deg (twist U g a) = deg (rat g) + ∑ i, ord (a i).val := by
  have ha : det (gdiag a) = ∏ i, a i := by
    apply Units.ext
    rw [val_det_apply, val_gdiag, Matrix.det_diagonal]
    exact (map_prod (Units.coeHom R) _ _).symm
  rw [twist, deg, ← val_det_apply, map_mul, map_mul, map_mul, map_inv, ha,
    mul_assoc, mul_left_comm, inv_mul_cancel_left, ord_mul', ord_prod, add_comm]
  rfl

variable (S : Sheet ι κ) (θ : Equiv.Perm ι)

omit [Fintype ι] [DecidableEq ι] in
public lemma Sheet.ord_fold (u : ℝ) (i : ι) :
    ord (S.fold P θ (betaU p) u i).val = S.times P θ u i := by
  rw [S.fold_eq θ _ (logP_pos p) (Finset.Subset.refl _),
    S.times_eq θ (logP_pos p) (Finset.Subset.refl _), ord_prod, Nat.cast_sum]
  simp only [ord_pow, ord_betaU, mul_one]

public lemma Sheet.deg_path (U : Fr p ι) (g : GL ι ℚ_[p]) (u : ℝ) :
    deg (S.path p θ U g u) =
      deg (rat g) + ∑ a, ((turns P (S.lo a) (S.hi a) u).card : ℤ) := by
  simp only [path, deg_twist, ord_fold]
  rw [← Nat.cast_sum, S.sum_times θ (logP_pos p), Nat.cast_sum]

public lemma Sheet.rate (U : Fr p ι) (g : GL ι ℚ_[p]) :
    Fr.rate g (S.path p θ U g) = S.total := by
  let k (a : κ) (u : ℝ) : ℝ := (turns P (S.lo a) (S.hi a) u).card
  have hk (a : κ) : IntegrableOn (k a) (slit p) ∧
      (∫ u in slit p, k a u) = S.len a := by
    have h : IntegrableOn (fun _ => (1 : ℝ)) (Set.Ioc (S.lo a) (S.hi a)) :=
      integrableOn_const measure_Ioc_lt_top.ne
    simpa [k, slit, setIntegral_const, Real.volume_real_Ioc, len] using
      integral_sum_turns (logP_pos p) (-P) h
  simp only [Fr.rate, height, deg_path, Int.cast_add, Int.cast_sum, Int.cast_natCast]
  have kc : Integrable (fun _ => (deg (rat g) : ℝ)) (volume.restrict (slit p)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hi : ∀ a ∈ Finset.univ, Integrable (k a) (volume.restrict (slit p)) :=
    fun a _ => (hk a).1
  change (∫ u in slit p, (deg (rat g) : ℝ) + ∑ a, k a u) - _ = _
  rw [integral_add kc (integrable_finsetSum _ hi), integral_finsetSum _ hi,
    Finset.sum_congr rfl (fun a _ => (hk a).2), setIntegral_const]
  simp [slit, Real.volume_real_Ioc, (logP_pos p).le, mul_comm _ (P), total]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
