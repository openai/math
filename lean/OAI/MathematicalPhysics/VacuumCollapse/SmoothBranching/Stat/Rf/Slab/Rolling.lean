module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.MomentAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor

/-!
# Sample tensor of a Gaussian column map

Algebraic realization of Wick moments, in particular their Hermite polynomial
interpretation for pure powers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Rolling

set_option autoImplicit false

noncomputable section

open Micro

variable {I K : Type}

@[expose] public section

def columns (f : K → Arr I) : (d : ℕ) → Spool K d → Arr (Spool I d)
  | 0 => f
  | d+1 => fun (k : K × Spool K d) => outer (f k.1) (columns f d k.2)

def slots : (d : ℕ) → Spool K d ≃ (Fin (d+1) → K)
  | 0 => slots1
  | d+1 => slotsCons (slots d)

instance spoolFin [Fintype K] : (d : ℕ) → Fintype (Spool K d)
  | 0 => inferInstanceAs (Fintype K)
  | d+1 =>
    letI := spoolFin d
    inferInstanceAs (Fintype (K × Spool K d))

def roll [Fintype K] (f : K → Arr I) (g : K → ℝ) : Roll I :=
  fun d => wickEval (slots d) g (columns f d)

end

variable [Fintype K] (u : K → ℂ) (g : K → ℝ)

/-- Wick evaluation of the pure tensor power. -/
def scalar (d : ℕ) : ℂ :=
  ∑ l : Fin d → K, wickWeight g l * ∏ i, u (l i)

variable {d : ℕ} (k : K)

section

variable [DecidableEq K]

def lower (l : Fin (d+1) → K) (i : Fin (d+1)) : ℂ :=
  if k = l i then wickWeight g (i.removeNth l) else 0

lemma lower_sum (i : Fin (d+1)) :
    ∑ l, lower g k l i * ∏ j, u (l j) = u k * scalar u g d := by
  rw [← (Fin.insertNthEquiv (fun _ => K) i).sum_comp, Fintype.sum_prod_type]
  simp only [lower, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    Fin.removeNth_insertNth, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [scalar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

end

variable [WickTheory]

lemma slot_sum :
    ∑ l : Fin (d+1) → K, wickWeight g (Fin.cons k l) * ∏ j, u (l j) =
      g k * scalar u g (d+1) - (d+1 : ℕ) * (u k * scalar u g d) := by
  classical
  have w (l : Fin (d+1) → K) :
      (wickWeight g (Fin.cons k l) : ℂ) = g k * wickWeight g l - ∑ i, lower g k l i := by
    simp [wickWeight_cons, lower, apply_ite Complex.ofReal]
  simp only [w, sub_mul, mul_assoc, Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [lower_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

lemma scalar_eq (n : ℕ) :
    scalar u g n = hermite n (wick1 g u) (∑ i, u i * u i) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scalar, wickWeight_zero, hermite]
  | one =>
    rw [scalar, ← slots1.sum_comp, hermite, wick1_apply]
    simp only [wickWeight_one, Fin.prod_univ_one, Complex.real_smul]
    rfl
  | more d ih0 ih1 =>
    rw [hermite, ← ih0, ← ih1, wick1_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib, scalar,
      ← (Fin.consEquiv (fun _ => K)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ (n := d+1), Fin.cons_zero, Fin.cons_succ]
    simp_rw [mul_left_comm _ (u k) _, ← Finset.mul_sum, slot_sum]
    rw [Complex.real_smul]
    ring

variable {f : K → Arr I} (hf : ∀ k, FinSupp (f k)) {x : Arr I} (hx : FinSupp x)

section
omit [Fintype K] [WickTheory]

include hf in
lemma columns_fin (d : ℕ) (k : Spool K d) : FinSupp (columns f d k) := by
  induction d with
  | zero => exact hf k
  | succ d ih =>
    change K × Spool K d at k
    exact (hf k.1).outer (ih k.2)

include hx in
lemma outerPow_fin (d : ℕ) : FinSupp (outerPow d x) := by
  induction d with
  | zero => exact hx
  | succ d ih => exact hx.outer ih

include hf hx in
lemma pair_columns (d : ℕ) (k : Spool K d) :
    pair (outerPow d x) (columns f d k) = ∏ i, pair x (f (slots d k i)) := by
  induction d with
  | zero =>
    rw [Fin.prod_univ_one]
    rfl
  | succ d ih =>
    obtain ⟨k, l⟩ := k
    change pair (outer x (outerPow d x)) (outer (f k) (columns f d l)) =
      ∏ i, pair x (f ((Fin.cons k (slots d l) : Fin (d+2) → K) i))
    rw [Fits.pair_outer (hx.fits _) ((outerPow_fin hx d).fits _) ((hf k).fits 1)
      ((columns_fin hf d l).fits 1), ih, Fin.prod_univ_succ (n := d+1), Fin.cons_zero]
    simp only [Fin.cons_succ]

end

include hf

public theorem roll_matches :
    Matches (wick1 g f) (∑ k, outer (f k) (f k)) (roll f g) := by
  constructor
  · rfl
  · rw [wick_mul11]
    exact (add_sub_cancel_right _ _).symm
  · intro d x hx
    have p : pair x (wick1 g f) = wick1 g (fun i => pair x (f i)) :=
      map_wickEval' _ _ (pairForm x) _
    have p' : pair (outer x x) (∑ k, outer (f k) (f k)) =
        ∑ k, pair x (f k) * pair x (f k) := by
      rw [pair_sum_right]
      exact Finset.sum_congr rfl fun k _ =>
        Fits.pair_outer (hx.fits _) (hx.fits _) ((hf k).fits 1) ((hf k).fits 1)
    rw [p, p', ← scalar_eq (fun i => pair x (f i)), scalar, ← (slots d).sum_comp]
    refine (map_wickEval' _ _ (pairForm (outerPow d x)) _).trans ?_
    change wickEval _ _ (fun k => pair (outerPow d x) (columns f d k)) = _
    simp only [wickEval_apply, pair_columns hf hx, Complex.real_smul]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Rolling
