module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Inverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.PPSystem.Sandwich

/-!
Closure of the enlarged palette.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log

theorem MatrixClosed.centralizer {R : Type*} [Ring R] (s : Set R) :
    MatrixClosed (Subring.centralizer s) := by
  classical
  intro I J _ _ f g _ gfg hf hfg hgf i j x hx
  let d (K : Type) := Matrix.diagonal (fun _ : K => x)
  have comm {K L : Type} [Fintype K] [Fintype L] (a : Matrix K L R)
      (ha : ∀ i j, a i j ∈ Subring.centralizer s) : d K * a = a * d L := by
    ext u v
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact ha u v x hx
  have h : d J * g = g * d I := calc
    _ = d J * (g * f) * g := by rw [Matrix.mul_assoc, gfg]
    _ = g * (f * d J) * g := by rw [comm _ hgf, Matrix.mul_assoc g]
    _ = g * (d I * (f * g)) := by rw [← comm _ hf]; simp only [Matrix.mul_assoc]
    _ = g * d I := by rw [comm _ hfg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gfg]
  simpa only [d, Matrix.diagonal_mul, Matrix.mul_diagonal] using Matrix.ext_iff.mpr h i j

end BSD.Log

namespace BSD.P3.Refinement
open Log

variable {R : P2.Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

omit [R.World] in
private theorem ordinary_closed (m : ℕ) [NeZero m] (s : Set ℝ) :
    MatrixClosed (R.paletteMod m s) :=
  fun _ _ _ _ f g _ => Support.PPSystem.matrix_quasiInv (P := R.relations m s) f g

theorem palettePlus_closed (n : ℕ) (s : Set (Axis z)) :
    MatrixClosed (M.palettePlus n s) := by
  rw [M.palettePlus_eq]
  exact .iInf fun _ => .iInf fun _ => .comap (.inf (ordinary_closed _ _) (.centralizer _)) _

end BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
open scoped ERankMetric

namespace BSD.P3.Refinement

theorem red_lip (R : P2.Realization) {m n : ℕ} (h : m ∣ n) :
    LipschitzWith 1 (R.red h) := by
  intro x y
  have k (z) : erk (R.red h z).coeHom ≤ erk z.coeHom := by
    rw [← erk_epi_comp (R.trans h), R.trans_red]
    exact erk_comp_le_left ..
  rw [edist_end_eq_erk, edist_end_eq_erk, ENNReal.coe_one, one_mul]
  simpa using! k (x-y)

variable {R : P2.Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

theorem palettePlus_rankClosed (n : ℕ) (s : Set (Axis z)) :
    IsClosed (M.palettePlus n s : Set (End (R.Wmod (c.val ^ n)))) := by
  rw [M.palettePlus_eq]
  simp only [Subring.coe_iInf]
  refine isClosed_iInter fun i => isClosed_iInter fun h =>
    IsClosed.preimage (red_lip R _).continuous
      (IsClosed.inter (R.paletteMod_closed _ _) ?_)
  exact Set.isClosed_centralizer (M.pigments i s).centralizer

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
