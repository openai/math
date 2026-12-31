module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Staff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# Normalized derivative estimates and reality

The horizontal derivative `nx` (vary x, keep physical frequency fixed,
scale derivative by radius) costs the usual `δ`, thanks to `1 - ρ ≤ δ`.
Symbols in the standard (1,0) class are even `Sharp` in any regime:
the better bounds after a first horizontal, vertical or mixed derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

namespace First.Solve
open scoped Price

open DSS
open scoped Matrix.Norms.Elementwise

section
open scoped Dominance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : Regime} {m n : ℝ} {s t : ℋ ℝ} {a : ℋ (Loc → E)}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regime.S.nx (ha : r.S m s a) (i : Fin 4) :
    r.S (m+r.δ) s (nx i a) := by
  apply (ha.pdx i).add
  have hk (j : Fin 4) : r.S (m+r.δ) s (fun z => z.2 j • pd (.inr j) a z) :=
    ((r.xi.apply j).smul (ha.pdk j)).mono (by price only [r.sum]) (by dominance only)
  have hh := Regime.S.sum Finset.univ (fun j _ => hk j)
  exact ((r.radial i).smul hh).mono (by rw [zero_add]) (by dominance only)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regime.S.nk (ha : r.S m s a) (i : Fin 4) :
    r.S (m-r.ρ) s (nk i a) := ha.pdk i

theorem Sharp.mono (ha : Sharp r m s a) (hm : m ≤ n) (hs : r.g.Dom s t) :
    Sharp r n t a where
  sym := ha.sym.mono hm hs
  dx i := (ha.dx i).mono hm hs
  dk i := (ha.dk i).mono (by price) hs
  mix i j := (ha.mix i j).mono (by price) hs

theorem Sharp.of_standard (ha : (standard r.g).S m s a) :
    Sharp r m s a := by
  have h (i) : (standard r.g).S m s (nx i a) :=
    (ha.nx i).mono (by change m+0 ≤ m; rw [add_zero]) .refl
  exact ⟨ha.of_standard, fun i => (h i).of_standard,
    fun i => (ha.nk i).of_standard, fun i j => ((h j).nk i).of_standard⟩

end

variable {k : ℕ} {a b : Loc → Staff}

theorem Reality.add (ha : Reality k a) (hb : Reality k b) : Reality k (a+b) :=
  fun i j => ⟨(ha i j).1.add (hb i j).1, (ha i j).2.add (hb i j).2⟩

theorem Reality.sub (ha : Reality k a) (hb : Reality k b) : Reality k (a-b) :=
  fun i j => ⟨(ha i j).1.sub (hb i j).1, (ha i j).2.sub (hb i j).2⟩

theorem Reality.smul (ha : Reality k a) (c : ℝ) : Reality k (c • a) :=
  fun i j => ⟨(ha i j).1.smul c, (ha i j).2.smul c⟩

theorem Reality.weight (ha : Reality k a) {c : Loc → ℂ}
    (hc : realSym c ∧ echoSym k c) :
    Reality k (fun z => c z • a z) :=
  fun i j => ⟨hc.1.mul (ha i j).1, hc.2.mul (ha i j).2⟩

open Torus (br)

/-- For tests in normalized phase space: a fixed compact containing
all bracket-normalized frequencies away from zero. -/
theorem exists_compact_br (d : ℕ) :
    ∃ K : Set (X d), IsCompact K ∧ K ⊆ {x | x ≠ 0} ∧
      ∀ y, 1 ≤ len y → (br y)⁻¹ • y ∈ K := by
  refine ⟨Metric.closedBall 0 1 ∩ {y | 1/2 ≤ len y},
    (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_len),
    fun y h => len_pos.mp ((half_pos one_pos).trans_le h.2), fun y hy => ?_⟩
  have h := Torus.br_pos y
  constructor
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ h, mul_one]
    exact Torus.norm_le_br _
  · change 1/2 ≤ len _
    rw [len_smul, abs_of_pos (inv_pos.mpr h), le_inv_mul_iff₀ h]
    price only [Torus.br_le y, hy]

end First.Solve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
