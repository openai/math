module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.ZMod
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.GField.Carries
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Fields carrying reductions of a p-adic matrix representation
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

-- As in `OAI.NumberTheory.Langlands.Duality.Vectors`, `continuous_reduce`.
lemma continuous_toZModPow (n : ℕ) :
    Continuous (PadicInt.toZModPow (p := p) n) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_const_nhds.congr'
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_of_superset (Metric.closedBall_mem_nhds x (zpow_pos hp (-(n : ℤ)))) ?_
  intro y hy
  simp only [Set.mem_ofPred]
  symm
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simpa [Metric.mem_closedBall, dist_eq_norm_sub] using hy

namespace ZpMatRep

open NumberTheory.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section General

variable {G : Type*} [Group G] (ρ : ZpMatRep p G ι)

/-- The congruence class projects. -/
lemma red_val {m n : ℕ} (hmn : m ≤ n) (g : G) :
    (ρ.red n g).map (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))) = ρ.red m g :=
  Matrix.ext fun _ _ => PadicInt.cast_toZModPow _ _ hmn _

variable [TopologicalSpace G]

theorem continuous_bar (h : ρ.barRep.IsContinuous) : Continuous ρ.bar := by
  rw [← FRep.toMatrix_ofMatrixBasis ρ.bar]
  exact h.matrix _

theorem continuous_of_bar (h : ρ.barRep.IsContinuous) : Continuous ρ := by
  refine continuous_matrix fun i j => ?_
  have he : Isometry (fun z : ℤ_[p] => (z : ℚ_[p])) := fun _ _ => rfl
  apply he.isEmbedding.isInducing.continuous_iff.mpr
  apply (algebraMap_isometry ℚ_[p] (QpBar p)).isEmbedding.isInducing.continuous_iff.mpr
  exact (ρ.continuous_bar h).matrix_elem i j

theorem continuous_red (h : ρ.barRep.IsContinuous) (m : ℕ) : Continuous (ρ.red m) :=
  continuous_matrix fun i j =>
    (continuous_toZModPow m).comp ((ρ.continuous_of_bar h).matrix_elem i j)

theorem isOpen_ker_red (h : ρ.barRep.IsContinuous) (m : ℕ) :
    IsOpen ((ρ.red m).ker : Set G) :=
  (isOpen_discrete {1}).preimage (ρ.continuous_red h m)

end General

variable (ρ : ZpMatRep p (AbsGal ℚ) ι)

/-- Minimal label field for precision m. -/
def level (m : ℕ) : GField := GField.level (ρ.red m)

theorem U_level (h : ρ.barRep.IsContinuous) (m : ℕ) :
    (ρ.level m).U.toSubgroup = (ρ.red m).ker :=
  GField.U_level (ρ.isOpen_ker_red h m)

theorem level_le_iff (h : ρ.barRep.IsContinuous) (m : ℕ) (K : GField) :
    ρ.level m ≤ K ↔ K.Carries (ρ.red m) :=
  GField.level_le_iff (ρ.isOpen_ker_red h m) K

theorem carries_level (h : ρ.barRep.IsContinuous) (m : ℕ) :
    (ρ.level m).Carries (ρ.red m) :=
  (ρ.level_le_iff h m _).mp le_rfl

theorem level_mono (h : ρ.barRep.IsContinuous) : Monotone ρ.level := by
  intro m n hmn
  apply (ρ.level_le_iff h m _).mpr
  intro x y hxy
  rw [← ρ.red_val hmn, ← ρ.red_val hmn, ρ.carries_level h n x y hxy]

theorem d_level_le (h : ρ.barRep.IsContinuous) (m : ℕ) :
    (ρ.level m).d ≤ (p ^ m) ^ ((Fintype.card ι) ^ 2) := by
  apply (GField.d_level_le (ρ.isOpen_ker_red h m)).trans
  change Nat.card (ι → ι → ZMod (p ^ m)) ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    pow_two, pow_mul]

end ZpMatRep
end OAI.ArithmeticGeometry.Langlands
