module
import Mathlib.Analysis.Calculus.Deriv.Add
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn.Rooms
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Instances.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn.Tangent
import Mathlib.Analysis.Matrix.Normed

/-!
# Open subgroup in a product of special linear groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
open Filter Module
open scoped Topology

abbrev Blocks (ι : Type*) := Pack ι ℚ_[2]

variable {ι : Type*}

def diag : Square ℚ_[2] := Matrix.diagonal ![1, -1]

def reflect : Blocks ι := fun _ => diag

/-- Monoid with local separation hypotheses. -/
structure House (H : Submonoid (Blocks ι)) : Prop where
  closed : IsClosed (H : Set (Blocks ι))
  unit x : x ∈ H → IsUnit x
  inv x : x ∈ H → Ring.inverse x ∈ H
  turn x : x ∈ H → reflect*x*reflect ∈ H
  det : ∀ x ∈ H, ∀ i j, (x i).det = (x j).det
  crosses (i) (a b : Fin 2) : a ≠ b →
    ¬ ∀ᶠ x in 𝓝 (1 : Blocks ι), x ∈ H → x i a b = 0
  apart (i j) (p : Square ℚ_[2]) :
    (∀ᶠ x in 𝓝 (1 : Blocks ι), x ∈ H → p * x i = x j * p) →
      p = 0 ∨ (i = j ∧ ∃ c : ℚ_[2], p = c • (1 : Square ℚ_[2]))

namespace House

open scoped Matrix.Norms.Operator

variable [Fintype ι] {H : Submonoid (Blocks ι)}

/-- Determinant-one part. -/
private def ground (H : Submonoid (Blocks ι)) : Submonoid (Blocks ι) where
  carrier := {x | x ∈ H ∧ ∀ i, (x i).det = 1}
  one_mem' := ⟨H.one_mem, by simp⟩
  mul_mem' := fun h k => ⟨H.mul_mem h.1 k.1, by simp [Matrix.det_mul, h.2, k.2]⟩

private theorem diagonal (h : House H) {x} (hx : x ∈ tangent H) :
    flat x ∈ tangent H := by
  have ht : reflect*x*reflect ∈ tangent H := by
    obtain ⟨f, e, d, m⟩ := hx
    refine ⟨_, ?_, (d.const_mul reflect).mul_const reflect, m.mono fun _ => h.turn _⟩
    rw [e, mul_one]
    ext i a b
    fin_cases a <;> fin_cases b <;> simp [reflect, diag]
  have : flat x = (2⁻¹ : ℚ_[2]) • (x+reflect*x*reflect) := by
    ext i a b
    fin_cases a <;> fin_cases b <;> simp [flat, reflect, diag] <;> ring
  exact this.symm ▸ (tangent H).smul_mem _ ((tangent H).add_mem hx ht)

private def row (i : ι) (a b : Fin 2) : Blocks ι →L[ℚ_[2]] ℚ_[2] :=
  LinearMap.toContinuousLinearMap {
    toFun x := x i a b
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

private theorem trace (h : House H) {x} (hx : x ∈ tangent H) (i j) :
    (x i).trace = (x j).trace := by
  obtain ⟨f, e, d, m⟩ := hx
  have a (i) : HasDerivAt (fun t => (f t i).det) (x i).trace 0 := by
    have k (a b) : HasDerivAt (fun t => f t i a b) (x i a b) 0 := by
      simpa [row] using! ((row i a b).hasStrictFDerivAt.comp _
        d.hasStrictFDerivAt).hasStrictDerivAt.hasDerivAt
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two]
    simpa [e] using! ((k 0 0).mul (k 1 1)).sub ((k 0 1).mul (k 1 0))
  exact (a i).unique ((a j).congr_of_eventuallyEq (m.mono fun _ p => h.det _ p i j))

omit [Fintype ι] in
private theorem comm (h : House H) (x) (hx : x ∈ H) (y) (hy : y ∈ H) :
    x*y*Ring.inverse x*Ring.inverse y ∈ ground H := by
  refine ⟨H.mul_mem (H.mul_mem (H.mul_mem hx hy) (h.inv _ hx)) (h.inv _ hy), fun i => ?_⟩
  have e (z) (hz : z ∈ H) : (z i).det * (Ring.inverse z i).det = 1 := by
    simpa [Matrix.det_mul] using congrArg Matrix.det (congrFun (Ring.mul_inverse_cancel z (h.unit z hz)) i)
  simp only [Pi.mul_apply, Matrix.det_mul]
  rw [mul_right_comm _ (y i).det _, e x hx, one_mul, e y hy]

private theorem rooms (h : House H) :
    Rooms (tangent H) (tangent (ground H)) where
  le := Tangent.mono (fun _ hx => hx.1)
  bracket := Tangent.bracket h.unit h.comm
  flats := h.diagonal
  trace := h.trace
  crosses i a b ne := by
    by_contra! hz
    apply h.crosses i a b ne
    refine Tangent.locally h.closed (row i a b).ker ?_ ?_ (fun _ hx => hz _ hx)
    · exact Matrix.one_apply_ne ne
    · intro x (hx : x i a b = 0) y (hy : y i a b = 0)
      change (x i * y i) a b = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp_all
  apart i j p hp := by
    let S : Submodule ℚ_[2] (Blocks ι) := {
      carrier := {x | p * x i = x j * p}
      zero_mem' := by simp
      add_mem' := by simp +contextual [add_mul, mul_add]
      smul_mem' := by simp +contextual
    }
    apply h.apart i j
    refine Tangent.locally h.closed S (by simp [S]) ?_ (fun _ hx => hp _ hx)
    intro x (hx : p * x i = _) y (hy : p * y i = _)
    change p * (x i * y i) = x j * y j * p
    rw [←mul_assoc, hx, mul_assoc, hy, ←mul_assoc]

private def defect : End ℚ_[2] (Blocks ι) where
  toFun x i := Matrix.single 1 1 (x i).trace
  map_add' := by intros; ext; simp [Matrix.single]; split <;> simp
  map_smul' := by intros; ext; simp [Matrix.single]

omit [Fintype ι] in
private theorem repair (x y : Blocks ι)
    (nz : ∀ i, y i 0 0 ≠ 0) (a : ∀ i, (y i).det = 1)
    (b : ∀ i, ((y - defect x) i).det = 1) :
    y - defect x = y := by
  have : defect x = 0 := by
    funext i
    have e := (a i).trans (b i).symm
    simp [defect, Matrix.det_fin_two] at e
    change Matrix.single 1 1 (x i).trace = 0
    have z : (x i).trace = 0 := by simpa using (e.resolve_right (nz i)).symm
    simp [z]
  rw [this, sub_zero]

/-- The image contains an open subgroup of the product of special linear groups. -/
theorem openness (h : House H) :
    ∀ᶠ x in 𝓝 (1 : Blocks ι), (∀ i, (x i).det = 1) → x ∈ H := by
  have hd (x) : x - defect x ∈ tangent (ground H) :=
    h.rooms.filled (by simp [defect, Matrix.trace_fin_two])
  have : ∀ᶠ x in 𝓝 (1 : Blocks ι), ∀ i, x i 0 0 ≠ 0 := by
    rw [eventually_all]
    exact fun i => (row i 0 0).continuous.continuousAt.eventually_ne (by simp [row])
  filter_upwards [Tangent.around defect hd, this] with y hy nz det
  obtain ⟨x, hx, hd⟩ := hy
  exact repair x y nz det hd ▸ hx

end House

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
