module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seed
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Based.BasedArrow

/-!
# Central operators on an object
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED
open scoped Ac Scalar

variable {C : Ac.{0}} [Scalar C] {X Y Z : C}
variable {R : Type} [CommRing R] [Algebra K0 R]

abbrev Rep (R : Type) [CommRing R] [Algebra K0 R] (X : C) :=
  R →ₐ[K0] Mor X X

namespace Rep

/-- Intertwining. -/
def Over (r : Rep R X) (s : Rep R Y) (f : Mor X Y) : Prop :=
  ∀ a, r a ≫ₐ f = f ≫ₐ s a

theorem Over.seq {r : Rep R X} {s : Rep R Y} {t : Rep R Z}
    {f : Mor X Y} {g : Mor Y Z} (hf : r.Over s f) (hg : s.Over t g) :
    r.Over t (f ≫ₐ g) := by
  intro a
  rw [← Mor.seq_assoc, hf, Mor.seq_assoc, hg, Mor.seq_assoc]

variable (r : Rep R X)

theorem seq (a b) : r a ≫ₐ r b = r (a * b) := by
  rw [mul_comm, map_mul]
  rfl

theorem over (a) : r.Over r (r a) :=
  fun b => by rw [seq, seq, mul_comm]

theorem inv (u : Rˣ) : r u ≫ₐ r ↑u⁻¹ = aid _ := by
  rw [seq, Units.mul_inv, map_one]
  rfl

variable {I : Type} [Fintype I]

theorem cancel_unit (u : Rˣ) (f : Mor Y X) (h : f ≫ₐ r u = 0) :
    f = 0 := by
  rw [← Mor.seq_aid f, ← r.inv u, ← Mor.seq_assoc, h, Mor.zero_seq]

theorem join {v : I → R} (hv : Unimod v) :
    ∃ a : I → R, ∀ {Y : C} (f : Mor Y X),
      ∑ i, (f ≫ₐ r (v i)) ≫ₐ r (a i) = f := by
  obtain ⟨a,e⟩ := hv
  refine ⟨a, fun f => ?_⟩
  simp only [Mor.seq_assoc, seq, mul_comm (v _), ← Mor.seq_sum, ← map_sum, e, map_one]
  exact Mor.seq_aid _

theorem cancel {v : I → R} (hv : Unimod v)
    (f : Mor Y X) (h : ∀ i, f ≫ₐ r (v i) = 0) : f = 0 := by
  obtain ⟨a,e⟩ := r.join hv
  rw [← e f]
  simp [h]

variable {K B : Type} [Fintype K] [Fintype B]

/-- Postmultiply a sum. -/
theorem stretch (f : K → Mor Y X) (a : K → R) (b : R) :
    ∑ k, f k ≫ₐ r (a k * b) = (∑ k, f k ≫ₐ r (a k)) ≫ₐ r b := by
  simp only [Mor.sum_seq, Mor.seq_assoc, seq]

theorem contract (f : K → Mor Y X) (a : K → B → R) (v : B → R) :
    ∑ b, (∑ k, f k ≫ₐ r (a k b)) ≫ₐ r (v b) =
      ∑ k, f k ≫ₐ r (∑ b, v b * a k b) := by
  simp only [map_sum, map_mul, Mor.seq_sum, Mor.sum_seq, Mor.seq_assoc]
  rw [Finset.sum_comm]
  rfl

theorem contract_base (f : K → Mor Y X) (a : K → B → R) (v : B → K0) :
    ∑ b, v b • (∑ k, f k ≫ₐ r (a k b)) =
      ∑ k, f k ≫ₐ r (∑ b, v b • a k b) := by
  simp only [Finset.smul_sum, map_sum, map_smul, Mor.seq_sum, Scalar.seq_smul]
  rw [Finset.sum_comm]

theorem factor (f : K → Mor Y X) (a : K → R) (s t : R) :
    ∑ k, f k ≫ₐ r (s * (a k * t)) = (∑ k, f k ≫ₐ r (a k)) ≫ₐ r (s * t) := by
  simp only [mul_left_comm s (a _), stretch]

end Rep

theorem Unimod.scale {I : Type} [Fintype I] {R : Type} [CommRing R] (u : Rˣ)
    {v : I → R} (h : Unimod v) :
    Unimod (fun i => ↑u * v i) := by
  obtain ⟨a,e⟩ := h
  exact ⟨fun i => a i * ↑u⁻¹, by simp only [mul_assoc, Units.inv_mul_cancel_left, e]⟩

end OAI.ArithmeticGeometry.Langlands.Script.Generic
