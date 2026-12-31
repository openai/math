module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Reads
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeatTranslate
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Seat coordinates for paired reads
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
open Matrix
open scoped Ac Scalar
variable {C : Ac.{0}} [Scalar C] [Tensor C] {D B : C}
variable [DecidableEq d]

def fst (d : Type) [DecidableEq d] : Matrix d (d ⊕ d) P := fromCols 1 0
def snd (d : Type) [DecidableEq d] : Matrix d (d ⊕ d) P := fromCols 0 1

section
omit [Division] [TorsionData]

omit [Fintype d] in
theorem minus_eq : minus d = snd d - fst d := by
  ext i j : 1
  cases j <;> simp [minus, fst, snd, Matrix.one_apply]
  split <;> simp

private theorem fst_mulVec (t) : fst d *ᵥ t = t ∘ Sum.inl := by
  simp [fst, fromCols_mulVec]
private theorem snd_mulVec (t) : snd d *ᵥ t = t ∘ Sum.inr := by
  simp [snd, fromCols_mulVec]

private theorem fst_pull (W : Width d) :
    W.pull (fst d) = W.sum 0 := by
  apply Width.ext
  rw [Width.pull_val, Width.sum_val]
  have ct : (fst d)ᴴ = fromRows 1 0 := by
    ext i : 1
    cases i <;> simp [fst, Matrix.one_apply, eq_comm]
    split <;> simp
  rw [ct]
  simp [fst, fromRows_mul]

private theorem snd_pull (W : Width d) :
    W.pull (snd d) = Width.sum 0 W := by
  apply Width.ext
  rw [Width.pull_val, Width.sum_val]
  have ct : (snd d)ᴴ = fromRows 0 1 := by
    ext i : 1
    cases i <;> simp [snd, Matrix.one_apply, eq_comm]
    split <;> simp
  rw [ct]
  simp [snd, fromRows_mul]

end

variable [TorsionLaws]

omit [DecidableEq d] in
theorem Reads.disp_eq (s : Reads d D B) (W : Width d) (u : s.z.Rˣ) (f) :
    s.disp W u f = s.z.op (↑u * (s.z.seat.push (minus d)).read W f) := by
  classical
  simp only [Reads.disp, Seat.push_read, minus_eq, sub_mulVec, fst_mulVec, snd_mulVec]

section

variable {R S : Type} [CommRing R] [Algebra K0 R] [CommRing S] [Algebra K0 S]

/-- Framed seats agree up to units. -/
def Seat.Match (x : Seat d R) (y : Seat d S) (m : S →ₐ[K0] R) : Prop :=
  ∀ W : Width d, W.Nonneg → ∃ u : Rˣ, ∀ f ∈ gamma W,
    x.read W f = ↑u * m (y.read W f)

theorem Reads.fst_match (s : Reads d D B) :
    (s.z.seat.push (fst d)).Match s.x.seat s.left := fun W hw => by
  simp only [Seat.push_read, fst_mulVec, fst_pull]
  exact s.agree_left _ hw

theorem Reads.snd_match (s : Reads d D B) :
    (s.z.seat.push (snd d)).Match s.y.seat s.right := fun W hw => by
  simp only [Seat.push_read, snd_mulVec, snd_pull]
  exact s.agree_right _ hw

theorem Seat.Match.neg {e : Type} [Fintype e] {x : Seat e R} {T : Matrix d e P}
    {y : Seat d S} {m : S →ₐ[K0] R} (h : (x.push T).Match y m) :
    (x.push (-T)).Match (y.push (-1)) m := by
  intro W hw
  obtain ⟨u,hu⟩ := h _ (hw.pull (-1 : Matrix d d P))
  refine ⟨u, fun f hf => ?_⟩
  rw [Seat.push_read, Seat.push_read, ← hu _ (gamma_pull hf _), Seat.push_read,
    ← Width.pull_mul]
  simp only [mulVec_mulVec, Matrix.neg_mul, Matrix.one_mul]

omit [DecidableEq d] in
theorem Seat.Match.translate [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
    {x : Seat d R} {y : Seat d S} {m : S →ₐ[K0] R} (h : x.Match y m) (t : Param d) :
    (x.translate t).Match (y.translate t) m := by
  intro W hw
  obtain ⟨u,hu⟩ := h W hw
  exact ⟨u, fun f hf => by
    rw [Seat.translate_read, Seat.translate_read]
    exact hu _ (gamma_shift hf _)⟩

end

end OAI.ArithmeticGeometry.Langlands.Script.Generic
