module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Leg
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Geo
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.KnotPass

/-!
# Lanes survive displacement
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open CategoryTheory.Langlands NumberTheory.Langlands

open ED ED.Torsion ED.Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
open Matrix
open scoped Ac Scalar
variable {C : Ac.{0}} [Scalar C] [Tensor C] {D B : C}
variable [TensorScalar C] {O : C} (s : Reads d D B)

variable {I : Type} [Fintype I]

section
variable {R : Type} [CommRing R] [Algebra K0 R]

omit [Tensor C] [TensorScalar C] in
theorem Fits.post {r : Rep R D} {x : Seat d R} {A : Row d I} {p : I → Mor O D}
    (h : Fits r x A p) (a : R) :
    Fits r x A (fun i => p i ≫ₐ r a) := by
  unfold Fits at *
  simp only [Mor.seq_assoc, Rep.seq, mul_comm a, Rep.stretch, h, Mor.zero_seq]

end

variable [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
variable (A : Row d I)

section
variable [DecidableEq d]

omit [TensorScalar C] in
private theorem left (t : Param d) (p : I → Mor O D)
    (h : Fits s.x.op (s.x.seat.translate t) A p) :
    Fits s.z.op ((s.z.seat.push (fst d)).translate t) A (fun i => p i ▷ₐ B) := by
  unfold Fits at *
  obtain ⟨u,hu⟩ := s.fst_match.translate t _ A.nonneg
  simp only [hu _ (A.mem _), mul_comm (u.val), Rep.stretch, s.op_left, ← wr_seq, ← sum_tMap,
    h, zero_tMap, Mor.zero_seq]

private theorem right (t : Param d) (p : I → Leg B O D)
    (h : Fits s.z.op ((s.z.seat.push (snd d)).translate t) A p) :
    Fits (Rep.left s.y.op D) (s.y.seat.translate t) A p := by
  obtain ⟨u,hu⟩ := s.snd_match.translate t _ A.nonneg
  unfold Fits at *
  simp only [hu _ (A.mem _), mul_comm u.val, Rep.stretch, s.op_right] at h
  simp only [Rep.left_apply]
  exact Rep.cancel_unit s.z.op u _ h

end

variable {W : Width d} {K J : Type} [Fintype K]
variable {f : K → Param d → K0} {g : J → Param d → K0}

namespace Fan
variable (F : Fan W f g)

/-- A shifted row equation on x transfers to all legs, on y. -/
theorem pass_leg (u : s.z.Rˣ) (a : I → K → Mor O D)
    (h : ∀ t, Fits s.x.op (s.x.seat.translate t) A (fun i => ∑ k, f k t • a i k))
    (j : J) (t : Param d) :
    Fits (Rep.left s.y.op D) (s.y.seat.translate t) A (fun i => F.leg s u (a i) j t) := by
  classical
  let p i (v : Param d) := ∑ k, f k v • (a i k ▷ₐ B)
  have hp (i) : Based (gamma W) (p i) := Based.sums fun k => Based.leaf (F.mem_f _) _
  have hx (v) := left s A v _ (h v)
  simp only [sum_tMap, Scalar.smul_tensor] at hx
  have hy := knot_pass s.z.op s.z.seat (fst d) (minus d) A F.w hp hx t
  rw [show fst d + minus d = snd d by rw [minus_eq]; abel] at hy
  simp only [p, plug_sum] at hy
  apply right
  obtain ⟨v,hv⟩ := F.single (s.z.seat.push (minus d)) t
  simp only [leg, cord, Rep.contract_base, hv, Rep.factor]
  exact (hy.post _).post _

end Fan

end OAI.ArithmeticGeometry.Langlands.Script.Generic
