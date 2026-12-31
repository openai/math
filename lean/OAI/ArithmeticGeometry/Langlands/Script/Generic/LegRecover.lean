module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Leg
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Geo
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Recovering from displaced legs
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
variable [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws] [DecidableEq d]

/-- Specialization at the translate `t−x`. -/
abbrev backward {R : Type} [CommRing R] [Algebra K0 R]
    (x : Seat d R) (t : Param d) :=
  (x.push (-1 : Matrix d d P)).translate t

variable {W : Width d} (t : Param d)

-- Reading a column in slot -x of the joint frame
omit [TensorScalar C] in
private theorem left (hw : W.Nonneg)
    {K : Type} [Fintype K] (f : K → Param d → K0) (hf : ∀ k, f k ∈ gamma W)
    (a : K → Mor O D) :
    ∃ u : s.z.Rˣ,
      ∑ k, (a k ▷ₐ B) ≫ₐ
        s.z.op (((s.z.seat.push (-fst d)).translate t).read W (f k)) =
      (plug s.x.op (backward s.x.seat t) W (fun c => ∑ k, f k c • a k) ▷ₐ B) ≫ₐ
        s.z.op u := by
  obtain ⟨u,hu⟩ := s.fst_match.neg.translate t _ hw
  exact ⟨u, by
    simp only [hu _ (hf _), mul_comm u.val, Rep.stretch, s.op_left,
      ← wr_seq, ← sum_tMap, plug_sum, backward]⟩

-- Reading in slot -y, with adjusted unit
private theorem right (hw : W.Nonneg) (u : s.z.Rˣ) :
    ∃ v : s.z.Rˣ, ∀ h : Param d → Leg B O D, Based (gamma W) h →
      plug (Rep.left s.y.op D) (backward s.y.seat t) W (fun c => h c ≫ₐ s.z.op u) =
        plug s.z.op ((s.z.seat.push (-snd d)).translate t) W h ≫ₐ s.z.op v := by
  obtain ⟨w,hw⟩ := s.snd_match.neg.translate t _ hw
  refine ⟨w⁻¹ * u, fun h hh => ?_⟩
  induction hh with
  | leaf hf a =>
    rw [plug_blade]
    rw [show (fun c => blade _ a c ≫ₐ s.z.op u) = blade _ (a ≫ₐ s.z.op u)
        from funext fun c => Scalar.smul_seq .., plug_blade,
      Rep.left_apply, ← s.op_right, hw _ hf]
    simp only [Mor.seq_assoc, Rep.seq, Units.val_mul]
    rw [mul_comm w.val, mul_assoc, Units.mul_inv_cancel_left, mul_comm u.val]
  | add _ _ i j =>
    simp only [Pi.add_apply, Mor.add_seq, ← Pi.add_def, map_add, i, j]

namespace Fan

variable {K : Type} [Fintype K] {f : K → Param d → K0}
variable {g : Seed W} (F : Fan W f g.f)

/-- Each translated specialization of all the legs is jointly a pure operator,
followed by joint frame multipliers generating the unit ideal. -/
theorem leg_recover (u : s.z.Rˣ) (a : K → Mor O D) :
    ∃ v : g.J → s.z.R, Unimod v ∧ ∀ j,
      plug (Rep.left s.y.op D) (backward s.y.seat t) (W+W) (F.leg s u a j) =
        (plug s.x.op (backward s.x.seat t) W (fun c => ∑ k, f k c • a k) ▷ₐ B) ≫ₐ
          s.z.op (v j) := by
  obtain ⟨w,hw⟩ := right (O := O) s t (F.w.add F.w) u
  obtain ⟨b,hb⟩ := F.cord_knot s.z.op (fun k => a k ▷ₐ B) s.z.seat
    (minus d) (-snd d) t
  rw [show minus d + -snd d = -fst d by rw [minus_eq]; abel] at hb
  obtain ⟨l,hl⟩ := left s t F.w f F.mem_f a
  refine ⟨_, (g.unimod ((s.z.seat.push (minus d - -snd d)).translate (-t))).scale
    (w * (l * b)), fun j => ?_⟩
  unfold leg
  rw [hw _ ((F.based_cord ..).mono F.cloud_le), hb, hl]
  simp only [Mor.seq_assoc, Rep.seq, Units.val_mul, mul_assoc, mul_comm, mul_left_comm]

end Fan

end OAI.ArithmeticGeometry.Langlands.Script.Generic
