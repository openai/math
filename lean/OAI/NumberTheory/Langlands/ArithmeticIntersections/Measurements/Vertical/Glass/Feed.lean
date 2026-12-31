module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc.Live
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame

/-!
A polynomial gate over supplied signals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable {J : Type}

/-- A presentation of a gate's entries as polynomials in signals. -/
abbrev Script (G : Gate s p L) (J : Type) :=
  L → G.I → Block (Poly p J) G.src G.dst

def scriptRange (G : Gate s p L) (Q : Script G J) (i : s.ι) : Set (Poly p J) :=
  {q | ∃ l t y x, q = Q l t i y x}

/-- Expressions in live signals. -/
structure Fed (K : Kit s p N L) (G : Gate s p L)
    (Z : J → Signal p L) (Q : Script G J) : Prop where
  src : G.src.At G.time
  dst : G.dst.At G.time
  grade : G.src.grade = G.dst.grade
  live : ∀ j, K.Live G.time (Z j)
  tame : Tame s (scriptRange G Q)
  control : K.Control (0,G.time) Q
  val (l t i y x) : G.val l t i y x =
    MvPolynomial.bind₁ (fun j ↦ Z j l) (Q l t i y x)

/-- Affordable at provided grades, with cost zero. -/
def PaidScript (f : Frame s) (G : Gate s p L) (Q : Script G J) (d : J → ℝ) : Prop :=
  ∀ a > (0:ℝ), ∀ᶠ i in s.U, ∀ l t y x,
    Gauss d (Q l t i y x) ((G.total t i y x - a) * f.k i)

namespace Fed

variable {K : Kit s p N L} {G : Gate s p L} {Z : J → Signal p L} {Q : Script G J}

theorem live_val (h : Fed K G Z Q) (t i y x) :
    K.osc.Live G.time (K.RelV G.time) (fun l ↦ G.val l t i y x) := by
  simp only [h.val]
  exact Osc.live_bind (fun hr ↦ by rw [h.control hr]) h.live

theorem legal [Finite J] [Finite L] (h : Fed K G Z Q) : G.Legal K.osc where
  src := h.src
  dst := h.dst
  grade := h.grade
  here := Eventually.of_forall fun _ l t y x ↦ (h.live_val t _ y x).here l
  tame := by
    apply (tame_iUnion (fun l ↦ h.tame.bind (fun j ↦ Z j l))).subset
    rintro i _ ⟨l,t,y,x,rfl⟩
    exact Set.mem_iUnion.mpr ⟨l,_,⟨l,t,y,x,rfl⟩,(h.val l t i y x).symm⟩

end Fed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
