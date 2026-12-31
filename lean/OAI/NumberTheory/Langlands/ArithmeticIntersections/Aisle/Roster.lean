module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
import OAI.NumberTheory.Langlands.JointJensenOnCurves

/-!
# Taking a common marking
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Aisle

open Filter

variable [LMS.RevalueAPI.{0}] {B : Base} {p : Nat.Primes} [IsAlgClosed (Tilt p (Cp p))]

/-- Including a second roster covered by the first up to equality on the region. -/
theorem roster {m n : Marking B} (s : m.SoundAt p) (j : m.JointAt p) (t : n.SoundAt p)
    (h : ∀ e ⦃S U⦄, Study.Domain S U → ∀ ⦃A x⦄, x ∈ n p e S U A →
      ∃ y ∈ m p e S U A, ∀ z, BLine.pt z ∈ U → y z = x z) :
    Marking.SoundAt (m ⊔ n) p ∧ Marking.JointAt (m ⊔ n) p := by
  refine ⟨s.sup t, fun e _ U d => (j e d).of_expr_germ ?_⟩
  rintro b hb A x (hx | hx)
  · exact ⟨x, .var hx, .rfl⟩
  · obtain ⟨y, hy, w⟩ := h e d hx
    refine ⟨y, .var hy, ?_⟩
    have : ∀ᶠ z in b.cn, BLine.pt z ∈ U :=
      preimage_mem_comap (d.isOpen.mem_nhds hb)
    exact this.mono w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Aisle
