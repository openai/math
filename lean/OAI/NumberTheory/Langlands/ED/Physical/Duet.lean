module

public import OAI.NumberTheory.Langlands.ED.Physical.Reading

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

open scoped InnerProductSpace

variable {H : Submodule ℂ s.H} {Q : QuatStr H} {t : Tint} {p : Tests R}

/-- The contraction on two marked positions gives exactly
the Hilbert-space quaternion operator. -/
def Beat (p : Tests R) (t : Tint) (Q : QuatStr H) (u v : H)
    (A : Diagram d R.B) (x y : d → ℂ) : Prop :=
  let G := glow Q t
  table s t A x y = face G u v ∧
  ∀ (q : Labels) W, shotAt x y (pair s (p q) ⟨Set.univ,A⟩).deg W / brank (A 0) =
    (-2 * (⟪v,turn G q.val u⟫_ℂ).re : ℝ)

lemma Reading.beat (h : Reading s p t) (fit : s.skew.Fits H.subtypeₗᵢ Q)
    {A : Diagram d R.B} (ha : s.Horizontal A) {x y} (k : Fork s A x y)
    {u v : H} (hx : s.vec A x = u) (hy : s.vec A y = v) :
    Beat p t Q u v A x y := by
  have e : table s t A x y = face (glow Q t) u v := by
    rw [table,face_fork fit k hx hy,glow_face]
  exact ⟨e, fun q W => by rw [(h.horizontal ha x y q W).2,e,face_halo]⟩

variable [R.Coherent] [Division.Laws] [PencilExtension.{0}]

theorem Reading.duet (h : Reading s p t) (sk : s.IsSkew s.skew) (fit : s.skew.Fits H.subtypeₗᵢ Q)
    {A : Diagram d R.B} {B : Diagram e R.B} {X}
    (ha : s.Horizontal A) (hb : s.Horizontal B) (g : s.Product A B X)
    {x y} {u v : H} (hx : s.vec A x = u) (hy : s.vec B y = v) :
    Beat p t Q u v X (leftRow x) (rightRow y) :=
  h.beat fit (ha.product hb g) (fork h.valid ha hb g sk x y)
    ((ha.vec_left h.valid hb g _).trans hx)
    ((ha.vec_right h.valid hb g _).trans hy)

end OAI.NumberTheory.Langlands.ED.Physical
