module

public import OAI.NumberTheory.Langlands.ED.Physical.Reading
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Audible

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

open FundamentalCurve
open scoped InnerProductSpace

variable {p : Tests R} {t : Tint}
variable {G : Type} [Group G] [TopologicalSpace G]
variable [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {close : Bool}
variable {v : (d → ℂ) →ₗ[ℂ] m.height s close}

/-- **Any** clear tape gives exactly the same contractions. -/
lemma Reading.opus (h : Reading s p t)
    {Q : QuatStr (m.height s close)}
    (fit : s.skew.Fits (m.height s close).subtypeₗᵢ Q)
    {w D T} (c : WindUp.Clear m s v w D T)
    (x y : d → ℂ) (q : Labels) :
    shot x y (pair s (p q) ⟨D,T⟩).rk =
      (q.val * face (glow Q t) (v x) (v y)).halo := by
  have k : vert s ⟨D,T⟩ x y = face Q (v x) (v y) := by
    change Label.mk (vgram D T x y) (s.vomega D T x y) = _
    rw [c.gram,c.omega,s.omega_apply,face,Q.omega_apply]
    change Label.mk _ ⟪s.skew.J ((m.height s close).subtypeₗᵢ (v x)),_⟫_ℂ = _
    rw [fit]
    rfl
  rw [h.vertical c.vertical x y q,k,glow_face]

end OAI.NumberTheory.Langlands.ED.Physical
