module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ExternalInduction
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.AlgebraicConstants

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Differentiating ring programs along plots
-/

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Nonstandard KaehlerDifferential

variable {H : Hall}

/-- Plot tangent applied to the differential of a function. -/
def hear (g : Plot H) (x : H.A) : ℂ := g.hit (D ℚ H.A x)

lemma hear_add (g : Plot H) (x y : H.A) :
    hear g (x+y) = hear g x + hear g y := by simp [hear]

lemma hear_mul (g : Plot H) (x y : H.A) :
    hear g (x*y) = H.eval (g.pt 0) x * hear g y + H.eval (g.pt 0) y * hear g x := by
  simp [hear,Derivation.leibniz,LinearMap.map_smulₛₗ]

private lemma inv_ok {L : Type} [Field L] [CharZero L] (K : Subfield L)
    (δ : Derivation ℚ L L) (x y b : L) (h : x ∈ K) (e : x*y = 1)
    (l : x*b + y*δ x = 0) : y ∈ K ∧ δ y = b := by
  have p := δ.leibniz x y
  rw [e,δ.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at p
  exact ⟨(inv_eq_of_mul_eq_one_right e) ▸ K.inv_mem h,
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e)
      (add_right_cancel (p.symm.trans l.symm))⟩

section
variable [M : World] [Arith M]

def Heard (H : ★Hall) (s : ★(H.Mark)) (K : Subfield (★ℂ)) (δ : Derivation ℚ (★ℂ) (★ℂ))
    (g : ★(Plot H)) (x : ★(H.A)) : Prop :=
  ☆(H.eval s x) ∈ K ∧ δ ☆(H.eval s x) = ☆(hear g x)

end

theorem heard_walk : ∀ᵂ M, ∀ (H : ★Hall) (s : ★(H.Mark)) (K : Subfield (★ℂ))
    [IsAlgClosed K] (δ : Derivation ℚ (★ℂ) (★ℂ)) (g : ★(Plot H)) (S : ★(Set H.A)),
    ☆(g.pt 0 = s) → (∀ x : ★(H.A), ☆(x ∈ S) → Heard H s K δ g x) →
      Walk H S (Heard H s K δ g) := by
  eventually M =>
  intro H s K _ δ g S pt input
  constructor
  case input => exact input
  case const =>
    intro a ha
    unfold Heard
    have e : ☆(H.eval s ⬡(☆(algebraMap H.E H.A a) : ★(H.A))) = ☆((a:ℂ)) := by
      transfer
      exact (H.loc s).commutes a
    rw [e]
    refine ⟨algebraic_mem K ha, (deriv_frozen ha (RingHom.id _) δ).trans ?_⟩
    transfer
    rw [hear, frozen (Algebra.IsAlgebraic.isAlgebraic a), map_zero]
  case add =>
    intro x y hx hy
    unfold Heard
    suffices ∀ z, z = ☆(H.eval s x) + ☆(H.eval s y) →
        ∀ b, b = ☆(hear g x) + ☆(hear g y) → z ∈ K ∧ δ z = b from
      this _ (by transfer; exact map_add ..) _ (by transfer; exact hear_add ..)
    rintro _ rfl _ rfl
    rw [← hx.2,← hy.2, map_add]
    exact ⟨K.add_mem hx.1 hy.1,rfl⟩
  case mul =>
    intro x y hx hy
    have e : ☆(H.eval s ⬡(☆(x*y) : ★(H.A))) = ☆(H.eval s x) * ☆(H.eval s y) := by
      transfer; exact map_mul ..
    unfold Heard
    rw [e, δ.leibniz, hx.2, hy.2]
    refine ⟨K.mul_mem hx.1 hy.1, ?_⟩
    simp only [smul_eq_mul]
    transfer [pt]
    rw [hear_mul, pt]
  case inv =>
    intro x y hx e
    apply inv_ok _ δ _ _ _ hx.1
    · transfer [e]; rw [← map_mul,e,map_one]
    · rw [hx.2]
      transfer [e,pt]
      rw [← pt, ← hear_mul,e,hear]
      simp
