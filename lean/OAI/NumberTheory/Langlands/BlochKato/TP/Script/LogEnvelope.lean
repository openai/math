module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.MPoly.Poly

/-! # Enclosing a scalar logarithm by a height charge -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open _root_.NumberField MvPolynomial

private theorem lift_emb {F : Type} [Field F] [NumberField F]
    (e : F →+* MPoly.K) (f : F →+* ℂ) :
    ∃ g : MPoly.K →+* ℂ, ∀ x, g (e x) = f x := by
  let := e.toAlgebra
  let := f.toAlgebra
  have : Algebra.IsAlgebraic F MPoly.K :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ F).injective
  let g : MPoly.K →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom, g.commutes⟩

public theorem log_le_height {ι : Type} (a : MPoly.K) (ha : IsIntegral ℤ a) :
    Pin.log a ≤ MPoly.h (C a : MPoly.Poly ι) • Pin.H := by
  classical
  obtain ⟨F,x,rfl⟩ := Pin.located a
  have hx : IsIntegral ℤ x :=
    (isIntegral_algHom_iff F.emb.toIntAlgHom F.emb.injective).1 ha
  intro p
  rw [Pin.log_apply, ← p.abv_place F x, Voice.smul_apply, Pin.H, Pin.base_apply,
    ← p.rational_place F]
  cases p.place F with
  | finite v =>
    rw [ite_eq_right (by intro h; cases h), mul_zero]
    exact Real.log_nonpos ((Place.finite v).abv.nonneg _) (v.abv_int_le_one ⟨x,hx⟩)
  | infinite v =>
    rw [Place.restrict_infinite, ite_eq_left (congrArg _ (Subsingleton.elim _ _)), mul_one]
    change Real.log (v x) ≤ _
    obtain ⟨g,hg⟩ := lift_emb F.emb v.embedding
    rw [← v.norm_embedding_eq, ← hg]
    rcases (norm_nonneg (g (F.emb x))).eq_or_lt with h|h
    · rw [← h, Real.log_zero]
      exact MPoly.h_nonneg _
    refine Real.log_le_log h ?_
    simpa only [MPoly.mass_C] using MPoly.mass_le (C (F.emb x) : MPoly.Poly ι) g
