module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.FrameVariation
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Width
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.Transversality
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-! Zooming the low edge, reading analytic germs. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

open Transport
namespace OrientationData

open scoped Matrix.Norms.Frobenius

section
variable {ι : Type} [Fintype ι] {f : ℂ → Matrix ι ι ℂ}

lemma walked {x} (a : ∀ i j, AnalyticAt ℂ (fun z => f z i j) x) :
    AnalyticAt ℂ f x := by
  -- As Crown.analyticAt_l2
  let e : (ι → ι → ℂ) ≃L[ℂ] Matrix ι ι ℂ :=
    (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  have h : AnalyticAt ℂ (fun z i j => f z i j) x :=
    analyticAt_pi_iff.mpr fun _ => analyticAt_pi_iff.mpr (a _)
  exact (e.analyticAt _).comp h

lemma tread {x} (a : AnalyticAt ℂ f x) (i j) :
    deriv (fun z => f z i j) x = deriv f x i j := by
  let l := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact (l.hasFDerivAt.comp_hasDerivAt x a.differentiableAt.hasDerivAt).deriv

variable [DecidableEq ι]

open LowEnergy

lemma zoom {s x : ℂ} (u v : GL ι ℂ) (a : AnalyticAt ℂ f (s*x)) :
    AnalyticAt ℂ (fun z => u.val * f (s*z) * v.val) x ∧
    omega (fun z => u.val * f (s*z) * v.val) x =
      s • (v⁻¹.val * omega f (s*x) * v.val) := by
  have h : AnalyticAt ℂ (fun z => f (s*z)) x :=
    a.comp (analyticAt_const.fun_mul analyticAt_id)
  refine ⟨(analyticAt_const.fun_mul h).fun_mul analyticAt_const, ?_⟩
  have t : deriv (fun z => f (s*z)) x = s • deriv f (s*x) :=
    (a.differentiableAt.hasDerivAt.scomp x (by simpa using (hasDerivAt_id' x).const_mul s)).deriv
  erw [omega, omega,deriv_mul_const (analyticAt_const.fun_mul h).differentiableAt,
      deriv_const_mul _ h.differentiableAt,t,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp [← Matrix.mul_assoc]
end

section
variable [M : World] [Arith M]
variable (I : Type) [FrameIx I]

abbrev GermSequence := CellPath (ixOf I)

variable {I}

abbrev stroll (f : GermSequence I) (z : ★ℂ) : Matrix I I (★ℂ) :=
  asMat ℂ I I (eval f z)

/-- Scaled left derivative. -/
abbrev tempo (f : GermSequence I) (z : ★ℂ) : Matrix I I (★ℂ) :=
  asMat ℂ I I ✧(LowEnergy.omega f z)

abbrev Walks (f : GermSequence I) (z : ★ℂ) := ☆(AnalyticAt ℂ f z)
end

lemma retime : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    (f : GermSequence I) (s : ★ℂ) (u v : GL I (★ℂ)),
    ∃ g : GermSequence I, ∀ z, Walks f (s*z) →
      stroll g z = u.val * stroll f (s*z) * v.val ∧ Walks g z ∧
      tempo g z = s • (v⁻¹.val * tempo f (s*z) * v.val) := by
  eventually M =>
  intro I _ _ _ f s u v
  obtain ⟨u,rfl⟩ := ‡(asGL_surjective ℂ) I u
  obtain ⟨v,rfl⟩ := ‡(asGL_surjective ℂ) I v
  refine ⟨✧(fun z => u.val * f (s*z) * v.val), ?_⟩
  unfold tempo stroll
  lin_transfer
  exact fun z h => ⟨rfl,zoom u v h⟩

lemma walk : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Fintype I] [DecidableEq I]
    {K : Type} [Field K] {p : ★ℝ → Prop} {σ : K →+* ★ℂ}
    (l : SmallDisc p σ) (X : GL I l.R),
    ∃ f : GermSequence I, ∀ z (h : InSmallDisc p z),
       stroll f z = (l.readGL X h).val ∧ Walks f z ∧
       tempo f z = (X.val⁻¹ * X.val.map l.d.D).map (l.eval h) := by
  eventually M =>
  intro I _ _ _ K _ p σ l X
  choose m a w using fun i j => l.model (X.val i j)
  obtain ⟨b,rfl⟩ := ‡(asMat_surjective (ℂ → ℂ)) I I (.of m)

  let f : GermSequence I := ✧(fun z => Matrix.of fun i j => b i j z)
  refine ⟨f,fun z h => ?_⟩
  have eval : stroll f z = (l.readGL X h).val := by
    ext i j
    change _ = l.eval h _
    rw [w]
    unfold stroll f
    lin_transfer
    rfl

  have walks : Walks f z := by
    have hol := fun i j => (a i j).hol h
    rw [(toIx I).symm.surjective.forall] at hol
    simp_rw [(toIx I).symm.surjective.forall] at hol
    unfold f
    lin_transfer [hol]
    exact fun t => walked t
  refine ⟨eval,walks,?_⟩

  have der : asMat ℂ I I ✧(deriv f z) = (X.val.map l.d.D).map (l.eval h) := by
    ext i j
    rw [Matrix.map_apply,Matrix.map_apply,l.write (a i j) (w i j)]
    lin_transfer +zeta [walks]
    exact fun a => (tread a _ _).symm
  have inv : X.val⁻¹.map (l.eval h) = (l.readGL X h).val⁻¹ := by
    rw [Matrix.inv_eq_left_inv X.inv_val,
       Matrix.inv_eq_left_inv (l.readGL X h).inv_val]
    rfl
  rw [Matrix.map_mul,inv,← eval,← der]
  unfold tempo stroll
  lin_transfer
  rfl

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
