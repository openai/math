module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Displacement
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Center
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.TensorEntries
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ApproxFlag

/-!
# NearFlags comparison to returns
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

section
variable [M : World] [Arith M] {X : InternalSystem} {H : Hall'} {F : CField} {f : Pass' H X}
  {u k : ★ ℝ} {y : X.Place} {P : PRoot X} {i : Ix}
  {x : ReturnEstimates.Space i} {η ε : ★ ℝ} {cc : Chart i H} {R : Part H}

abbrev Rate (k : ★ ℝ) := Poly (sExp k)

abbrev lift (f : Pass' H X) (m : Mark H) : Head X := ☆(f.lift m)

lemma soften {k} (hk : Huge k) {z} (a : OrderBound.Soft k z) : Rate k z := by
  refine a.trans (Poly.self.of_le ?_) (RealAPI.exp_pos _).le hk.exp
  exact RealAPI.exp_le_exp.mpr
    ((RealAPI.rpow_le_rpow_of_exponent_le hk.one_le
      (show (1 : ★ ℝ)/2 ≤ 1 by norm_num)).trans_eq (RealAPI.rpow_one _))

lemma SeedControl.huge (s : SeedControl F f u k y P x η ε cc R) : Huge k :=
  s.scale.of_le s.large

lemma SeedControl.mist (s : SeedControl F f u k y P x η ε cc R) : Availability.Mist (Rate k) ε := by
  rintro r hr ⟨n,le⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (s.sharp (n+1)) hr)
  rw [RealAPI.exp_neg, inv_mul_lt_iff₀ (RealAPI.exp_pos _), mul_one, RealAPI.exp_nat_mul]
  exact le.trans_lt (pow_lt_pow_right₀ s.huge.exp.one_lt (by omega))

end

lemma gl_bound : ∀ᵂ M, ∀ {n : Ix} [Finite n.E] {p : (★ ℝ) → Prop} [AddCut p]
    (g : iGL ℂ n.E), p ☆(Period.biSize g) → Both p (asGL ℂ n.E g) := by
  eventually M =>
  intro n _ p _ g a
  apply ‡(asGL_bound ℂ) readsComplex a
  transfer
  exact le_rfl

lemma duodial : ∀ᵂ M, ∀ {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ (m : Mark H), ☆(m ∈ R) →
    ∀ {e} [Finite (IxOf X e)], FinStock e →
      MatrixPair (Rate k) (center P e) (comparison X e (lift f m)) := by
  eventually M =>
  intro X H F f u k y P i x η ε cc R s m mem e _ se
  have : Giant (sExp k) := ⟨s.huge.exp⟩
  have := ‡finite_rank s.limited
  let Q : PRoot X := ☆(X.X.V.P (f.lift m))
  have a : MatrixPair (Rate k) (dial P) (dial Q) := by
    constructor
    · have sx : FinStock ☆TensorExpr.x := by
        refine ⟨1,?_⟩
        transfer; rfl
      exact ‡gl_bound _ (soften s.huge ((‡SeedControl.polish s _ sx).of_le (by transfer; exact le_rfl)))
    intro a b
    refine s.mist.mono ?_
    change cnorm _ ≤ _
    unfold dial
    have z := s.early
    lin_transfer +zeta [z,mem]
    intro z mem
    rw [Matrix.sub_apply, ← dist_eq_norm_sub,dist_comm]
    exact (z m mem).period ..
  have eq : comparison X e (lift f m) = center Q e := by
    unfold comparison center
    lin_transfer +zeta; exact pan_P ..
  rw [eq]
  exact ⟨(‡SeedControl.soft_center s _ se).relax (fun _ _ => soften s.huge),‡mote_val a se⟩

def Shift [M : World] [Arith M] {i : Ix} {u : ★ ℝ}
    (x y : ReturnEstimates.Space i) (σ : MetricFlow u) : Prop :=
  ∀ j, σ (ReturnEstimates.atIdx x j) = ReturnEstimates.atIdx y j

lemma paired : ∀ᵂ M, ∀ {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ (m : Mark H), ☆(m ∈ R) →
    ∀ {σ : MetricFlow u}, Shift x (read cc m) σ →
      Paired σ X y (tplace X (lift f m)) := by
  eventually M =>
  intro X H F f u k y P i x η ε cc R s m mem σ h z w r
  obtain ⟨j,rfl,rfl⟩ : ∃ j, z = ReturnEstimates.atIdx x j ∧ w = ReturnEstimates.atIdx (read cc m) j := by
    have a := s.early
    transfer [a,mem,r]
    obtain ⟨π,rfl,tie⟩ := (a m mem).ties
    obtain ⟨b,rfl,rfl⟩ := r
    exact ⟨_,rfl,congrFun tie b⟩
  exact h _

lemma haze : ∀ᵂ M, ∀ {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ (m : Mark H), ☆(m ∈ R) →
    ∀ {σ : MetricFlow u}, Shift x (read cc m) σ →
    ∀ {e} [Finite (IxOf X e)] {S : ModuleFlag F (IxOf X e)}, FinStock e → S.Good →
    ∀ (b : F →+* ★ ℂ), (∀ z, b z = σ z) →
    ∀ v, NearFlags (sharp k v) (flash P S) (awake X e b S (lift f m)) := by
  eventually M =>
  intro X H F f u k y P i x η ε cc R s m mem σ h e _ S se sg b eq v
  have : Giant (sExp k) := ⟨s.huge.exp⟩
  refine ((‡duodial s m mem se).blur (blur_duos sg _ b ?_)).relax (MumfordTate.mist_cost s.huge.exp _)
  obtain ⟨A,-,rfl,sub⟩ := s.seeds
  intro z
  rw [eq]
  refine duos A σ.toAlgHom.toRingHom ?_ ?_ z z.property
  · exact fun x hx => soften s.huge (Poly.self.of_le (s.dew ⟨x,hx⟩))
  intro t ht
  change Holds _ (t - σ t)
  rcases sub ht with fixed|⟨j,rfl⟩
  · rw [anchored σ (‡ballast s.limited u fixed),sub_self]
    exact .zero
  rw [h]
  refine s.mist.mono ?_
  change cnorm _ ≤ _
  have a := s.early
  transfer [a,mem]
  rw [← dist_eq_norm_sub,dist_comm]
  exact (dist_le_pi_dist (H.loc m ∘ cc) x j).trans (a m mem).close

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
