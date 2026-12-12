module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.ReturnPath

/-!
# Preparing the home call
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
open MumfordTate HodgeBounds

lemma revolve : ∀ᵂ M, ∀ [AutWorld M] {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ {I : Ix} {b : PacketSteps H I} (j) (p : CardAt (register b) j) {σ τ : MetricFlow u},
      Shift x (read cc (stop b)) σ → Shift x (read cc (play b j p)) τ →
      ∀ z : F, asAut (cardAut p) (σ z) = τ z := by
  eventually M =>
  intro _ X H F f u k y P i x η ε cc R s I b j p σ τ h h'
  obtain ⟨A,-,e,sub⟩ := s.seeds
  suffices eq :
      ((asAut (cardAut p)).toRingHom.toRatAlgHom.comp
        (σ.toAlgHom.restrictScalars ℚ)).comp F.val =
      (τ.toAlgHom.restrictScalars ℚ).comp F.val from DFunLike.congr_fun eq
  refine algHom_ext_of_eq_adjoin ℚ e.symm ?_
  intro z hz
  change autApp (cardAut p) (σ z) = τ z
  rcases sub hz with a | ⟨r,rfl⟩
  · have t := ‡ballast s.limited u a
    rw [anchored σ t,anchored τ t]
    rcases a with n | ⟨w,-,rfl⟩
    · rw [InternalSystem.formCoeffs,Set.mem_ofPred] at n
      have g := s.good
      -- use f to compare fields
      have all : ∀ _ : Pass' H X, ☆(X.X.H.E ≤ H.E) := by transfer; exact fun f => f.le
      have e := all f
      transfer [g,n,e]
      obtain ⟨_a,_r,_c,_d,rfl⟩ := n
      exact b.fixes p.has ⟨_,e (g.coeff ..)⟩
    · transfer; exact _root_.map_intCast ..
  · rw [h,h']; transfer; exact b.plays_spec p _

lemma arrive : ∀ᵂ M, ∀ {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ {I : Ix} [Finite I.E] [Nonempty I.E] {o : Ask H I} {b}, Allows k (η/2) o →
    ReturnPath k η cc R o b → ∀ {α b₀ b₁}, IntervalOK k α b₀ b₁ → fee η < st α →
    ∀ {σ : MetricFlow u}, Shift x (read cc (stop b)) σ →
    Paired σ X y (tplace X (depart X f b)) →
    ∃ (K : Subfield (★ ℂ)) (a : F →+* K),
      (∀ z, (a z : ★ ℂ) = σ z) ∧
      Call X I (register b) k α b₀ b₁ K (depart X f b) (ride X f b) := by
  eventually M =>
  intro X H F f u k y P i x η ε cc R s I _ _ o b small tour α b₀ b₁ ok r σ h pair
  obtain ⟨A,fin,e,sub⟩ := s.seeds
  let B := σ '' A
  let K := vault B
  have incl : F ≤ (ReturnEstimates.acl B).comap (σ.toAlgHom.restrictScalars ℚ) := by
    rw [← e]
    exact adjoin_le_iff.mpr (fun z hz => vault_mem (Set.mem_image_of_mem σ hz))
  let a : F →+* K := (σ.toAlgHom.toRingHom.comp (inc F)).codRestrict K
    (fun z => incl z.property)
  have comm (z) : (a z : ★ ℂ) = σ z := rfl
  have place := ‡Paired.place comm pair s.place
  refine ⟨K,a,comm,
    ‡ride_call ?_ (‡purse s small tour ?_) (fin.image σ) place ok r⟩
  · have v := s.early
    transfer [v,tour]
    exact fun _ p => (v _ (tour.region p)).here
  · rintro _ ⟨z,hz,rfl⟩
    rcases sub hz with zi | ⟨j,rfl⟩
    · have t := ‡ballast s.limited u zi
      rw [anchored σ t]
      exact .inl t
    rw [h]
    exact .inr (Set.mem_range_self _)

lemma haze_ride : ∀ᵂ M, ∀ [AutWorld M] {X : InternalSystem} {H : Hall'} {F} {f : Pass' H X} {u k y P} {i : Ix}
    {x : ReturnEstimates.Space i} {η ε cc R}, SeedControl F f u k y P x η ε cc R →
    ∀ {I : Ix} {o : Ask H I} {b}, ReturnPath k η cc R o b →
    ∀ {σ : MetricFlow u}, Shift x (read cc (stop b)) σ →
    ∀ {K : Subfield (★ ℂ)} {a : F →+* K}, (∀ z, (a z : ★ ℂ) = σ z) →
    ∀ {e} [Finite (IxOf X e)] {S : ModuleFlag F (IxOf X e)}, FinStock e → S.Good →
    ∀ v j (p : CardAt (register b) j), NearFlags (sharp k v) (flash P S)
      (awake X e (rotate K (cardAut p)) (S.vecScale a) (landing X (ride X f b j p))) := by
  eventually M =>
  intro _ X H F f u k y P i x η ε cc R s I o b tour σ h K a comm e _ S se sg v j p
  let ρ := rotate K (cardAut p)
  have reg : ☆(⬡(play b j p) ∈ R) := by transfer [tour]; exact tour.region p
  obtain ⟨τ,w⟩ := s.twin _ reg
  have l : landing X (ride X f b j p) = lift f (play b j p) := by transfer; rfl
  have ff : (S.vecScale a).vecScale ρ = S.vecScale (ρ.comp a) :=
    funext fun _ => vecSpan_vecSpan ..
  rw [awake, l, ff]
  refine ‡haze s _ reg w se sg _ (fun z => ?_) v
  change asAut (cardAut p) (a z) = _
  rw [comm]
  exact ‡revolve s j p h w z

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
