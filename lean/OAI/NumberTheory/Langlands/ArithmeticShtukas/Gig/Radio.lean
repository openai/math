module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Live
public import OAI.NumberTheory.Langlands.LatticeModifications.Mission.Stationary

/-!
# Stationary booking

Stationary terrain is a realization of the corresponding stationary
mission. Also pull back the stationary weather to the mission pitch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open LatticeModifications Filter WireSys

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {X : I → WireSys B.N}

abbrev radio (e : ∀ i, (X i).Emb o.sys) (T : I → Terrain l y) : Mission.Run X o l y :=
  fun i => .stationary (e i) (T i)

lemma radio_live (U : UFrame I) (e : ∀ i, (X i).Emb o.sys) (T : I → Terrain l y) :
    Live (radio e T) (.id U) T (fun i _ => (e i).spec) where
  frame := ⟨fun i => ⟨i,()⟩, by intro i _ h; exact h, rfl⟩
  years := .of_forall fun i => ⟨fun _ => (), by intro _ h; exact h,
    show ∀ᶠ j in pure i, T j = T i from rfl,
    fun A x z h => by
      change z = fun _ => e i x at h
      subst z
      exact facet_own ..⟩

lemma radio_pitch (U : UFrame I) (e : ∀ i, (X i).Emb o.sys) (T : I → Terrain l y) :
    Traces (.id U) (pitch U (radio e T)) Sigma.fst := by
  intro i _ h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
