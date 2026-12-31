module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career

/-!
# Horizontal identity

At the actual terrain appointment itself with no wind or lag in
specialisation, every FG gift has a remote representative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Stereo Almanac Anchor Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}

variable (T : I → Terrain l (fun _ => a))

abbrev primaryTour : Mission.Run (fun _ : I => o.sys) o l (fun _ => a) :=
  radio (fun _ => .id _) T

lemma primary_works (U : UFrame I) : (primaryTour T).Works U :=
  .of_forall fun _ => Mission.valid_stationary ..

lemma primary_lift_surjective (w : I → Sigils) :
    Function.Surjective ((primaryTour T).lifted (w := w)) := by
  intro z
  refine ⟨fun i => z ⟨i,()⟩, ?_⟩
  funext j
  obtain ⟨i,⟨⟩⟩ := j
  exact congrFun (Mission.lift_stationary (.id _) (T i) (z ⟨i,()⟩)) ()

variable [VelocityKit.{0}]
  {g : Foundry B S} {s : g.Shop} (K : Career s U (fun _ => o.sys))

lemma primary_collects (b : Banner l a) (wide) :
    K.Collects ⟨o,l,a,primaryTour T,b⟩ wide := by
  intro t _ Ω
  let D := K.diary ⟨o,l,a,primaryTour T,b⟩ t
  let v := D.gift U Ω
  obtain ⟨x,hx⟩ := primary_lift_surjective T (K.word t) ((D.site U).rep v)
  use x
  change (D.site U).Tracks ((primaryTour T).lifted (w := K.word t) x) v
  rw [hx]
  exact (D.site U).tracks_rep v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
