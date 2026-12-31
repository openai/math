module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.RActivation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Sundeck.Air
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn

/-!
# Escaping turns suffice for a direct near-side ensemble
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {B : Backdrop} {R Fw : WireSys B.N}
  {T : Orchard.Tree g K B R}
  {S : Dawnfold.Fleet T Fw} {D : Daylight g.setup}
  {I : Type} {U : UFrame I}
  {b : Pins} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

open Dawnfold

namespace Sundeck

/-- The criterion for the dispatch. We only need this over the whole
era, not on innings. -/
def Escapes (a : CardR T I) (U : UFrame I) : Prop :=
  ∀ j, Tendsto (fun i => a.v.k i j) U.f atTop

variable {good : Customs g.setup B} {t : Tuner} {a a' : CardR T I}

lemma aims (desk : ClimateDesk good) (turn : Escapes a U)
    (hv : Velocity (a.far S b x) U) :
    (a.near b x).Aims U := by
  have vn : Velocity (a.near b x) U := by
    intro c hc s hs
    have v := U.eventually_bind.mp (hv c hc |>.eventually (eventually_mem_set.mpr hs))
    apply U.eventually_bind.mpr
    exact v.mono fun _ vi => Eventually.of_forall fun _ => vi.exists.choose_spec
  refine ⟨?_, vn _ (.inl rfl), vn _ (.inr rfl), _, desk.spin _, fun H => ?_⟩
  · rfl
  apply U.eventually_bind.mpr
  exact (g.tags_lids _ turn H).mono fun _ h => Eventually.of_forall fun _ => h

variable (k : Club D good) (desk : ClimateDesk good) (prep : S.Prepared good t)
include k prep

lemma air (h : a.v.Swing U x) (h' : a'.v.Swing U x)
    (d : a.v.Duet a'.v U) (b : Pins) :
    ∃ u u', Air good (a.near b x) (a'.near b x) U x.shape u u' := by
  obtain ⟨_,guild⟩ := prep.guild h
  have l := guild h
  have r := guild h'
  obtain ⟨_,c⟩ := l.calm
  obtain ⟨_,c'⟩ := r.calm
  have rl := prep.duet h' h d.symm
  refine ⟨_,_,l.fair c,r.fair c',l.welcome,r.welcome,
    ⟨_,_,_,_,(l.hearing _).2,(r.hearing _).2,rl⟩,?_⟩

  -- Share slower predictions, going by way of the far chambers
  -- for this part, since they have sharp access to the tag.
  intro A z rate
  obtain ⟨_,pass⟩ := l.rich k.guide A z rate
  have pass' := l.shares r k.guide (prep.duet h h' d) rl A z rate _ pass
  exact ⟨_,l.pulls rate pass,r.pulls rate pass'⟩

include desk

lemma ready (h : a.v.Swing U x) (h' : a'.v.Swing U x) (d : a.v.Duet a'.v U)
    (turn : Escapes a U) (turn' : Escapes a' U)
    (hv : Velocity (a.far S b x) U) (hv' : Velocity (a'.far S b x) U) (E : U.Epoch) :
    Ready good (a.near b x) (a'.near b x) E x.shape := by
  refine ⟨aims desk turn hv, aims desk turn' hv', air k prep h h' d b,?_⟩
  filter_upwards [h.cascade E.cascade,h'.cascade E.cascade,d.cascade E.cascade] with i l r s
  exact air k prep l r s b

end Sundeck

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
