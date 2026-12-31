module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar.Eve
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Vesper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Dock
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.View.Sunup

/-!
## From view to duet

The two stationary meetings get coupling readings because each is at a
dock from its partner far meeting.  The two **far** meetings (not the near!)
admit a recital, hence the common-representative construction from `Show`.
Thus there's coupling even at the near meetings.
The shared fare is high (depends on the width needed at both);
this high authority can later be spent when comparing offers,
using the high-to-low loan.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar

open Cabaret _root_.Filter
open LatticeModifications Supply PIT Stereo Twilight
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {X W : WireSys B.N} {D : Daylight S} {good : Customs S B}
    {v : View S X W} {r r' : Rower S X W}
    {g : Face} {x : Col → S.clock.Color} {L : v.Panel g}

section
variable (I : Type) (b : Pins) (speed : S.clock.Panel → ℝ)
    (h : v.Sees r g x L) (root : r.l.RootDay v.style.a)
    (h' : v.Sees r' g x L) (root' : r'.l.RootDay v.style.a)

abbrev part : Program S (fun _ : I => W) Unit b :=
  ⟨r.o, r.l, v.style.rig _ _, h.ready.nest, root, speed, (r.pool v.style x I).far⟩

variable [Vesper]

omit [Serre.Available] in
lemma artist (welcome : good r.o r.l) :
    Artist good g v.ban v.style.maple (fun _ => L)
      (part I b speed h root) (v.style.mist r.l x) := by
  refine ⟨fun U => h.pitch U welcome, ?_, h.ready.ordinary⟩
  intro U
  exact ⟨_,h.sailing.shines,fun d =>
    U.eventually_bind.mpr (.of_forall fun _ => h.sailing.synch d)⟩

omit [Serre.Available] in
lemma recital
    (welcome : good r.o r.l) (welcome' : good r'.o r'.l)
    (pins : InConcert g x b speed) :
    Recital good g v.ban v.style.maple (fun _ => L)
      (part I b speed h root) (part I b speed h' root')
      (v.style.mist _ x) (v.style.mist _ x) := by
  refine ⟨artist _ _ _ _ _ welcome,
    artist _ _ _ _ _ welcome', Vesper.shares _ _ _ _, Vesper.shares _ _ _ _,
    fun _ => rfl, rfl, fun w => pins (b.col w) ?_⟩
  cases w <;> first | exact Or.inl rfl | exact Or.inr rfl

lemma dock {U : UFrame I} (E : U.Epoch) (rule : Dawnfold.SlotRule r.o) :
    Dock (part I b speed h root) (r.row v.style x).run (fun _ => v.tie) E g := by
  have a := h.sailing
  obtain ⟨_,pos,raises⟩ := a.raises U
  refine ⟨rule, ?_, _, _, pos, rfl, raises, .of_forall a.floats, .of_forall a.docked⟩
  exact .of_forall fun _ =>
    ⟨_, .of_forall fun _ => Mission.valid_stationary ..,
      a.near.legal.climate (.of_forall fun _ => rfl), a.near⟩

end

theorem duet [Vesper]
    (k : House D good) (club : Club D good)
    (rules : ∀ {o l}, good o l → Dawnfold.SlotRule o) :
    DuetEvening D good := by
  intro X W _ _ v r r' g x b root root' speed _ _ I U _ _ K E _ _ _
    rep wel wel' seen sub pins runs near far near' far'
  obtain ⟨_,h,h'⟩ := seen
  exact ((recital I b speed h root h' root' wel wel' pins).ensemble k E sub).land club runs
    (dock I b speed h root E (rules wel))
    (dock I b speed h' root' E (rules wel'))
    near near' far far' (fun _ => rep)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar
