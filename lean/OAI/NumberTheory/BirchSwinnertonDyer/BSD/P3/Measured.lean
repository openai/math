module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TranslationStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.TowerRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq

/-!
# Control properties of phase actions

Measuring a matrix sheaf with phase events by a length sensor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open SharedCat SharedCat.QSlot P2
open scoped ENNReal NNReal Cut
variable {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I]
variable {M A : Type*} [Category* M] [Category* A] [Preadditive M] [Abelian A] [LengthInf A]

/-- The measurement setup for the phase tower. -/
structure PhaseSetting (X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)) (Q : Obj M ⥤ A) : Prop where
  setting : TowerEnd.Setting ((atlas (RefinedPole p)).rays I Seam) Q X
  regular (l : List I) (hl : l.Nodup) (w : I → Cut (Duration p)) :
    Regular X (l.map fun i => durationPin i (w i))
  cart (i : I) (qs) (hr : Regular X qs)
      {d e : Cut (Duration p)} (h : apart d.val e.val) :
    CartSq (QSlot X qs) (durationPin i d) (durationPin i e)

open PhaseActions

variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)} {Q : Obj M ⥤ A}

namespace PhaseEvents

omit [Finite I] [LinearOrder I] in
/-- Lists of windows pinning every axis. -/
def FullBox (qs : List (Cut (Twist I (RefinedPole p) Seam))) : Prop :=
  ∃ l : List I, l.Nodup ∧ (∀ i, i ∈ l) ∧
    ∃ w : I → ℝ≥0, qs = l.map fun i => window p i (w i)

/-- A measurement property of an event system. -/
def FullLaw (Q : Obj M ⥤ A) [Q.Additive] {ps}
    {Ω : Type*} [MeasureSpace Ω] (E : Events Ω (TowerEnd X ps)) : Prop :=
  ∀ (qs) (_ : FullBox qs) (hl : Live X ps qs)
      (t : Twist I (RefinedPole p) Seam) {s} (_ : MeasurableSet s),
    erk (End.coeHom (TowerEnd.probe Q qs hl t (E s))) =
      elen (Q.obj ((Γ (QSlot X qs)).obj t)) * volume s

/-- The systems also countably additive and of the expected rank. -/
structure Measured (E : PhaseEvents p X) (Q : Obj M ⥤ A) [Q.Additive] : Prop
    extends PhaseSetting X Q where
  event_countable (i : I) :
    letI := TowerEnd.rank Q X [expPin p i 1]
    (E.event i).IsCountablyAdditive
  joint_countable {J : Type} [Finite J] (a : J ↪ I) :
    letI := TowerEnd.rank Q X (axes p a)
    (E.joint a).IsCountablyAdditive
  joint_rank {J : Type} [Fintype J] (a : J ↪ I) : FullLaw Q (E.joint a)

end PhaseEvents
open PhaseEvents

def Duration.exp (p : Nat.Primes) (v : ℝ≥0) : Cut (Duration p) :=
  ⟨Duration.exponent p v, _root_.map_nonneg _ v.2⟩

namespace PhaseSetting

variable (S : PhaseSetting X Q)
include S

lemma regular_window_list (l : List I) (hl : l.Nodup) (w : I → ℝ≥0) :
    Regular X (l.map fun i => window p i (w i)) := by
  simpa [durationPin_window] using S.regular l hl (fun i => Duration.window p (w i))

lemma regular_full {qs} (h : FullBox qs) : Regular X qs := by
  obtain ⟨l,hl,-,w,rfl⟩ := h
  exact S.regular_window_list _ hl w

lemma regular_exp_list (l : List I) (hl : l.Nodup) (v : ℝ≥0) :
    Regular X (l.map fun i => expPin p i v) :=
  S.regular l hl (fun _ => Duration.exp p v)

lemma regular_duration (i : I) (d : Cut (Duration p)) :
    Regular X [durationPin i d] :=
  S.regular [i] (by simp) (fun _ => d)

lemma regular_exp (i : I) (v : ℝ≥0) : Regular X [expPin p i v] :=
  S.regular_duration i (Duration.exp p v)

lemma regular_pair {i j : I} (h : i ≠ j) :
    Regular X [expPin p i 1, expPin p j 1] :=
  S.regular_exp_list [i,j] (by simp [h]) 1

lemma regular_axes {J : Type} [Finite J] (a : J ↪ I) :
    Regular X (axes p a) := by
  have := S.regular_exp_list ((order J).map a) (nodup_order.map a.injective) 1
  rw [List.map_map] at this
  exact this

end PhaseSetting

namespace PhaseEvents

variable {qs : List (Cut (Twist I (RefinedPole p) Seam))}

omit [Finite I] [LinearOrder I] in
lemma FullBox.live (hq : FullBox qs) (i : I) : Live X [expPin p i 1] qs := by
  obtain ⟨l,-,hall,w,rfl⟩ := hq
  apply live_expPin X i (Duration.window p (w i))
  rw [durationPin_window]
  exact QSlot.killed _ (List.mem_map.mpr ⟨i,hall i,rfl⟩)

omit [Finite I] [LinearOrder I] in
lemma FullBox.live_axes {J : Type} [Finite J] (hq : FullBox qs) (a : J ↪ I) :
    Live X (axes p a) qs := by
  intro d hd
  obtain ⟨j,rfl⟩ := (mem_axes p).mp hd
  exact hq.live (a j) _ List.mem_cons_self

variable [Q.Additive]
variable {E : PhaseEvents p X}

namespace Measured

variable (S : E.Measured Q)
include S
variable {i j : I}

lemma pair_countable (h : i ≠ j) :
    letI := TowerEnd.rank Q X [expPin p i 1, expPin p j 1]
    (E.pair h).IsCountablyAdditive := by
  let := TowerEnd.rank Q X [expPin p i 1, expPin p j 1]
  let := TowerEnd.rank Q X (axes p (pairIndices h))
  apply Events.IsCountablyAdditive.map
  · apply Events.IsCountablyAdditive.push
    exact S.joint_countable _
  · exact S.setting.continuous_widen (S.toPhaseSetting.regular_pair h) (axes_pair_subset p h)

lemma pair_rank (h : i ≠ j) : FullLaw Q (E.pair h) := by
  intro qs hq hl t s hs
  have mp : MeasurePreserving (fun f : Fin 2 → Phase p => (f 0, f 1)) volume volume :=
    volume_preserving_piFinTwo (fun _ => Phase p)
  rw [pair_eq E h hs, ← mp.measure_preimage hs.nullMeasurableSet]
  exact S.joint_rank (pairIndices h) qs hq (hq.live_axes _) t (hs.preimage mp.measurable)

lemma event_rank (i : I) : FullLaw Q (E.event i) := by
  intro qs hq hl t s hs
  let a : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have mp : MeasurePreserving (fun f : Unit → Phase p => f ()) volume volume :=
    measurePreserving_eval (fun _ : Unit => (volume : Measure (Phase p))) ()
  have := S.joint_rank a qs hq (hq.live_axes _) t (hs.preimage mp.measurable)
  rw [joint_event E a () hs, mp.measure_preimage hs.nullMeasurableSet] at this
  exact this

end Measured
end PhaseEvents
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
