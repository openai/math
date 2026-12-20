module
public import OAI.NumberTheory.EllipticRank.Flux.Unwrap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

theorem release_mono : Monotone (b.release (I := I)) :=
  fun _ _ h => Sector.openAt_mono (b.reveal_le_iff.mpr h)

theorem shell (U : (b.tray.pow I).Sub) :
    b.Codes (b.wrap (b.release U)) (b.release U) := by
  have g : b.reveal (b.wrap (b.release U)) =
      b.reveal ⊥ ⊔ (b.reveal ⊤ ⊓ (b.release U).envelope) :=
    Viewlift.up_down ..
  have hi := b.release_mono (le_top (a := U))
  have lo := b.release_mono (bot_le (a := U))
  rw [b.codes_top.release] at hi
  rw [b.codes_bot.release] at lo
  rwa [reveal_bot,reveal_top,inf_eq_right.mpr (Sector.envelope_le_iff.mpr hi),
    sup_eq_right.mpr (Sector.envelope_le_iff.mpr lo)] at g

/-- Coding cuts closed under meet (least enclosing pair). -/
theorem codes_meet {v : J → (b.tray.pow I).Sub}
    (h : ∀ i, b.Codes (v i) (b.release (v i))) (l : Legal v := by legal) :
    b.Codes (Sub.meet v) (b.release (Sub.meet v)) := by
  have k := b.shell (Sub.meet v)
  have e : b.wrap (b.release (Sub.meet v)) = Sub.meet v := by
    refine le_antisymm (Sub.le_meet (fun i => (k.le_iff (h i)).mpr
      (b.release_mono (Sub.meet_le v i)))) ?_
    rw [← b.reveal_le_iff,k]
    exact Sector.sub_envelope _
  rwa [e] at k

variable [compileScale.Small I] [compileScale.Small J]

/-- Tightness by telescoping slack: meeting with tight pair
  can't increase slack significantly. -/
theorem valid_meet {v : J → (b.tray.pow I).Sub}
    (h : ∀ i, b.Valid (v i)) (l : Legal v := by legal) : b.Valid (Sub.meet v) := by
  classical
  let cut (p : IPred J) := ⋀ₕ i, if i ∈ p then v i else ⊤
  have lc : Legal cut := by unfold cut; legal
  have test (p U) : U ≤ cut p ↔ ∀ i ∈ p, U ≤ v i := by
    unfold cut; rw [Sub.le_meet_iff]
    exact forall_congr' (fun i => by by_cases hi : i ∈ p <;> simp [hi])
  have codes p : b.Codes (cut p) (b.release (cut p)) := by
    apply b.codes_meet
    intro i
    split
    · exact (h i).1
    · rw [b.codes_top.release]; exact b.codes_top
  have t := ipred_telescope_thru (show compileScale ≤ z.G by xrtrop)
    (fun p => b.slack (b.release (cut p)))
    (fun p i _ => by
      have e : cut (IPred.plus i p) = cut p ⊓ v i := by
        apply eq_of_forall_le_iff
        intro
        simp [test,or_imp,forall_and]
        exact and_comm
      rw [e, ((codes p).inf (h i).1).release]
      have c := (h i).2.2.2
      unfold Crisp at c
      xrtrop only [c,b.submod (b.release (cut p)) (b.release (v i)),
        b.nn (b.release (cut p) ⊔ b.release (v i))])
  rw [show cut IPred.fullP = Sub.meet v by simp [cut],
    show cut IPred.emptyP = ⊤ by simp [cut], b.codes_top.release,slack_n] at t
  have c := b.codes_meet (fun i => (h i).1)
  exact ⟨c,c.of_crisp (by unfold Crisp; xrtrop only [t,b.nn (b.release (Sub.meet v))])⟩
