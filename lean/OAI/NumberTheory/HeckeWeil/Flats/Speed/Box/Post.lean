module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Letters

/-!
# Variable-volume data transport, part I: posting with known addresses

b slots at both ends, and chunks indexed by batch and slot.
Chunks move according to a permutation. Only some batches need
transmitting. The receiver can group by batch inexpensively since the
number of batches is structural.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

namespace Mail

@[oom_hint] def count (c : Scale) := c.r0 ^ ⌜20000⌝
@[oom_inline] abbrev Batch (c : Scale) := Fin (count c)

variable {c : Scale} (f : Focus c)

@[oom_inline] abbrev Address := Batch c × Slot f
@[oom_inline] abbrev Map := Address f → Address f
@[oom_inline] abbrev Words := Address f → Bits f.w

variable [PairAPI]

/-- The witness map `a` sends a receiving chunk to its desired sending chunk.
Gather them by sender batch. Within each batch emit a reversed Tag
call: tag from the gathered sender address, checking the gathered receive
words against the send words. -/
def post (a : Map f) (S R : Words f) (live : Batch c → Prop) :
    Batch c → Query f.b f.w :=
  let slots := gatherColor Prod.fst (fun p => (a p).1) (fun p => (a p).2)
  let words := gatherColor Prod.fst (fun p => (a p).1) R
  fun j =>
    if live j then
      some ⟨fun i => slots (j, i), fun i => words (j, i), fun i => S (j, i)⟩
    else none

@[wire_rule] lemma post_gates :
    Gates (fun p : _ × _ × _ × _ => post f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ ⌜10000⌝) := by
  unfold post
  wire
  oom

lemma uses_post (a : Map f) (S R : Words f) (live : Batch c → Prop) :
    uses (post f a S R live) = pop live := by
  simp [uses, post]

lemma pass_post (a : Equiv.Perm (Address f)) (S R : Words f) (live : Batch c → Prop)
    (off : ∀ p, ¬ live (a p).1 → S (a p) = R p) :
    Pass (post f a S R live) ↔ ∀ p, S (a p) = R p := by
  let u := matchColor Prod.fst (fun p => (a p).1)
  let tag (j) (i) := (a (u (j, i))).2
  have fst p : (a (u p)).1 = p.1 := by
    apply matchColor_eq Prod.fst (fun p => (a p).1) _ p
    intro z
    exact (Nat.card_congr (a.subtypeEquiv (fun _ => Iff.rfl))).symm
  have eq (j i) : a (u (j, i)) = (j, tag j i) := Prod.ext (fst _) rfl
  have bij j : Function.Bijective (tag j) := by
    rw [Finite.injective_iff_bijective.symm]
    intro i k e
    have : (j, i) = (j, k) := u.injective (a.injective (by rw [eq, eq, e]))
    exact congrArg Prod.snd this
  rw [Pass, ← u.forall_congr_right, Prod.forall]
  refine forall_congr' fun j => ?_
  simp only [post]
  split
  · rw [good_some]
    change Function.Bijective (tag j) ∧
      (∀ i, S (j, tag j i) = R (u (j, i))) ↔ _
    simp only [bij, eq, true_and]
  · exact iff_of_true good_none (fun i => off _ (by rw [fst]; exact ‹¬ live j›))

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Mail
