module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceGeo
import OAI.NumberTheory.Langlands.BlochKato.Price.PullComp
import OAI.NumberTheory.Langlands.BlochKato.Price.Bounds

/-!
# Wire transport over a zero distance

As in :gluing:pullback of PRICE. The wire is free. It broadcasts
the block on the moving leg from the old site to the new one;
then both sites can be relabelled into the new placement.
Thus with the other placements held fixed, the price of an
evaluation can't go up, so in fact stays the same.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Room

open scoped Classical

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} (C : Room k s)

private lemma free {p} (hp : Active s p) (zero : C.width p = 0) (N : ℕ) :
    C.h (C.wire p N) ≤ 1 := by
  unfold Pre.wire
  have live j := C.lives_mark (Mark.on_tag p j)
  induction N with
  | zero => simp [C.h_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (C.add_le_soft hp (Pre.Lives.sum fun i _ => live i) (live n)).trans ?_
    simpa [zero, soft, C.h_mark]

private lemma step (P : Pencil k J) {a} (ha : a ∈ P.legs) {f g : J → I}
    (hf : f a ∈ s) (hg : g a ∈ s) (d : C.profile.dist (f a) (g a) = 0)
    (fixed : ∀ j, j ≠ a → f j = g j) (z) :
    C.h (C.eval (P.push g) z) ≤ C.h (C.eval (P.push f) z) := by
  let p := ({f a, g a} : Finset I)
  have hp : Active s p := ⟨by simp [p], by simp [p, Set.insert_subset_iff, hf, hg]⟩
  have wi : C.width p = 0 := (C.profile_width hp.2).symm.trans d
  let b (m : Mark J) := m a
  let N := P.support.sup b + 1
  calc
    _ ≤ C.h (C.t (C.eval (P.push f) z) (C.wire p N)) := by
      apply C.h_bill_le
      rw [Pre.bill_t, Pencil.push, Pencil.push, C.eval_placement, C.eval_placement]
      refine C.bill_wire P.support ⟨f a, hf⟩ p (by simp [p]) _ _ b N ?_ ?_ ?_ _
      · exact fun _ h => Nat.lt_succ_of_le (Finset.le_sup h)
      · intro m _ n _ h
        exact Mark.group_eq_iff.mp h a ha rfl
      · intro r m _ n _ h broadcast
        apply Mark.group_eq_iff.mpr
        intro j hj hjr
        by_cases e : j = a
        · subst j
          exact broadcast (by simp [p, ← hjr])
        · exact Mark.group_eq_iff.mp h j hj ((fixed j e).trans hjr)
    _ ≤ _ := by rw [C.h_t]; exact mul_le_of_le_one_right (C.nn _) (free C hp wi N)

private lemma move (P : Pencil k J) {f g : J → I}
    (hf : Set.MapsTo f P.legs s) (hg : Set.MapsTo g P.legs s)
    (d : ∀ j ∈ P.legs, C.profile.dist (f j) (g j) = 0)
    (z) :
    C.h (C.eval (P.push g) z) ≤ C.h (C.eval (P.push f) z) := by
  let F (q : Finset J) j := if j ∈ q then g j else f j
  suffices ∀ q ⊆ P.legs, C.h (C.eval (P.push (F q)) z) ≤ C.h (C.eval (P.push f) z) by
    have e : P.push (F P.legs) = P.push g :=
      Pencil.push_congr P.on_legs (fun _ h => ite_eq_left h)
    rw [← e]
    exact this _ Finset.Subset.rfl
  intro q sub
  induction q using Finset.induction_on with
  | empty => rw [show F ∅ = f by ext; simp [F]]
  | insert a q ha ih =>
    obtain ⟨mem, sub'⟩ := Finset.insert_subset_iff.mp sub
    apply le_trans _ (ih sub')
    apply step C P mem
    · simpa [F, ha] using hf mem
    · simpa [F] using hg mem
    · simpa [F, ha] using d a mem
    · intro j hj; simp [F, hj]

theorem eval_zero_move {t : Set J} {f g : J → I}
    (hf : Set.MapsTo f t s) (hg : Set.MapsTo g t s)
    (d : ∀ j ∈ t, C.profile.dist (f j) (g j) = 0)
    {P : Pencil k J} (on : P.On t) (z) :
    C.h (C.eval (P.push f) z) = C.h (C.eval (P.push g) z) := by
  have sub := Pencil.legs_subset.mpr on
  have l : Set.MapsTo f P.legs s := fun _ h => hf (sub h)
  have r : Set.MapsTo g P.legs s := fun _ h => hg (sub h)
  refine le_antisymm (move C _ r l ?_ z) (move C _ l r (fun j h => d j (sub h)) z)
  intro j h
  rw [Profile.dist, Finset.pair_comm]
  exact d j (sub h)

/-- Profiles pull back invariantly along pointwise zero-distance moves. -/
theorem profile_zero_move {t : Set J} {f g : J → I}
    (hf : Set.MapsTo f t s) (hg : Set.MapsTo g t s)
    (d : ∀ j ∈ t, C.profile.dist (f j) (g j) = 0) :
    (C.profile.pull f).cut t = (C.profile.pull g).cut t := by
  ext u
  by_cases hu : u.On t
  · have lf : (u.push f).On s := Test.push_on.mpr (hu.mono hf)
    have rg : (u.push g).On s := Test.push_on.mpr (hu.mono hg)
    rw [Profile.cut_of hu, Profile.cut_of hu, Profile.pull, Profile.pull,
      profile, ite_eq_left lf, profile, ite_eq_left rg]
    refine iSup_congr fun z => ?_
    exact congrArg₂ (· / ·) (C.eval_zero_move hf hg d hu.1 z)
      (C.eval_zero_move hf hg d hu.2 z)
  · rw [Profile.cut_missing hu, Profile.cut_missing hu]

theorem profile_geometry : C.profile.Geometry s where
  nonneg hp := by rw [C.profile_width hp.2]; exact C.width_nonneg hp
  singleton ha := by rw [C.profile_width (by simpa), C.width_singleton ha]
  mono hp hq sub := by
    rw [C.profile_width hp.2, C.profile_width hq.2]
    exact C.width_mono hp hq sub
  union hp hq h := by
    rw [C.profile_width hp.2, C.profile_width hq.2, C.profile_width (by simp [hp.2, hq.2])]
    exact C.width_union hp hq h

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
