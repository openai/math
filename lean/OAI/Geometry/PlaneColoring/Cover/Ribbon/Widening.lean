module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Sound
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Widening the ribbon and finishing the proof

Use two test deductions at two arbitrary windows:

1. For a chain not of period six, gray is 2-periodic.
2. A widening lemma valid for spacing 5, 6, or as an induction step.

The last step uses finite recurrence in a disk.
-/

public section
noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon

open Grid

variable {H : Cover} [H.Knots] (check : Grid.Valid) (w : H.Chain) (hn : w.period ≠ 6)
include check hn

theorem tests (l r : ℤ) :
    (Gray w (l-1) ↔ Gray w (l+1)) ∧
    (Alternates w → r-l=5 ∨ r-l=6 ∨ Previous w (r-l) → GoodPair w l r) := by
  obtain ⟨f,hf⟩ := Labels.normalize (w.adj l).ntie
  let v : Window H := ⟨w,l,r,f⟩
  have il : v.index 8 = l := add_zero _
  have ir : v.index 24 = r := add_zero _
  have q := check v.sig (v.rules hn (by rw [Window.knot,il]; exact hf))
  constructor
  · have h : v.sig.gray () 7 ↔ v.sig.gray () 9 := q 0 (by decide) trivial rfl rfl ()
    exact h
  · have h : v.sig.alt () →
        (v.sig.eqK () 11 22 ∨ v.sig.eqK () 11 21 ∨ v.sig.prev ()) →
          v.sig.good () 8 24 := q 1 (by decide) trivial rfl rfl ()
    rw [v.eval_eqK (), v.eval_eqK (), v.eval_good (), il, ir] at h
    intro halt hd
    apply h halt
    rcases hd with hd|hd|hd
    · exact .inl (congrArg w (show l+3 = r+(-2) by omega))
    · exact .inr (.inl (congrArg w (show l+3 = r+(-3) by omega)))
    · exact .inr (.inr hd)

omit check hn [H.Knots] in
private theorem const_of_succ {p : ℤ → Prop} (h : ∀ i, p i ↔ p (i+1)) (i j : ℤ) : p i ↔ p j := by
  have h₀ (k : ℤ) : p 0 ↔ p k := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ _ ih => exact ih.trans (h _)
    | pred _ ih => rw [h (_-1),sub_add_cancel]; exact ih
  exact (h₀ i).symm.trans (h₀ j)

theorem dichotomy : Alternates w ∨ ∀ i j, w.pos i ↔ w.pos j := by
  let p (i : ℤ) := Gray w i ↔ Gray w (i+1)
  have step (i) : p i ↔ p (i+1) := by
    have g := (tests check w hn (i+1) 0).1
    rw [add_sub_cancel_right] at g
    unfold p
    rw [g]
    exact iff_comm
  by_cases h : p 0
  · right
    apply const_of_succ
    intro i
    by_contra ne
    have bend : Bend w (i+1) := by rwa [Bend,add_sub_cancel_right]
    have e := (const_of_succ step 0 i).mp h
    exact ne (by simpa [p,Gray,bend] using e)
  · exact .inl (fun i => mt (const_of_succ step 0 i).mpr h)

theorem widening (halt : Alternates w) (i j : ℤ) (h : 5 ≤ j-i) : GoodPair w i j := by
  suffices ∀ (n : ℕ) (u v : ℤ), 5 ≤ v-u → v-u ≤ n → GoodPair w u v from
    this (j-i).toNat i j h (by omega)
  intro n
  induction n with
  | zero => intro u v h₁ h₂; omega
  | succ n ih =>
    intro u v h₁ h₂
    apply (tests check w hn u v).2 halt
    by_cases h₃ : v-u = 5
    · exact .inl h₃
    by_cases h₄ : v-u = 6
    · exact .inr (.inl h₄)
    exact .inr (.inr (fun k l hd => ih k l (by omega) (by omega)))

variable [H.Good] [H.HasParity]

theorem constant : ∀ i j, w.pos i ↔ w.pos j := by
  rcases dichotomy check w hn with halt|h
  swap
  · exact h
  exfalso
  obtain ⟨i,hi⟩ : ∃ i, ¬Gray w i := by
    by_contra! h
    exact halt 0 (iff_of_true (h _) (h _))
  have near j (hj : 5 ≤ j-i) : Plus H (w i).x (w j).x :=
    (widening check w hn halt i j hj).mpr (fun h => hi h.1)
  -- Trapped in a disk, hence periodic.
  have per : w.period ≠ 0 := by
    intro he
    have inf := (Ici_infinite (i+5)).image (w.injective_of_period_zero he).injOn
    have finite := (Crown.finite H (isCompact_closedBall (w i).x 1)).biUnion
      (fun x _ => Knot.finite_fiber H x)
    apply inf
    apply finite.subset
    rintro _ ⟨j,(hj : i+5 ≤ _),rfl⟩
    have d : dist (w j).x (w i).x ≤ 1 := by
      rw [dist_comm]
      exact (near j (by omega)).le
    exact mem_biUnion (show H.Crown (w j).x ∧ _ from ⟨(w j).crown,d⟩) rfl
  have plus := near (i+1 + w.period*4) (by omega)
  have eq : w (i+1+w.period*4) = w (i+1) := by
    rw [w.eq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_right ..
  rw [eq] at plus
  have n := (w.adj i).ntie
  exact Plus.blocked n.toCTie n.left_sub plus

omit hn in
theorem of_valid : H.Ribbon where
  skip_dists w i := ⟨dist_pos.mpr (skipFrom w i).distinct,(skipFrom w i).lt⟩
  triple_dists w := tripleAt w
  ribbon w := or_iff_not_imp_left.mpr (fun hn => constant check w hn)

end OAI.Geometry.PlaneColoring.Cover.Ribbon
