module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Slide.SplitPrice
public import OAI.NumberTheory.Langlands.BlochKato.Price.Arcs.SegmentProof

/-!
# Busemann convexity via exterior split coupling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Slide

open Real

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
  {s : Set I} {P : Pre O K s}
  {α Ω : Type}

section

variable {q : Charge P} [DecidableEq I] (h : Ready q)

include h

lemma place_cable (f : Bool → s) :
    q.h (place P (fun _ => id) (fun _ : Bool => P.u) f) =
      exp (dist q (f false) (f true) * log 2) := by
  have e := h.cable_price Bool (f false) (f true)
  rw [show (Nat.card Bool : ℝ) = 2 by norm_num] at e
  rw [← e]
  apply q.bill_eq
  apply sum_bill
  unfold cable
  simp [mul_comm]

lemma dist_mean [Fintype Ω] {μ : Mass Ω} (A B : Leg q μ) :
    dist q A.z B.z ≤ ∑ ω, μ.wt ω * dist q (A.corner ω) (B.corner ω) := by
  have e := h.coupling μ (fun i : Bool => if i then B else A)
    (fun _ => id) (fun _ : Bool => P.u)
  simp only [place_cable h, log_exp, ← mul_assoc, ← Finset.sum_mul] at e
  exact (le_of_mul_le_mul_right (e (exp_pos _)).2 (log_pos (by norm_num)))

end

def thirds (a b c : α) : Option Bool → α
  | none => a
  | some false => b
  | some true => c

variable {k : Type} [NormedField k] [IsUltrametricDist k] (R : Room k s)

lemma room_dist [DecidableEq I] (x y : s) :
    R.profile.dist x y = dist R.charge x y := by
  rw [Profile.dist_eq]
  exact R.profile_width (by simp [Set.insert_subset_iff])

def leg [DecidableEq I] [Fintype Ω] (μ : Mass Ω)
    {a b x : s} {u : ℝ} (h : Arcs.Spot R.profile a b x u)
    (right : Ω → Bool) (hit : μ.hit right = u) :
    Leg R.charge μ where
  x := a
  y := b
  z := x
  right := right
  xz := by simpa only [hit, room_dist] using h.left
  zy := by simpa only [hit, room_dist] using h.right

lemma bend_room (ready : Ready R.charge) (a b c d x y : s) {u t : ℝ}
    (le : u ≤ t)
    (hx : Arcs.Spot R.profile a b x u)
    (hy : Arcs.Spot R.profile c d y t) :
    R.profile.dist x y ≤
      (1-t)*R.profile.dist a c + (t-u)*R.profile.dist a d + u*R.profile.dist b d := by
  classical
  let μ : Mass (Option Bool) := {
    wt := thirds (1-t) (t-u) u
    nn
      | none => sub_nonneg.mpr hy.mem.2
      | some false => sub_nonneg.mpr le
      | some true => hx.mem.1
    total := by simp [Fintype.sum_option, thirds]
  }
  let A := leg R μ hx (thirds false false true)
      (by simp [Mass.hit, Fintype.sum_option, thirds, μ])
  let B := leg R μ hy (thirds false true true)
      (by simp [Mass.hit, Fintype.sum_option, thirds, μ])
  simp only [room_dist]
  have e := dist_mean ready A B
  rw [Fintype.sum_option, Fintype.sum_bool] at e
  rw [add_assoc, add_comm ((t-u)*_)]
  exact e

theorem bend [PhaseAPI] (ready : ∀ {I : Type} {s : Set I} (R : Room k s), Ready R.charge) :
    Arcs.Bend k := by
  intro I S p hp
  obtain ⟨R, _, rfl⟩ := PhaseAPI.realize hp
  exact bend_room R (ready R)

end Slide

end OAI.NumberTheory.Langlands.BlochKato.Price
