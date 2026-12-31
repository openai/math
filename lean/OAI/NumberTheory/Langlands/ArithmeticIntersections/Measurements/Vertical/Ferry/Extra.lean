module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Sale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Translate

/-!
# Sleeve operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

variable {A A' : Osc p L} {T : Stamp s p N L}

namespace Extra

lemma one : Extra o A (.one : Stamp s p N L) := .rack .nil (Rack.legal_nil _)

lemma sleeve (h : Extra o A T) : Sleeve A T := by
  induction h with
  | rack r h => exact .rack r h
  | request x a t h => exact .request x a t h
  | pair _ _ l r => exact .pair l r

lemma of_sleeve (h : Sleeve A T) : Extra false A T := by
  induction h with
  | rack r h => exact .rack r h
  | request x a t h => exact .request x a t h (by simp)
  | pair _ _ l r => exact .pair l r

lemma legal (h : Extra o A T) : T.Legal A := h.sleeve.legal

lemma extend (h : Extra o A T) (hs : A.Sub A') (hm : A.Valid) (hm' : A'.Valid) :
    Extra o A' T := by
  induction h with
  | rack r h => exact .rack r (h.extend hs hm hm')
  | request x a t h point => exact .request x a t (fun i => (h i).extend hs hm hm') point
  | pair _ _ l r => exact .pair l r

lemma pull (h : Extra o A T) (g : M → L) : Extra o (A.pull g) (T.pull g) := by
  induction h with
  | rack r h => exact .rack _ (h.pull g)
  | request x a t h point =>
    rw [Tray.stamp, Stamp.pull_single]
    refine .request x (a.pull g) t ?_ ?_
    · exact fun i => ⟨fun l => (h i).tame (g l), fun l j =>
        (Osc.pull_here g).mpr ((h i).here (g l) j)⟩
    · intro ho
      obtain ⟨i, hi, hi'⟩ := point ho
      exact ⟨i, hi, by change a.val i ∘ g = 1; rw [hi']; rfl⟩
  | pair _ _ l r => rw [Stamp.pull_pair]; exact .pair l r

lemma rename (h : Extra o A T) (hm : A.Valid) (e : Equiv.Perm Var) :
    Extra o (A.rename e) (T.rename e) := by
  induction h with
  | rack r h =>
    simp only [Stamp.rename, gears, map_one]
    exact .rack _ (h.rename hm e)
  | request x a t h point =>
    rw [Tray.stamp, Stamp.rename_single]
    refine .request x { a with val := fun i l j => MvPolynomial.rename e (a.val i l j) } t ?_ ?_
    · exact fun i => ⟨fun l => ((h i).tame l).rename_singleton e, fun l j =>
        ((h i).here l j).rename e hm⟩
    · intro ho
      obtain ⟨i, hi, hi'⟩ := point ho
      exact ⟨i, hi, funext fun l => funext fun j => by
        change MvPolynomial.rename e (a.val i l j) = 1
        simp [hi']⟩
  | pair _ _ l r => rw [Stamp.rename_pair]; exact .pair l r

set_option backward.isDefEq.respectTransparency.types false in
lemma vert (h : Extra o A T) (u : ℝ) :
    Extra o (A.shift u) (T.vertical u) := by
  induction h with
  | rack r h =>
    have : ((gears r : Stamp s p N L).vertical u) = gears (r.vertical u) :=
      Stamp.congr (by intro x i j; simp [gears]) rfl rfl
    rw [this]
    exact .rack _ (h.vertical u)
  | request x a t h point =>
    rw [Stamp.vertical, Tray.stamp, Stamp.move_single, Stamp.retime_nil rfl]
    exact .request _ a _ (fun i => (h i).vert u) point
  | pair _ _ l r => rw [Stamp.vertical_pair]; exact .pair l r

end Extra

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
