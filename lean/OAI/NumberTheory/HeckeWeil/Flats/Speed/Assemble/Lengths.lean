module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Paths

/-!
# Geometry of opposite-half splicing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Splice

variable {c : Scale} {s : Stage c}

def dir (b : Bool) : ℝ := if b then 1 else -1

/-- Absolute owner coordinate on this axis -/
def X (l : Line s) : ℕ :=
  (2 * (l.1 l.2).2.val + 1) * s.layout.M

/-- Center placement -/
def center (a : s.Pos) : Point c.k :=
  WithLp.toLp _ (fun i => dir (a i).1 * X (s := s) (a, i))

/-- Edge incidences where contact bits live on our oriented line -/
def edge (l : Line s) (j : Fin (s.Q + 1)) : Point c.k :=
  WithLp.toLp _ (fun i => if i = l.2 then
    dir (other l).1 * (2 * j.val * (s.layout.M : ℝ)) else center l.1 i)

/-- A path segment visits this precise point relative to a catalyst cell -/
lemma edge_contact (a : s.Pos) (t : Tip c.k) (q : Fin s.Q) :
    edge (s := s) (across a t.2 q, t.2) (edgeIndex a t) =
      s.layout.contact t + center a := by
  ext i
  rcases t with ⟨b, k⟩
  by_cases h : i = k
  · subst i
    simp [edge, edgeIndex, other, side, across_eq, Layout.contact, pole, center, X, dir]
    cases b <;> cases (a k).1 <;> simp <;> ring
  · simp [edge, h, Layout.contact, pole, center, X, across]

lemma edge_center (l : Line s) : dist (edge l 0) (center l.1) = X l := by
  rw [dist_comm, dist_eq_norm]
  have g : center l.1 - edge l 0 = EuclideanSpace.single l.2
      (dir (side l) * X l) := by
    ext i
    by_cases h : i = l.2
    · subst i
      simp [center, edge, side]
    · simp [edge, h]
  rw [g]
  cases side l <;> simp [dir]

/-- Half-width of grid -/
@[oom_hint] def radius (s : Stage c) := 2 * s.Q * s.layout.M

lemma X_le (l : Line s) : X l ≤ radius s :=
  Nat.mul_le_mul_right _ (by omega)

lemma center_le (a : s.Pos) (i : Fin c.k) :
    |center a i| ≤ radius s := by
  change |dir (a i).1 * X (s := s) (a, i)| ≤ _
  simpa [show |dir (a i).1| = 1 by cases (a i).1 <;> simp [dir], abs_mul]
    using (Nat.cast_le (α := ℝ)).mpr (X_le (s := s) (a, i))

@[oom_hint] def slack (s : Stage c) := s.src.G / c.r

/-- From terminal to grid point. Charge axial distance plus small slack; the squared
transverse distance is controlled by terminal radius times slack. -/
lemma reach (t : Tip c.k) (p : Point c.k) (x : ℕ) (hx : x ≤ radius s)
    (axis : p t.2 = dir t.1 * x)
    (off : ∀ i, i ≠ t.2 → |p i| ≤ radius s) :
    dist (s.terminal t) p ≤ s.L - (x : ℝ) + slack s := by
  have coord (i : Fin c.k) :
      dist (s.terminal t i) (p i) ^ 2 ≤
        (if i = t.2 then (s.L - (x : ℝ)) ^ 2 else 0) + (radius s : ℝ) ^ 2 := by
    split
    next eq =>
      subst i
      rw [axis]
      refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
      rcases t with ⟨b, _⟩
      cases b <;> simp [Real.dist_eq, Stage.terminal, pole, dir]
    next ne =>
      simpa [Stage.terminal, pole, ne] using
        pow_le_pow_left₀ (abs_nonneg _) (off i ne) 2
  have sq : dist (s.terminal t) p ^ 2 ≤
      (s.L - (x : ℝ)) ^ 2 + c.k * (radius s : ℝ) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    refine (Finset.sum_le_sum fun i _ => coord i).trans ?_
    simp [Finset.sum_add_distrib]
  have far : 2 * (x : ℝ) ≤ s.L := by norm_cast; oom
  have budget : c.k * (radius s : ℝ) ^ 2 ≤ s.L * slack s := by norm_cast; oom
  nlinarith only [sq, far, budget, Nat.cast_nonneg (α := ℝ) x,
    Nat.cast_nonneg (α := ℝ) (slack s)]

lemma friend_bound (l : Line s) :
    dist (s.terminal (friend l)) (center l.1) ≤ s.L - (X l : ℝ) + slack s :=
  reach _ _ _ (X_le _) rfl (fun _ _ => center_le _ _)

lemma other_bound (l : Line s) :
    dist (s.terminal (other l)) (edge l (Fin.last s.Q)) ≤
      s.L - (radius s : ℝ) + slack s := by
  apply reach _ _ _ le_rfl
  · simp [edge, other, radius]
  · intro i hi
    change i ≠ l.2 at hi
    simpa [edge, hi] using center_le l.1 i

end Splice
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
