module

public import OAI.NumberTheory.BSD.C04.Col
public import OAI.NumberTheory.BSD.C04.Herm.Defs

/-!
# Costs of columns and walls

Entries of `c.sq R` are the embedded integers `c i * c j`.
`w.sq R` descends this to walls.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD

variable {ι κ : Type*}

namespace Col

section Ring

variable (R : Type*) [Ring R] [StarRing R]

/-- Square (width increment per unit thickness). -/
def sq (c : Col ι) (R : Type*) [Ring R] [StarRing R] : Herm ι R :=
  Herm.outer (c.vec R)

theorem sq_eq (c : Col ι) : c.sq R = Herm.outer (c.vec R) := rfl

theorem sq_apply (c : Col ι) (i j : ι) :
    c.sq R i j = (c i : R) * (c j : R) := by
  rw [sq_eq, Herm.outer_apply, vec_apply, vec_apply, star_intCast]

@[simp] theorem sq_neg (c : Col ι) :
    (-c).sq R = c.sq R := by
  ext i j; simp [sq_apply]

theorem Parallel.sq {c d : Col ι} (h : c.Parallel d) :
    c.sq R = d.sq R :=
  h.congr (fun c => c.sq R) (sq_neg R)

theorem sq_pad (c : Col ι) (e : ι ↪ κ) :
    (c.pad e).sq R = (c.sq R).pad e := by
  ext i j
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨_, rfl⟩ := hi; obtain ⟨_, rfl⟩ := hj
      simp [sq_apply]
    · simp [sq_apply, pad_apply_of_notMem _ _ hj, Herm.pad_out_right _ _ _ hj]
  · simp [sq_apply, pad_apply_of_notMem _ _ hi, Herm.pad_out_left _ _ hi]

theorem sq_nonneg [Finite ι] [PartialOrder R] [StarOrderedRing R] (c : Col ι) :
    0 ≤ c.sq R := Herm.nonneg_iff.mpr (Matrix.posSemidef_vecMulVec_self_star _)

theorem sq_ne_zero [CharZero R] (c : Col ι) : c.sq R ≠ 0 := by
  obtain ⟨i,hi⟩ := c.exists_ne_zero
  intro h
  have hh := sq_apply R c i i
  rw [h, Herm.zero_apply, ← Int.cast_mul] at hh
  exact Int.cast_ne_zero.mpr (mul_ne_zero hi hi) hh.symm

end Ring

variable (R S : Type*) [CommRing R] [StarRing R] [Ring S] [StarRing S]
  [Algebra R S] [StarModule R S]

theorem cast_sq (c : Col ι) :
    (c.sq R).cast S = c.sq S := by
  ext i j
  rw [Herm.cast_apply, sq_apply, map_mul, map_intCast, map_intCast, sq_apply]

end Col

namespace Wall

section Ring

variable (R : Type*) [Ring R] [StarRing R]

/-- Square (width increment per unit thickness). -/
def sq (w : Wall ι) (R : Type*) [Ring R] [StarRing R] : Herm ι R :=
  lift (fun c _ => c.sq R) (fun c _ => c.sq_neg R) w

@[simp] theorem sq_wall (c : Col ι) (i : ℤ) : (c.wall i).sq R = c.sq R := rfl

@[simp] theorem sq_col (w : Wall ι) : w.col.sq R = w.sq R := by
  rw [← sq_wall R w.col w.label, wall_col]

theorem sq_pad (w : Wall ι) (e : ι ↪ κ) :
    (w.pad e).sq R = (w.sq R).pad e := by
  cases w
  simp [pad_wall, Col.sq_pad]

theorem Alt.sq {w v : Wall ι} (h : w.Alt v) : w.sq R = v.sq R := by
  rw [← sq_col, ← sq_col R v]
  exact h.1.sq R

theorem sq_nonneg [Finite ι] [PartialOrder R] [StarOrderedRing R] (w : Wall ι) :
    0 ≤ w.sq R := by simpa using w.col.sq_nonneg R

theorem sq_ne_zero [CharZero R] (w : Wall ι) : w.sq R ≠ 0 := by
  simpa using w.col.sq_ne_zero R

end Ring

variable (R S : Type*) [CommRing R] [StarRing R] [Ring S] [StarRing S]
  [Algebra R S] [StarModule R S]

theorem cast_sq (w : Wall ι) :
    (w.sq R).cast S = w.sq S := by
  cases w; simp [Col.cast_sq]

end Wall

end OAI.NumberTheory.BSD
