module

public import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Frame

/-!
# Ray subdivisions of a Cox frame

Each modification adds one auxiliary boundary index. Regarding a new character as a pair
(old coordinates, signed distance from a graph), old variables retain their old degrees
in the first factor, and have nonnegative second coordinate given by the chosen ray.
The active-set properties in `Subdivision` suffice to track ampleness and lattice indices.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

/-- A nonzero ray `r/q` in the nonnegative orthant. -/
structure Ray (T : Type*) where
  denominator : ℤ
  direction : T → ℤ
  denominator_pos : 0 < denominator
  direction_nonneg : 0 ≤ direction
  direction_ne_zero : direction ≠ 0

variable {X J Γ T : Type*}

/-- Projection of characters to old coordinates. -/
def proj : (Option T → ℤ) →+ (T → ℤ) where
  toFun a t := a (some t)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma proj_apply (a : Option T → ℤ) (t : T) : proj a t = a (some t) := rfl

lemma proj_unit_none : proj (unit (.none : Option T)) = 0 := by
  ext t
  exact unit_of_ne (by simp)

lemma proj_unit_some (t : T) : proj (unit (some t)) = unit t := by
  classical
  ext u
  simp [proj_apply, unit_apply]

/-- Inclusion of old indices. -/
def embedIndex : J ⊕ T → J ⊕ Option T := Sum.map id some

namespace Ray

variable (R : Ray T)

/-- Each ray coordinate lies in `[0, 1)`. -/
def InUnitBox : Prop := ∀ t, R.direction t < R.denominator

variable [Fintype T]

/-- Residue pairing with the ray, using the raw pairing for auxiliaries. -/
def remainder (F : Frame X J Γ T) : J ⊕ T → ℤ :=
  Sum.elim (fun j => dot (F.degree j) R.direction % R.denominator) R.direction

lemma remainder_nonneg (F : Frame X J Γ T) (i : J ⊕ T) : 0 ≤ R.remainder F i := by
  cases i with
  | inl j => exact Int.emod_nonneg _ R.denominator_pos.ne'
  | inr t => exact R.direction_nonneg t

lemma remainder_eq (h : R.InUnitBox) (F : Frame X J Γ T) (i : J ⊕ T) :
    R.remainder F i = dot (F.character i) R.direction % R.denominator := by
  cases i with
  | inl j => rfl
  | inr t =>
    rw [F.character_inr, unit_dot, Int.emod_eq_of_lt (R.direction_nonneg t) (h t)]
    rfl

lemma remainder_lt (h : R.InUnitBox) (F : Frame X J Γ T) (i : J ⊕ T) :
    R.remainder F i < R.denominator := by
  rw [R.remainder_eq h]
  exact Int.emod_lt_of_pos _ R.denominator_pos

/-- Signed distance (below the graph is positive), scaled by the denominator. -/
def height : (Option T → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun a => dot (proj a) R.direction - R.denominator * a none) (fun a b => by
    rw [map_add, add_dot, Pi.add_apply, mul_add]
    omega)

lemma height_apply (a : Option T → ℤ) :
    R.height a = dot (proj a) R.direction - R.denominator * a none := rfl

lemma height_unit_none : R.height (unit none) = -R.denominator := by
  rw [height_apply, proj_unit_none, zero_dot, unit_self, mul_one, zero_sub]

lemma height_unit_some (t : T) : R.height (unit (some t)) = R.direction t := by
  classical
  rw [height_apply, proj_unit_some, unit_dot]
  simp [unit_apply]

lemma eq_of_proj_height {a b : Option T → ℤ} (hp : proj a = proj b)
    (hd : R.height a = R.height b) : a = b := by
  funext i
  cases i with
  | some t => exact congrFun hp t
  | none =>
    rw [height_apply, height_apply, hp] at hd
    exact mul_left_cancel₀ R.denominator_pos.ne' (sub_right_inj.mp hd)

end Ray

variable [Fintype T] [AddCommGroup Γ]

/--
Subdivision along `R` preserves the old components of each character. Its height
is the corresponding remainder. Active indices stay active and one of positive
remainder becomes active. The new boundary variable has index `.inr none` (the star).
-/
structure Subdivision (F : Frame X J Γ T) (v : X → J → Γ) (R : Ray T)
    (G : Frame X J Γ (Option T)) : Prop where
  proj_character : ∀ i, proj (G.character (embedIndex i)) = F.character i
  height_character : ∀ i, R.height (G.character (embedIndex i)) = R.remainder F i
  embed_mem_active : ∀ x i, i ∈ F.active v x → embedIndex i ∈ G.active v x
  exists_active_pos_remainder : ∀ x, ∃ i, 0 < R.remainder F i ∧ embedIndex i ∈ G.active v x
  star_mem_active : ∀ x i, i ∈ F.active v x → 0 < R.remainder F i → .inr none ∈ G.active v x
  active_of_star_mem_active : ∀ x, .inr none ∈ G.active v x →
    ∀ i, embedIndex i ∈ G.active v x → i ∈ F.active v x

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
