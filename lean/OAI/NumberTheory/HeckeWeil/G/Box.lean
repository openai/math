module
public import OAI.NumberTheory.HeckeWeil.G.Ops
public import OAI.NumberTheory.HeckeWeil.G.Power

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR
open scoped unitInterval

/-- A point at fraction t. -/
structure Fraction {X : Type*} [MetricSpace X] (x y : X) (t : I) (z : X) : Prop where
  left : dist z x ≤ t * dist x y
  right : dist z y ≤ (1 - (t : ℝ)) * dist x y

section
variable {X : Type*} [MetricSpace X] {x y z : X} {t : I}

/-- A move admitting a midpoint. -/
def Short (x y : X) : Prop := ∃ z, Fraction x y halfTime z

lemma Fraction.map {Y : Type*} [MetricSpace Y] {f : X → Y} (h : Fraction x y t z)
    (hf : Isometry f) : Fraction (f x) (f y) t (f z) := by
  constructor
  · simpa only [hf.dist_eq] using h.left
  · simpa only [hf.dist_eq] using h.right

lemma Fraction.symm (h : Fraction x y t z) : Fraction y x (unitInterval.symm t) z := by
  constructor
  · rw [dist_comm y]; exact h.right
  · rw [unitInterval.coe_symm_eq, sub_sub_cancel, dist_comm y]; exact h.left

lemma Short.symm (h : Short x y) : Short y x := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by simpa using hz.symm⟩

lemma Short.map {Y : Type*} [MetricSpace Y] {f : X → Y} (h : Short x y)
    (hf : Isometry f) : Short (f x) (f y) :=
  h.elim fun _ hz => ⟨_, hz.map hf⟩

lemma Short.refl (x : X) : Short x x := ⟨x, by constructor <;> simp⟩

variable [OAI.NumberTheory.Transcendence.Schanuel.CAT.Space X]

lemma Fraction.eq (h : Fraction x y t z) : z = chord x y t := eq_chord h.left h.right

lemma fraction_chord (x y : X) (t : I) : Fraction x y t (chord x y t) :=
  ⟨(dist_chord_left ..).le, (dist_chord_right ..).le⟩

lemma short (x y : X) : Short x y := ⟨_, fraction_chord ..⟩
end

open Web

variable {F : Frame} {A B C : F} {W : Web F}

section
variable [Curved W]

lemma Curved.cross_le (x y z w : W A) : cross x y z w ≤ dist x y * dist z w := by
  obtain ⟨X, c, f, h⟩ := Curved.ambient (W := W) A
  simpa only [cross, h.dist_eq] using AR.cross_le (f x) (f y) (f z) (f w)

lemma Fraction.cn {x y z : W A} {t} (h : Fraction x y t z) (w : W A) :
    dist w z ^ 2 ≤
      (1 - (t : ℝ)) * dist w x ^ 2 + t * dist w y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  obtain ⟨X, c, f, hf⟩ := Curved.ambient (W := W) A
  simpa only [← (h.map hf).eq, hf.dist_eq] using AR.cn (f x) (f y) t (f w)

variable {x x' : W A} {y y' : W B} {m : W A} {n : W B} {t : I}

private lemma frac_ten_aux (hx : Fraction x x' t m) (hy : Fraction y y' t n) :
    dist (m ⊗ᵍ n) (x ⊗ᵍ y) ≤ t * dist (x ⊗ᵍ y) (x' ⊗ᵍ y') := by
  have h₀ := (hy.map (isometry_ten_l x)).cn (x ⊗ᵍ y)
  have h₁ := (hy.map (isometry_ten_l x')).cn (x ⊗ᵍ y)
  have h₂ := (hx.map (isometry_ten_r n)).cn (x ⊗ᵍ y)
  simp only [dist_self, dist_ten_l, dist_ten_r] at h₀ h₁ h₂
  rw [dist_comm]
  have ht := unitInterval.nonneg t
  have hu := unitInterval.one_minus_nonneg t
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination (1 - (t : ℝ)) * h₀ + (t : ℝ) * h₁ + h₂

lemma Fraction.ten (hx : Fraction x x' t m) (hy : Fraction y y' t n) :
    Fraction (x ⊗ᵍ y) (x' ⊗ᵍ y') t (m ⊗ᵍ n) := by
  refine ⟨frac_ten_aux hx hy, ?_⟩
  rw [dist_comm (x ⊗ᵍ y)]
  exact frac_ten_aux hx.symm hy.symm

lemma Short.ten (hx : Short x x') (hy : Short y y') : Short (x ⊗ᵍ y) (x' ⊗ᵍ y') :=
  hx.elim fun _ hx => hy.elim fun _ hy => ⟨_, hx.ten hy⟩

lemma Short.box (hx : Short x x') (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 + dist (x ⊗ᵍ y') (x' ⊗ᵍ y) ^ 2 =
      2 * dist x x' ^ 2 + 2 * dist y y' ^ 2 := by
  apply le_antisymm
  · have h := Curved.cross_le (x ⊗ᵍ y) (x ⊗ᵍ y') (x' ⊗ᵍ y) (x' ⊗ᵍ y')
    simp only [cross, dist_ten_l, dist_ten_r] at h
    linarith
  · obtain ⟨m, hm⟩ := hx
    have h₀ := (hm.map (isometry_ten_r y')).cn (x ⊗ᵍ y)
    have h₁ := (hm.map (isometry_ten_r y')).cn (x' ⊗ᵍ y)
    have h₂ := (hm.map (isometry_ten_r y)).cn (m ⊗ᵍ y')
    simp only [dist_ten_l, dist_ten_r, coe_halfTime] at h₀ h₁ h₂
    rw [dist_comm (x' ⊗ᵍ y) (x ⊗ᵍ y')] at h₁
    rw [dist_comm y', dist_comm (m ⊗ᵍ y'), dist_comm (m ⊗ᵍ y')] at h₂
    linarith

end

/-- The cross-term in a box. -/
def coupling (x x' : W A) (y y' : W B) : ℝ :=
  dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 - dist x x' ^ 2 - dist y y' ^ 2

lemma coupling_comm (x x' : W A) (y y' : W B) :
    coupling x x' y y' = coupling y y' x x' := by
  rw [coupling, coupling, dist_ten_comm]
  ring

lemma dist_sq_ten (x x' : W A) (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + coupling x x' y y' := by
  rw [coupling]; ring

lemma coupling_le (x x' : W A) (y y' : W B) :
    coupling x x' y y' ≤ 2 * dist x x' * dist y y' := by
  rw [coupling]
  linear_combination pow_le_pow_left₀ dist_nonneg (dist_ten_le x x' y y') 2

variable [Curved W] {x x' : W A} {y y' : W B}

lemma Short.abs_coupling (hx : Short x x') (y y' : W B) :
    |coupling x x' y y'| ≤ 2 * dist x x' * dist y y' := by
  refine abs_le.mpr ⟨?_, coupling_le ..⟩
  have h := coupling_le x x' y' y
  rw [coupling, dist_comm y'] at h
  rw [coupling]
  linarith [hx.box y y']

/-- Cube calculation: apply parallelogram three ways. -/
lemma Short.couple_ten (hx : Short x x') (hy : Short y y') (z z' : W C) :
    coupling (x ⊗ᵍ y) (x' ⊗ᵍ y') z z' =
      coupling x x' z z' + coupling y y' z z' := by
  have h₀ := hx.box (y ⊗ᵍ z) (y' ⊗ᵍ z')
  have h₁ := hy.box (x ⊗ᵍ z) (x' ⊗ᵍ z')
  have h₂ := (hx.ten hy.symm).box z z'
  let g := (F.assoc B A C)⁻¹ᵍ ≫ᵍ F.swap B A ⊠ᵍ F.id C
  rw [← W.dist_act g, ← W.dist_act g (y ⊗ᵍ x' ⊗ᵍ z')] at h₁
  simp only [g, act_seq, inv_assoc_act, act_par, act_swap, act_id] at h₁
  rw [dist_comm ((x' ⊗ᵍ y) ⊗ᵍ z')] at h₁
  rw [← W.dist_act (F.assoc A B C)⁻¹ᵍ,
      ← W.dist_act (F.assoc A B C)⁻¹ᵍ (x ⊗ᵍ y' ⊗ᵍ z')] at h₀
  simp only [inv_assoc_act] at h₀
  unfold coupling
  linarith [hx.box y y']

lemma Short.pow (hx : Short x x') (n : ℕ) : Short (powPt x n) (powPt x' n) := by
  induction n with
  | zero => exact Short.refl _
  | succ n ih => exact hx.ten ih

lemma Short.couple_pow (hx : Short x x') (n : ℕ) (y y' : W B) :
    coupling (powPt x n) (powPt x' n) y y' = n * coupling x x' y y' := by
  induction n with
  | zero => simp [coupling]
  | succ n ih =>
    rw [powPt_succ, powPt_succ, hx.couple_ten (hx.pow _), ih, Nat.cast_succ]
    ring

lemma Short.dist_sq_pow (hx : Short x x') (n : ℕ) :
    dist (powPt x n) (powPt x' n) ^ 2 =
      n * dist x x' ^ 2 + n * ((n : ℝ) - 1) * coupling x x' x x' / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, powPt_succ, dist_sq_ten, ih, coupling_comm x _ (powPt ..),
      hx.couple_pow, Nat.cast_succ]
    ring

end OAI.NumberTheory.HeckeWeil.G
