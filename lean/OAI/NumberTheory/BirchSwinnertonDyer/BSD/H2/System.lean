module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CoreRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.Cone
import Mathlib.Tactic.Linarith


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
namespace BSD.H2
open CAT

variable {G : Rig} {A B C : G} {X : Raw G}

/-- Mixed term of two movements. -/
def cross (x x' : X.pt A) (y y' : X.pt B) : ℝ :=
  (dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 - dist x x' ^ 2 - dist y y' ^ 2) / 2

/-- Centering (stronger than vanishing mean). -/
def Centered (x : X.pt A) : Prop :=
  cross 0 x 0 x = 0

namespace Raw

class Geo (X : Raw G) : Prop where
  complete (A : G) : CompleteSpace (X.pt A)
  cat (A : G) : CAT0 (X.pt A)

attribute [instance] Geo.complete Geo.cat

instance (X : Raw G) (A : G) : Nonempty (X.pt A) := ⟨0⟩

class AllTight (X : Raw G) : Prop where
  tight (A : G) : Tight (X.pt A)

attribute [instance] AllTight.tight

/-- Conical. Used usually in conjunction with tightness. -/
class Conical (X : Raw G) [X.Geo] : Prop where
  cone (A : G) : IsCone (X.pt A)

attribute [instance] Conical.cone

/-- The mixed term factors through the scalar valuation. -/
class Factor (X : Raw G) : Prop where
  eq {A B : G} (x x' : X.pt A) (y y' : X.pt B) :
    cross x x' y y' = (vol x' - vol x) * (vol y' - vol y)

end Raw

structure Places where
  place : Type
  weight : place → ℝ
  pos : ∀ v, 0 < weight v

instance : CoeSort Places Type := ⟨Places.place⟩

structure System (P : Places) (G : Rig) where
  gen : Raw G
  loc : P → Raw G
  [gen_geo : gen.Geo]
  [gen_tight : gen.AllTight]
  [gen_cone : gen.Conical]
  [gen_factor : gen.Factor]
  [loc_geo (v : P) : (loc v).Geo]
  R (v : P) {A : G} : gen.pt A → (loc v).pt A
  dist_R (v : P) {A : G} (x y : gen.pt A) :
    dist (R v x) (R v y) ≤ dist x y
  norm_R (v : P) {A : G} (x : gen.pt A) :
    dist 0 (R v x) = dist 0 x
  R_shift (v : P) {A : G} (t) (x : gen.pt A) :
    R v (shift t x) = shift t (R v x)
  R_act (v : P) {A B : G} (e : A ≅ B) (x) : R v (e ◃ x) = e ◃ R v x
  R_ten (v : P) {A B : G} (x : gen.pt A) (y : gen.pt B) :
    R v (x ⊗ₛ y) = R v x ⊗ₛ R v y
  R_blk (v : P) {A B C : G} (s : SumFrame A B C) (x y) :
    R v s⟬x, y⟭ = s⟬R v x, R v y⟭

attribute [instance] System.gen_geo System.gen_tight System.gen_cone System.gen_factor
  System.loc_geo

namespace System

attribute [simp] norm_R R_shift R_act R_ten R_blk

variable {P : Places} (S : System P G) (v : P) {D E : G}

@[simp] theorem R_zero (D : G) : S.R v (0 : S.gen.pt D) = 0 := by
  rw [eq_comm, ← dist_eq_zero, norm_R, dist_self]

@[simp] theorem vol_R (x : S.gen.pt D) : vol (S.R v x) = vol x := by
  have h : vol (S.R v x) - vol (0 : (S.loc v).pt D) =
      vol x - vol (0 : S.gen.pt D) := by
    rw [Raw.vol_sub, Raw.vol_sub, ← R_shift, dist_comm _ 0, norm_R,
      dist_comm (S.R v _), norm_R, dist_comm x 0, dist_comm (shift 1 x)]
  simpa using h

theorem lipschitz_R (D : G) : LipschitzWith 1 (S.R v (A := D)) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using S.dist_R v x y

@[fun_prop] theorem continuous_R (D : G) : Continuous (S.R v (A := D)) :=
  (S.lipschitz_R v D).continuous

@[simp] theorem cross_zero_R (x : S.gen.pt D) (y : S.gen.pt E) :
    cross 0 (S.R v x) 0 (S.R v y) = cross 0 x 0 y := by
  rw [cross, cross, ← R_ten]
  simp only [Raw.ten_zero_zero, norm_R]

@[simp] theorem centered_R (x : S.gen.pt D) :
    Centered (S.R v x) ↔ Centered x := by simp [Centered]

end System

/-! ## Geometry -/

private theorem preserves_scale {Y : Type*} [MetricSpace Y] [CAT0 Y] [Zero Y] [IsCone Y]
    (f : ℝ → Y) (hz : f 0 = 0)
    (h : ∀ {s t : ℝ}, s ∈ Set.Icc 0 1 → 0 ≤ t → mix s (f 0) (f t) = f (s * t))
    {t : ℝ} (ht : 0 ≤ t) :
    f t = scale t (f 1) := by
  rcases le_total t 1 with ht' | ht'
  · simpa [hz, mix_zero_eq_scale ⟨ht, ht'⟩] using (h ⟨ht, ht'⟩ zero_le_one).symm
  have ht0 : 0 < t := zero_lt_one.trans_le ht'
  have hi : t⁻¹ ∈ Set.Icc 0 1 := ⟨by positivity, inv_le_one_of_one_le₀ ht'⟩
  have hh := h hi ht
  rw [hz, mix_zero_eq_scale hi, inv_mul_cancel₀ ht0.ne'] at hh
  rw [← hh, scale_scale ht hi.1, mul_inv_cancel₀ ht0.ne', scale_one]

section Geometry

variable {Y Z W : Type*} [MetricSpace Y] [MetricSpace Z] [MetricSpace W]

theorem map_mix_of_dist [Busemann Y] [Busemann Z]
    (f : Y → Z) (c : ℝ) (h : ∀ x y, dist (f x) (f y) = c * dist x y)
    (t : ℝ) (x y : Y) :
    f (mix t x y) = mix t (f x) (f y) := by
  refine IsMix.unique ?_ (clip_mem t) (isMix_mix_clip ..)
  constructor
  · rw [h, h, (isMix_mix_clip ..).left]
    exact (mul_left_comm ..).le
  · rw [h, h, (isMix_mix_clip ..).right]
    exact (mul_left_comm ..).le

private theorem isometry_mix [Busemann Y] [Busemann Z]
    {f : Y → Z} (h : Isometry f) (t : ℝ) (x y : Y) :
    f (mix t x y) = mix t (f x) (f y) :=
  map_mix_of_dist f 1 (fun x y => by simpa using h.dist_eq x y) t x y

variable [CAT0 Y] [Zero Y] [IsCone Y] [CAT0 Z] [Zero Z] [IsCone Z]
  [CAT0 W] [Zero W] [IsCone W]

theorem map₂_scale (f : Y → Z → W) (hz : f 0 0 = 0)
    (h : ∀ t x x' y y', f (mix t x x') (mix t y y') = mix t (f x y) (f x' y'))
    (t : ℝ) (x y) :
    f (scale t x) (scale t y) = scale t (f x y) := by
  simpa using preserves_scale (fun t => f (scale t x) (scale t y)) (by simp [hz])
    (fun hs ht => by
      rw [← h, scale_zero, scale_zero, mix_zero_eq_scale hs, mix_zero_eq_scale hs,
        scale_scale hs.1 ht, scale_scale hs.1 ht]) (le_max_right t 0)

theorem map_scale_of_mix (f : Y → Z) (hz : f 0 = 0)
    (h : ∀ t x y, f (mix t x y) = mix t (f x) (f y))
    (t : ℝ) (x : Y) : f (scale t x) = scale t (f x) :=
  map₂_scale (fun x (_ : Y) => f x) hz (fun _ _ _ _ _ => h ..) t x x

end Geometry

namespace Raw

variable [X.Geo] {t : ℝ}

theorem act_mix (e : A ≅ B) (t : ℝ) (x y : X.pt A) :
    e ◃ mix t x y = mix t (e ◃ x) (e ◃ y) :=
  isometry_mix (X.isometry_act e) ..

theorem ten_mix_left (t : ℝ) (x : X.pt A) (y y' : X.pt B) :
    x ⊗ₛ mix t y y' = mix t (x ⊗ₛ y) (x ⊗ₛ y') :=
  isometry_mix (Device.isometry_ten_left x B) ..

theorem ten_mix_right (t : ℝ) (x x' : X.pt A) (y : X.pt B) :
    mix t x x' ⊗ₛ y = mix t (x ⊗ₛ y) (x' ⊗ₛ y) :=
  isometry_mix (Device.isometry_ten_right A y) ..

private theorem ten_mix_aux (ht : t ∈ Set.Icc 0 1)
    (x x' : X.pt A) (y y' : X.pt B) :
    dist (x ⊗ₛ y) (mix t x x' ⊗ₛ mix t y y') ≤
      t * dist (x ⊗ₛ y) (x' ⊗ₛ y') := by
  apply le_of_sq_le_sq _ (mul_nonneg ht.1 dist_nonneg)
  rw [ten_mix_right]
  refine (dist_mix_sq_le ht ..).trans ?_
  rw [Device.dist_ten_left, Device.dist_ten_right, dist_mix_left ht, ten_mix_left]
  have h := dist_mix_sq_le ht (x ⊗ₛ y) (x' ⊗ₛ y) (x' ⊗ₛ y')
  rw [Device.dist_ten_right, Device.dist_ten_left] at h
  linarith only [mul_le_mul_of_nonneg_left h ht.1]

theorem ten_mix (t : ℝ) (x x' : X.pt A) (y y' : X.pt B) :
    mix t x x' ⊗ₛ mix t y y' = mix t (x ⊗ₛ y) (x' ⊗ₛ y') := by
  rw [← mix_clip, ← mix_clip t y]
  refine IsMix.unique ?_ (clip_mem t) (isMix_mix_clip ..)
  refine ⟨ten_mix_aux (clip_mem t) .., ?_⟩
  rw [dist_comm, dist_comm (x ⊗ₛ y), ← mix_flip, ← mix_flip _ y' y]
  exact ten_mix_aux (in_flip (clip_mem t)) ..

theorem ten_mid (x x' : X.pt A) (y y' : X.pt B) :
    mid x x' ⊗ₛ mid y y' = mid (x ⊗ₛ y) (x' ⊗ₛ y') := ten_mix ..

theorem diagonals (x x' : X.pt A) (y y' : X.pt B) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 + dist (x ⊗ₛ y') (x' ⊗ₛ y) ^ 2 =
      2 * dist x x' ^ 2 + 2 * dist y y' ^ 2 := by
  have h := quad_strong (x ⊗ₛ y) (x ⊗ₛ y') (x' ⊗ₛ y') (x' ⊗ₛ y)
  rw [← ten_mid, ← ten_mid, mid_comm y' y, dist_self,
    Device.dist_ten_left, Device.dist_ten_right, Device.dist_ten_left, Device.dist_ten_right,
    dist_comm x' x, dist_comm y' y] at h
  have k := quad_strong (x ⊗ₛ y) (x ⊗ₛ y') (x' ⊗ₛ y) (x' ⊗ₛ y')
  rw [← ten_mid, ← ten_mid, mid_self, mid_self,
    Device.dist_ten_right, Device.dist_ten_right, Device.dist_ten_left, Device.dist_ten_left,
    Device.dist_ten_left, dist_comm (x' ⊗ₛ y')] at k
  linarith only [h, k]

theorem blk_mix (s : SumFrame A B C) (t : ℝ) (x x' : X.pt A) (y y' : X.pt B) :
    s⟬mix t x x', mix t y y'⟭ = mix t s⟬x, y⟭ s⟬x', y'⟭ := by
  refine IsMix.unique ?_ (clip_mem t) (isMix_mix_clip ..)
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (clip_mem t).1 dist_nonneg)
    rw [dist_blk_sq, mul_pow, dist_blk_sq,
      (isMix_mix_clip ..).left, (isMix_mix_clip ..).left]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (in_flip (clip_mem t)).1 dist_nonneg)
    rw [dist_blk_sq, mul_pow, dist_blk_sq,
      (isMix_mix_clip ..).right, (isMix_mix_clip ..).right]
    exact le_of_eq (by ring)

theorem blk_mid (s : SumFrame A B C) (x x' : X.pt A) (y y' : X.pt B) :
    s⟬mid x x', mid y y'⟭ = mid s⟬x, y⟭ s⟬x', y'⟭ := blk_mix ..

theorem act_mid (e : A ≅ B) (x x' : X.pt A) :
    e ◃ mid x x' = mid (e ◃ x) (e ◃ x') := act_mix ..

variable [X.Conical]

theorem ten_scale (t : ℝ) (x : X.pt A) (y : X.pt B) :
    scale t x ⊗ₛ scale t y = scale t (x ⊗ₛ y) :=
  map₂_scale X.ten (X.ten_zero_zero ..) ten_mix ..

theorem blk_scale (s : SumFrame A B C) (t : ℝ) (x : X.pt A) (y : X.pt B) :
    s⟬scale t x, scale t y⟭ = scale t s⟬x, y⟭ :=
  map₂_scale (X.blk s) (X.blk_zero s) (blk_mix s) ..

theorem act_scale (e : A ≅ B) (t : ℝ) (x : X.pt A) :
    e ◃ scale t x = scale t (e ◃ x) :=
  map_scale_of_mix (X.act e) (X.act_zero e) (act_mix e) ..

theorem ten_plus (x x' : X.pt A) (y y' : X.pt B) :
    plus x x' ⊗ₛ plus y y' = plus (x ⊗ₛ y) (x' ⊗ₛ y') := by
  rw [plus, plus, plus, ten_scale, ten_mid]

theorem blk_plus (s : SumFrame A B C) (x x' : X.pt A) (y y' : X.pt B) :
    s⟬plus x x', plus y y'⟭ = plus s⟬x, y⟭ s⟬x', y'⟭ := by
  rw [plus, plus, plus, blk_scale, blk_mid]

theorem act_plus (e : A ≅ B) (x x' : X.pt A) :
    e ◃ plus x x' = plus (e ◃ x) (e ◃ x') := by
  rw [plus, plus, act_scale, act_mid]

theorem plus_cyl (x : X.pt A) (y : X.pt B) :
    plus (x ⊗ₛ 0) (0 ⊗ₛ y) = x ⊗ₛ y := by
  rw [← ten_plus]; simp

end Raw

@[simp] theorem pair_act (e : A ≅ B) (x x' : X.pt A) :
    pair (e ◃ x) (e ◃ x') = pair x x' := by
  rw [pair, pair, ← X.act_zero e, Device.dist_act, Device.dist_act, Device.dist_act]

theorem pair_blk (s : SumFrame A B C) (x : X.pt A) (y : X.pt B) (x' y') :
    pair s⟬x, y⟭ s⟬x', y'⟭ = share A B * pair x x' + share B A * pair y y' := by
  rw [pair, pair, pair, ← X.blk_zero s, Raw.dist_blk_sq, Raw.dist_blk_sq, Raw.dist_blk_sq]
  ring

theorem dist_ten_sq (x x' : X.pt A) (y y' : X.pt B) :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + 2 * cross x x' y y' := by
  unfold cross; ring

theorem norm_ten_sq (x : X.pt A) (y : X.pt B) :
    dist 0 (x ⊗ₛ y) ^ 2 =
      dist 0 x ^ 2 + dist 0 y ^ 2 + 2 * cross 0 x 0 y := by
  simpa using dist_ten_sq 0 x 0 y

theorem pair_ten [X.Factor] (x : X.pt A) (y : X.pt B) (x' y') :
    pair (x ⊗ₛ y) (x' ⊗ₛ y') =
      pair x x' + pair y y' + vol x * vol y' + vol y * vol x' := by
  rw [pair, pair, pair, norm_ten_sq, norm_ten_sq, dist_ten_sq]
  simp only [Raw.Factor.eq, vol_zero]
  ring

theorem centered_iff [X.Factor] (x : X.pt A) :
    Centered x ↔ vol x = 0 := by simp [Centered, Raw.Factor.eq]

end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
