module

public import OAI.NumberTheory.HeckeWeil.AR.Solar
public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Elementary solar geometry

`IsSolar.dir` gives the Tits direction for the image ray.
For `AxialSolar`, rates and lengths are preserved.
For `OrderedSolar`, calls can only decrease, and sorting with anchors (thus
also clipping) is preserved.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped unitInterval

section
variable {X Y : Type*} [Cone X] [Cat Y] {R : X → Y} (hR : IsSolar R)
include hR

lemma IsSolar.zero : R 0 = 0 := size_eq_zero.mp (by rw [hR.size, size_zero])

lemma IsSolar.lipschitz : LipschitzWith 1 R :=
  .of_dist_le_mul fun x y => by simpa using hR.dist_le x y

lemma IsSolar.continuous : Continuous R := hR.lipschitz.continuous

lemma IsSolar.le_pair (x y : X) : pair x y ≤ pair (R x) (R y) := by
  rw [pair, pair, hR.size, hR.size]
  gcongr
  exact hR.dist_le x y

lemma IsSolar.pair_eq_iff (x y : X) :
    pair (R x) (R y) = pair x y ↔ dist (R x) (R y) = dist x y := by
  rw [pair, pair, hR.size, hR.size, div_left_inj' (by norm_num : (2 : ℝ) ≠ 0),
    sub_right_inj, sq_eq_sq₀ dist_nonneg dist_nonneg]

lemma IsSolar.chord_of_dist {x y : X}
    (h : dist (R x) (R y) = dist x y) (t : I) :
    R (chord x y t) = chord (R x) (R y) t := by
  apply eq_chord
  · rw [h, ← dist_chord_left]; exact hR.dist_le ..
  · rw [h, ← dist_chord_right]; exact hR.dist_le ..

lemma IsSolar.dil_unit (x : X) (t : I) :
    R (dil t x) = chord 0 (R x) t := by
  rw [← chord_zero_left, hR.chord_of_dist, hR.zero]
  rw [hR.zero, dist_origin_left, dist_origin_left, hR.size]

lemma IsSolar.dist_self {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    dist (R (dil s x)) (R (dil t x)) = |s - t| * AR.size x := by
  apply le_antisymm ((hR.dist_le ..).trans (dist_dil_self hs ht x).le)
  have h := abs_size_sub (R (dil s x)) (R (dil t x))
  rwa [hR.size, hR.size, size_dil hs, size_dil ht, ← sub_mul, abs_mul,
    abs_of_nonneg (size_nonneg x)] at h

lemma IsSolar.ray (x : X) : IsRay (fun t => R (dil t x)) := by
  intro s t hs ht
  dsimp
  rw [hR.dist_self hs ht, dil_zero_left, dil_one, hR.zero, dist_origin_left, hR.size]

/-- Direction of the image ray, evaluated at 1 giving `R x`. -/
def IsSolar.dir (hR : IsSolar R) (x : X) : Tits Y where
  path t := R (dil t x)
  isRay := hR.ray x
  nonpos _ ht := by rw [dil_nonpos ht, hR.zero]

lemma IsSolar.dir_apply (x : X) (t : ℝ) : hR.dir x t = R (dil t x) := rfl

@[simp] lemma IsSolar.dir_one (x : X) : hR.dir x 1 = R x := by rw [hR.dir_apply, dil_one]

lemma IsSolar.rayPair_dir (x : X) : rayPair (hR.dir x) = charge R x := rfl

end

lemma isSolar_id {X : Type*} [Cone X] : IsSolar (id : X → X) :=
  ⟨fun _ => rfl, fun _ _ => le_rfl⟩

section
variable {X : Type*} [Cone X]

/-- Radial direction. -/
def rad (x : X) : Tits X := isSolar_id.dir x

lemma rad_apply (x : X) (t : ℝ) : rad x t = dil t x := rfl
@[simp] lemma rad_one (x : X) : rad x 1 = x := dil_one _

end

section
variable {X Y : Type*} [AxialCone X] [Axial Y] {R : X → Y} (hR : AxialSolar R)
include hR

lemma AxialSolar.anchor (t : ℝ) : R (anchor t) = anchor t := by
  rw [AR.anchor, hR.shift, hR.zero]; rfl

lemma AxialSolar.rate : rate Y = rate X := by
  have h := hR.size (AR.anchor 1)
  rw [hR.anchor] at h
  have g := congrArg (fun a : ℝ => a ^ (2 : ℕ)) h
  rwa [size_sq_anchor, size_sq_anchor, one_pow, mul_one, mul_one] at g

lemma AxialSolar.len (x : X) : len (R x) = len x := by
  have h := congrArg (fun a => a ^ 2) (hR.size (AR.shift x 1))
  simp only [hR.shift, size_sq_shift, hR.size, hR.rate] at h
  linarith

lemma AxialSolar.dist_anchor (x : X) (r : ℝ) :
    dist (R x) (R (AR.anchor r)) = dist x (AR.anchor r) := by
  rw [← hR.pair_eq_iff, hR.anchor, pair_anchor, pair_anchor, hR.len]

end

section
variable {X Y : Type*} [BTCone X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)
include hR

lemma OrderedSolar.gap_le (x y : X) : gap (R x) (R y) ≤ gap x y := by
  rw [gap, gap, hR.len]
  exact sub_le_sub le_rfl ((hR.len (x ⊓ y)).ge.trans
    (len_mono (le_inf (hR.mono inf_le_left) (hR.mono inf_le_right))))

lemma OrderedSolar.call_le (x y : X) (t : ℝ) : call (R x) (R y) t ≤ call x y t := by
  rw [call, ← hR.shift]
  exact hR.gap_le ..

lemma OrderedSolar.inCap {x : X} {a b : ℝ} (hx : InCap a b x) : InCap a b (R x) :=
  ⟨(hR.anchor _).ge.trans (hR.mono hx.1), (hR.mono hx.2).trans (hR.anchor _).le⟩

lemma OrderedSolar.capped {x : X} : Capped x → Capped (R x) :=
  fun ⟨a, b, h⟩ => ⟨a, b, hR.inCap h⟩

lemma OrderedSolar.tight (x : X) : Tight (R x) :=
  map_mem_closure hR.continuous (bt_tight x) fun _ => hR.capped

end

lemma sort_slack {Y : Type*} [WBT Y] {a b x y : Y}
    (ha : a ≤ x ⊓ y) (hb : x ⊔ y ≤ b) :
    dist a (x ⊓ y) ^ 2 + dist b (x ⊔ y) ^ 2 ≤ dist a b ^ 2 - dist x y ^ 2 := by
  have h₁ := dist_sq_chain ha inf_le_sup
  have h₂ := dist_sq_chain (ha.trans inf_le_sup) hb
  rw [dist_inf_sup] at h₁
  rw [dist_comm b]
  linarith

/-- Compatibility with sorting up to an error controlled by the contraction slack. -/
lemma map_sort_slack {X Y : Type*} [WBT X] [WBT Y] {f : X → Y} (hm : Monotone f)
    (hd : ∀ x y, dist (f x) (f y) ≤ dist x y) (x y : X) :
    dist (f (x ⊓ y)) (f x ⊓ f y) ^ 2 + dist (f (x ⊔ y)) (f x ⊔ f y) ^ 2 ≤
    dist x y ^ 2 - dist (f x) (f y) ^ 2 :=
  (sort_slack (le_inf (hm inf_le_left) (hm inf_le_right))
    (sup_le (hm le_sup_left) (hm le_sup_right))).trans
    (sub_le_sub (pow_le_pow_left₀ dist_nonneg ((hd ..).trans (dist_inf_sup ..).le) _) le_rfl)

section
variable {X Y : Type*} [WBT X] [WBT Y]

lemma sort_map_of_dist {f : X → Y} (hm : Monotone f)
    (hd : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {x y} (h : dist (f x) (f y) = dist x y) :
    f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y := by
  have hh := map_sort_slack hm hd x y
  rw [h, sub_self] at hh
  have he := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (hh.antisymm (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  simpa using he

variable {C : Type*} [WBTCone C] {f : C → X}

lemma AxialSolar.map_clip (hf : AxialSolar f) (hm : Monotone f)
    (x : C) (a b : ℝ) : f (clip x a b) = clip (f x) a b := by
  rw [clip, clip, (sort_map_of_dist hm hf.dist_le (hf.dist_anchor ..)).2,
    (sort_map_of_dist hm hf.dist_le (hf.dist_anchor ..)).1, hf.anchor, hf.anchor]

end

namespace OrderedSolar
variable {X Y : Type*} [BTCone X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)
include hR

lemma sort_of_dist {x y : X} (h : dist (R x) (R y) = dist x y) :
    R (x ⊓ y) = R x ⊓ R y ∧ R (x ⊔ y) = R x ⊔ R y :=
  sort_map_of_dist hR.mono hR.dist_le h

lemma inf_anchor (x : X) (t : ℝ) : R (x ⊓ anchor t) = R x ⊓ anchor t := by
  rw [(hR.sort_of_dist (hR.dist_anchor ..)).1, hR.anchor]

lemma sup_anchor (x : X) (t : ℝ) : R (x ⊔ anchor t) = R x ⊔ anchor t := by
  rw [(hR.sort_of_dist (hR.dist_anchor ..)).2, hR.anchor]

lemma clip (x : X) (a b : ℝ) : R (clip x a b) = clip (R x) a b :=
  hR.map_clip hR.mono x a b

end OrderedSolar

end OAI.NumberTheory.HeckeWeil.AR
