module

public import OAI.NumberTheory.HeckeWeil.AR.ConvexCost
public import OAI.NumberTheory.HeckeWeil.AR.Axial

/-!
# HN of cone costs

For a cone cost f (convex l.s.c. homogeneous), the HN optimizer p
is characterized by the support inequality

`-pair x p ≤ f x` with equality at `x = p`.

Indeed test `IsHN.support_rel` (the strong convexity bound) at
zero and at `cadd p x`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped unitInterval

section
variable {X : Type*} [Cone X] {f g : X → WithTop ℝ}

lemma ConeHomog.zero (hf : ConeHomog f) : f 0 = 0 := by simpa using hf le_rfl 0

lemma ConeHomog.add (hf : ConeHomog f) (hg : ConeHomog g) :
    ConeHomog (fun x => f x + g x) := by
  intro t ht x
  dsimp
  rw [hf ht, hg ht, WT.mul_add]

lemma ConeHomog.mul (hf : ConeHomog f) (c : ℝ) :
    ConeHomog (fun x => ↑c * f x) := by
  intro t ht x
  dsimp
  rw [hf ht, mul_left_comm]

lemma ConeHomog.convex_iff (hf : ConeHomog f) :
    GeoConvex f ↔ ∀ x y, f (cadd x y) ≤ f x + f y := by
  constructor
  · intro h x y
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    rw [cadd_eq, hf h2]
    refine (WT.mul_le h2 (h ..)).trans ?_
    rw [coe_halfTime, WT.mul_add, ← mul_assoc, ← WithTop.coe_mul,
      ← mul_assoc _ _ (f y), ← WithTop.coe_mul]
    norm_num
  · intro h x y t
    rw [chord_eq_cadd]
    refine (h ..).trans ?_
    rw [hf (sub_nonneg.mpr t.property.2), hf t.property.1]

namespace ConeCost

lemma zero (hf : ConeCost f) : f 0 = 0 := hf.homog.zero
lemma cadd (hf : ConeCost f) (x y : X) : f (cadd x y) ≤ f x + f y :=
  hf.homog.convex_iff.mp hf.convex x y

lemma add (hf : ConeCost f) (hg : ConeCost g) : ConeCost (fun x => f x + g x) :=
  ⟨hf.convex.add hg.convex, hf.lsc.add hg.lsc, hf.homog.add hg.homog⟩

lemma mul (hf : ConeCost f) {c : ℝ} (hc : 0 ≤ c) : ConeCost (fun x => ↑c * f x) :=
  ⟨hf.convex.mul hc, hf.lsc.wtMul hc, hf.homog.mul c⟩

lemma isHN (hf : ConeCost f) : IsHN f (hn f) :=
  hf.convex.hn hf.lsc

end ConeCost

lemma neg_pair_cost (p : X) : ConeCost (fun x => ↑(-pair x p : ℝ)) where
  convex := geoConvex_coe.mpr (fun x y t => by linarith [pair_chord x y p t])
  lsc := (WithTop.continuous_coe.comp
    (continuous_id.pair continuous_const).neg).lowerSemicontinuous
  homog := fun _ ht x => by beta_reduce; rw [pair_dil_left ht, ← mul_neg, WithTop.coe_mul]

lemma IsHN.of_support {p : X}
    (hv : f p ≤ ↑(-(size p ^ 2) : ℝ)) (hs : ∀ x, ↑(-pair x p : ℝ) ≤ f x) :
    IsHN f p := by
  intro x
  rw [objective, objective]
  apply (add_le_add hv le_rfl).trans
  apply le_trans _ (add_le_add (hs x) le_rfl)
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  linarith [dist_sq_eq x p, sq_nonneg (dist x p)]

lemma IsHN.value_le {p : X} (hp : IsHN f p) (hf : ConeCost f) :
    f p ≤ ↑(-(size p ^ 2) : ℝ) := by
  have h := hp.support_rel hf.convex 0
  rwa [hf.zero, pair_zero_right, sub_zero, WT.slide_le, zero_add] at h

lemma IsHN.support {p : X} (hp : IsHN f p) (hf : ConeCost f) (x : X) :
    ↑(-pair x p : ℝ) ≤ f x := by
  have h := (hp.support_rel hf.convex (cadd p x)).trans (hf.cadd ..)
  rw [WithTop.add_le_add_iff_left ((hp.value_le hf).trans_lt (WithTop.coe_lt_top _)).ne,
    pair_comm, pair_cadd_left] at h
  rwa [pair_comm p x, sub_add_eq_sub_sub, sub_self, zero_sub] at h

lemma IsHN.value {p : X} (hp : IsHN f p) (hf : ConeCost f) :
    f p = ↑(-(size p ^ 2) : ℝ) :=
  (hp.value_le hf).antisymm (by simpa only [pair_self] using hp.support hf p)

namespace ConeCost
variable (hf : ConeCost f)
include hf

lemma support (x : X) : ↑(-pair x (hn f) : ℝ) ≤ f x :=
  hf.isHN.support hf x

lemma value : f (hn f) = ↑(-(size (hn f) ^ 2) : ℝ) :=
  hf.isHN.value hf

lemma objective_hn : objective f (hn f) = ↑(-(size (hn f) ^ 2) / 2 : ℝ) := by
  rw [objective, hf.value, ← WithTop.coe_add]
  congr 1
  ring

lemma unique {p : X} (hp : IsHN f p) : hn f = p :=
  hf.convex.strong_objective.unique hf.isHN (hp _)
    (by rw [hf.objective_hn]; exact WithTop.coe_ne_top)

lemma hn_eq {p : X}
    (hv : f p ≤ ↑(-(size p ^ 2) : ℝ)) (hs : ∀ x, ↑(-pair x p : ℝ) ≤ f x) :
    hn f = p :=
  hf.unique (.of_support hv hs)

lemma hn_mul {c : ℝ} (hc : 0 ≤ c) :
    hn (fun x => ↑c * f x) = dil c (hn f) := by
  apply (hf.mul hc).hn_eq
  · rw [hf.homog hc, hf.value, size_dil hc, ← WithTop.coe_mul, ← WithTop.coe_mul,
      WithTop.coe_le_coe]
    linarith
  · intro x
    rw [pair_dil_right hc, ← mul_neg, WithTop.coe_mul]
    exact WT.mul_le hc (hf.support x)

end ConeCost
end

section
variable {X : Type*} [AxialCone X] {f : X → WithTop ℝ} (hf : ConeCost f)
include hf

lemma ConeCost.shift_eq {a : ℝ} (h : ∀ t, f (anchor t) = ↑(t * a : ℝ))
    (x : X) (t : ℝ) : f (shift x t) = f x + ↑(t * a : ℝ) := by
  apply le_antisymm
  · simpa [h] using hf.cadd x (anchor t)
  · rw [WT.slide_le, ← neg_mul]
    simpa [h] using hf.cadd (shift x t) (anchor (-t))

lemma ConeCost.len_hn {a : ℝ} (h : ∀ t, f (anchor t) = ↑(t * a : ℝ)) :
    len (hn f) = -a := by
  have w (t : ℝ) : -(t * len (hn f)) ≤ t * a := by
    have w := hf.support (anchor t)
    rwa [h t, pair_comm, pair_anchor, WithTop.coe_le_coe] at w
  linarith [w 1, w (-1)]

end

end OAI.NumberTheory.HeckeWeil.AR
