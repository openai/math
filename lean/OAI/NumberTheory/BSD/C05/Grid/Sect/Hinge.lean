module

public import OAI.NumberTheory.BSD.C05.Grid.Sect.Convex
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import Mathlib.Algebra.Order.Star.Real
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Ranks bounded by hinges

A hinge is the max of zero and a nondecreasing affine function. For
0 ≤ rank ≤ m * hinge and rank convex, show deficit and ratio are monotone.
Apply along PSD rank-one rays of a width pair.
-/

public section

namespace OAI.NumberTheory.BSD.C05

open Set

theorem Mid.of_convex {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) : Mid f := by
  intro x y z e
  have H := h.2 (mem_univ x) (mem_univ z)
    (show (0:ℝ) ≤ 1/2 by cash) (show (0:ℝ) ≤ 1/2 by cash) (by cash)
  simp only [smul_eq_mul] at H
  rw [show (1/2:ℝ) * x + (1/2:ℝ) * z = y by cash] at H
  cash

@[expose] def Hinge (g : ℝ → ℝ) : Prop :=
  ∃ a c, 0 ≤ c ∧ ∀ t, g t = max (a + t * c) 0

namespace Hinge

variable {g f : ℝ → ℝ} {m : ℝ}

theorem const (h : 0 ≤ m) : Hinge (fun _ => m) :=
  ⟨m, 0, le_rfl, fun _ => by rw [mul_zero, add_zero, max_eq_left h]⟩

theorem mul_left (hg : Hinge g) (hm : 0 ≤ m) : Hinge (fun t => m * g t) := by
  obtain ⟨a, c, hc, he⟩ := hg
  refine ⟨m*a, m*c, mul_nonneg hm hc, fun t => ?_⟩
  beta_reduce
  rw [he, mul_max_of_nonneg _ _ hm, mul_zero, mul_add, mul_left_comm m t]

theorem mul_right (hg : Hinge g) (hm : 0 ≤ m) : Hinge (fun t => g t * m) := by
  simpa only [mul_comm m] using hg.mul_left hm

theorem nonneg (hg : Hinge g) (x) : 0 ≤ g x := by
  obtain ⟨_, _, _, he⟩ := hg
  rw [he]; exact le_max_right ..

theorem monotone (hg : Hinge g) : Monotone g := by
  obtain ⟨a, c, hc, he⟩ := hg
  intro x y h
  rw [he, he]
  gcongr

theorem convex (hg : Hinge g) : ConvexOn ℝ univ g := by
  obtain ⟨a, c, _, he⟩ := hg
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv e
  simp only [he, smul_eq_mul]
  rw [show a + (u*x + v*y)*c = u*(a+x*c)+v*(a+y*c) by cash]
  cash

variable (hg : Hinge g) (hf : ConvexOn ℝ univ f)
    (hf0 : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ m * g x)
include hg hf hf0 hle

theorem deficit : Monotone (fun x => m * g x - f x) := by
  intro x y h
  beta_reduce
  rcases (hg.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
    exact (sub_nonpos.mpr (hf0 x)).trans (sub_nonneg.mpr (hle y))
  obtain ⟨a, c, hc, e⟩ := hg
  have aff {z} (hz : x ≤ z) : g z = a + z * c := by
    rw [e] at hx ⊢
    cash
  have hmid : Mid (fun t => f (-t) - m * (a + (-t)*c)) := by
    intro i j k e
    have := Mid.of_convex hf (-i) (-j) (-k) (by cash)
    beta_reduce
    obtain rfl : i = j+j-k := by cash
    cash
  rw [aff le_rfl, aff h, ← neg_le_neg_iff, neg_sub, neg_sub]
  have hb : BddAbove ((fun t => f (-t) - m * (a + (-t)*c)) '' Iic (-x)) := by
    use 0
    rintro _ ⟨t, ht, rfl⟩
    beta_reduce
    rw [← aff (le_neg.mpr ht)]
    exact sub_nonpos.mpr (hle _)
  simpa using hmid.le_at (neg_le_neg h) hb

theorem ratio : Monotone (fun x => f x / g x) := by
  intro x y h
  beta_reduce
  rcases (hg.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, div_zero]
    exact div_nonneg (hf0 _) (hg.nonneg _)
  have hy := hx.trans_le (hg.monotone h)
  obtain ⟨a, c, hc, e⟩ := hg
  rcases hc.eq_or_lt with he | hc
  · subst c
    simp only [mul_zero, add_zero] at e
    rw [e, e, (Mid.of_convex hf).constant _ x y]
    use m * max a 0
    rintro _ ⟨z, rfl⟩
    rw [← e z]
    exact hle z
  let z := -a/c
  have hz : a + z*c = 0 := by rw [div_mul_cancel₀ _ hc.ne', add_neg_cancel]
  have hz0 := hle z
  rw [e, hz, max_self, mul_zero] at hz0
  let t := g x / g y
  have tx : g x = a + x*c := by rw [e] at hx ⊢; cash
  have ty : g y = a + y*c := by rw [e] at hy ⊢; cash
  have ht : t * g y = g x := div_mul_cancel₀ _ hy.ne'
  have h0 : 0 ≤ t := div_nonneg hx.le hy.le
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hy).mpr (by rw [tx, ty]; cash))
  have ex : t*y + (1-t)*z = x := by
    rw [ty, tx] at ht
    cash
  have := hf.2 (mem_univ y) (mem_univ z) h0 h1 (by cash)
  rw [smul_eq_mul, smul_eq_mul, ex, smul_eq_mul, hz0.antisymm (hf0 z), smul_zero, add_zero] at this
  exact (div_le_div_iff₀ hx hy).mpr (by cash)

end Hinge

theorem hinge_delta {ι : Type*} [Finite ι] (A : Herm ι ℝ) (v : ι → ℝ) :
    Hinge (fun t : ℝ => (A + t • Herm.outer v).delta) := by
  by_cases h : v = 0
  · simp only [h, Herm.outer_zero, smul_zero, add_zero]
    exact Hinge.const A.delta_nonneg
  obtain ⟨a,c,hc,e⟩ := Herm.exists_delta_add_outer A h
  simp only [e]
  exact Hinge.mul_left ⟨a, 1, zero_le_one, fun t => by rw [mul_one]⟩ hc

variable {ι : Bool → Type}

/-- Hinge along all rank one increments. -/
@[expose] def DHinge (G : DWidth ι → ℝ) : Prop :=
  ∀ (U : DWidth ι) (b : Bool) (v : ι b → ℝ),
    Hinge (fun t : ℝ => G (U + t • DWidth.single (ι := ι) b (Herm.outer v)))

variable [∀ i, Finite (ι i)]

theorem DWidth.hinge_delta : DHinge (delta : DWidth ι → ℝ) := by
  intro U b v
  cases b
  · simpa [delta] using
      (C05.hinge_delta (U false) v).mul_right (U true).delta_nonneg
  · simpa [delta] using
      (C05.hinge_delta (U true) v).mul_left (U false).delta_nonneg

theorem DWidth.monotone_of_outer {α : Type*} [Preorder α] {F : DWidth ι → α}
    (h : ∀ (U : DWidth ι) (b) (v),
      Monotone (fun t : ℝ => F (U + t • single (ι := ι) b (Herm.outer v)))) : Monotone F := by
  classical
  have hs (U) (b : Bool) (A : Herm (ι b) ℝ) (hA : 0 ≤ A) : F U ≤ F (U + single b A) := by
    let := Fintype.ofFinite (ι b)
    obtain ⟨d, v, hd, rfl⟩ := Herm.exists_eq_sum_outer hA
    generalize (Finset.univ : Finset (ι b)) = s
    induction s using Finset.induction_on with
    | empty => simp [single_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm (d i • _), single_add, single_smul, ← add_assoc]
      refine ih.trans ?_
      simpa using h (U + single b (∑ j ∈ s, d j • Herm.outer (v j))) b (v i) (hd i)
  intro U V hUV
  let W := V - U
  have hW : 0 ≤ W := sub_nonneg.mpr hUV
  have e : U + single false (W false) + single true (W true) = V := by
    apply dpair_ext <;> simp [W]
  exact ((hs U false _ (hW false)).trans (hs _ true _ (hW true))).trans_eq (congrArg F e)

namespace DHinge

variable {F G : DWidth ι → ℝ} {m : ℝ}

theorem monotone (hg : DHinge G) : Monotone G :=
  DWidth.monotone_of_outer (fun _ _ _ => (hg ..).monotone)

variable (hg : DHinge G)
    (hf : ∀ (U : DWidth ι) (b) (v),
      ConvexOn ℝ univ (fun t : ℝ => F (U + t • DWidth.single (ι := ι) b (Herm.outer v))))
    (hf0 : ∀ x, 0 ≤ F x) (hle : ∀ x, F x ≤ m * G x)
include hg hf hf0 hle

theorem deficit : Monotone (fun x => m * G x - F x) :=
  DWidth.monotone_of_outer fun U b v =>
    (hg U b v).deficit (hf U b v) (fun _ => hf0 _) (fun _ => hle _)

theorem ratio : Monotone (fun x => F x / G x) :=
  DWidth.monotone_of_outer fun U b v =>
    (hg U b v).ratio (hf U b v) (fun _ => hf0 _) (fun _ => hle _)

end DHinge
end OAI.NumberTheory.BSD.C05
