module

public import OAI.NumberTheory.HeckeWeil.AR.Polar
public import OAI.NumberTheory.HeckeWeil.AR.Cost
public import OAI.NumberTheory.HeckeWeil.AR.WithTop

/-!
# Convex minimization on CAT(0) spaces

For a convex l.s.c. cost (values in `WithTop ℝ`): minimizing after adding half
squared distance to origin, with quadratic gap inequality, by strong convexity
(`GeoConvex.hn`, `IsHN.quad`). See `ConeCost` for the next step.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cat X] {f g : X → WithTop ℝ}

lemma GeoConvex.bound (hf : GeoConvex f) {x y : X} {a b : ℝ}
    (hx : f x ≤ a) (hy : f y ≤ b) (t : I) :
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ) := by
  rw [WithTop.coe_add, WithTop.coe_mul, WithTop.coe_mul]
  exact (hf x y t).trans (add_le_add (WT.mul_le (sub_nonneg.mpr t.property.2) hx)
    (WT.mul_le t.property.1 hy))

/-- Convexity by testing the real epigraph. -/
lemma GeoConvex.of_bound
    (h : ∀ {x y : X} {a b : ℝ}, f x ≤ a → f y ≤ b → ∀ t : I,
      f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ)) :
    GeoConvex f := by
  intro x y t
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t 1 with rfl | hs
  · simp
  cases hx : f x with
  | top =>
    rw [WithTop.mul_top (show (↑(1 - (t : ℝ) : ℝ) : WithTop ℝ) ≠ 0 by
      intro e
      exact hs (Subtype.ext (sub_eq_zero.mp (WithTop.coe_inj.mp e)).symm)), WithTop.top_add]
    exact le_top
  | coe a =>
    cases hy : f y with
    | top =>
      rw [WithTop.mul_top (by simpa using ht), WithTop.add_top]
      exact le_top
    | coe b =>
      rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add]
      exact h hx.le hy.le t

lemma geoConvex_coe {f : X → ℝ} : GeoConvex (fun x => ↑(f x)) ↔
    ∀ x y (t : I), f (chord x y t) ≤ (1 - (t : ℝ)) * f x + t * f y := by
  simp only [GeoConvex, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe]

lemma GeoConvex.level (hf : GeoConvex f) (a : WithTop ℝ) :
    Geoconvex {x | f x ≤ a} := by
  intro x hx y hy t
  change f _ ≤ a
  cases a with
  | top => exact le_top
  | coe a =>
    exact (hf.bound hx hy t).trans (WithTop.coe_le_coe.mpr (by linarith))

lemma GeoConvex.add (hf : GeoConvex f) (hg : GeoConvex g) :
    GeoConvex (fun x => f x + g x) := by
  intro x y t
  rw [WT.mul_add, WT.mul_add, add_add_add_comm]
  exact add_le_add (hf ..) (hg ..)

lemma GeoConvex.mul (hf : GeoConvex f) {c : ℝ} (hc : 0 ≤ c) :
    GeoConvex (fun x => ↑c * f x) := by
  intro x y t
  apply (WT.mul_le hc (hf x y t)).trans
  rw [WT.mul_add, mul_left_comm, mul_left_comm _ _ (f y)]

/-- 1-strong convexity. -/
def StrongCost (f : X → WithTop ℝ) : Prop :=
  ∀ ⦃x y : X⦄ ⦃a b : ℝ⦄, f x ≤ a → f y ≤ b → ∀ t : I,
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b - (1 - (t : ℝ)) * t * dist x y ^ 2 / 2 : ℝ)

lemma GeoConvex.strong_add_dist (hf : GeoConvex f) (z : X) :
    StrongCost (fun x => f x + ↑(dist x z ^ 2 / 2 : ℝ)) := by
  intro x y a b hx hy t
  rw [WT.slide_le, ← WithTop.coe_add] at hx hy ⊢
  apply (hf.bound hx hy t).trans
  rw [WithTop.coe_le_coe, dist_comm x z, dist_comm y z, dist_comm _ z]
  linarith [cn x y t z]

lemma GeoConvex.strong_objective (hf : GeoConvex f) : StrongCost (objective f) :=
  hf.strong_add_dist 0

lemma lsc_objective (hf : LowerSemicontinuous f) : LowerSemicontinuous (objective f) :=
  hf.add (WithTop.continuous_coe.comp (continuous_size.pow 2 |>.div_const 2)).lowerSemicontinuous

namespace StrongCost

/-- Quadratic lower bound: apply strong convexity and let `t → 0+`. -/
lemma quad (hf : StrongCost f) {x : X} (hx : ∀ y, f x ≤ f y) (y : X) :
    f x + ↑(dist x y ^ 2 / 2 : ℝ) ≤ f y := by
  cases hb : f y with
  | top => exact le_top
  | coe b =>
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (((hx y).trans_eq hb).trans_lt
      (WithTop.coe_lt_top _)).ne
    rw [← ha, ← WithTop.coe_add, WithTop.coe_le_coe]
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have g : Tendsto (fun t : ℝ => a + (1 - t) * (dist x y ^ 2 / 2))
        (𝓝[>] 0) (𝓝 (a + dist x y ^ 2 / 2)) := by
      simpa using (((h.const_sub 1).mul_const (dist x y ^ 2 / 2)).const_add a)
    apply le_of_tendsto g
    filter_upwards [self_mem_nhdsWithin, h.eventually_lt_const zero_lt_one] with t ht ht'
    change 0 < t at ht
    have w := WithTop.coe_le_coe.mp ((ha.le.trans (hx _)).trans
      (hf ha.ge hb.le ⟨t, ht.le, ht'.le⟩))
    dsimp at w
    rw [← mul_le_mul_iff_right₀ ht]
    linarith

lemma unique (hf : StrongCost f) {x y : X} (hx : ∀ z, f x ≤ f z)
    (hy : f y ≤ f x) (hx' : f x ≠ ⊤) : x = y := by
  have h : (↑(dist x y ^ 2 / 2 : ℝ) : WithTop ℝ) ≤ 0 :=
    (WithTop.add_le_add_iff_left hx').mp (by rw [add_zero]; exact (hf.quad hx y).trans hy)
  have g := WithTop.coe_le_coe.mp (show _ ≤ (↑(0 : ℝ) : WithTop ℝ) from h)
  exact dist_le_zero.mp (by nlinarith)

/-- A local lower bound around a point of finite cost gives a global lower bound,
by strong convexity (test on chord from `x` to `y` with `t` on inverse distance scale). -/
lemma bounded (hf : StrongCost f) (hl : LowerSemicontinuous f) {x : X} {a : ℝ}
    (ha : f x = a) :
    ∃ c : ℝ, ∀ y, (c : WithTop ℝ) ≤ f y := by
  have h₀ : (↑(a - 1 : ℝ) : WithTop ℝ) < f x := ha.ge.trans_lt' (WithTop.coe_lt_coe.mpr
    (by linarith))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hl x _ h₀)
  let k := r⁻¹
  have hk : 0 < k := inv_pos.mpr hr
  refine ⟨a - 2 - k ^ 2, fun y => ?_⟩
  cases hb : f y with
  | top => exact le_top
  | coe b =>
    let t := (2 + k * dist x y)⁻¹
    have hd := mul_nonneg hk.le (dist_nonneg (x := x) (y := y))
    have hp : 0 < 2 + k * dist x y := by linarith
    have ht : 0 < t := inv_pos.mpr hp
    have he : t * (2 + k * dist x y) = 1 := inv_mul_cancel₀ hp.ne'
    have ht' : t ≤ 1 / 2 := by nlinarith
    let u : I := ⟨t, ht.le, by linarith⟩
    have hm : dist (chord x y u) x < r := by
      rw [dist_chord_left, ← mul_lt_mul_iff_right₀ hk,
        show k * r = 1 from inv_mul_cancel₀ hr.ne']
      change k * (t * _) < _
      linarith
    have w := WithTop.coe_le_coe.mp ((h hm).le.trans (hf ha.le hb.le u))
    change a - 1 ≤ (1 - t) * a + t * b - (1 - t) * t * dist x y ^ 2 / 2 at w
    rw [WithTop.coe_le_coe, ← mul_le_mul_iff_right₀ ht]
    linarith [mul_le_mul_of_nonneg_right ht' (mul_nonneg ht.le (sq_nonneg (dist x y))),
      mul_nonneg ht.le (sq_nonneg (k - dist x y / 2))]

/-- Minimum attained (including for improper cost). -/
lemma exists_min (hf : StrongCost f) (hl : LowerSemicontinuous f) :
    ∃ x, ∀ y, f x ≤ f y := by
  let S := {a : ℝ | ∃ x, f x ≤ a}
  by_cases h : ∃ x, f x ≠ ⊤
  · obtain ⟨x, hx⟩ := h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
    obtain ⟨c, hc⟩ := hf.bounded hl ha.symm
    have hb : BddBelow S := ⟨c, by
      rintro _ ⟨y, hy⟩
      exact WithTop.coe_le_coe.mp ((hc y).trans hy)⟩
    obtain ⟨u, _, hu, hu'⟩ := exists_seq_tendsto_sInf (S := S) ⟨a, x, ha.ge⟩ hb
    change ∀ n, ∃ x, f x ≤ ↑(u n) at hu'
    choose z hz using hu'
    have hc : CauchySeq z := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hu.eventually_lt_const (lt_add_of_pos_right (sInf S)
          (show 0 < ε ^ 2 / 8 by positivity)))
      refine ⟨N, fun i hi j hj => ?_⟩
      have w := csInf_le hb (show _ ∈ S from ⟨_, hf (hz i) (hz j) halfTime⟩)
      rw [coe_halfTime] at w
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [hN i hi, hN j hj])
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
    have he : f p ≤ ↑(sInf S) := hl.isClosed_epigraph.mem_of_tendsto
      (hp.prodMk_nhds hu.wt) (.of_forall hz)
    exact ⟨p, fun y => WT.upper fun b hy =>
      he.trans (WithTop.coe_le_coe.mpr (csInf_le hb ⟨y, hy.le⟩))⟩
  · push Not at h
    exact ⟨0, fun y => by rw [h y]; exact le_top⟩

end StrongCost

lemma GeoConvex.hn (hf : GeoConvex f) (hl : LowerSemicontinuous f) :
    IsHN f (hn f) := by
  have h : ∃ x, IsHN f x := hf.strong_objective.exists_min (lsc_objective hl)
  rw [AR.hn, dite_eq_left h]
  exact h.choose_spec

lemma IsHN.quad {p : X} (hp : IsHN f p) (hf : GeoConvex f) (x : X) :
    objective f p + ↑(dist p x ^ 2 / 2 : ℝ) ≤ objective f x :=
  hf.strong_objective.quad hp x

lemma IsHN.support_rel {p : X} (hp : IsHN f p) (hf : GeoConvex f) (x : X) :
    f p + ↑(size p ^ 2 - pair p x : ℝ) ≤ f x := by
  have h := hp.quad hf x
  rw [objective, objective, WT.le_slide, add_assoc, add_assoc, ← WithTop.coe_add,
    ← WithTop.coe_add, dist_sq_eq] at h
  convert h using 1
  congr 2
  ring

end OAI.NumberTheory.HeckeWeil.AR
