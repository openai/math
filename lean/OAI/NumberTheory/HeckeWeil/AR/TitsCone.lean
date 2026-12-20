module

public import OAI.NumberTheory.HeckeWeil.AR.Rayed

/-!
# Tits cone

Pointwise interpolation on rayed paths stays rayed: reduce to exact
rays, then CN gives the contraction defect estimate of `Rayed.of_pair`.
Thus the Tits cone inherits CAT(0).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

variable {X : Type*} [Cat X]

private lemma chord_nonexp (u : I) (x x' y y' : X) :
    dist (chord x y u) (chord x' y' u) ≤ dist x x' + dist y y' :=
  (dist_chord_le ..).trans (add_le_add
    (mul_le_of_le_one_left dist_nonneg (sub_le_self _ u.2.1))
    (mul_le_of_le_one_left dist_nonneg u.2.2))

lemma Rayed.chord {x y : ℝ → X} (hx : Rayed x) (hy : Rayed y) (u : I) :
    Rayed (fun t => chord (x t) (y t) u) := by
  refine hx.map₂ (f := fun x y => AR.chord x y u) (chord_nonexp u) (fun a b => ?_) hy
  refine Rayed.of_pair a b ((1 - (u : ℝ)) * u) (fun s t hs hst => ?_)
  let v := fraction s t
  let z := AR.chord 0 (AR.chord (a t) (b t) u) v
  rw [dist_comm]
  apply (cn (a s) (b s) u z).trans
  have ha : dist z (a s) ≤ v * (u * dist (a t) (b t)) := by
    rw [← a.chord_fraction hs.le hst, ← dist_chord_left]
    exact dist_chord_tip ..
  have hb : dist z (b s) ≤ v * ((1 - (u : ℝ)) * dist (a t) (b t)) := by
    rw [← b.chord_fraction hs.le hst, ← dist_chord_right]
    exact dist_chord_tip ..
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ha 2)
    (sub_nonneg.mpr u.2.2)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hb 2) u.2.1
  dsimp only [v] at h1 h2
  linear_combination h1 + h2

namespace Tits

instance : Cat (Tits X) where
  comparison := by
    constructor
    intro a b u
    obtain ⟨c, hc⟩ := a.heads.rayed.chord b.heads.rayed u
    refine ⟨c, fun z => ?_⟩
    apply le_of_tendsto_of_tendsto ((z.heads.dist hc).pow 2)
      ((((z.tends a).pow 2).const_mul _ |>.add (((z.tends b).pow 2).const_mul _)).sub
        (((a.tends b).pow 2).const_mul _))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (cn ..) (sq_nonneg t)
  complete := inferInstance

end Tits

lemma Heads.chord {x y : ℝ → X} {a b} (hx : Heads x a) (hy : Heads y b) (u : I) :
    Heads (fun t => chord (x t) (y t) u) (chord a b u) := by
  obtain ⟨c, hc⟩ := hx.rayed.chord hy.rayed u
  suffices c = AR.chord a b u by rwa [← this]
  apply eq_chord
  · exact le_of_tendsto_of_tendsto' (hc.dist hx) ((hx.dist hy).const_mul _) (fun t => by
      rw [dist_chord_left, mul_div_assoc])
  · exact le_of_tendsto_of_tendsto' (hc.dist hy) ((hx.dist hy).const_mul _) (fun t => by
      rw [dist_chord_right, mul_div_assoc])

namespace Tits

instance : Dil (Tits X) where
  dil r a :=
    { path := fun t => a (max r 0 * t)
      nonpos := fun _ ht => a.nonpos
        (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) ht)
      isRay := by
        have hr := le_max_right r 0
        refine isRay_of_dist (v := max r 0 * size (a 1)) fun s t hs ht => ?_
        rw [a.dist_apply (mul_nonneg hr hs) (mul_nonneg hr ht),
          ← mul_sub, abs_mul, abs_of_nonneg hr]
        ring }

lemma dil_apply {r : ℝ} (hr : 0 ≤ r) (a : Tits X) (t : ℝ) :
    (dil r a) t = a (r * t) :=
  congrArg a (by rw [max_eq_left hr])

lemma dil_nonpos' {r : ℝ} (hr : r ≤ 0) (a : Tits X) :
    dil r a = 0 := by
  ext t
  change a (max r 0 * t) = 0
  rw [max_eq_right hr, zero_mul, a.at_zero]

instance : Cone (Tits X) where
  dil_nonpos := dil_nonpos'
  dil_one a := by ext t; rw [dil_apply zero_le_one, one_mul]
  dil_mul hr hs a := by
    ext t; rw [dil_apply (mul_nonneg hr hs), dil_apply hr, dil_apply hs]
    congr 1; ring
  dist_dil {r} hr a b := by
    rcases hr.eq_or_lt with rfl | hr
    · rw [dil_nonpos' le_rfl, dil_nonpos' le_rfl, dist_self, zero_mul]
    have h := ((a.tends b).comp (tendsto_id.const_mul_atTop hr)).const_mul r
    apply tendsto_nhds_unique_of_eventuallyEq (tends ..) h
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [dil_apply hr.le, dil_apply hr.le]
    dsimp
    field_simp
  dist_dil_self hr hs a := by
    apply tendsto_nhds_unique_of_eventuallyEq (tends ..) tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [dil_apply hr, dil_apply hs, a.dist_apply (mul_nonneg hr ht.le)
      (mul_nonneg hs ht.le), ← sub_mul, abs_mul, abs_of_pos ht, a.size_eq]
    field_simp

/-- Canonical solar map to the original space. -/
def evalOne (a : Tits X) : X := a 1

lemma evalOne_dil (a : Tits X) (t : ℝ) : evalOne (dil t a) = a t := by
  rcases le_total t 0 with ht | ht
  · rw [dil_nonpos ht, a.nonpos ht]; rfl
  · rw [evalOne, dil_apply ht, mul_one]

lemma isSolar_evalOne : IsSolar (evalOne : Tits X → X) where
  size a := a.size_eq.symm
  dist_le x y := by simpa [evalOne] using apply_dist x y zero_le_one

end Tits

lemma Heads.scale {x : ℝ → X} {a} (hx : Heads x a) {r : ℝ} (hr : 0 ≤ r) :
    Heads (fun t => x (r * t)) (dil r a) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, dil_nonpos (show (0 : ℝ) ≤ 0 from le_rfl)]; exact heads_const _
  unfold Heads at hx
  have h := (hx.comp (tendsto_id.const_mul_atTop hr)).const_mul r
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Tits.dil_apply hr.le]
  dsimp
  field_simp

lemma Rayed.scale {x : ℝ → X} (hx : Rayed x) {r : ℝ} (hr : 0 ≤ r) :
    Rayed (fun t => x (r * t)) :=
  (hx.heading.scale hr).rayed

end OAI.NumberTheory.HeckeWeil.AR
