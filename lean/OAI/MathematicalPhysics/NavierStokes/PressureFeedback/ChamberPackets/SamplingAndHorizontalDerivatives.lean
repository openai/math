module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Sampling
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.FixedTimePacketBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Sampling and horizontal derivatives: tariffs

The large-order interpolation applies across a ratio of `p.x 300`.
Its direction cost is only a power of `p.S`.
Here are the resulting estimates for our chamber parameters.
Here "horizontal" in World means zero *vertical spatial* component;
with a purely spatial vector (as in `QC.horizontal`) we understand to
use angular component zero as well.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {p : CostBounds} {c : Camera p} {k n : ℕ} {A B : ℝ} {f : World → E}

namespace CostBounds

variable (p)

open Trop

@[trop_rule pay]
theorem rx_mint : p.rx = (p.κ ^ (0.994 : ℝ))⁻¹ := rfl

@[trop_rule pay]
theorem tick_mint : p.tick = (p.S ^ 50)⁻¹ := rfl

variable [p.Ready]

@[trop_rule pay]
theorem ra_range (i) : Trigger (p.ra i)
    (p.rx ≤ p.ra i ∧ p.ra i ≤ (p.a 700.1)⁻¹) := by
  unfold Trigger ra
  split_ifs <;> constructor <;> spend []

theorem rx_pos : 0 < p.rx := by spend []
theorem ra_pos (i) : 0 < p.ra i := by spend []
theorem tick_pos : 0 < p.tick := by spend []

theorem four_T : 4 ≤ p.T := by
  exact_mod_cast (by spend [] : (4 : ℝ) ≤ p.T)

/-- `Gap` over the entire working range of string depths. We can afford
a ratio exp(S^300) because T ≈ S^500. -/
theorem gap (hl : p.T ≤ n) (hu : n ≤ p.T ^ 4)
    (hb : 0 ≤ B) (ha : A ≤ p.x 300 * B) : Gap n A B := by
  have hi : p.x 400 ≤ Real.exp (n / 4) := by
    rw [Ready.x_eq, Real.exp_le_exp]
    push_cast
    spend [Nat.cast_le (α := ℝ) |>.mpr hl]
  refine ⟨p.four_T.trans hl, hb, ?_⟩
  have h := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast at h
  spend [hi, hb, ha, h, Nat.cast_nonneg (α := ℝ) n]

end CostBounds

@[trop_rule pay]
theorem dirCost_mint (n) : dirCost n = 12 * ((n : ℝ) / 2) ^ 25 * n := rfl

@[trop_rule pay]
theorem tapFee_mint (k n) : tapFee k n = (k + 1 : ℝ) * dirCost n := rfl

namespace CostBounds

variable (p) [p.Ready]

theorem double_T : 2 * p.T ≤ p.T ^ 4 := by
  exact_mod_cast (by spend [] : 2 * (p.T : ℝ) ≤ (p.T : ℝ) ^ 4)

theorem T_le : p.T ≤ p.T ^ 4 := by
  have := p.double_T
  omega

theorem gap_T (hb : 0 ≤ B) (ha : A ≤ p.x 300 * B) : Gap p.T A B :=
  p.gap le_rfl p.T_le hb ha

/-- The direction fee is polynomial in S over that whole range. -/
theorem fee_top (hu : n ≤ p.T ^ 4) (hk : k ≤ 1000) :
    tapFee k n ≤ p.S ^ 100000 := by
  have hu := (Nat.cast_le (α := ℝ)).mpr hu
  have hk := (Nat.cast_le (α := ℝ)).mpr hk
  push_cast at hu hk
  spend [hu, hk, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]

end CostBounds

variable [p.Ready]

theorem strip_nonempty (p : CostBounds) [p.Ready] (z) : (strip p z).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ => z), mem_strip_center p.V_pos _⟩

theorem Camera.FlatOk.covers (hc : c.FlatOk) (d) :
    Covers (c.gen d) (400 * (p.a 701)⁻¹) :=
  Camera.covers_of_shape hc d (q := p.rx) (fun _ => rfl) (fun _ => rfl)
    (by spend []) (by spend []) p.rx_pos p.ra_pos le_rfl (by spend [])

theorem Camera.FlatOk.covers_far (hc : c.FlatOk) (d) :
    Covers (c.farGen d) (400 * (p.a 701)⁻¹) :=
  Camera.covers_of_shape hc d (q := (p.a 821)⁻¹) (fun _ => rfl) (fun _ => rfl)
    (by spend []) (by spend []) (by spend []) p.ra_pos le_rfl (by spend [])

/-- Single-section sampling of all section values. -/
theorem QC.sample_strip_value (hc : c.FlatOk) {d z}
    (hf : QC p k p.T (c.gen d) f (strip p z) univ A)
    (yf : Cyclic f) (ha : A ≤ p.x 300 * B)
    (a) (hb : ∀ x ∈ strip p z, ‖f (x, a)‖ ≤ B) (b) (x) (hx : x ∈ strip p z) :
    ‖f (x, b)‖ ≤ 2 * B :=
  (hc.covers d).value (by spend [])
    (p.gap_T ((norm_nonneg _).trans (hb x hx)) ha) hf (Camera.stable d z) yf a hb b x hx

/-- One value bound (on one section) implies all value bounds, at cost 2. -/
theorem Ultra.sample_value (hc : c.FlatOk) (hf : Ultra c k f A)
    (yf : Cyclic f) (ha : A ≤ p.x 300 * B)
    (a) (hb : ∀ x, ‖f (x, a)‖ ≤ B) (v : World) :
    ‖f v‖ ≤ 2 * B :=
  (hf _).sample_strip_value hc yf ha a (fun x _ => hb x) v.2 v.1
    (mem_strip_center p.V_pos v.1)

section

variable [CompleteSpace E]

theorem QC.sample_strip (hc : c.FlatOk) {d z}
    (hf : QC p k p.T (c.gen d) f (strip p z) univ A)
    (hk : k ≤ 1000) (yf : Cyclic f) (ha : A ≤ p.x 300 * B)
    (a) (hb : EOn p k (slice f a) (strip p z) B) (b) :
    EOn p k (slice f b) (strip p z) (2 * B) :=
  (hc.covers d).slices (by spend [p.fee_top p.T_le hk])
    (p.gap_T (hb.nonneg (strip_nonempty _ _)) ha) hf (Camera.stable d z) yf a hb b

/-- One spatial (`Sharp`) bound implies all spatial bounds, at cost 4
(including the passage back from strips). -/
theorem Ultra.sample (hc : c.FlatOk) (hf : Ultra c k f A)
    (hk : k ≤ 1000) (yf : Cyclic f) (ha : A ≤ p.x 300 * B)
    (a) (hb : Sharp p k (slice f a) B) (b) :
    Sharp p k (slice f b) (4 * B) := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc]
  exact sharp_of_strips p.V_pos fun z =>
    (hf z).sample_strip hc hk yf ha a (hb.subset (subset_univ _)) b

/-- A bound with far generators suppresses all angles. -/
theorem QC.far (hc : c.FlatOk) {d} {s : Set R3}
    (hf : QC p k p.T (c.farGen d) f s univ A) (hk : k ≤ 1000)
    (yf : Cyclic f) (b a : Ang) :
    EOn p k (fun x => f (x, b) - f (x, a)) s (A / p.x 200) := by
  rw [show A / p.x 200 = 2 * ((A / p.x 200) / 2) by ring]
  exact (hc.covers_far d).suppress (by spend [p.fee_top p.T_le hk])
    (p.gap_T (by spend [hf.nonneg]) (by spend [hf.nonneg]))
    hf (Camera.farGen_fst d) yf b a

/-- Interpolate from QC at larger radius and a sharper strip bound. Expend half the depth
(2*T to T) and the factor of radius to *reset* the base price. No loss of spatial order. -/
theorem QC.shrink {d z} {r : ℝ}
    (hf : QC p k n (r • c.gen d) f (strip p z) univ A)
    (hk : k ≤ 1000) (hn : 2 * p.T ≤ n)
    (hr : p.S ^ 100000 ≤ r) (ha : A ≤ p.x 300 * B)
    (hb : ∀ b, EOn p k (slice f b) (strip p z) B) :
    QC p k p.T (c.gen d) f (strip p z) univ B :=
  (hf.depth hn).interp_shrink
    (p.gap (by omega) p.double_T ((hb 0).nonneg (strip_nonempty _ _)) ha)
    (Camera.stable d z) (fun _ _ _ _ => hb _) le_rfl ((p.fee_top p.double_T hk).trans hr)

end

/-! ## Coordinates for generator steps -/

namespace Camera

variable (c : Camera p) (d : Fin c.lanes)

open ContinuousLinearMap

/-- The lane phase map. -/
def phaseL : R3 →L[ℝ] Ang :=
  pi fun i => c.K i • c.axis d

/-- Generator coordinates, applied to a horizontal increment
(zero vertical component). The triangular change to horizontal generator coordinates
unshears the angular increment (add the phase of the spatial increment), then
rescales the spatial pair by 1/rx and each angular coordinate by 1/ra. -/
def coord : Gen → World →L[ℝ] ℝ
  | .inl j => p.rx⁻¹ • ((EuclideanSpace.proj j.castSucc).comp (fst ..))
  | .inr i => (p.ra i)⁻¹ • ((proj i).comp (snd .. + (c.phaseL d).comp (fst ..)))

section

omit [p.Ready]

theorem phaseL_apply (v) : c.phaseL d v = c.phase d v := rfl

theorem coord_inl (j v) : c.coord d (.inl j) v = v.1 j.castSucc / p.rx := by
  rw [div_eq_inv_mul]
  rfl

theorem coord_inr (i v) :
    c.coord d (.inr i) v = (v.2 i + c.phase d v.1 i) / p.ra i := by
  rw [div_eq_inv_mul]
  rfl

end

theorem coord_gen (i j) : c.coord d i (c.gen d j) = if i = j then 1 else 0 := by
  cases i with
  | inl i =>
    cases j <;> simp [coord_inl, gen, unitVec, ite_div, p.rx_pos.ne']
  | inr i =>
    cases j with
    | inl j => simp [coord_inr, gen]
    | inr j =>
      by_cases h : i = j
      · subst j
        simp [coord_inr, gen, phase, (p.ra_pos i).ne']
      · simp [coord_inr, gen, phase, h]

theorem coord_ext {u v : World} (hz : u.1 2 = v.1 2)
    (h : ∀ i, c.coord d i u = c.coord d i v) : u = v := by
  have h₁ : u.1 = v.1 := by
    ext i
    refine Fin.lastCases hz (fun j => ?_) i
    have := h (.inl j)
    rwa [coord_inl, coord_inl, div_left_inj' p.rx_pos.ne'] at this
  refine Prod.ext h₁ (funext fun i => ?_)
  have := h (.inr i)
  rwa [coord_inr, coord_inr, h₁, div_left_inj' (p.ra_pos i).ne', add_left_inj] at this

/-- Generator expansion of a horizontal vector. -/
theorem coord_sum {v : World} (hz : v.1 2 = 0) :
    ∑ i, c.coord d i v • c.gen d i = v := by
  apply c.coord_ext d
  · simp [Prod.fst_sum, gen_vertical, hz]
  · intro i
    simp [coord_gen, -Fintype.sum_sum_type]

theorem gen_horiz (i) : ‖(c.gen d i).1‖ ≤ p.rx := by
  cases i <;> simp [gen, unitVec, norm_smul, abs_of_pos p.rx_pos, p.rx_pos.le]

variable {c}

theorem FlatOk.phaseL_norm (hc : c.FlatOk) : ‖c.phaseL d‖ ≤ p.a 857 := by
  apply opNorm_le_bound _ (by spend [])
  intro x
  apply (pi_norm_le_iff_of_nonneg (by spend [])).mpr
  intro i
  change |c.K i * c.axis d x| ≤ _
  rw [abs_mul]
  spend [hc.K_le i, hc.axis d, (c.axis d).le_opNorm x]

theorem FlatOk.coord_norm (hc : c.FlatOk) (i) : ‖c.coord d i‖ ≤ p.a 858 := by
  apply opNorm_le_bound _ (by spend [])
  intro x
  cases i with
  | inl i =>
    rw [coord_inl, norm_div]
    spend [PiLp.norm_apply_le x.1 i.castSucc, norm_fst_le x]
  | inr i =>
    rw [coord_inr, ← phaseL_apply, norm_div]
    spend [norm_le_pi_norm x.2 i, norm_snd_le x, norm_le_pi_norm (c.phaseL d x.1) i,
      (c.phaseL d).le_opNorm x.1, norm_fst_le x, hc.phaseL_norm d]

end Camera

section

variable {d : Fin c.lanes} {v : World} {r : ℝ}

theorem Reach.coord (h : Reach (c.gen d) v r) (i) : |c.coord d i v| ≤ r := by
  simpa only [mul_one, Real.norm_eq_abs] using
    h.map (c.coord d i) zero_le_one (fun j => by rw [Camera.coord_gen]; split <;> simp)

/-- Geometric description of the generator ball; see `Reach.of_flat`
for the converse (up to the dimension constant 21). -/
theorem Reach.flat (h : Reach (c.gen d) v r) :
    v.1 2 = 0 ∧ ‖v.1‖ ≤ r * p.rx ∧
      ∀ i, |v.2 i + c.phase d v.1 i| ≤ r * p.ra i := by
  refine ⟨?_, h.map (ContinuousLinearMap.fst ..) p.rx_pos.le (c.gen_horiz d), fun i => ?_⟩
  · induction h <;> simp_all [Camera.gen_vertical]
  · have := h.coord (.inr i)
    rwa [Camera.coord_inr, abs_div, abs_of_pos (p.ra_pos i), div_le_iff₀ (p.ra_pos i)] at this

theorem Reach.of_coord (hz : v.1 2 = 0) (hx : ∀ i, |c.coord d i v| ≤ r) :
    Reach (c.gen d) v (21 * r) := by
  rw [← c.coord_sum d hz]
  refine (Reach.sum Finset.univ (fun i => c.coord d i v) id).mono ?_
  calc
    _ ≤ ∑ _ : Gen, r := Finset.sum_le_sum (fun i _ => hx i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      norm_num [Gen, AngIdx]

theorem Reach.of_flat (hz : v.1 2 = 0) (hx : ‖v.1‖ ≤ r * p.rx)
    (hb : ∀ i, |v.2 i + c.phase d v.1 i| ≤ r * p.ra i) :
    Reach (c.gen d) v (21 * r) := by
  apply Reach.of_coord hz
  rintro (i | i)
  · rw [Camera.coord_inl, abs_div, abs_of_pos p.rx_pos, div_le_iff₀ p.rx_pos]
    exact (PiLp.norm_apply_le _ _).trans hx
  · rw [Camera.coord_inr, abs_div, abs_of_pos (p.ra_pos i), div_le_iff₀ (p.ra_pos i)]
    exact hb i

/-- Worst-case cost of a horizontal increment (ignore the shear). -/
theorem Camera.FlatOk.reach (hc : c.FlatOk) (hz : v.1 2 = 0) (d) :
    Reach (c.gen d) v (p.a 859 * ‖v‖) :=
  (Reach.of_coord hz (fun i => (c.coord d i).le_of_opNorm_le (hc.coord_norm d i) v)).mono
    (by spend [])

end

/-! ## Cheap horizontal derivatives -/

/-- Full Lipschitz bound from spatial first-order and prolonged value prices. -/
theorem Ultra.lip (hc : c.FlatOk) (hf : Ultra c k f A)
    (ha : A ≤ p.x 300 * B)
    (hb : ∀ b, Sharp p 1 (slice f b) B) (x y) :
    dist (f y) (f x) ≤ 2 * p.V * B * dist y x := by
  have hB := (hb x.2).nonneg univ_nonempty
  -- From x to the corner z: horizontal interpolation in one strip.
  let z : World := (x.1, y.2)
  have hz : (z - x).1 2 = 0 := by simp [z]
  have h := (hf _).tap_dist (p.gap_T hB ha) (Camera.stable _ _)
    (fun _ _ b => (hb b).norm_le trivial) (hc.reach hz _) (x := x)
    (mem_strip_center p.V_pos _)
  rw [sub_add_cancel, ← dist_eq_norm] at h
  -- From z to y: spatial first-order control.
  have h' : dist (f y) (f z) ≤ B / p.V⁻¹ * dist y.1 x.1 := by
    simp only [dist_eq_norm]
    exact (hb y.2).jetOn.norm_sub_le (by spend []) le_rfl convex_univ trivial trivial
  refine (dist_triangle _ _ _).trans ((add_le_add h' h).trans ?_)
  rw [Prod.dist_eq, Prod.dist_eq (x := y)]
  simp only [z, dist_self]
  spend [hB, dist_nonneg (x := y.1) (y := x.1), dist_nonneg (x := y.2) (y := x.2)]

variable [CompleteSpace E] {u : R3}

/-- Spatial strip bound on a horizontal derivative from a spatial strip
bound on f (plus a much looser QC bound). Crucial: same spatial order k
and loss `p.a 860`, far less than the ∼ V cost of an ordinary derivative. -/
theorem QC.horizontal (hc : c.FlatOk) {d z}
    (hf : QC p k p.T (c.gen d) f (strip p z) univ A)
    (hk : k ≤ 1000) (ha : A ≤ p.x 300 * B)
    (hb : ∀ b, EOn p k (slice f b) (strip p z) B)
    (hu : u 2 = 0) (b) :
    EOn p k (slice (diflat u f) b) (strip p z) (p.a 860 * ‖u‖ * B) := by
  rw [diflat_gdir hf.smooth]
  have hn := (hb b).nonneg (strip_nonempty _ _)
  apply (hf.tap_reach (p.gap_T hn ha) (Camera.stable d z) hb (hc.reach hu _) b).weaken
  simp [Prod.norm_def]
  spend [hn, p.fee_top p.T_le hk]

theorem Ultra.horizontal (hc : c.FlatOk) (hf : Ultra c k f A)
    (hk : k ≤ 1000) (ha : A ≤ p.x 300 * B)
    (hb : ∀ b, Sharp p k (slice f b) B)
    (hu : u 2 = 0) (b) :
    Sharp p k (slice (diflat u f) b) (p.a 861 * ‖u‖ * B) :=
  (sharp_of_strips p.V_pos fun z =>
    (hf z).horizontal hc hk ha (fun b => (hb b).subset (subset_univ _)) hu b).weaken
    (by spend [(hb b).nonneg univ_nonempty])

/-- Same estimate with probe pricing. On each nonvanishing mode,
QC bound still loose and spatial bound still sharp (with the weight in
denominator), the ratio still ≤ x 300. -/
theorem Priced.horizontal (hc : c.FlatOk) {t} {w : Weight} {N}
    (hf : Priced p k (w t) f B)
    (hu : Ultra c k f A) (yf : Cyclic f) (tf : Through N f)
    (hw : Subrate w) (hw' : ∀ z m, m ≤ N → w t z m ≤ p.x 200)
    (hk : k ≤ 1000) (ha : A ≤ p.x 200 * B) (he : u 2 = 0) :
    Priced p k (w t) (diflat u f) (p.a 860 * ‖u‖ * B) := by
  intro z m b
  rw [mode_diflat hu.smooth, mul_div_assoc]
  have hn := (hf z m b).nonneg (strip_nonempty _ _)
  have hpos := hw.pos t z m
  rcases le_or_gt m N with hm | hm
  · exact ((hu.mode m) z).horizontal hc hk (by spend [hw' z m hm, hpos, hn, ha]) (hf z m) he b
  · rw [tf.high hu.smooth.continuous yf hm, diflat_slice]
    unfold slice gdir
    simp only [fderiv_fun_const]
    exact HolderJetOn.zero.weaken (by spend [hn])

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
