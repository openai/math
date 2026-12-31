module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.VelocityAux.VelocityBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Ball
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Zoom


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Step.VelocityAux

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology FastCol

variable [Scale]

variable [Params]

/-- A scene seen by the velocity estimates: includes the physical
position chart but no separate pose and frame shift. -/
structure World where
  s : Shape
  r : ℝ
  R : ℝ
  Φ : AsymptoticVector3 → AsymptoticVector3
  ω : AsymptoticVector3 → AsymptoticVector3
  w : AsymptoticVector3 → AsymptoticVector3
  good : s.Good
  rates : Rates r R
  chart : Chart s r R Φ
  splits : s.Splits ω
  push : Push Φ ω w

namespace World

open NearlyInternal.Annular

/-! ## Pullback of tests -/

variable (M : World)

abbrev J : AsymptoticVector3 → Mat := jacobianWithin univ M.Φ

theorem source : Source M.w := push_source M.push

theorem compact_ω : BoundedSupport M.ω :=
  ⟨1, fun _ hx => M.splits.supp fun h => hx.not_ge (M.good.norm_le h)⟩

theorem spaceable_ω : Spaceable M.ω :=
  ⟨M.splits.reg.ni, M.compact_ω⟩

theorem spaceable_left {g : AsymptoticVector3 → 𝓡} (hg : NearlyInternal g) :
    Spaceable (fun y => g y • M.w y) :=
  Spaceable.smul_left ⟨M.push.reg.ni, M.source.compact⟩ hg

/-- Density after pullback. -/
def density (g : AsymptoticVector3 → 𝓡) (y : AsymptoticVector3) : AsymptoticVector3 :=
  g (M.Φ y) • (M.J y *ᵥ M.ω y)

theorem regular_density {g : AsymptoticVector3 → 𝓡} (hg : Regular g) : Regular (M.density g) :=
  (hg.after M.chart.reg).smul ((M.chart.reg.cjac uniqueDiffOn_univ).mulVec M.splits.reg)

theorem spaceable_density {g : AsymptoticVector3 → 𝓡} (hg : Regular g) :
    Spaceable (M.density g) :=
  M.spaceable_ω.of_support (M.regular_density hg).ni
    (fun y hy => by simp [density, hy])

theorem pull_vector {g : AsymptoticVector3 → 𝓡} (hg : NearlyInternal g) :
    spaceIntegral (fun y => g y • M.w y) = spaceIntegral (M.density g) := by
  have hc : IsChange univ M.Φ :=
    ⟨OpenRep.univ, M.chart.reg, M.chart.bijective.1.injOn,
      fun y _ => (M.chart.det_pos y).ne'⟩
  rw [← (hc.pull_global M.chart.bijective.2 (M.spaceable_left hg)).2]
  exact congrArg _ (funext fun y => by
    rw [abs_of_pos (M.chart.det_pos y), smul_comm, push_mul M.push]; rfl)

theorem test_eq {g : AsymptoticVector3 → 𝓡} (hg : NearlyInternal g) (i) :
    spaceIntegral (fun y => g y * M.w y i) = (spaceIntegral (M.density g)) i := by
  rw [← M.pull_vector hg]
  exact spaceIntegral_clm (M.spaceable_left hg) (ContinuousLinearMap.proj i)

/-! For weak estimates we integrate single-entry multiples of vorticity. -/

def coeff (g : AsymptoticVector3 → 𝓡) (i j : Fin 3) (y : AsymptoticVector3) : 𝓡 :=
  g (M.Φ y) * M.J y i j

theorem regular_coeff {g : AsymptoticVector3 → 𝓡} (hg : Regular g) (i j) :
    Regular (M.coeff g i j) :=
  (hg.after M.chart.reg).mul
    (((M.chart.reg.cjac uniqueDiffOn_univ).apply i).apply j)

/-- Reduce scalar annular tests against physical vorticity to
tests against label vorticity, with a Jacobian coefficient. We'll
estimate vector-valued integrals of scalars against label vorticity
(an easy way to use the Weak bound). -/
theorem split {g : AsymptoticVector3 → 𝓡} (hg : Regular g) (i) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j, ‖spaceIntegral (fun y => M.coeff g i j y • M.ω y)‖ ≤ C) :
    ‖spaceIntegral (fun y => g y * M.w y i)‖ ≤ C := by
  let f (j) (y) := M.coeff g i j y • M.ω y
  have hf (j) : Spaceable (f j) :=
    M.spaceable_ω.smul_left (M.regular_coeff hg i j).ni
  have hd : spaceIntegral (fun y => M.density g y i) = (spaceIntegral (M.density g)) i :=
    spaceIntegral_clm (M.spaceable_density hg) (ContinuousLinearMap.proj i)
  have he (x) : M.density g x i = ∑ j, f j x j := by
    simp [density, Matrix.mulVec, dotProduct, Finset.mul_sum, f, coeff, mul_assoc]
  rw [M.test_eq hg.ni, ← hd]
  simp_rw [he]
  have hh (j) : Spaceable (fun y => f j y j) :=
    (hf j).map (L := ContinuousLinearMap.proj j) (NearlyInternalOn.id.apply j)
  rw [spaceIntegral_sum (fun j _ => hh j)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc (fun j _ => ?_)
  have hj : spaceIntegral (fun y => f j y j) = (spaceIntegral (f j)) j :=
    spaceIntegral_clm (hf j) (ContinuousLinearMap.proj j)
  rw [hj]
  exact (norm_le_pi_norm _ _).trans (h j)

variable {x y X : AsymptoticVector3} {g : AsymptoticVector3 → 𝓡} {q : ℝ}

/-! ## Peers -/

theorem clip (hx : M.s.mark x) : M.s.clip x = longLen x := by
  unfold Shape.clip
  rw [← M.good.reach hx, min_eq_left (M.good.box hx).long_le]

/-- Shares lengths and cap attribute. -/
structure Peer (x y : AsymptoticVector3) : Prop where
  l : ‖L y‖ = ‖L x‖
  k : ‖K y‖ = ‖K x‖
  cap : M.s.cap y ↔ M.s.cap x

section
variable {M}

theorem Peer.short (h : M.Peer x y) : shortLen y = shortLen x := by
  unfold shortLen; rw [h.l, h.k]

theorem Peer.long {x y} (h : M.Peer x y) : longLen y = longLen x := by
  unfold longLen; rw [h.l, h.k]

theorem Peer.len_eq {x y} (h : M.Peer x y) (i) : ‖len y i‖ = ‖len x i‖ := by
  unfold len; split
  · exact h.k
  · exact h.l

theorem Peer.trans {x y z} (h : M.Peer x y) (g : M.Peer y z) : M.Peer x z :=
  ⟨g.l.trans h.l, g.k.trans h.k, g.cap.trans h.cap⟩

theorem peer_cell (M : World) {x y} (hx : M.s.mark x) (hy : y ∈ cell x) :
    M.Peer x y :=
  ⟨(M.good.box hx).norm_L_eq hy, (M.good.box hx).norm_K_eq hy, M.good.cap_cell hx hy⟩

theorem peer_pos (M : World) {x} (hx : M.s.mark x) {v} (hv : ‖v‖ < 1) :
    M.Peer x (pos x v) :=
  M.peer_cell hx ((M.good.box hx).pos_mem_cell.mpr hv)

end

/-! ## Zooming and the local discount -/

variable [FarApart]

theorem coeff_jet (ht : Test g X q) (hy : M.s.mark y)
    {d} (hd : d ≤ te (-1) * min q (shortLen y)) (i j) :
    JetBound (box d) (M.coeff g i j) y M.r := by
  have hr : d ≤ M.s.clip y / M.R := by
    rw [M.clip hy]
    trop [hd, shortLen_nonneg y, shortLen_le y, M.rates.base, M.rates.frame]
  have hj := (M.chart.jet y (M.good.norm_le hy)).mono_set (box_mono hr)
  rw [← one_mul M.r]
  exact ((ht.jetNorm _).comp (PositiveOrderJetBound.of_jacobianWithin_ball M.chart.reg.atPoint hj
    (by trop [hd, ht.pos, M.rates.pos, M.rates.pose]))).mul ((hj.apply i).apply j)

/-- The local gain. The far case can exploit the pure weak gain with
a very mild loss. The near case also blends weak and pointwise bounds,
and uses short-coordinate volume gain separately.
-/
def discount (S q : ℝ) : ℝ :=
  let t := S / min q S
  max (min (pe 1) (de (-1.99) * t ^ 2)) (min (de (-0.25)) (de (-1.82) * t ^ 2))

open Classical in
def rate (x : AsymptoticVector3) (q : ℝ) : ℝ :=
  if M.s.cap x then pe 1 else discount (shortLen x) q

theorem rate_le (x q) : M.rate x q ≤ pe 1 := by
  unfold rate discount; split
  · exact le_rfl
  · exact max_le (min_le_left ..) ((min_le_left ..).trans (by trop))

theorem rate_weak (hx : ¬ M.s.cap x) (q) :
    M.rate x q ≤ de (-1.82) * (shortLen x / min q (shortLen x)) ^ 2 := by
  rw [rate, ite_eq_right hx]
  exact max_le ((min_le_right ..).trans
    (mul_le_mul_of_nonneg_right (by trop) (sq_nonneg _))) (min_le_right ..)

theorem rate_blend (hx : ¬ M.s.cap x) (hq : 0 < q) :
    M.rate x q ≤ de (-0.99) * (shortLen x / min q (shortLen x)) := by
  rw [rate, ite_eq_right hx]
  generalize ht : (shortLen x / min q (shortLen x)) = t
  unfold discount
  rw [ht]
  have : 0 ≤ t := by trop [ht, hq, shortLen_nonneg x]
  trop [this]

omit [FarApart] in
theorem rate_nonneg (x q) : 0 ≤ M.rate x q := by
  unfold rate discount; split <;> simp only [pe, de] <;> positivity

section Ball

variable (ht : Test g X q) (hx : M.s.mark x) {d : ℝ}
  (h0 : te (-2) * min q (shortLen x) ≤ d)
  (hd : d ≤ te (-1) * min q (shortLen x))

include ht hx h0 hd

/-- Discount for one component (nominal or error). At radius d,
a smooth ball average pays for either estimate in hc: pointwise
bound B or second-order weak cancellation ε. The weak estimate
loses `(short/d)^2`. On caps don't use cancellation. -/
theorem ball_vort {B ε c : ℝ} (hb : 0 ≤ B) (he : 0 ≤ ε)
    {v : AsymptoticVector3 → AsymptoticVector3} (hv : M.s.Vort B ε v)
    (hc : B ≤ c ∨ ¬M.s.cap x ∧ ε * (shortLen x / min q (shortLen x)) ^ 2 ≤ c)
    (i j) :
    BallTestBound x d (fun y => M.coeff g i j y • v y)
      (te 5 * ‖L x‖ * c) := by
  have hs := M.good.box hx
  have hp : 0 < d := by trop [h0, ht.pos, hs.short_pos]
  have hl : d < shortLen x := by trop [hd, hs.short_pos]
  have hk y (hy : ‖y - x‖ ≤ d) : y ∈ cell x :=
    hs.mem_cell_of_dist_lt (hy.trans_lt hl)
  have hj y (hy : ‖y - x‖ ≤ d) :=
    M.coeff_jet ht (M.good.mark_cell hx (hk _ hy))
      (d := d) (by rwa [(M.peer_cell hx (hk _ hy)).short]) i j
  have hr := M.regular_coeff ht.reg i j
  rcases hc with hc | ⟨hcap, hc⟩
  · apply BallTestBound.of_le (hr.ni.smul hv.reg.ni) hp
    intro y hy
    have hvy := (hv.co (M.good.mark_cell hx (hk _ hy))).le
    rw [hs.norm_L_eq (hk _ hy)] at hvy
    rw [norm_smul]
    trop [hb, hc, (hj _ hy).norm, hvy, M.rates.pose]
  · have hw := Weak.ballTestBound_smul (hv.weak hx hcap)
      M.good hx hcap hv.reg.ni hr hp hl hj
    apply hw.mono hp
    trop [he, hc, h0, ht.pos, hs.short_pos, M.rates.pos, M.rates.pose]

theorem ball (i j) :
    BallTestBound x d (fun y => M.coeff g i j y • M.ω y)
      (te 5 * ‖L x‖ * M.rate x q) := by
  obtain ⟨a, b, ha, hb, hω⟩ := M.splits
  rw [hω]
  simp only [Pi.add_apply, smul_add]
  have hn := (M.regular_coeff ht.reg i j).ni
  refine BallTestBound.add
    (M.ball_vort ht hx h0 hd (Real.exp_pos _).le (Real.exp_pos _).le ha ?_ i j)
    (M.ball_vort ht hx h0 hd (Real.exp_pos _).le (Real.exp_pos _).le hb ?_ i j)
    (hn.smul ha.reg.ni) (hn.smul hb.reg.ni)
  · unfold rate; split
    · exact Or.inl le_rfl
    next h => rw [and_iff_right h, ← min_le_iff]; exact le_max_left ..
  · unfold rate; split
    · exact Or.inl (by trop)
    next h => rw [and_iff_right h, ← min_le_iff]; exact le_max_right ..

end Ball

/-- Global annular test bound from localized discounts. Verify at
each contributing mark y:
* lies in a common box with radii R
* we can fit test balls inside that box
* the chosen bound b holds with discount.

The local zoom radius depends on y through short length.
-/
theorem zoom (ht : Test g X q) (i) (c : AsymptoticVector3) (R : Fin 3 → ℝ)
    (hr : ∀ j, 0 < R j) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y, M.s.mark y → ‖X - M.Φ y‖ = q →
      (∀ j, ‖y j - c j‖ ≤ R j) ∧ (∀ j, min q (shortLen y) ≤ R j) ∧
      ‖L y‖ * M.rate y q ≤ b) :
    ‖spaceIntegral (fun y => g y * M.w y i)‖ ≤ te 5 * b * ∏ j, R j := by
  have hb' : 0 ≤ te 5 * b := by trop [hb]
  apply M.split ht.reg i (mul_nonneg hb' (Finset.prod_nonneg fun j _ => (hr j).le))
  intro j
  have hm : 0 < te (-1) * min q (de (-120)) := by trop [ht.pos]
  have hk y (hy : M.coeff g i j y • M.ω y ≠ 0) :
      M.s.mark y ∧ ‖X - M.Φ y‖ = q :=
    ⟨not_not.mp fun hn => hy (by rw [M.splits.supp hn, smul_zero]),
      ht.support _ fun he => hy (by rw [coeff, he, zero_mul, zero_smul])⟩
  apply norm_spaceIntegral_le_zoom ((M.regular_coeff ht.reg i j).ni.smul M.splits.reg.ni)
    c R hr (fun y hy => (h y (hk y hy).1 (hk y hy).2).1) hb' hm
    (show 1 < te 1 by trop)
  intro y hy
  obtain ⟨hmark, he⟩ := hk y hy
  obtain ⟨-, hu, hh⟩ := h y hmark he
  have hp := (M.good.box hmark).short_pos
  refine ⟨te (-1) * min q (shortLen y),
    by trop [M.good.short_ge hmark, ht.pos],
    fun i => by trop [hp, ht.pos, hu i], ?_⟩
  intro d hd hd'
  have dl : te (-2) * min q (shortLen y) ≤ d := by trop [hd, hp, ht.pos]
  exact (M.ball ht hmark dl hd'.le i j).mono (by trop [dl, hp, ht.pos])
    (by trop [hh, M.rate_nonneg y q])

/-! ## Near scales -/

omit [FarApart] in
/-- Star property used at label positions (even modulo the rotation
in the chart bounds): if physical points are near we are in a common
star. -/
theorem pack (hx : M.s.mark x) (hy : M.s.mark y)
    (h : ‖M.Φ x - M.Φ y‖ < longLen x) :
    M.Peer x y ∧ ∀ j, ‖y j - x j‖ ≤ ‖len x j‖ := by
  obtain ⟨θ, hd⟩ := M.chart.orbit x y (M.good.norm_le hx) (M.good.norm_le hy)
  rw [norm_sub_rev] at hd
  obtain ⟨hl, hk, hc, hb⟩ := M.good.orbit hx hy (O2.proper θ) (hd.trans_lt h)
  refine ⟨⟨hl, hk, hc⟩, fun j => ?_⟩
  have hh := (norm_le_pi_norm (coord x y) j).trans hb
  rw [coord, Sinv_apply, norm_mul, norm_inv, Pi.sub_apply] at hh
  have hp := norm_pos_iff.mpr ((M.good.box hx).len_pos j).ne'
  trop [hp, hh]

section
variable {M}
omit [FarApart]

theorem Peer.rate (h : M.Peer x y) : M.rate y q = M.rate x q := by
  by_cases hx : M.s.cap x
  · rw [World.rate, World.rate, ite_eq_left hx, ite_eq_left (h.cap.mpr hx)]
  · rw [World.rate, World.rate, ite_eq_right hx, ite_eq_right (mt h.cap.mp hx), h.short]

end

omit [Params] [FarApart] in
theorem width {k q : ℝ} (hk : 0 ≤ k) (hq : 0 < q) :
    ∏ j, k * min q ‖len x j‖ ≤ k ^ 3 * min q (shortLen x) * q ^ 2 := by
  rw [Fin.prod_univ_three, len_0, len_1, len_2]
  trop

theorem near (hx : M.s.mark x) (hq : q < longLen x) (ht : Test g (M.Φ x) q) (i) :
    ‖spaceIntegral (fun y => g y * M.w y i)‖ ≤
      te 10 * ‖L x‖ * M.rate x q * min q (shortLen x) * q ^ 2 := by
  have hs := M.good.box hx
  let R j := te 1 * min q ‖len x j‖
  have hr (j) : 0 < R j := mul_pos (Real.exp_pos _) (lt_min ht.pos
    (norm_pos_iff.mpr (hs.len_pos j).ne'))
  refine (M.zoom ht i x R hr (mul_nonneg (norm_nonneg (L x)) (M.rate_nonneg x q)) ?_).trans ?_
  · intro y hy he
    obtain ⟨hp, hb⟩ := M.pack hx hy (he.trans_lt hq)
    have h := M.chart.back x y (M.good.norm_le hx) (M.good.norm_le hy)
    rw [he, norm_sub_rev] at h
    rw [hp.short, hp.rate, hp.l]
    refine ⟨fun j => ?_, fun j => ?_, le_rfl⟩
    · have hay : ‖y j - x j‖ ≤ M.r * q := (norm_le_pi_norm (y - x) j).trans h
      unfold R
      trop [hay, M.rates.pose, M.rates.pos, ht.pos, hb j]
    · unfold R
      trop [le_norm_len x j, ht.pos]
  · have hw : ∏ j, R j ≤ _ := width (Real.exp_pos _).le ht.pos
    trop [hw, ht.pos, M.rate_nonneg x q]

/-! ## Far scales -/

/-- If marked, we don't probe much below the short length. This simple
condition ensures it is true at *all contributing marks*. -/
def Far (x : AsymptoticVector3) (q : ℝ) : Prop := M.s.mark x → shortLen x ≤ te 1 * q

omit [FarApart] in
theorem Far.mono {M : World} (h : M.Far x q) {t} (ht : q ≤ t) : M.Far x t :=
  fun hx => (h hx).trans (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)

omit [FarApart] in
theorem back (hy : M.s.mark y) (he : ‖M.Φ x - M.Φ y‖ ≤ 1) :
    ‖y - x‖ ≤ M.r * ‖M.Φ x - M.Φ y‖ := by
  have huy := M.good.norm_le hy
  have hux : ‖x‖ ≤ 1 := by
    rw [← M.chart.unit, ← sub_add_cancel (M.Φ x) (M.Φ y)]
    trop [he, (M.chart.unit y).mpr huy]
  rw [norm_sub_rev]
  exact M.chart.back _ _ hux huy

theorem also_far (hf : M.Far x q) (hy : M.s.mark y) (he : ‖M.Φ x - M.Φ y‖ ≤ q) :
    shortLen y ≤ te 1 * q := by
  by_contra! hn
  have hs := M.good.box hy
  have h := M.back hy (he.trans (by trop [hn, hs.short_le]))
  have hx : x ∈ cell y :=
    hs.mem_cell_of_dist_lt (by rw [norm_sub_rev]; trop [h, he, hn, M.rates.pos, M.rates.pose])
  exact hn.not_ge ((M.peer_cell hy hx).short.symm.trans_le (hf (M.good.mark_cell hy hx)))

theorem far (hf : M.Far x q) (ht : Test g (M.Φ x) q) (i) :
    ‖spaceIntegral (fun y => g y * M.w y i)‖ ≤
      de (-1.8) * min q 1 ^ 3 := by
  let c := if q ≤ 1 then x else 0
  refine (M.zoom ht i c (fun _ => te 1 * min q 1)
    (fun _ => by trop [ht.pos]) (show 0 ≤ de (-1.81) by trop) ?_).trans ?_
  · intro y hy he
    have hs := M.good.box hy
    refine ⟨fun j => ?_, fun _ => by trop [hs.short_le, ht.pos], ?_⟩
    · refine (norm_le_pi_norm (y - c) j).trans ?_
      unfold c
      split
      next hq =>
        trop [M.back hy (he.trans_le hq), he, hq, M.rates.pos, M.rates.pose]
      next hq =>
        rw [sub_zero]
        trop [lt_of_not_ge hq, hs.norm_le]
    · by_cases hc : M.s.cap y
      · trop [M.rate_le y q, (M.good.cap_len hy hc).2]
      · trop [M.rate_weak hc q, M.also_far hf hy he.le, hs.short_pos, ht.pos, hs.horiz_le]
  · rw [Fin.prod_univ_three]
    trop [ht.pos]

section TheCut

theorem far_cut (x) : M.Far x ‖cut M.s x‖ := by
  intro hx
  rw [norm_cut (M.good.norm_le hx), ← M.good.reach hx]
  trop [(M.good.box hx).short_pos, shortLen_le x]

theorem cut_lt (hx : M.s.mark x) : ‖cut M.s x‖ < longLen x := by
  rw [norm_cut (M.good.norm_le hx), ← M.good.reach hx]
  trop [(M.good.box hx).long_pos]

omit [FarApart] in
theorem cut_peer {y} (hx : M.s.mark x) (hy : M.s.mark y)
    (hp : M.Peer x y) :
    ‖cut M.s y‖ = ‖cut M.s x‖ := by
  rw [norm_cut (M.good.norm_le hx), norm_cut (M.good.norm_le hy),
      ← M.good.reach hx, ← M.good.reach hy]
  unfold longLen
  rw [hp.l, hp.k]

/-- A cutoff smaller than the short length; for computations on
a cell, we choose it once. -/
theorem micro (hx : M.s.mark x) :
    ∃ h : 𝓡, 0 < h ∧ ‖h‖ < shortLen x ∧ M.Far x ‖h‖ ∧ h ≤ cut M.s x := by
  let q := te (-1) * shortLen x
  have hp := (M.good.box hx).short_pos
  refine ⟨cpowN (Real.log q), cpowN_pos _, ?_⟩
  have he : ‖cpowN (Real.log q)‖ = q := by
    rw [norm_cpowN, Real.exp_log (by unfold q; trop)]
  rw [he]
  have hq : q < ‖cut M.s x‖ := by
    rw [norm_cut (M.good.norm_le hx), ← M.good.reach hx]
    unfold q; trop [hp, shortLen_le x]
  exact ⟨by unfold q; trop, fun _ => by unfold q; trop,
    (col_lt (cut_pos M.good x).le (he.trans_lt hq)).le⟩

end TheCut

/-! ## Pointwise bounds -/

open Classical in
/-- Cost for near velocity, in units of horizontal times short length. -/
def cost (x : AsymptoticVector3) := if M.s.cap x then pe 1.1 else de (-0.98)

theorem cheap (hx : M.s.mark x) : ‖L x‖ * M.cost x ≤ de (-0.98) := by
  unfold cost
  split
  next hc => trop [(M.good.cap_len hx hc).2]
  next => trop [(M.good.box hx).horiz_le]

theorem pays_near (hx : M.s.mark x) (hq : q < longLen x) :
    Paid M.w (M.Φ x) q 1 (‖L x‖ * shortLen x * M.cost x) := by
  intro g hg i
  refine (M.near hx hq hg i).trans ?_
  have hs := (M.good.box hx).short_pos
  unfold cost
  split
  · trop [hg.pos, hs, M.rate_le x q]
  next hc => trop [hg.pos, hs, M.rate_blend hc hg.pos]

theorem pays_far (hf : M.Far x q) :
    Paid M.w (M.Φ x) q 1 (de (-1.8)) :=
  fun _ hg i => (M.far hf hg i).trans (by trop [hg.pos])

theorem pays_far_grad (hf : M.Far x q) :
    Paid M.w (M.Φ x) q 2 (de (-1.8)) :=
  fun _ hg i => (M.far hf hg i).trans (by trop [hg.pos])

variable {h t : 𝓡}

/-- Low (far) velocity at a fixed cutoff. -/
abbrev B (h) := NearlyInternal.cBsLo h M.w

def nearVel (h) := NearlyInternal.cBs M.w - M.B h

variable [NearlyInternal.ColKernelTheory]

omit [FarApart] in
theorem curl_hi (hh : 0 < h) :
    ccurl univ (NearlyInternal.vHi h M.w) = M.nearVel h :=
  NearlyInternal.ccurl_vHi hh M.source.reg M.source.compact

omit [FarApart] in
theorem regular_BS : Regular (NearlyInternal.cBs M.w) :=
  NearlyInternal.cBs_op.reg M.source.reg M.source.compact

omit [NearlyInternal.ColKernelTheory] in
/-- Although this is a far field, we will need this estimate at
cutoffs that are also near (at the long length) — that is the key to
making the frame choice work uniformly in layer thicknesses. -/
theorem far_low (hh : 0 < h) (hf : M.Far x ‖h‖) :
    ‖M.B h (M.Φ x)‖ ≤ de (-1.8) ∧
    ‖jacobianWithin univ (M.B h) (M.Φ x)‖ ≤ de (-1.8) :=
  ⟨(Paid.low M.push.reg M.source.compact hh (n := 0)
      (fun _ hq => M.pays_far (hf.mono hq))).norm,
    (Paid.low M.push.reg M.source.compact hh (n := 1)
      (fun _ hq => M.pays_far_grad (hf.mono hq))).jacobian
        ((NearlyInternal.regular_vLo hh M.push.reg M.source.compact).ccurl uniqueDiffOn_univ)⟩

theorem near_high (hx : M.s.mark x) :
    ‖M.nearVel (cut M.s x) (M.Φ x)‖ ≤ ‖L x‖ * shortLen x * M.cost x :=
  (Paid.high M.push.reg M.source.compact (cut_pos M.good x) (n := 0)
    (fun _ _ hq => M.pays_near hx (hq.trans_lt (M.cut_lt hx)))).norm

omit [NearlyInternal.ColKernelTheory] in
/-- Annuli not much smaller than the short length benefit from the *full*
cancellation gain. -/
theorem medium
    (hx : M.s.mark x) (hc : ¬ M.s.cap x)
    (hh : 0 < h) (hf : M.Far x ‖h‖) (hk : h ≤ cut M.s x) :
    ‖M.nearVel (cut M.s x) (M.Φ x) - M.nearVel h (M.Φ x)‖ ≤
      ‖L x‖ * shortLen x * de (-1.8) := by
  simp only [nearVel, Pi.sub_apply, sub_sub_sub_cancel_left]
  refine Paid.band M.push.reg M.source.compact hh hk fun q lo hi _ hg i =>
    (M.near hx (hi.trans_lt (M.cut_lt hx)) hg i).trans ?_
  trop [M.rate_weak hc q, (M.good.box hx).short_pos, hg.pos, hf hx, lo]

/-- On smaller annuli it's the potential estimate that sees two orders. -/
theorem potential (hx : M.s.mark x) (hc : ¬ M.s.cap x)
    (hh : 0 < h) (hq : ‖h‖ < shortLen x) :
    ‖NearlyInternal.vHi h M.w (M.Φ x)‖ ≤ ‖L x‖ * shortLen x ^ 2 * de (-1.8) := by
  apply AtCost.norm
  refine Paid.potential M.push.reg M.source.compact hh fun q _ hi _ hg i =>
    (M.near hx ((hi.trans_lt hq).trans_le (shortLen_le x)) hg i).trans ?_
  trop [M.rate_weak hc q, hg.pos, hi.trans_lt hq]

/-- All annuli are "far" if the point pulls back to an unmarked point. -/
theorem exterior (hx : ¬M.s.mark x) :
    ‖NearlyInternal.cBs M.w (M.Φ x)‖ ≤ de (-1.8) ∧
    ‖jacobianWithin univ (NearlyInternal.cBs M.w) (M.Φ x)‖ ≤ de (-1.8) := by
  have hf q : M.Far x q := fun h => False.elim (hx h)
  exact ⟨(Paid.full M.push.reg M.source.compact (n := 0)
      (fun q _ => M.pays_far (hf q))).norm,
    (Paid.full M.push.reg M.source.compact (n := 1)
      (fun q _ => M.pays_far_grad (hf q))).jacobian M.regular_BS⟩

theorem vel (y : AsymptoticVector3) : ‖NearlyInternal.cBs M.w y‖ ≤ de (-0.9) := by
  obtain ⟨x, rfl⟩ := M.chart.bijective.2 y
  by_cases hx : M.s.mark x
  · have hs := M.good.box hx
    rw [← sub_add_cancel (NearlyInternal.cBs M.w (M.Φ x)) (M.B (cut M.s x) (M.Φ x))]
    refine um_add ((M.near_high hx).trans ?_)
      ((M.far_low (cut_pos M.good x) (M.far_cut x)).1.trans (by trop))
    trop [hs.short_pos, hs.short_le, M.cheap hx]
  · exact (M.exterior hx).1.trans (by trop)

theorem jac_mark (hx : M.s.mark x) :
    ‖jacobianWithin univ (NearlyInternal.cBs M.w) (M.Φ x)‖ ≤ max (‖L x‖ * pe 1.1) (de (-1.8)) := by
  refine (Paid.full M.push.reg M.source.compact (n := 1) ?_).jacobian M.regular_BS
  intro q hq g hg i
  rcases lt_or_ge q ‖cut M.s x‖ with h | h
  · refine (M.near hx (h.trans (M.cut_lt hx)) hg i).trans ?_
    trop [M.rate_le x q, hq, (M.good.box hx).short_pos]
  · exact (M.pays_far_grad ((M.far_cut x).mono h) g hg i).trans (by trop [hq])

theorem grad (y) : ‖jacobianWithin univ (NearlyInternal.cBs M.w) y‖ ≤ pe 2 := by
  obtain ⟨x, rfl⟩ := M.chart.bijective.2 y
  by_cases hx : M.s.mark x
  · trop [M.jac_mark hx, (M.good.box hx).horiz_le]
  · trop [(M.exterior hx).2]

end World
end HarmonicTransfer.Tip.Step.VelocityAux

end

end OAI.MathematicalPhysics.NavierStokes
