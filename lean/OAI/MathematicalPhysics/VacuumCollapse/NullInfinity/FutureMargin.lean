module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import Mathlib.Analysis.Calculus.TangentCone.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchRepair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge

/-!
# Getting uniform margins for II.B future by directed constraint repair

* Extend the given reference data as vacuum data past the spherical edge.
  Inside, request the residual of slightly zoomed data. Thus the source is
  small, supported on the closed disk; the directed repair gives vacuum
  through the edge to a positive depth.
* For data converging to the (now extended) reference, do it again,
  this time asking for the residual of the reference itself. Use a
  slight slack in the radius to preserve a germ. The vacuum condition
  need only hold on individually given margins; the result has a
  *uniform* margin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Filter _root_.Set SmoothBranching.PDE SmoothBranching.Constraint SmoothBranching.Constraint.Repair
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise

/-- For convenience use globally extended data. -/
public structure Outer (k : ℕ) (r : ℝ) (d : Data) : Prop where
  cd : ContDiff ℝ k d
  valid : ∀ x, d.ValidAt x
  vac : ∀ x, r < rad x → d.VacAt x

namespace Outer

local notation "R" => (1/10 : ℝ)
local notation "D" => Constraint.shell (-1) R

variable {k : ℕ} {d : Data} {r s : ℝ}

public lemma mono (hd : Outer k r d) (hrs : r ≤ s) : Outer k s d :=
  { hd with vac := fun x hx => hd.vac x (hrs.trans_lt hx) }

private lemma zoom (hd : Outer k r d) {c} (hc : 0 < c) (hs : r ≤ c * s) :
    Outer k s (d.zoom c) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun _ => Data.contDiffAt_zoom hd.cd.contDiffAt,
    fun _ => (hd.valid _).zoom, fun x hx => Data.VacAt.zoom (hd.vac _ ?_)⟩
  rw [rad_smul, abs_of_pos hc]
  exact hs.trans_lt (mul_lt_mul_of_pos_left hx hc)

private lemma zooms {c : ℕ → ℝ} {v : ℕ → Data}
    (hv : TendsCOn k atTop v d univ) (hc : Tendsto c atTop (𝓝 1)) :
    TendsCOn k atTop (fun n => (v n).zoom (c n)) d univ := by
  intro x _
  have hc := tendsCAt_const (x := x) (n := k) hc
  have h := (hc.smul tendsCAt_id).andThen (hv _ trivial)
  simpa using! h.fst.prodMk (hc.smul h.snd)

private lemma depth {a : ℝ} (ha : 0 < a) :
    ∃ b ∈ Ioo 0 R, ∀ x, rad x ∈ Ioc b R → x ∈ front D a := by
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min ha zero_lt_one)
  replace hs' := lt_min_iff.mp hs'
  refine ⟨R / (1+s), ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩,
    fun x ⟨hl, hu⟩ hd => ?_⟩
  rw [div_lt_iff₀' (by positivity)] at hl
  let y := (1+s) • x
  have ry : rad y = (1+s) * rad x := by rw [rad_smul, abs_of_pos (by positivity)]
  have hy : rad y < 1/2 :=
    ry.trans_lt ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_lt (by linarith))
  apply (ry.symm ▸ hl : R < rad y).not_ge
  refine ((mem_shell_iff_of_lt (by norm_num) hy).mp (hd ?_)).2
  unfold y
  rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left ((norm_le_rad _).trans hu) hs.le).trans_lt (by linarith)

-- Bring back one output of the directed solver.

private lemma back [SecondAPI] {p} (hp : DiskCompression R (1/4) p)
    {a b t : ℝ} (hd : ∀ x, rad x ∈ Ioc b R → x ∈ front D a) (ht : b ≤ t)
    {v w z : Data} (hv : Outer (k+8) R v) (hw : Outer (k+8) t w) (hz : Valid z)
    (hs : Function.support (z - v ∘ p) ⊆ D)
    (he : EqOn (Res 0 z)
      (Res 0 (v ∘ p) + periodize (Res 0 w - Res 0 v)) (front D a)) :
    let h := singleHit (-1) R (z - v ∘ p)
    ContDiff ℝ k h → Outer k t (v + h) ∧ ∀ x, R < rad x → (v + h) x = v x := by
  intro h hc
  have off {x} (hx : R < rad x) : v + h =ᶠ[𝓝 x] v := by
    have h0 : h =ᶠ[𝓝 x] 0 :=
      germ_zero closed_ring support_singleHit (fun hx' => hx.not_ge hx'.2)
    simpa using (EventuallyEq.refl _ v).add h0
  have eq {x} (hx : rad x ≤ R) : v ∘ p =ᶠ[𝓝 x] v := (hp.eq x hx).fun_comp v
  have inner {x} (hx : rad x ≤ R) : v + h =ᶠ[𝓝 x] z := by
    have hn := continuous_rad.continuousAt.eventually
      (gt_mem_nhds (hx.trans_lt (by norm_num : R < 1/2)))
    filter_upwards [eq hx, hn] with y hy hy'
    have : h y = (z - v ∘ p) y := by
      unfold h singleHit
      refine indicator_apply_eq_self.mpr fun hn => not_ne_iff.mp fun h' => hn ?_
      exact (mem_shell_iff_of_lt (by norm_num) hy').mp (hs h')
    rw [Pi.add_apply, this, Pi.sub_apply, hy, add_sub_cancel]
  refine ⟨⟨(hv.cd.of_le (Nat.cast_le.mpr (by omega))).add hc, fun x => ?_, fun x hx => ?_⟩,
    fun _ hx => (off hx).self_of_nhds⟩
  · rcases le_or_gt (rad x) R with hx | hx
    · exact (valid_iff.mp hz x).congr (inner hx).self_of_nhds
    · exact (hv.valid x).congr (off hx).self_of_nhds
  rcases lt_or_ge R (rad x) with hu | hu
  · exact (hv.vac x hu).congr (off hu)
  refine Data.VacAt.congr ((res_zero_iff (valid_iff.mp hz x)).mp ?_) (inner hu)
  have hn : ‖x‖ < 1/2 := ((norm_le_rad x).trans hu).trans_lt (by norm_num)
  rw [he (hd _ ⟨ht.trans_lt hx, hu⟩), Pi.add_apply, res_congr _ (eq hu),
    periodize_eq _ hn, Pi.sub_apply, add_sub_cancel, res_zero_of (hw.vac x hx)]

variable [SecondAPI] [Constraint.API]

private lemma repair (hd : Outer (k+8) R d) :
    ∃ b ∈ Ioo 0 R, ∀ (t : ℕ → ℝ) (v w : ℕ → Data),
      TendsCOn (k + 8 : ℕ) atTop v d univ → TendsCOn (k + 8 : ℕ) atTop w d univ →
      (∀ᶠ n in atTop, t n ∈ Icc b R ∧ Outer (k+8) R (v n) ∧ Outer (k+8) (t n) (w n)) →
      ∃ u, TendsCOn k atTop u d univ ∧
        ∀ᶠ n in atTop, Outer k (t n) (u n) ∧ ∀ x, R < rad x → u n x = v n x := by
  -- Set up a compressed problem on the torus (cf. Launch.Repair).
  have L : Layout (-1) R (1/4) := by constructor <;> norm_num
  obtain ⟨p, hp⟩ := exists_diskCompression L.room (L.pos.trans L.room) L.small
  obtain ⟨C, hC, vc, fc⟩ := compressed_bounds L hp (k+6)
  have K := compact_disk (1/4)
  obtain ⟨_, hc⟩ := exists_cBall K (fun _ _ => hd.cd.contDiffAt)
  obtain ⟨a, ha, δ, hδ, z, hz⟩ := API.directed 0 (d ∘ p) {D}
    (compressed_valid hp (fun _ _ => hd.valid _)) ⟨_, (vc _ _ hc).lower (by omega)⟩
    (coneFamily_shell L.ne L.pos (L.room.trans L.small) L.lt)
  obtain ⟨b, hb, hdepth⟩ := depth ha
  refine ⟨b, hb, ?_⟩
  intro t v w hv hw hi
  let f n := Res 0 (w n) - Res 0 (v n)
  have hs : ∀ᶠ n in atTop, Function.support (f n) ⊆ ring (-1) R := by
    filter_upwards [hi] with n hi x hx
    refine ⟨by linarith [rad_nonneg x], le_of_not_gt fun h => hx ?_⟩
    rw [show f n x = _ from Pi.sub_apply _ _ _, res_zero_of (hi.2.1.vac x h),
      res_zero_of (hi.2.2.vac x (hi.1.2.trans_lt h)), sub_self]
  have hf : TendsCOn (k + 6 : ℕ) atTop f 0 (disk (1/4)) := by
    intro x _
    have det := ((Matrix.isUnit_iff_isUnit_det _).mp (hd.valid x).pos.isUnit).ne_zero
    rw [← sub_self (Res 0 d)]
    exact ((hw x trivial).constraintResidual (by norm_cast) det 0).sub
      ((hv x trivial).constraintResidual (by norm_cast) det 0)
  have small : Shrinks (HBall (k+6)) atTop (fun n => periodize (f n)) :=
    (hf.shrinks_cBall le_rfl K).imp_mul hC (hs.mono fun n hn => fc (f n) hn)
  have hv' := hv.mono (subset_univ (disk (1/4)))
  have near : Shrinks (PairBall (k+7)) atTop (fun n => v n ∘ p - d ∘ p) :=
    (hv'.shrinks_cBall_sub le_rfl K).imp_mul hC (Eventually.of_forall fun n => vc (v n - d))
  have hin : ∀ᶠ n in atTop, Input (d ∘ p) D δ (v n ∘ p) (periodize (f n)) := by
    filter_upwards [hi, hs, near δ hδ, small δ hδ] with n hi hs hn hf
    exact ⟨compressed_valid hp (fun _ _ => hi.2.1.valid _),
      hn.lower (by omega), hf.lower (by omega), periodize_supp L hs⟩
  -- Apply the solver and bring the output back.
  have h0 : |(0 : ℝ) - 0| ≤ δ := by simpa using hδ.le
  let g n := z 0 (v n ∘ p) (periodize (f n)) - v n ∘ p
  have hg : Shrinks (HBall (k+7)) atTop g := by
    obtain ⟨s, hs, bd⟩ := good_iff.mp (hv'.good_cBall le_rfl K)
    obtain ⟨B, hB⟩ := hz.estimate (k+6) (by omega)
    refine small.imp_mul (lt_max_of_lt_left (c := B (C*s)) zero_lt_one) ?_
    filter_upwards [bd, hin, small _ (mul_pos hC hs)] with n bd hin hf r hr
    have h := hB.bound rfl h0 hin (vc _ _ bd) hf hr
    exact ((h.1.lower (Nat.le_succ _)).prodMk_same h.2).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) hr.nonneg)
  have hu : Shrinks (CBall k univ) atTop (fun n => singleHit (-1) R (g n)) :=
    (hg.h_cBall (by omega)).imp
      (hin.mono fun _ hn _ => L.cBall_single (hz.support rfl h0 hn))
  refine ⟨fun n => v n + singleHit (-1) R (g n), ?_, ?_⟩
  · rw [← add_zero d]
    exact (hv.of_le (Nat.cast_le.mpr (by omega))).add (hu.cBall_tendsCOn isOpen_univ)
  filter_upwards [hi, hin, hu 1 zero_lt_one] with n hi hn hu
  exact back hp hdepth hi.1.1 hi.2.1 hi.2.2 (hz.valid rfl h0 hn)
    (hz.support rfl h0 hn) (hz.res rfl h0 hn) hu.contDiff

/-- Extend past the edge as vacuum data. -/
public theorem thicken (hd : Outer (k+8) R d) :
    ∃ t ∈ Ioo 0 R, ∃ z, Outer k t z ∧ ∀ x, R ≤ rad x → z x = d x := by
  obtain ⟨b, hb, h⟩ := repair hd
  obtain ⟨t, -, ht, hlim⟩ := exists_seq_strictMono_tendsto' hb.2
  have hc : Tendsto (fun n => R / t n) atTop (𝓝 1) := by
    simpa using! (tendsto_const_nhds (x := R)).div hlim (by norm_num)
  have hv : TendsCOn (k + 8 : ℕ) atTop (fun _ : ℕ => d) d univ :=
    fun _ _ => hd.cd.contDiffAt.tendsCAt
  obtain ⟨u, -, hu⟩ := h t _ _ hv (zooms hv hc) (Eventually.of_forall fun n => by
    have hp := hb.1.trans (ht n).1
    exact ⟨Ioo_subset_Icc_self (ht n), hd, hd.zoom (by positivity)
      (div_mul_cancel₀ _ hp.ne').ge⟩)
  obtain ⟨n, hu, he⟩ := hu.exists
  refine ⟨_, ⟨hb.1.trans (ht n).1, (ht n).2⟩, _, hu, fun x hx => ?_⟩
  rcases hx.eq_or_lt with hx | hx
  · have hh : EqOn (u n) d (rad ⁻¹' Ioo R 1) := fun y hy => he y hy.1
    apply hh.closure hu.cd.continuous hd.cd.continuous
    rw [closure_rad_preimage_Ioo (by norm_num) zero_lt_one (by norm_num)]
    exact ⟨hx.le, hx.ge.trans (by norm_num)⟩
  · exact he x hx

/-- Uniform thickening, preserving a germ for each datum. -/
public theorem uniform (hd : Outer (k+8) r d) (hr : r < R) :
    ∃ b ∈ Ico r R, ∀ {s : ℕ → ℝ} {v : ℕ → Data}, Tendsto s atTop (𝓝 R) →
      TendsCOn (k + 8 : ℕ) atTop v d univ →
      (∀ᶠ n in atTop, s n ∈ Ioo 0 R ∧ Outer (k+8) (s n) (v n)) →
      ∃ z, TendsCOn k atTop z d univ ∧
        ∀ᶠ n in atTop, Outer k b (z n) ∧ ∀ x, s n < rad x → z n x = v n x := by
  obtain ⟨b, hb, h⟩ := repair (hd.mono hr.le)
  have hm := max_lt hr hb.2
  refine ⟨_, ⟨le_max_left .., hm⟩, ?_⟩
  intro s v hs hv hi
  -- Normalize support radius by zooming.
  let c n := s n * 10
  have hc : Tendsto c atTop (𝓝 1) := by simpa using hs.mul_const 10
  have he (n) : s n = c n * R := by unfold c; ring
  obtain ⟨u, hu, hi'⟩ := h (fun _ => max r b) _ (fun _ => d)
    (zooms hv hc) (fun _ _ => hd.cd.contDiffAt.tendsCAt) (hi.mono fun n hn =>
      ⟨⟨le_max_right .., hm.le⟩, hn.2.zoom (mul_pos hn.1.1 (by norm_num)) (he n).le,
        hd.mono (le_max_left ..)⟩)
  have hc' := hc.inv₀ one_ne_zero
  rw [inv_one] at hc'
  refine ⟨_, zooms hu hc', ?_⟩
  filter_upwards [hi, hi'] with n hi hi'
  have hp : 0 < c n := mul_pos hi.1.1 (by norm_num)
  have h1 : c n ≤ 1 := by unfold c; linarith [hi.1.2]
  refine ⟨hi'.1.zoom (inv_pos.mpr hp) (le_mul_of_one_le_left
    (hb.1.le.trans (le_max_right ..)) ((one_le_inv₀ hp).mpr h1)), fun x hx => ?_⟩
  have hx' : R < rad ((c n)⁻¹ • x) := by
    rw [rad_smul, abs_of_pos (by positivity), lt_inv_mul_iff₀ hp, ← he]
    exact hx
  simp only [Data.zoom, Data.h, Data.k, hi'.2 _ hx', smul_inv_smul₀ hp.ne',
    inv_smul_smul₀ hp.ne', Prod.mk.eta]

end Outer

/-!
## Extending converging exterior data through the edge

Norm smallness is tested on the exterior itself. Preserve for each
datum some vacuum margin however small. No constraints deeper in
(that will be a separate step, `Outer.uniform`).
-/

namespace Reach

local notation "R" => (1/10 : ℝ)
variable {k : ℕ} {d : Data}

lemma enlarge {f : Data} {r v w : ℝ} (hr : r < R) (hw : v < w)
    (hf : ∀ x, r < rad x → ContDiffAt ℝ k f x)
    (hv : ∀ x, rad x ∈ Ioo R 1 → jnorm k f x ≤ v) :
    ∃ s ∈ Ioo r R, ∀ x, rad x ∈ Icc s 1 → jnorm k f x ≤ w := by
  have h : ∀ x, rad x ∈ Icc R 1 → jnorm k f x ≤ v := by
    intro x hx
    have hcl := closure_rad_preimage_Ioo (n := 3)
      (by norm_num : R ≠ 0) zero_lt_one (by norm_num)
    refine le_on_closure (s := rad ⁻¹' Ioo R 1) (fun y hy => hv y hy)
      ?_ continuousOn_const (hcl.symm ▸ hx)
    rw [hcl]
    exact fun y hy => (hf _ (hr.trans_le hy.1)).continuousAt_jnorm.continuousWithinAt
  have he : ∀ᶠ s in 𝓝 R, ∀ x, rad x ≤ 1 → s ≤ rad x → jnorm k f x ≤ w := by
    apply (isCompact_rad_le _).eventually_all
    intro x hx
    rcases lt_or_ge (rad x) R with hr'|hr'
    · have ht := continuous_rad.continuousAt.tendsto.comp (tendsto_snd (f := 𝓝 R) (g := 𝓝 x))
      exact (ht.eventually_lt tendsto_fst hr').mono fun _ hy hy' => (hy.not_ge hy').elim
    · have ht := (hf x (hr.trans_le hr')).continuousAt_jnorm
      exact (tendsto_snd.eventually (ht.eventually
        (ge_mem_nhds ((h x ⟨hr', hx⟩).trans_lt hw)))).mono fun _ hy _ => hy
  obtain ⟨s, hs, he⟩ := ((show ∀ᶠ s in 𝓝[<] R, s ∈ Ioo r R from Ioo_mem_nhdsLT hr).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s, hs, fun x hx => he x hx.2 hx.1⟩

abbrev P := V 3 × ℝ

def point (s : ℝ) (p : P) : V 3 := ((p.2 / 4 + s) / rad p.1) • p.1

def place (s : ℝ) (x : V 3) : P := (x, 4 * (rad x - s))

def fill (s : ℝ) (f : Data) : Data := Seeley.extend (f ∘ point s) ∘ place s

lemma radius {s} (hs : 0 < s) {p} (hp : 0 < rad p.1) (ht : 0 ≤ p.2) :
    rad (point s p) = p.2 / 4 + s := by
  rw [point, rad_smul, abs_of_pos (by positivity), div_mul_cancel₀ _ hp.ne']

lemma fill_outer {s} (hs : 0 < s) (f) {x} (hx : s ≤ rad x) : fill s f x = f x := by
  have hz : 0 ≤ (place s x).2 := mul_nonneg (by norm_num) (sub_nonneg.mpr hx)
  rw [fill, Function.comp_apply, Seeley.extend_nonneg hz, Function.comp_apply, place, point]
  dsimp
  rw [show 4 * (rad x - s) / 4 + s = rad x by ring,
    div_self (hs.trans_le hx).ne', one_smul]

abbrev Sym (v : Mat 3 3 × Mat 3 3) := v.1.IsSymm ∧ v.2.IsSymm

lemma fill_sym {s} (hs : 1/20 < s) {f} (hf : ∀ x, s ≤ rad x → Sym (f x)) (x) :
    Sym (fill s f x) := by
  let T := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap
  have h : (T.prodMap T) (fill s f x) = fill s f x := by
    rw [fill, Function.comp_apply, ← Seeley.extend_map]
    apply Seeley.extend_congr
    intro t ht
    have hx : 0 < rad (place s x).1 := by
      change 0 < rad x
      by_contra! he
      change t ∈ Seeley.touch (4 * (rad x - s)) at ht
      rw [Seeley.touch_empty (show 4 * (rad x - s) < -(1/8) by linarith)] at ht
      exact ht
    have ht := Seeley.nonneg_of_mem ht
    have h := hf (point s ((place s x).1, t)) (by
      rw [radius (p := (_, t)) (by linarith) hx ht]; exact le_add_of_nonneg_left (by positivity))
    exact Prod.ext h.1 h.2
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

variable [Seeley.Theory] {s : ℕ → ℝ} {f : ℕ → Data}

-- Convergence behind the edge; Seeley's bound samples only in the
-- enlarged annulus, where values and derivatives are small.

lemma fill_small (hs : ∀ n, s n ∈ Ioo (1/20) R) (hs' : Tendsto s atTop (𝓝 R))
    {a} (ha : Tendsto a atTop (𝓝 0)) (hna : ∀ n, 0 ≤ a n)
    (hf : ∀ n x, rad x ∈ Icc (s n) 1 →
      ContDiffAt ℝ k (f n) x ∧ jnorm k (f n) x ≤ a n)
    {x} (hx : rad x ≤ R) :
    TendsCAt k atTop (fun n => fill (s n) (f n)) 0 x := by
  rcases le_or_gt (rad x) 0 with h0 | h0
  · refine tendsCAt_fixed.congr ?_ (EventuallyEq.refl ..)
    filter_upwards [tendsto_snd.eventually (continuous_rad.continuousAt.eventually
      (gt_mem_nhds (show rad x < 1/100 by linarith)))] with p hp
    exact (Seeley.extend_far (show 4 * (rad p.2 - s p.1) < -(1/8) by
      linarith [(hs p.1).1])).symm
  have coords : TendsCAt k atTop (fun n => place (s n)) (place R) x :=
    tendsCAt_id.prodMk (tendsCAt_fixed.mul
      ((contDiffAt_rad (rad_pos_iff.mp h0)).tendsCAt.sub (tendsCAt_const hs')))
  obtain ⟨K, hc, hi, hK⟩ := exists_compact_subset
    (x := x) (isOpen_Ioi.preimage continuous_rad) h0
  have hp : TendsCOn k atTop (fun n => point (s n)) (point R) (K ×ˢ Icc 0 1) := by
    intro p hp
    have hr : 0 < rad p.1 := hK hp.1
    exact (((tendsCAt_id.snd.post (contDiffAt_id.div_const 4)).add (tendsCAt_const hs')).div
      (tendsCAt_id.fst.post (contDiffAt_rad (rad_pos_iff.mp hr))) hr.ne').smul tendsCAt_id.fst
  obtain ⟨b, _, hb⟩ := good_iff.mp (hp.good_cBall le_rfl (hc.prod isCompact_Icc))
  have hu : Shrinks (CBall k (K ×ˢ Iic 1)) atTop (fun n => Seeley.extend (f n ∘ point (s n))) := by
    let B n := k.factorial * a n * max 1 b ^ k
    have hlim : Tendsto (fun n => Seeley.cost k * B n) atTop (𝓝 0) := by
      simpa using
        ((ha.const_mul (k.factorial : ℝ)).mul_const (max 1 b ^ k)).const_mul (Seeley.cost k)
    refine Shrinks.of_eventually ?_ hlim
    filter_upwards [hb] with n hb
    have hB : 0 ≤ B n := by have := hna n; unfold B; positivity
    have hnn := mul_nonneg (zero_le_one.trans (Seeley.cost_one_le k)) hB
    refine CBall.of_singleton hnn ?_
    rintro ⟨y, t⟩ ⟨hy, ht : t ≤ 1⟩
    have h (u) (hu : u ∈ Seeley.touch t) :
        ContDiffWithinAt ℝ k (f n ∘ point (s n)) (univ ×ˢ Ici 0) (y, u) ∧
        jnormWithin k (f n ∘ point (s n)) (univ ×ˢ Ici 0) (y, u) ≤ B n := by
      have hu₀ := Seeley.nonneg_of_mem hu
      have hu₁ : u ≤ 1 := by
        rcases lt_or_ge t 0 with h | h
        · exact (Seeley.touch_bounds h hu).2.1.trans (by norm_num)
        · rwa [show u = t by simpa [Seeley.touch_nonneg h] using hu]
      have hz : (y, u) ∈ K ×ˢ Icc 0 1 := ⟨hy, hu₀, hu₁⟩
      have hs := hs n
      obtain ⟨cd, bd⟩ := hf n (point (s n) (y, u)) (by
        rw [radius (p := (y, u)) (by linarith [hs.1]) (hK hy) hu₀]
        change u / 4 + s n ∈ _
        constructor <;> linarith [hs.2])
      have cp := hb.contDiffAt _ hz
      have cc := cd.comp _ cp
      rw [jnormWithin_eq_jnorm (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
        (show (y, u) ∈ univ ×ˢ Ici 0 from ⟨trivial, hu₀⟩) cc]
      exact ⟨cc.contDiffWithinAt, (jnorm_comp cd cp).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left bd (by positivity))
        (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl (hb.bound _ hz)) _)
        (by positivity) (mul_nonneg (by positivity) (hna n)))⟩
    have h' := fun u hu => (h u hu).1
    exact ⟨hnn, by
      rintro _ rfl; exact Seeley.contDiffAt_extend (WithTop.coe_le_coe.mpr le_top) h',
      by rintro _ rfl; exact Seeley.jnorm_extend_le h' hB (fun u hu => (h u hu).2)⟩
  have nh : K ×ˢ Iic 1 ∈ 𝓝 (place R x) :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
      (ge_mem_nhds (show 4 * (rad x - R) < 1 by linarith))
  exact coords.andThen (hu.cBall_tendsCAt nh)

public lemma extend [SecondAPI]
    (hd : Outer k R d)
    {r : ℕ → ℝ} (hr : ∀ n, r n < R) {e : ℕ → Data}
    (he : ∀ n x, r n < rad x → ContDiffAt ℝ k (e n) x ∧ (e n).VacAt x)
    (hc : TendsCOn k atTop e d {x | R < rad x})
    {a} (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ n, 0 < a n)
    (hb : ∀ n x, rad x ∈ Ioo R 1 → jnorm k (e n - d) x ≤ a n) :
    ∃ s v, Tendsto s atTop (𝓝 R) ∧ TendsCOn k atTop v d univ ∧
      ∀ᶠ n in atTop, s n ∈ Ioo (max 0 (r n)) R ∧ Outer k (s n) (v n) ∧
        ∀ x, s n < rad x → v n x = e n x := by
  obtain ⟨t, -, ht, ht'⟩ := exists_seq_strictMono_tendsto' (by norm_num : 1/20 < R)
  let f n := e n - d
  have hcd n x (hx : r n < rad x) : ContDiffAt ℝ k (f n) x :=
    (he n x hx).1.sub hd.cd.contDiffAt
  choose s hs h using fun n => enlarge (max_lt (ht n).2 (hr n))
    (show a n < 2 * a n by linarith [hp n])
    (fun x hx => hcd n x ((le_max_right ..).trans_lt hx)) (hb n)
  have hr' n : r n < s n := (le_max_right ..).trans_lt (hs n).1
  have hlo n := (ht n).1.trans ((le_max_left ..).trans_lt (hs n).1)
  have hs₀ n : 0 < s n := by linarith [hlo n]
  have hs' := tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds
    (f := s) (fun n => (le_max_left ..).trans (hs n).1.le) (fun n => (hs n).2.le)

  let v n := d + fill (s n) (f n)
  have heq {n x} (hx : s n < rad x) : v n x = e n x := by
    simp [v, fill_outer (hs₀ n) _ hx.le, f]
  have hv : TendsCOn k atTop v d univ := by
    intro x _
    rcases lt_or_ge R (rad x) with hx | hx
    · refine (hc x hx).congr ?_ (EventuallyEq.refl ..)
      exact (tendsto_snd.eventually (continuous_rad.continuousAt.eventually (lt_mem_nhds hx))).mono
        fun p h => (heq ((hs p.1).2.trans h)).symm
    have hlim : Tendsto (fun n => 2 * a n) atTop (𝓝 0) := by simpa using ha.const_mul 2
    simpa using! hd.cd.contDiffAt.tendsCAt.add (fill_small (fun n => ⟨hlo n, (hs n).2⟩) hs'
      hlim (fun n => by linarith [hp n])
      (fun n x hx => ⟨hcd n x ((hr' n).trans_le hx.1), h n x hx⟩) hx)
  have sym n x : Sym (v n x) := by
    have hf := fill_sym (f := f n) (hlo n) (fun y hy => by
      have h := (he n y ((hr' n).trans_le hy)).2
      exact ⟨h.pos.1.sub (hd.valid y).pos.1, h.symm.sub (hd.valid y).symm⟩) x
    exact ⟨(hd.valid x).pos.1.add hf.1, (hd.valid x).symm.add hf.2⟩
  have hi : ∀ᶠ n in atTop, ∀ x, rad x ≤ R →
      ContDiffAt ℝ k (v n) x ∧ (v n).ValidAt x := by
    apply (isCompact_rad_le R).eventually_all
    intro x _
    have h := hv x trivial
    filter_upwards [h.eventually_contDiffAt le_rfl (by simp),
      h.fst.tendsto.eventually (hd.valid x).pos.eventually_symm] with p cd pos
    exact ⟨cd, pos (sym _ _).1, (sym _ _).2⟩
  refine ⟨_, _, hs', hv, ?_⟩
  filter_upwards [hi] with n hi
  have out x (hx : s n < rad x) : ContDiffAt ℝ k (v n) x ∧ (v n).VacAt x := by
    have eq : v n =ᶠ[𝓝 x] e n :=
      (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => heq hy
    have h := he n x ((hr' n).trans hx)
    exact ⟨h.1.congr_of_eventuallyEq eq, h.2.congr eq⟩
  have all x : ContDiffAt ℝ k (v n) x ∧ (v n).ValidAt x := by
    rcases le_or_gt (rad x) R with hx | hx
    · exact hi x hx
    · have h := out x ((hs n).2.trans hx)
      exact ⟨h.1, h.2.toValidAt⟩
  exact ⟨⟨max_lt (hs₀ n) (hr' n), (hs n).2⟩,
    ⟨contDiff_iff_contDiffAt.mpr fun x => (all x).1, fun x => (all x).2,
      fun x hx => (out x hx).2⟩, fun _ => heq⟩

end Reach

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity
