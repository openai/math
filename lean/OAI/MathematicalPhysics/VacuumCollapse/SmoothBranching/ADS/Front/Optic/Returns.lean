module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Bright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Iterate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI

/-!
# Short legs and long returns

First step for ADS. We collect deterministic estimates
about ray transport on short legs, and put them at scales adapted
to following these legs through the returns.

The main point here is then to **chain** these legs to estimate
the long return maps near marked rays up to early times. This
is done in both directions, in real variables. Marked rays themselves
between any pair of mark times have triangular linearization; not
only the momentum block but also the position block is controlled,
by symplecticity. We apply a discrete iteration argument with
quadratic error bounds.

* `Stamp`: pointwise jet bounds
* `Sunny`: internalized optical assumptions (also use `Bright`)
* `trip`: positive flow in the yard metric (circle)
* `short_move`, `short_mom`, `short_fill`, etc.: one short leg
* `bend`: momentum map of a marked return
* `bend_pairing`, `dTrip_triangle`: linearization
* `long_return`: jet bounds for a long return near the marked ray
* `bend_stamp`: jet bounds on `bend`

We lift to Euclidean phase space (so `trip` becomes `liftTrip`),
discarding input radial spatial coordinate. Momentum remains in
the right-invariant frame. This lift works for both jet chaining
and symplectic pairings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Set Filter Ultra Years WGeo
open scoped Topology ContDiff Real FastInstances FastInstances.Normed

/-! ## Handy exact jet estimates -/

section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth at a point with finite-order jet bounds. -/
structure Stamp (k : ℕ) (f : E → F) (x : E) (C : ℝ) : Prop where
  cd : ContDiffAt ℝ ∞ f x
  bound : jnorm k f x ≤ C

namespace Stamp

variable {k : ℕ} {f g : E → F} {x : E} {C D : ℝ}

lemma nonneg (h : Stamp k f x C) : 0 ≤ C :=
  (jnorm_nonneg ..).trans h.bound

lemma finite (h : Stamp k f x C) : ContDiffAt ℝ k f x :=
  h.cd.of_le (WithTop.coe_le_coe.mpr le_top)

lemma diff (h : Stamp k f x C) : DifferentiableAt ℝ f x :=
  h.cd.differentiableAt (by simp)

lemma lower (h : Stamp k f x C) {j : ℕ} (hle : j ≤ k) : Stamp j f x C :=
  ⟨h.cd, (jnorm_mono hle).trans h.bound⟩

lemma mono (h : Stamp k f x C) (hle : C ≤ D) : Stamp k f x D :=
  ⟨h.cd, h.bound.trans hle⟩

lemma congr (h : Stamp k f x C) (e : g =ᶠ[𝓝 x] f) : Stamp k g x C :=
  ⟨h.cd.congr_of_eventuallyEq e, (jnorm_congr e).le.trans h.bound⟩

lemma val (h : Stamp k f x C) : ‖f x‖ ≤ C :=
  (norm_le_jnorm ..).trans h.bound

lemma dn (h : Stamp k f x C) (hk : 1 ≤ k) : ‖fderiv ℝ f x‖ ≤ C :=
  (fderiv_le_jnorm hk).trans h.bound

lemma d (h : Stamp (k + 1) f x C) : Stamp k (fderiv ℝ f) x C :=
  ⟨h.cd.fderiv_right (by simp), jnorm_fderiv_le.trans h.bound⟩

lemma const (a : F) : Stamp k (fun _ => a) x ‖a‖ :=
  ⟨contDiffAt_const, (jnorm_const ..).le⟩

lemma self (x : E) : Stamp k (fun y => y) x (max 1 ‖x‖) := by
  cases k with
  | zero => exact ⟨contDiffAt_id, jnorm_zero.le.trans (le_max_right ..)⟩
  | succ k =>
    refine ⟨contDiffAt_id, ?_⟩
    rw [jnorm_succ', funext (fun z : E => fderiv_fun_id (𝕜 := ℝ) (x := z)), jnorm_const]
    exact max_le (le_max_right ..) (ContinuousLinearMap.norm_id_le.trans (le_max_left ..))

lemma add (h : Stamp k f x C) (h' : Stamp k g x D) :
    Stamp k (fun y => f y + g y) x (C + D) :=
  ⟨h.cd.add h'.cd, (jnorm_add h.finite h'.finite).trans (add_le_add h.bound h'.bound)⟩

lemma sub (h : Stamp k f x C) (h' : Stamp k g x D) :
    Stamp k (fun y => f y - g y) x (C + D) :=
  ⟨h.cd.sub h'.cd, (jnorm_sub h.finite h'.finite).trans (add_le_add h.bound h'.bound)⟩

lemma prod {g : E → G} (h : Stamp k f x C) (h' : Stamp k g x D) :
    Stamp k (fun y => (f y, g y)) x (max C D) :=
  ⟨h.cd.prodMk h'.cd, (jnorm_prodMk h.finite h'.finite).le.trans
    (max_le_max h.bound h'.bound)⟩

lemma fst {g : E → F × G} (h : Stamp k g x C) :
    Stamp k (fun y => (g y).1) x C :=
  ⟨h.cd.fst, (max_le_iff.mp ((jnorm_prod h.finite).ge.trans h.bound)).1⟩

lemma snd {g : E → F × G} (h : Stamp k g x C) :
    Stamp k (fun y => (g y).2) x C :=
  ⟨h.cd.snd, (max_le_iff.mp ((jnorm_prod h.finite).ge.trans h.bound)).2⟩

lemma scale (h : Stamp k f x C) (a : ℝ) :
    Stamp k (fun y => a • f y) x (|a| * C) :=
  ⟨contDiffAt_const.smul h.cd, (jnorm_const_smul a h.finite).le.trans
    (mul_le_mul_of_nonneg_left h.bound (norm_nonneg _))⟩

lemma smul {g : E → ℝ} (h : Stamp k g x C) (h' : Stamp k f x D) :
    Stamp k (fun y => g y • f y) x (2 ^ k * C * D) :=
  ⟨h.cd.smul h'.cd, (jnorm_smul h.finite h'.finite).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h.bound (by positivity)) h'.bound
      (jnorm_nonneg ..) (mul_nonneg (by positivity) h.nonneg))⟩

lemma comp {g : F → G} (h : Stamp k g (f x) C) (h' : Stamp k f x D) :
    Stamp k (fun y => g (f y)) x (k.factorial * C * (max 1 D)^k) := by
  refine ⟨h.cd.comp x h'.cd, (jnorm_comp h.finite h'.finite).trans ?_⟩
  have hlo := zero_le_one.trans (le_max_left 1 (jnorm k f x))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.bound (Nat.cast_nonneg _))
    (pow_le_pow_left₀ hlo (max_le_max le_rfl h'.bound) _)
    (pow_nonneg hlo _) (mul_nonneg (Nat.cast_nonneg _) h.nonneg)

lemma post (h : Stamp k f x C) (L : F →L[ℝ] G) :
    Stamp k (fun y => L (f y)) x (‖L‖ * C) :=
  ⟨L.contDiff.contDiffAt.comp _ h.cd, (jnorm_clm_comp L h.finite).trans
    (mul_le_mul_of_nonneg_left h.bound (norm_nonneg _))⟩

lemma pre (L : G →L[ℝ] E) {y : G} (h : Stamp k f (L y) C) :
    Stamp k (fun z => f (L z)) y (max 1 ‖L‖ ^ k * C) :=
  ⟨h.cd.comp _ L.contDiff.contDiffAt, (jnorm_comp_clm L h.finite).trans
    (mul_le_mul_of_nonneg_left h.bound
      (pow_nonneg (zero_le_one.trans (le_max_left ..)) _))⟩

lemma trans (a : E) (h : Stamp k f (a + x) C) :
    Stamp k (fun y => f (a + y)) x C :=
  ⟨h.cd.comp _ (contDiffAt_const.add contDiffAt_id),
    (jnorm_comp_add_left _ _ _ _).le.trans h.bound⟩

lemma pre_small (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1) {y : G} (h : Stamp k f (L y) C) :
    Stamp k (fun z => f (L z)) y C :=
  (h.pre L).mono (by rw [max_eq_left hL, one_pow, one_mul])

lemma right {g : G × E → F} {y : G} (h : Stamp k g (y, x) C) :
    Stamp k (fun z => g (y, z)) x C := by
  let L := ContinuousLinearMap.inr ℝ G E
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]; change ‖((0:G), z)‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have e z : (y, (0:E)) + L z = (y, z) := Prod.ext (add_zero _) (zero_add _)
  exact (pre_small L hl (trans (y, 0) ((e x).symm ▸ h))).congr
    (Eventually.of_forall fun z => congrArg g (e z).symm)

end Stamp

lemma stamp_mvt {k : ℕ} {C : ℝ} {f : E → F} {s : Set E} {x y : E}
    (hk : 1 ≤ k) (hs : Convex ℝ s) (h : ∀ z ∈ s, Stamp k f z C) (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (h z hz).diff)
    (fun z hz => (h z hz).dn hk) hx hy

end

/-! ## Optical inputs -/

open WGeo.Yard (time dome)
open WGeo.Ray (FlowTheory height EarlyMark Point pack Space)

/-- Packets of estimates taken from the ray-geometry side. -/
class Sunny [Request] [Design] [Scene] [Pace] [Yard] [UIdx] : Prop where
  setup : Yard.Setup
  good : Ray.Good dome
  short : Ray.Estimates dome 1 4 (1/4) 4 height (1/1000)
  occupancy (a b : ℝ) (ht : |b - a| ≤ 2) (p q : Point)
    (hp : rad p.2 = 1) (hq : rad q.2 = 1) :
    Ray.Occupancy p q (Ray.flow dome .pos a b p) (Ray.flow dome .pos a b q) (b - a)
  cross (x : Ray.Args) (hx : x ∈ Ray.legs 4 (1/4) 4)
    (he : 1/4 ≤ |reQ (Ray.joint dome .pos x).1|) :
    ∃ c ≤ height, Ray.Cross (Ray.joint dome .pos) x (K + 2) c
  rate : ∃ L, Ray.Rates dome Yard.span L
  returns : Ray.Returns dome Yard.span
  test : Ray.EarlyTest dome

section

variable [Request] [Design] [Scene] [Pace] [Yard]

theorem ev_sunny [Sparse] [YardOK] [YardOptics] [FlowTheory] [Ray.ShortTheory] [Ray.CrossTheory] :
    Ev Sunny := by
  have h := YardOptics.circ
  obtain ⟨_, _, hr⟩ := h.rates
  obtain ⟨B, _, hb⟩ := h.close.short 4 (1/4) 4 (by norm_num)
  obtain ⟨C, _, hc⟩ := h.close.crossing (K + 2) 4 (1/4) 4 (by norm_num) (1/4) (by norm_num)
  filter_upwards [YardOK.setup, h.close.good, hb (1/1000) (by norm_num), height_huge B,
    h.close.occupancy, hc, height_huge C, hr, h.early] with i hs hg hj hB ho he hC hr ht
  exact {
    setup := hs
    good := hg
    short := ⟨fun s => (hj.flow s).mono hB, fun s => (hj.speed s).mono hB,
      hj.flow_err, hj.speed_err⟩
    occupancy := ho .pos
    cross := fun x hx hb => ⟨C, hC, he .pos x hx hb⟩
    rate := ⟨_, hr⟩
    returns := hr.toReturns
    test := ht
  }

/-! ## Short legs and scaling -/

variable [UIdx]

/-- Abbreviation: we use only the positive ray here. -/
abbrev trip := Ray.flow dome .pos
abbrev liftTrip := Ray.liftFlow dome .pos
abbrev jointTrip := Ray.joint dome .pos

section

omit [Request] [Design] [Scene] [Pace] [Yard] [UIdx]

lemma rad_mvt {n : ℕ} {f : ℝ → V n} {a b C : ℝ} (f' : ℝ → V n)
    (h : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ uIcc a b, rad (f' t) ≤ C) :
    rad (f b - f a) ≤ C * |b-a| := by
  let x := f b - f a
  let L := (dotProductBilin ℝ ℝ x).toContinuousLinearMap
  have h' := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (L.hasFDerivAt.comp_hasDerivAt _ (h t ht)).hasDerivWithinAt)
    (fun t ht => (abs_dotProduct_le x _).trans
      (mul_le_mul_of_nonneg_left (hb t ht) (rad_nonneg _)))
    left_mem_uIcc right_mem_uIcc
  rw [Function.comp_apply, Function.comp_apply, ← map_sub, mul_assoc] at h'
  rcases (rad_nonneg x).eq_or_lt with hx|hx
  · exact hx.ge.trans (mul_nonneg
      ((rad_nonneg _).trans (hb a left_mem_uIcc)) (abs_nonneg _))
  · apply le_of_mul_le_mul_left _ hx
    change rad x * rad x ≤ _
    rw [← sq, rad_sq]
    exact (le_abs_self _).trans h'

lemma nonzero_of_unit {p : V 3} (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ zero_lt_one)

lemma sph (q : S3) : rad q.1 = 1 := rad_eq_one.mpr q.2

lemma rad_tri {n : ℕ} (x y z : V n) :
    rad (x - z) ≤ rad (x - y) + rad (y - z) :=
  (sub_add_sub_cancel x y z) ▸ rad_add_le (x-y) (y-z)

lemma rad_step {n : ℕ} (x y : V n) :
    rad y ≤ rad x + rad (y - x) := by
  rw [← sub_le_iff_le_add']
  exact rad_sub_rad_le y x

/-- Normalization difference paid at the second radius. -/
lemma dir_pair {n : ℕ} (x y : V n) :
    rad y * rad (dir x - dir y) ≤ 2 * rad (x - y) := by
  have hx : rad (dir x) ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    · exact (rad_dir h).le
  have e : rad y • (dir x - dir y) = x - y + (rad y - rad x) • dir x := by
    rw [smul_sub, sub_smul, rad_smul_dir, rad_smul_dir]
    abel
  have := rad_add_le (x-y) ((rad y - rad x) • dir x)
  rw [← e, rad_smul, abs_of_nonneg (rad_nonneg _), rad_smul, abs_sub_comm] at this
  have h : |rad x - rad y| * rad (dir x) ≤ rad (x-y) :=
    (mul_le_of_le_one_right (abs_nonneg _) hx).trans (abs_rad_sub_rad_le x y)
  rarith [this, h]

lemma pack_big {z w : Point} {B : ℝ}
    (hx : rad (z.1.1 - w.1.1) ≤ B) (hp : rad (z.2 - w.2) ≤ B) :
    ‖pack z - pack w‖ ≤ B := by
  rw [Prod.norm_def]
  exact max_le ((norm_le_rad _).trans hx) ((norm_le_rad _).trans hp)

private lemma unit_band {z : Point} (hz : rad z.2 = 1) :
    Ray.band (1/4) 4 (pack z) :=
  ⟨(sph z.1).symm ▸ (show (1:ℝ) ∈ Icc (1/4) 4 from ⟨by norm_num, by norm_num⟩),
    hz.symm ▸ (show (1:ℝ) ∈ Icc (1/4) 4 from ⟨by norm_num, by norm_num⟩)⟩

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def sndMap (L : F →L[ℝ] F) : E × F →L[ℝ] E × F :=
  (ContinuousLinearMap.id ℝ E).prodMap L

private lemma norm_sndMap {C : ℝ} {L : F →L[ℝ] F} (hc : 1 ≤ C) (hl : ‖L‖ ≤ C) :
    ‖sndMap (E := E) L‖ ≤ C := by
  have hc0 := zero_le_one.trans hc
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 (fun x => ?_)
  rw [Prod.norm_def]
  exact max_le ((norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hc))
    ((L.le_opNorm x.2).trans (mul_le_mul hl (norm_snd_le _) (norm_nonneg _) hc0))

end

private def dil (r : ℝ) : Space →L[ℝ] Space :=
  sndMap (r • ContinuousLinearMap.id ℝ _)

private def dilate (r : ℝ) : Ray.Args →L[ℝ] Ray.Args :=
  sndMap (sndMap (dil r))

private lemma dil_le (r : ℝ) : ‖dil r‖ ≤ max 1 |r| := by
  unfold dil
  apply norm_sndMap (le_max_left ..)
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (le_max_right ..)

private lemma dilate_le (r : ℝ) : ‖dilate r‖ ≤ max 1 |r| :=
  norm_sndMap (le_max_left ..) (norm_sndMap (le_max_left ..) (dil_le r))

end

variable [Sunny] [FlowTheory]

lemma trip_ne (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    (trip a b p).2 ≠ 0 := Sunny.good.flow_ne _ _ _ hp

lemma trip_comp (a b c : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    trip b c (trip a b p) = trip a c p :=
  Sunny.good.flow_comp _ _ _ _ hp

lemma trip_cancel (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    trip b a (trip a b p) = p :=
  Sunny.good.flow_cancel _ _ _ hp

lemma trip_smul (a b : ℝ) (q : S3) {p : V 3} (hp : p ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    trip a b (q, r • p) = ((trip a b (q, p)).1, r • (trip a b (q, p)).2) :=
  Sunny.good.flow_smul _ _ _ (p := (q,p)) hp hr

lemma trip_dir (a b : ℝ) {z : Point} (hz : z.2 ≠ 0) :
    trip a b z =
      ((trip a b (z.1, dir z.2)).1, rad z.2 • (trip a b (z.1, dir z.2)).2) := by
  rw [← trip_smul _ _ _ (nonzero_of_unit (rad_dir hz)) (rad_pos_iff.mpr hz), rad_smul_dir]

private lemma joint_pull (x : Ray.Args) (hx : x.2.2.2 ≠ 0) {r : ℝ} (hr : 0 < r) :
    jointTrip x = dil r (jointTrip (dilate r⁻¹ x)) := by
  let z := Ray.unpack x.2.2
  change pack (trip x.1 x.2.1 z) = dil r (pack (trip x.1 x.2.1 (z.1, r⁻¹ • z.2)))
  change z.2 ≠ 0 at hx
  rw [trip_smul _ _ _ hx (inv_pos.mpr hr)]
  exact Prod.ext rfl (smul_inv_smul₀ hr.ne' _).symm

private lemma velocity_unit (t : ℝ) {z : Point} (hz : rad z.2 = 1) :
    rad (Ray.field dome .pos t (pack z)).1 ≤ 11/10 ∧
    rad (Ray.field dome .pos t (pack z)).2 ≤ 1 := by
  have hv := nonzero_of_unit hz
  have e := (Sunny.short.speed_err .pos).norm
    (x := (t,t,pack z)) ⟨by rw [sub_self, abs_zero]; norm_num, unit_band hz⟩
  change ‖Ray.field dome .pos t (Ray.liftFlow dome .pos t t (pack z)) -
    Ray.field Ray.empty .pos t (Ray.liftFlow Ray.empty .pos t t (pack z))‖ ≤ _ at e
  rw [Ray.liftFlow_pack, Sunny.good.flow_self _ _ hv, Ray.liftFlow_pack,
    Ray.empty_good.flow_self _ _ hv, Ray.field_empty _ _ (Ray.pack_valid hv), Prod.norm_def,
    Prod.fst_sub, Prod.snd_sub] at e
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp e
  change ‖(Ray.field dome .pos t (pack z)).1 -
    Ray.frame z.1.1 (Sense.pos.val • dir z.2)‖ ≤ _ at h₁
  constructor
  · refine (rad_step (Ray.frame z.1.1 (Sense.pos.val • dir z.2)) _).trans ?_
    rw [Ray.rad_frame, Ray.rad_s_dir _ hv]
    have : rad ((Ray.field dome .pos t (pack z)).1 -
        Ray.frame z.1.1 (Sense.pos.val • dir z.2)) ≤ 2/1000 := by toll [h₁]
    rarith [this]
  · rw [sub_zero] at h₂
    toll [h₂]

lemma trip_velocity (t : ℝ) {z : Point} (hz : z.2 ≠ 0) :
    rad (Ray.field dome .pos t (pack z)).1 ≤ 11/10 ∧
    rad (Ray.field dome .pos t (pack z)).2 ≤ rad z.2 := by
  let u := (z.1, dir z.2)
  have hu : rad u.2 = 1 := rad_dir hz
  have h := velocity_unit t hu
  have hr := rad_pos_iff.mpr hz
  have eq : pack z = ((pack u).1, rad z.2 • (pack u).2) :=
    Prod.ext rfl (rad_smul_dir z.2).symm
  rw [eq, Sunny.good.field_smul _ _ (Ray.pack_valid (nonzero_of_unit hu)) hr]
  refine ⟨h.1, ?_⟩
  rw [rad_smul, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le h.2

lemma trip_energy (a : ℝ) (z : Point) (hz : z.2 ≠ 0) :
    let e := fun t => rad (trip a t z).2
    ContDiff ℝ 1 e ∧ ∀ t, |deriv e t| ≤ e t := by
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun t => ?_
    refine (contDiffAt_rad (trip_ne a t hz)).comp (f := fun s => (trip a s z).2) t ?_
    have h : ContDiffAt ℝ 1 (fun s => jointTrip (a,s,pack z)) t :=
      (Sunny.good.cd_joint _ _ _ (Ray.pack_valid hz)).comp
        (f := fun s => (a,s,pack z)) t
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    exact h.snd.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      without_expected_type
        congrArg (Prod.snd : Space → V 3) (Ray.liftFlow_pack dome .pos a s z).symm)
  · intro t
    have hn := trip_ne a t hz
    have d := (differentiableAt_rad hn).hasFDerivAt.comp_hasDerivAt t
      (Sunny.good.flow_snd_deriv .pos a t hz)
    change HasDerivAt (fun t => rad (trip a t z).2) _ _ at d
    rw [d.deriv, fderiv_rad hn]
    refine (abs_dotProduct_le ..).trans ?_
    rw [rad_dir hn, one_mul]
    exact (trip_velocity t hn).2

lemma trip_chord (a t s : ℝ) {z : Point} (hz : z.2 ≠ 0) :
    rad ((trip a t z).1.1 - (trip a s z).1.1) ≤ 11/10 * |t - s| :=
  rad_mvt _ (fun u _ => Sunny.good.flow_fst_deriv _ a u hz)
    (fun u _ => (trip_velocity u (trip_ne a u hz)).1)

private lemma mom_error_unit {a b : ℝ} (ht : |b-a| ≤ 4) {z : Point} (hz : rad z.2 = 1) :
    |rad (trip a b z).2 - 1| ≤ 1/10 := by
  have h := (Sunny.short.flow_err .pos).norm
    (x := (a,b,pack z)) ⟨ht, unit_band hz⟩
  change ‖Ray.liftFlow dome .pos a b (pack z) -
    Ray.liftFlow Ray.empty .pos a b (pack z)‖ ≤ _ at h
  rw [Ray.liftFlow_pack, Ray.liftFlow_pack, Ray.flow_empty _ _ _ (nonzero_of_unit hz)] at h
  have hp : ‖(trip a b z).2 - z.2‖ ≤ 1/1000 := without_expected_type (norm_snd_le _).trans h
  have herr : |rad (trip a b z).2 - rad z.2| ≤ 1/10 :=
    (abs_rad_sub_rad_le ..).trans (by toll [hp])
  rwa [hz] at herr

lemma short_ratio {a b : ℝ} (ht : |b-a| ≤ 4) {z : Point} (hz : z.2 ≠ 0) :
    9/10 * rad z.2 ≤ rad (trip a b z).2 ∧ rad (trip a b z).2 ≤ 11/10 * rad z.2 := by
  rw [trip_dir a b hz, rad_smul, abs_of_nonneg (rad_nonneg _)]
  have ⟨h₁,h₂⟩ := abs_le.mp (mom_error_unit ht (z := (z.1, dir z.2)) (rad_dir hz))
  have hp := rad_nonneg z.2
  constructor <;> rarith [h₁ * hp, h₂ * hp]

private lemma short_move_unit {a b : ℝ} (ht : |b-a| ≤ 4) {z w : Point}
    (hz : rad z.2 = 1) (hw : rad w.2 = 1) :
    rad (((trip a b z).1.1 - (trip a b w).1.1) - (z.1.1 - w.1.1)) ≤
      2 * (height * ‖pack z - pack w‖) * |b-a| := by
  let f := fun s => (trip a s z).1.1 - (trip a s w).1.1
  have e : f a = z.1.1 - w.1.1 := by
    unfold f trip
    rw [Sunny.good.flow_self _ _ (nonzero_of_unit hz),
      Sunny.good.flow_self _ _ (nonzero_of_unit hw)]
  rw [← e]
  refine rad_mvt (f := f)
    _ (fun s _ => (Sunny.good.flow_fst_deriv .pos a s (nonzero_of_unit hz)).sub
      (Sunny.good.flow_fst_deriv .pos a s (nonzero_of_unit hw))) ?_
  intro s hs
  have h := (Sunny.short.speed .pos).leg_lip
    ((abs_sub_left_of_mem_uIcc hs).trans ht) (unit_band hz) (unit_band hw)
  unfold Ray.speed Ray.joint at h
  rw [Ray.liftFlow_pack, Ray.liftFlow_pack] at h
  exact (Toll.charge4 _).2.trans
    (mul_le_mul_of_nonneg_left (without_expected_type (norm_fst_le _).trans h) zero_le_two)

omit [FlowTheory] in
private lemma short_mom_unit {a b : ℝ} (ht : |b-a| ≤ 4) {z w : Point}
    (hz : rad z.2 = 1) (hw : rad w.2 = 1) :
    rad ((trip a b z).2 - (trip a b w).2) ≤ 2 * (height * ‖pack z - pack w‖) := by
  have h := (Sunny.short.flow .pos).leg_lip ht (unit_band hz) (unit_band hw)
  unfold Ray.joint at h
  rw [Ray.liftFlow_pack, Ray.liftFlow_pack] at h
  exact (Toll.charge3 _).2.trans
    (mul_le_mul_of_nonneg_left (without_expected_type (norm_snd_le _).trans h) zero_le_two)

variable [Bright]

lemma short_move {a b : ℝ} (ht : |b-a| ≤ 4) {z w : Point}
    (hz : z.2 ≠ 0) (hw : w.2 ≠ 0) :
    rad (((trip a b z).1.1 - (trip a b w).1.1) - (z.1.1 - w.1.1)) ≤
      2 * height * max (rad (z.1.1 - w.1.1)) (rad (dir z.2 - dir w.2)) * |b-a| := by
  rw [trip_dir a b hz, trip_dir a b hw]
  refine (short_move_unit ht (z := (z.1,dir z.2)) (w := (w.1,dir w.2))
    (rad_dir hz) (rad_dir hw)).trans ?_
  toll [pack_big (z := (z.1,dir z.2)) (w := (w.1,dir w.2)) (le_max_left ..) (le_max_right ..)]

lemma short_mom {a b : ℝ} (ht : |b-a| ≤ 4) {z w : Point}
    (hz : z.2 ≠ 0) (hw : w.2 ≠ 0) :
    rad ((trip a b z).2 - (trip a b w).2) ≤
      height ^ 2 * max (rad w.2 * rad (z.1.1 - w.1.1)) (rad (z.2 - w.2)) := by
  rw [trip_dir a b hz, trip_dir a b hw]
  let z' := (z.1, dir z.2)
  let w' := (w.1, dir w.2)
  have hz' : rad z'.2 = 1 := rad_dir hz
  have hw' : rad w'.2 = 1 := rad_dir hw
  change rad (rad z.2 • (trip a b z').2 - rad w.2 • (trip a b w').2) ≤ _
  refine (rad_tri _ (rad w.2 • (trip a b z').2) _).trans ?_
  rw [← sub_smul, ← smul_sub, rad_smul, rad_smul, abs_of_nonneg (rad_nonneg _)]
  toll [short_mom_unit ht hz' hw',
    (short_ratio ht (nonzero_of_unit hz')).2, hz',
    abs_rad_sub_rad_le z.2 w.2, dir_pair z.2 w.2,
    pack_big (z := z') (w := w') (le_max_left ..) (le_max_right ..)]

lemma short_pos {a b : ℝ} (ht : |b-a| ≤ 4) {z w : Point}
    (hz : z.2 ≠ 0) (hw : w.2 ≠ 0) :
    rad ((trip a b z).1.1 - (trip a b w).1.1) ≤
      height ^ 2 * max (rad (z.1.1 - w.1.1)) (rad (dir z.2 - dir w.2) * |b-a|) := by
  refine (rad_step (z.1.1-w.1.1) _).trans ?_
  toll [ht, short_move ht hz hw]

lemma short_horizontal {a b : ℝ} (ht : |b-a| ≤ 4) (q q' : S3) {p : V 3} (hp : p ≠ 0) :
    rad ((trip a b (q, p)).1.1 - (trip a b (q', p)).1.1) ≤ height ^ 2 * rad (q.1-q'.1) := by
  refine (short_pos ht hp hp).trans ?_
  simp only [sub_self, rad_zero, zero_mul, max_eq_left (rad_nonneg _), le_rfl]

/-! ## Higher regularity on short legs ending near poles

Near each leg of interest we also need smoothness to high orders,
except at an initial wall where we can use a smooth continuation
from one side, together with actual C² regularity.

We scale from unit momentum. Costs of these estimates are not
tight; we will only need bounded powers of the height, even on
the very long compositions.
-/

omit [FlowTheory] [Bright] in
private lemma short_fill_unit (x : Ray.Args) (hx : x ∈ Ray.legs 4 (1/4) 4)
    (he : 1/4 ≤ |reQ (jointTrip x).1|) :
    ContDiffAt ℝ 2 jointTrip x ∧ ∃ F : Ray.Args → Space, Stamp (K+2) F x height ∧
      ∀ᶠ y in 𝓝 x, (Ray.wall x = 0 → 0 ≤ Ray.wall y) → jointTrip y = F y := by
  obtain ⟨c, hc, h⟩ := Sunny.cross x hx he
  refine ⟨h.cd, ?_⟩
  by_cases hw : Ray.wall x = 0
  · obtain ⟨F, hd, hj, hg⟩ := h.side .pos
    refine ⟨F, ⟨hd, hj.trans hc⟩, hg.mono fun y hy hw' => ?_⟩
    exact (hy (mul_nonneg zero_le_one (hw' hw))).1
  · exact ⟨jointTrip, ⟨(h.off hw).1, (h.off hw).2.trans hc⟩, Eventually.of_forall fun _ _ => rfl⟩

lemma short_fill (x : Ray.Args) (ht : |x.2.1 - x.1| ≤ 4)
    (hq : rad x.2.2.1 ∈ Icc (1/4) 4)
    (hp : rad x.2.2.2 ∈ Icc (height ^ 7)⁻¹ (height ^ 7))
    (he : 1/4 ≤ |reQ (jointTrip x).1|) :
    ContDiffAt ℝ 2 jointTrip x ∧ ∃ F : Ray.Args → Space, Stamp (K+2) F x (bill 1) ∧
      ∀ᶠ y in 𝓝 x, (Ray.wall x = 0 → 0 ≤ Ray.wall y) → jointTrip y = F y := by
  let r := rad x.2.2.2
  change r ∈ Icc _ _ at hp
  have hr : 0 < r := by toll [hp.1]
  have hv := rad_pos_iff.mp hr
  have hu : rad ((dilate r⁻¹ x).2.2.2) = 1 := rad_dir hv
  rw [joint_pull x hv hr] at he
  obtain ⟨hd, F, hs, hg⟩ := short_fill_unit (dilate r⁻¹ x)
    ⟨ht, hq, by rw [hu]; exact ⟨by norm_num, by norm_num⟩⟩ he
  have e : jointTrip =ᶠ[𝓝 x] fun y => dil r (jointTrip (dilate r⁻¹ y)) :=
    (continuous_snd.snd.snd.continuousAt.eventually_ne hv).mono (fun y hy => joint_pull y hy hr)
  refine ⟨?_, fun y => dil r (F (dilate r⁻¹ y)), ?_, ?_⟩
  · exact ((dil r).contDiff.contDiffAt.comp x
      (hd.comp x (dilate r⁻¹).contDiff.contDiffAt)).congr_of_eventuallyEq e
  · refine ((hs.pre _).post _).mono ?_
    toll [hp.1, hp.2, dil_le r, dilate_le r⁻¹, abs_of_pos hr, abs_inv r]
  · filter_upwards [e, (dilate r⁻¹).continuous.continuousAt.eventually hg]
      with y hy hg' hw
    exact hy.trans (congrArg (dil r) (hg' hw))

lemma short_smooth {a b : ℝ} (ht : |b-a| ≤ 4) (x : Space)
    (hq : rad x.1 ∈ Icc (1/4) 4)
    (hp : rad x.2 ∈ Icc (height ^ 7)⁻¹ (height ^ 7))
    (hw : reQ x.1 ≠ 0)
    (he : 1/4 ≤ |reQ (liftTrip a b x).1|) :
    Stamp (K+2) (liftTrip a b) x (bill 1) := by
  obtain ⟨_, F, h, heq⟩ := short_fill (a,b,x) ht hq hp he
  have h' : Stamp (K+2) jointTrip (a,b,x) (bill 1) :=
    h.congr (heq.mono fun y hy => hy (fun h => (hw h).elim))
  exact h'.right.right

end

/-! ## The return locations -/

open WGeo.Ray (frame coframe)

lemma sph_ne (q : S3) : q.1 ≠ 0 := rad_pos_iff.mp ((sph q).symm ▸ zero_lt_one)

lemma rad_im_le (v : V 4) : rad (imQ v) ≤ rad v := by
  refine Real.sqrt_le_sqrt ?_
  have := dot_packQ (imQ v) (imQ v) (reQ v) (reQ v)
  rw [packQ_imQ_reQ] at this
  exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans this.ge

lemma abs_re_le (v : V 4) : |reQ v| ≤ rad v :=
  (norm_le_pi_norm v 3).trans (norm_le_rad v)

lemma rad_coframe_le (q : S3) (v : V 4) : rad (coframe q.1 v) ≤ rad v := by
  rw [coframe, q.2, inv_one, one_smul]
  refine (rad_im_le _).trans ?_
  rw [rad, dot_mulQ, dot_conjQ, q.2, mul_one, rad]

def Vertex (q : S3) : Prop := q = 1 ∨ q = -1

lemma vertex_pole (a : Bool) : Vertex (pole a) := by
  cases a
  · exact .inl rfl
  · exact .inr rfl

lemma Vertex.re {q : S3} (h : Vertex q) : |reQ q.1| = 1 := by
  rcases h with rfl | rfl
  · exact abs_one
  · change |(-1:ℝ)| = _
    rw [abs_neg, abs_one]

lemma Vertex.im {q : S3} (h : Vertex q) : imQ q.1 = 0 := by
  rcases h with rfl | rfl
  · exact S3.xyz_one
  · change -S3.xyz 1 = 0
    rw [S3.xyz_one, neg_zero]

lemma Vertex.away {q : S3} (h : Vertex q) (v : V 4) :
    1 ≤ |reQ v| + rad (v - q.1) := by
  nth_rw 1 [← h.re]
  have he : reQ (v-q.1) = reQ v - reQ q.1 := rfl
  rw [← sub_le_iff_le_add']
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_sub_comm, ← he]
  exact abs_re_le _

/-- Endpoint vertex, for passage between marks. -/
def turn (i j : ℤ) (q : S3) : S3 := if (j - i) % 2 = 0 then q else -q

lemma Vertex.turn {q : S3} (h : Vertex q) (i j : ℤ) : Vertex (turn i j q) := by
  unfold Optic.turn
  split
  · exact h
  · rcases h with rfl | rfl
    · exact .inr rfl
    · exact .inl (Subtype.ext (neg_neg (1:S3).1))

section

variable [Request] [Design] [Scene] [Pace] [Yard] [UIdx]

abbrev dTrip (a b : ℝ) (x : Space) : Space →L[ℝ] Space :=
  fderiv ℝ (liftTrip a b) x

abbrev bend := Ray.mark dome

variable [Sunny]

section

variable [FlowTheory]

lemma dTrip_tan (a b : ℝ) {x : Space} (hx : x ∈ Ray.valid) (v : Space) :
    HasTan x v (liftTrip a b) (dTrip a b x v) :=
  HasTan.of_diff (Sunny.good.diff_liftFlow _ _ _ hx)

lemma dTrip_perp (a b : ℝ) {x : Space} (hx : x ∈ Ray.valid) (v : Space) :
    (dTrip a b x v).1 ⬝ᵥ (liftTrip a b x).1 = 0 := by
  have h := (dTrip_tan a b hx v).fst
  have hh := Ray.tan_eq (h.dot h) (HasTan.const _ _ 1)
    (Eventually.of_forall fun y => (trip a b (Ray.unpack y)).1.2)
  rw [dotProduct_comm (liftTrip a b x).1] at hh
  rarith [hh]

lemma dTrip_frame (a b : ℝ) {x : Space} (hx : x ∈ Ray.valid) (v : Space) :
    frame (liftTrip a b x).1 (coframe (liftTrip a b x).1 (dTrip a b x v).1) =
      (dTrip a b x v).1 :=
  Ray.frame_coframe (sph_ne _) (dTrip_perp _ _ hx v)

end

lemma bend_ne [FlowTheory] (i j : ℤ) {p : V 3} (hp : p ≠ 0) :
    bend i j p ≠ 0 :=
  trip_ne _ _ (p := (1,p)) hp

lemma bend_smul [FlowTheory] (i j : ℤ) {p : V 3} (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    bend i j (r • p) = r • bend i j p :=
  without_expected_type congrArg Prod.snd (trip_smul (time i) (time j) 1 hp hr)

variable [Bright]
  {i j : ℤ} {q : S3} {p : V 3}

lemma reaches (hi : EarlyMark i) (hj : EarlyMark j) (hq : Vertex q) (hp : p ≠ 0) :
    trip (time i) (time j) (q,p) = (turn i j q, bend i j p) :=
  Sunny.returns.ray (early_span hi) (early_span hj) q hq p hp

lemma lift_reaches (hi : EarlyMark i) (hj : EarlyMark j) (hq : Vertex q) (hp : p ≠ 0) :
    liftTrip (time i) (time j) (q.1,p) = ((turn i j q).1, bend i j p) :=
  (Ray.liftFlow_pack dome .pos _ _ (q,p)).trans (congrArg pack (reaches hi hj hq hp))

lemma bend_smooth (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (bend i j) p :=
  Sunny.returns.smooth (early_span hi) (early_span hj) p hp

lemma bend_tan (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) (v : V 3) :
    HasTan p v (bend i j) (fderiv ℝ (bend i j) p v) :=
  HasTan.of_diff ((bend_smooth hi hj hp).differentiableAt (by simp))

variable [FlowTheory]

lemma bend_cancel (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) :
    bend j i (bend i j p) = p :=
  (Sunny.returns.cocycle (early_span hi) (early_span hj) (early_span hi) p hp).trans
    (without_expected_type congrArg Prod.snd (Sunny.good.flow_self .pos (time i) (p := (1,p)) hp))

lemma dbend_cancel (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) (v : V 3) :
    fderiv ℝ (bend j i) (bend i j p) (fderiv ℝ (bend i j) p v) = v :=
  Ray.tan_eq ((bend_tan hi hj hp _).comp (bend_tan hj hi (bend_ne _ _ hp) _)) (HasTan.id _ _)
    ((eventually_ne_nhds hp).mono fun _ h => bend_cancel hi hj h)

lemma dTrip_bend (hi : EarlyMark i) (hj : EarlyMark j) (hq : Vertex q) (hp : p ≠ 0) (v : V 3) :
    dTrip (time i) (time j) (q.1,p) (0,v) = (0, fderiv ℝ (bend i j) p v) :=
  Ray.tan_eq (((HasTan.const _ _ q.1).prod (HasTan.id p v)).comp
      (dTrip_tan _ _ ⟨sph_ne q,hp⟩ _))
    ((HasTan.const _ _ (turn i j q).1).prod (bend_tan hi hj hp _))
    ((eventually_ne_nhds hp).mono fun _ h => lift_reaches hi hj hq h)

/--
Returning ray: the position block of the differential is a transpose,
using the momentum map in reverse (this formula allows arbitrary
variation of the initial position, before radial projection).
-/
lemma bend_pairing (hi : EarlyMark i) (hj : EarlyMark j) (hq : Vertex q) (hp : p ≠ 0)
    (w : Space) (v : V 3) :
    v ⬝ᵥ coframe (turn i j q).1 (dTrip (time i) (time j) (q.1,p) w).1 =
      fderiv ℝ (bend j i) (bend i j p) v ⬝ᵥ coframe q.1 w.1 := by
  have de := dbend_cancel hj hi (bend_ne i j hp) v
  rw [bend_cancel hi hj hp] at de
  let u : Space := (0, fderiv ℝ (bend j i) (bend i j p) v)
  have du : dTrip (time i) (time j) (q.1,p) u = (0,v) :=
    (dTrip_bend hi hj hq hp _).trans (congrArg _ de)
  have h : Ray.dtaut (liftTrip (time i) (time j) (q.1,p))
      (dTrip _ _ _ u) (dTrip (time i) (time j) (q.1,p) w) = Ray.dtaut (q.1,p) u w :=
    Sunny.good.dtaut_liftFlow _ _ _ ⟨sph_ne q,hp⟩ u w
  rw [du, lift_reaches hi hj hq hp, Ray.dtaut_vertical] at h
  exact h.trans (Ray.dtaut_vertical ..)

omit [FlowTheory] in
lemma bend_red (hi : EarlyMark i) (hj : EarlyMark j) (hle : i ≤ j) (hp : p ≠ 0) :
    rad (bend i j p) ≤ rad p * Real.exp (-(sigma * (time j - time i))) := by
  obtain ⟨_, h⟩ := Sunny.rate
  refine (h.energy (early_span hi) (early_span hj) hle p hp).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (rad_nonneg _))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (show (-1.001:ℝ) ≤ -1 by norm_num)
    (mul_nonneg Bright.slow.1.le (sub_nonneg.mpr (time_mono hle)))).trans
      (neg_one_mul _).le

omit [FlowTheory] [Bright] [Sunny] [Request] [Design] [Scene] [Pace] [Yard] [UIdx] in
lemma band_dir (hp : p ≠ 0) : Ray.InBand (dir p) := by
  unfold Ray.InBand
  rw [rad_dir hp]
  norm_num

omit [Bright] in
lemma bend_upper (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) :
    rad (bend i j p) ≤ height * rad p := by
  have h : rad (bend i j (dir p)) ≤ height := Sunny.test.size hi hj _ (band_dir hp)
  unfold dir at h
  have hr := rad_pos_iff.mpr hp
  rw [bend_smul _ _ hp (inv_pos.mpr hr), rad_smul, abs_of_pos (inv_pos.mpr hr)] at h
  rwa [inv_mul_le_iff₀ hr, mul_comm (rad p)] at h

lemma bend_lower (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) :
    rad p ≤ height * rad (bend i j p) := by
  nth_rw 1 [← bend_cancel hi hj hp]
  exact bend_upper hj hi (bend_ne i j hp)

lemma dbend_smul (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (bend i j) (r • p) = fderiv ℝ (bend i j) p := by
  refine ContinuousLinearMap.ext fun v => ?_
  let L := r • ContinuousLinearMap.id ℝ (V 3)
  have h : fderiv ℝ (bend i j) (r • p) (r • v) = r • fderiv ℝ (bend i j) p v :=
    Ray.tan_eq (((HasTan.id p v).clm L).comp
      (bend_tan hi hj (smul_ne_zero hr.ne' hp) (r • v))) ((bend_tan hi hj hp v).clm L)
      ((eventually_ne_nhds hp).mono (fun _ hy => bend_smul i j hy hr))
  rw [map_smul] at h
  rw [← inv_smul_smul₀ hr.ne' (fderiv ℝ _ _ v), h, inv_smul_smul₀ hr.ne']

lemma dbend_le (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) :
    ‖fderiv ℝ (bend i j) p‖ ≤ height := by
  rw [← dbend_smul hi hj hp (inv_pos.mpr (rad_pos_iff.mpr hp))]
  exact Sunny.test.deriv hi hj _ (band_dir hp)

lemma dTrip_triangle (hi : EarlyMark i) (hj : EarlyMark j) (hq : Vertex q) (hp : p ≠ 0)
    {B : ℝ} (hB : height ^ 2 ≤ B) :
    Flight.Triangle B (dTrip (time i) (time j) (q.1,p)) := by
  constructor
  · intro w
    let y := (dTrip (time i) (time j) (q.1,p) w).1
    let v := coframe (turn i j q).1 y
    have e := dTrip_frame (time i) (time j) (x := (q.1,p)) ⟨sph_ne q,hp⟩ w
    rw [lift_reaches hi hj hq hp] at e
    change frame (turn i j q).1 v = y at e
    have er : rad y = rad v := e ▸ Ray.rad_frame ..
    have h : rad v ^ 2 = _ := (rad_sq v).trans (bend_pairing hi hj hq hp w v)
    have h' := le_trans h.le (dotProduct_le ..)
    change ‖y‖ ≤ _
    toll [hB, er, h', (fderiv ℝ (bend j i) (bend i j p)).le_opNorm v,
      dbend_le hj hi (bend_ne i j hp), rad_coframe_le q w.1]
  · intro v
    rw [dTrip_bend hi hj hq hp]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (by toll [hB, dbend_le hi hj hp]) (norm_nonneg _))

lemma bend_lip (hi : EarlyMark i) (hj : EarlyMark j) (hp : p ≠ 0) {p' : V 3} (hp' : p' ≠ 0) :
    rad (bend i j p - bend i j p') ≤ height ^ 2 * rad (p-p') := by
  by_cases h : 0 ∈ segment ℝ p' p
  · have h' : 0 ∈ segment ℝ p p' := by rwa [segment_symm]
    have ha := norm_sub_le_of_mem_segment h'
    have hb := norm_sub_le_of_mem_segment h
    rw [zero_sub, norm_neg, norm_sub_rev] at ha
    rw [zero_sub, norm_neg] at hb
    toll [ha, hb, bend_upper hi hj hp, bend_upper hi hj hp', rad_sub_le (bend i j p) (bend i j p')]
  have hz : ∀ x ∈ segment ℝ p' p, x ≠ 0 := fun x hx e => h (e ▸ hx)
  have hle := (convex_segment p' p).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (bend_smooth hi hj (hz x hx)).differentiableAt (by simp))
    (fun x hx => dbend_le hi hj (hz x hx)) (left_mem_segment ..) (right_mem_segment ..)
  toll [hle]

end

/-! ## Chaining returns -/

/-- Absorb a term that costs half the left hand side. -/
lemma absorb {a b d : ℝ} (h : a ≤ b + d) (hd : d ≤ a / 2) : a ≤ 2 * b := by rarith [h, hd]

lemma rad_absorb {n : ℕ} {x y : V n} (h : rad (x - y) ≤ rad x / 2) :
    rad x ≤ 2 * rad y :=
  absorb (rad_step ..) h

private lemma pert_lower {n : ℕ} {x y : V n} (h : rad y ≤ rad x / 2) :
    rad x ≤ 2 * rad (x + y) :=
  absorb (by simpa using rad_sub_le (x+y) y) h

variable [Request] [Design] [Scene] [Pace] [UIdx]

private structure Hub (z : Point) : Prop where
  vertex : Vertex z.1
  band : rad z.2 ∈ Icc (height ^ 5)⁻¹ (height ^ 5)

variable [Bright]

private lemma Hub.ne {z : Point} (h : Hub z) : z.2 ≠ 0 :=
  rad_pos_iff.mp (by toll [h.band.1])

private lemma Hub.norm {z : Point} (h : Hub z) : ‖pack z‖ ≤ height ^ 5 := by
  rw [Prod.norm_def]
  exact max_le ((norm_le_rad z.1.1).trans (by toll [sph z.1])) ((norm_le_rad _).trans h.band.2)

private lemma Hub.spare {z : Point} (h : Hub z) (x : Space) (hx : ‖x‖ < (bill 2)⁻¹) :
    rad (pack z + x).2 ∈ Icc (height ^ 7)⁻¹ (height ^ 7) := by
  change rad (z.2+x.2) ∈ _
  constructor
  · have hlo := h.band.1
    have hd : rad x.2 ≤ rad z.2 / 2 := by toll [hlo, hx, norm_snd_le x]
    toll [pert_lower hd, hlo]
  · toll [rad_add_le z.2 x.2, hx, h.band.2, norm_snd_le x]

variable [Yard] [Sunny] [FlowTheory]

private lemma Hub.step {i j : ℤ} {z : Point} (h : Hub z)
    (hi : EarlyMark i) (hj : EarlyMark j) (ht : |time j - time i| ≤ 4)
    (x : Space) (hx : ‖x‖ < (bill 2)⁻¹) :
    Stamp (K+2) (liftTrip (time i) (time j)) (pack z + x) (bill 1) := by
  generalize hy : pack z + x = y
  have hp := hy ▸ h.spare x hx
  have e : y.1 - z.1.1 = x.1 := by rw [← hy]; exact add_sub_cancel_left _ _
  have hd : rad (y.1 - z.1.1) ≤ 2 * (bill 2)⁻¹ := by
    rw [e]; toll [hx, norm_fst_le x]
  have hsmall : rad (y.1 - z.1.1) ≤ 1/4 := by toll [hd]
  have hrad := abs_le.mp (abs_rad_sub_rad_le y.1 z.1.1)
  rw [sph] at hrad
  have hlo : 1/4 ≤ rad y.1 := by rarith [hrad.1, hsmall]
  have hn : y.1 ≠ 0 := rad_pos_iff.mp (by rarith [hlo])
  refine short_smooth ht _ ⟨hlo, by rarith [hrad.2, hsmall]⟩ hp ?_ ?_
  · exact abs_pos.mp (by rarith [h.vertex.away y.1, hsmall])
  · have he : rad ((Ray.unit y.1).1 - z.1.1) ≤ 4 * (bill 2)⁻¹ := by
      have ha := dir_pair y.1 z.1.1
      rw [sph, dir_eq (sph z.1), ← Ray.unit_val hn] at ha
      toll [ha, hd]
    have hw : y.2 ≠ 0 := rad_pos_iff.mp (by toll [hp.1])
    have hfar := short_horizontal ht (Ray.unit y.1) z.1 hw
    rw [reaches hi hj h.vertex hw] at hfar
    have hclose : rad ((liftTrip (time i) (time j) y).1 - (turn i j z.1).1) ≤ 1/4 :=
      hfar.trans (by toll [he])
    rarith [(h.vertex.turn i j).away (liftTrip (time i) (time j) y).1, hclose]

/--
Follow a chain of returns. `z` are the phase centers on the exact
marked ray. The price of controlling the whole map comes essentially
from the triangular bound, **not** multiplying short-piece bounds.
-/
private lemma chain (n : ℕ) (npos : 0 < n) (count : (n : ℝ) ≤ bill 2)
    (j : ℕ → ℤ) (z : ℕ → Point)
    (early : ∀ a, EarlyMark (j a))
    (hub : ∀ a, Hub (z a))
    (visit : ∀ a b, trip (time (j a)) (time (j b)) (z a) = z b)
    (step : ∀ a, |time (j (a+1)) - time (j a)| ≤ 4)
    (x : Space) (hx : ‖x‖ ≤ (bill 4)⁻¹) :
    Stamp K (liftTrip (time (j 0)) (time (j n))) (pack (z 0) + x) (bill 5) := by
  -- Coordinates around centers
  let F (a b : ℕ) (v : Space) :=
    liftTrip (time (j a)) (time (j b)) (pack (z a) + v) - pack (z b)
  have dx a b :
      HasFDerivAt (F a b) (dTrip (time (j a)) (time (j b)) (pack (z a))) 0 := by
    have d := Sunny.good.diff_liftFlow .pos (time (j a)) (time (j b))
      (Ray.pack_valid (hub a).ne)
    have d' : HasFDerivAt (liftTrip (time (j a)) (time (j b)))
        (dTrip (time (j a)) (time (j b)) (pack (z a))) (pack (z a) + 0) := by
      rw [add_zero]; exact d.hasFDerivAt
    exact without_expected_type
      (d'.comp (𝕜 := ℝ) (0 : Space) ((hasFDerivAt_id _).const_add (pack (z a)))).sub_const
        (pack (z b))
  have hf : Flight K n (bill 2) F := {
    big := by toll []
    length := count
    order := by toll [Toll.factorial K (Nat.le_add_right ..)]
    zero := by
      intro a b _ _
      simp only [F, add_zero, sub_eq_zero]
      exact (Ray.liftFlow_pack dome .pos _ _ _).trans (congrArg pack (visit a b))
    compose := by
      intro a b c _ _ _ v hv
      simp only [F, add_sub_cancel]
      have hn : (pack (z a) + v).2 ≠ 0 := rad_pos_iff.mp (by toll [((hub a).spare v hv).1])
      exact congrArg (· - pack (z c)) (Sunny.good.liftFlow_comp .pos _ _ _ hn)
    diff := fun {a b} _ _ => (dx a b).differentiableAt
    step := by
      intro a _ v hv
      have h := (((hub a).step (early _) (early _) (step a) v hv).trans _).sub
        (Stamp.const (pack (z (a+1))))
      exact ⟨h.cd, h.bound.trans (by toll [(hub (a+1)).norm])⟩
  }
  have hl : Flight.Linear n (bill 2) F := hf.of_triangle (by
    intro a b _ _
    rw [(dx a b).fderiv]
    exact dTrip_triangle (early _) (early _) (hub a).vertex (hub a).ne (by toll []))
  -- Rescale, transport the test jet and rescale back
  have hp : 0 < bill 3 := by toll []
  have hs : Stamp K (fun v => F 0 n ((bill 3)⁻¹ • v)) (bill 3 • x) 1 := by
    have h := (Stamp.self (k := K) (bill 3 • x)).scale (bill 3)⁻¹
    rw [abs_of_pos (inv_pos.mpr hp), norm_smul, Real.norm_of_nonneg hp.le,
      max_eq_left (by toll [hx]), mul_one] at h
    obtain ⟨hd, hj⟩ := hf.stable hl npos h.cd h.bound (inv_pos.mpr hp) (by toll [])
    exact ⟨hd, hj.trans (by toll [])⟩
  have hu : Stamp K (F 0 n) x (bill 4) := by
    let L := bill 3 • ContinuousLinearMap.id ℝ Space
    have hL : ‖L‖ ≤ bill 3 := by
      unfold L
      rw [norm_smul, Real.norm_of_nonneg hp.le]
      exact mul_le_of_le_one_right hp.le ContinuousLinearMap.norm_id_le
    refine ((Stamp.pre (y := x) L hs).mono (D := bill 4) (by toll [hL])).congr ?_
    exact Eventually.of_forall fun v => congrArg (F 0 n) (inv_smul_smul₀ hp.ne' v).symm
  -- Undo the centering
  have ha : Stamp K (fun v => liftTrip (time (j 0)) (time (j n)) (pack (z 0) + v))
      x (bill 5) := by
    refine ((hu.add (Stamp.const (pack (z n)))).mono (D := bill 5)
      (by toll [(hub n).norm])).congr ?_
    exact Eventually.of_forall fun v => (sub_add_cancel _ _).symm
  rw [← neg_add_cancel_left (pack (z 0)) x] at ha
  refine (ha.trans _).congr ?_
  exact Eventually.of_forall fun v => congrArg _ (add_neg_cancel_left _ _).symm

variable {i j : ℤ}

omit [Yard] [Sunny] [FlowTheory] in
private lemma schedule (hi : EarlyMark i) (hj : EarlyMark j) :
    ∃ (n : ℕ) (s : ℕ → ℤ), 0 < n ∧ (n : ℝ) ≤ bill 2 ∧ s 0 = i ∧ s n = j ∧
      (∀ a, EarlyMark (s a)) ∧ (∀ a, |time (s (a+1)) - time (s a)| ≤ 4) := by
  have h₁ := hi.1
  have h₂ := hj.1
  let n := (i+j+1).toNat
  let s (a : ℕ) := max (i - a) (min (i + a) j)
  have e : (n : ℤ) = i+j+1 := Int.toNat_of_nonneg (by omega)
  refine ⟨n, s, by omega, ?_, by unfold s; omega, by unfold s; omega, ?_, ?_⟩
  · have e' : (n : ℝ) = i+j+1 := by exact_mod_cast e
    have : (n : ℝ) ≤ height+height+1 := by rarith [e', early_count hi, early_count hj]
    toll [this]
  · intro a
    have ha : 0 ≤ s a := by unfold s; omega
    rcases le_total i j with hij | hji
    · exact early_down hj ha (by unfold s; omega)
    · exact early_down hi ha (by unfold s; omega)
  · intro a
    have hd : |s (a+1) - s a| ≤ 1 := by apply abs_le.mpr; unfold s; omega
    have hd' : |(s (a+1):ℝ) - s a| ≤ 1 := by exact_mod_cast hd
    unfold time
    rw [← sub_mul, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_of_le_one_left Real.pi_pos.le hd').trans Real.pi_le_four

/-- Return map in a neighborhood of any marked ray. -/
lemma long_return (hi : EarlyMark i) (hj : EarlyMark j) (x : Space)
    {q : S3} (hq : Vertex q) (hx : ‖x.1 - q.1‖ ≤ (bill 4)⁻¹)
    (hp : rad x.2 ∈ Icc (height ^ 4)⁻¹ (height ^ 4)) :
    Stamp K (liftTrip (time i) (time j)) x (bill 5) := by
  obtain ⟨n, s, hn, hc, h0, he, hall, hstep⟩ := schedule hi hj
  let z a := trip (time i) (time (s a)) (q,x.2)
  have hv : x.2 ≠ 0 := rad_pos_iff.mp (by toll [hp.1])
  have e : z 0 = (q,x.2) := by
    unfold z; rw [h0]
    exact Sunny.good.flow_self _ _ hv
  have hhub (a) : Hub (z a) := by
    unfold z
    rw [reaches hi (hall a) hq hv]
    refine ⟨hq.turn _ _, ?_⟩
    change rad (bend i (s a) x.2) ∈ _
    exact ⟨by toll [hp.1, bend_lower hi (hall a) hv],
      by toll [hp.2, bend_upper hi (hall a) hv]⟩
  have visit a b : trip (time (s a)) (time (s b)) (z a) = z b := trip_comp _ _ _ hv
  have hsmall : ‖x - pack (z 0)‖ ≤ (bill 4)⁻¹ := by
    rw [e, Prod.norm_def]
    exact max_le hx (show ‖x.2 - x.2‖ ≤ _ by rw [sub_self, norm_zero]; toll [])
  have h := chain n hn hc s z hall hhub visit hstep _ hsmall
  rwa [h0, he, add_sub_cancel] at h

lemma bend_stamp (hi : EarlyMark i) (hj : EarlyMark j)
    (p : V 3) (hp : rad p ∈ Icc (height ^ 4)⁻¹ (height ^ 4)) :
    Stamp K (bend i j) p (bill 5) := by
  have h := long_return hi hj ((1:S3).1,p) (.inl rfl)
    (show ‖(1:S3).1 - (1:S3).1‖ ≤ (bill 4)⁻¹ by rw [sub_self, norm_zero]; toll []) hp
  refine h.right.snd.congr (Eventually.of_forall fun v => ?_)
  exact without_expected_type
    congrArg Prod.snd (Ray.liftFlow_pack dome .pos (time i) (time j) (1,v)).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
