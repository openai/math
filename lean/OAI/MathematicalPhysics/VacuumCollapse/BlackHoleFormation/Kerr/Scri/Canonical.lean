module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Power
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Reflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet

/-!
# Conormal regularity criterion

Main results:

* `canonical`: regularity of the reflection extension.
* `Compare.estimate`, `surface_estimate`: jet bounds up to the face.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Polar conormal control

We feed the compactified metric first jet to the power regularization
lemma, in polar variables `(x, t, n)`. The hypotheses in dyadic variables
are exactly controlled by `bnorm2`.
-/

section

open _root_.Filter
open scoped Topology _root_.ContDiff

abbrev PCoord := ℝ × V 3 × ℝ
abbrev GW := Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)

variable {k M : ℕ} {α A : ℝ} {p : BCoord} {n : V 3} {a : PCoord}
  {g : V 4 → Mat 4 4} {l : ℕ∞ω}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def cone (p : BCoord) : V 4 := polar p.2.1 p.1 (dir p.2.2)
def tilt (n : V 3) : V 4 := tx 0 ((-1 : ℝ) • dir n)

lemma cone_c (hn : p.2.2 ≠ 0) : ContDiffAt ℝ l cone p :=
  contDiffAt_polar contDiffAt_snd.fst contDiffAt_fst
    ((contDiffAt_dir hn).comp p contDiffAt_snd.snd)

lemma tilt_c (hn : n ≠ 0) : ContDiffAt ℝ l tilt n :=
  contDiffAt_const.tx ((contDiffAt_dir hn).const_smul (-1 : ℝ))

lemma cone_d (p : BCoord) : HasDerivAt (fun r => cone (r, p.2)) (tilt p.2.2) p.1 :=
  (hasDerivAt_const p.1 p.2.1).tx (((hasDerivAt_id' p.1).const_sub 2).smul_const (dir p.2.2))

lemma x_cone (hn : p.2.2 ≠ 0) (hx : p.1 < 2) : x (cone p) = p.1 :=
  x_polar _ hx (rad_dir hn)

open ContinuousLinearMap

/-- Reorder power parameters: y, t, n. Thus `projects` = turn,
then squash, then cone. -/
def turn : PCoord →L[ℝ] BCoord :=
  ((snd ..).comp (snd ..)).prod ((fst ..).prod ((fst ..).comp (snd ..)))

lemma turn_norm (a : PCoord) : ‖turn a‖ ≤ ‖a‖ :=
  max_le ((norm_snd_le a.2).trans (norm_snd_le a))
    (max_le (norm_fst_le a) ((norm_fst_le a.2).trans (norm_snd_le a)))

/-- Linear change to recenter parameters for `bnorm`. -/
def splice (n : V 3) : BCoord →L[ℝ] BCoord :=
  ((fst ..).comp (snd ..)).prod ((fst ..).prod
    ((rad n)⁻¹ • (snd ..).comp (snd ..)))

lemma splice_apply (n : V 3) (p : BCoord) :
    splice n p = (p.2.1, p.1, (rad n)⁻¹ • p.2.2) := rfl

lemma cone_recenter (hn : p.2.2 ≠ 0) (hx : p.1 < 2) (w : BCoord) :
    cone (dyadic p.1 w) = recenter (cone p) (splice p.2.2 (w - (1, p.2))) := by
  have h : dir p.2.2 + (rad p.2.2)⁻¹ • (w.2.2 - p.2.2) = (rad p.2.2)⁻¹ • w.2.2 := by
    rw [dir, smul_sub, add_sub_cancel]
  simp only [recenter, splice_apply, cone, dyadic_apply, polar_zero,
    Prod.fst_sub, Prod.snd_sub, add_sub_cancel, x_polar _ hx (rad_dir hn),
    ang_polar _ hx (rad_dir hn), h, dir_smul (inv_pos.mpr (rad_pos_iff.mpr hn))]

def angleCost (k : ℕ) (n : V 3) : ℝ := max 1 (rad n)⁻¹ ^ k

lemma angleCost_cont (k : ℕ) (hn : n ≠ 0) : ContinuousAt (angleCost k) n :=
  (continuousAt_const.max (continuous_rad.continuousAt.inv₀ (rad_pos_iff.mpr hn).ne')).pow k

lemma angleCost_pos (k : ℕ) (n : V 3) : 0 < angleCost k n :=
  pow_pos (zero_lt_one.trans_le (le_max_left ..)) _

lemma splice_norm (n : V 3) (p : BCoord) :
    ‖splice n p‖ ≤ max 1 (rad n)⁻¹ * ‖p‖ := by
  have h := le_mul_of_one_le_left (norm_nonneg p) (le_max_left 1 (rad n)⁻¹)
  rw [splice_apply, Prod.norm_mk, Prod.norm_mk, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (rad_nonneg n))]
  exact max_le ((norm_fst_le p.2).trans ((norm_snd_le p).trans h))
    (max_le ((norm_fst_le p).trans h)
      (mul_le_mul (le_max_right ..) ((norm_snd_le p.2).trans (norm_snd_le p))
        (norm_nonneg _) (zero_le_one.trans (le_max_left ..))))

lemma jb_cone (hn : p.2.2 ≠ 0) (hx : p.1 < 2) {f : V 4 → F}
    (hf : ContDiffAt ℝ k f (cone p)) (h : bnorm k f (cone p) ≤ A) :
    JBound k (f ∘ cone ∘ dyadic p.1) (1, p.2) (angleCost k p.2.2 * A) := by
  have hr : JBound k (f ∘ recenter (cone p)) 0 A :=
    ⟨contDiffAt_comp_recenter ((x_cone hn hx).trans_lt hx) hf, h⟩
  refine (jb_affine (x := (1, p.2)) (splice p.2.2) hr (le_max_left ..)
    (splice_norm p.2.2)).congr (.of_forall fun z => ?_)
  simp only [Function.comp_apply, add_zero, cone_recenter hn hx]

lemma jb_tilt (hn : p.2.2 ≠ 0) :
    JBound k (fun z : BCoord => tilt z.2.2) (1, p.2) (jnorm k tilt p.2.2) :=
  jb_linear_one (x := (1, p.2)) (g := tilt)
    ((snd ℝ ℝ (V 3)).comp (snd ℝ ℝ (ℝ × V 3)))
    ⟨tilt_c hn, le_rfl⟩ (fun z => (norm_snd_le z.2).trans (norm_snd_le z))

def coneCost (k : ℕ) (n : V 3) : ℝ :=
  max (angleCost k n) (2^k * angleCost k n * jnorm k tilt n)

lemma coneCost_cont (k : ℕ) (hn : n ≠ 0) : ContinuousAt (coneCost k) n :=
  (angleCost_cont k hn).max ((continuousAt_const.mul (angleCost_cont k hn)).mul
    (tilt_c hn).continuousAt_jnorm)

lemma coneCost_pos (k : ℕ) (n : V 3) : 0 < coneCost k n :=
  (angleCost_pos k n).trans_le (le_max_left ..)

/-- Depth derivative of Cartesian first jet in cone coordinates. -/
def up (g : V 4 → Mat 4 4) (p : BCoord) : GW :=
  (fderiv ℝ g (cone p) (tilt p.2.2), fderiv ℝ (fderiv ℝ g) (cone p) (tilt p.2.2))

lemma up_d (h : ContDiffAt ℝ 2 g (cone p)) :
    HasDerivAt (fun r => gw g (cone (r, p.2))) (up g p) p.1 := by
  let c := fun r => cone (r, p.2)
  change ContDiffAt ℝ 2 g (c p.1) at h
  exact ((h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := c) p.1 (cone_d p)).prodMk
    (((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := c) p.1 (cone_d p))

lemma dyadic_cone (hα : 0 ≤ α) (hn : p.2.2 ≠ 0) (hx : p.1 ∈ Ioc 0 1)
    (hg : ContDiffAt ℝ (k+2) g (cone p)) (h : bnorm2 k α g (cone p) ≤ A)
    {B : ℝ} (hB : coneCost k p.2.2 ≤ B) :
    DyadicJet k α (gw g ∘ cone) (up g) p (B * A) := by
  have hA : 0 ≤ A := (bnorm2_nonneg ..).trans h
  have hx2 := hx.2.trans_lt one_lt_two
  have hd : ContDiffAt ℝ (k+1) (fderiv ℝ g) (cone p) :=
    hg.fderiv_right (by rw [add_assoc]; exact le_rfl)
  have h1 := jb_cone hn hx2 (hd.of_le le_self_add) (bnorm_fderiv_le_bnorm2.trans h)
  rcases max_le_iff.mp hB with ⟨hb1, hb2⟩
  refine ⟨((jb_cone hn hx2 (hg.of_le le_self_add) (bnorm_le_bnorm2.trans h)).prodMk h1).mono
      (mul_le_mul_of_nonneg_right hb1 hA), ?_, ?_⟩
  · have he := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 (neg_nonpos.mpr hα)
    have hb := h1.mono (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hA he)
      (angleCost_pos ..).le)
    have h2 : bnorm k (fderiv ℝ (fderiv ℝ g)) (cone p) ≤ p.1 ^ (-α) * A := by
      rw [Real.rpow_neg hx.1.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hx.1 α)]
      simpa only [x_cone hn hx2] using last_le_bnorm2.trans h
    have ht := jb_tilt (k := k) hn
    refine ((hb.clm_apply ht).prodMk
      ((jb_cone hn hx2 (hd.fderiv_right le_rfl) h2).clm_apply ht)).mono ?_
    rw [← mul_assoc, mul_right_comm, mul_left_comm _ B]
    exact mul_le_mul_of_nonneg_right hb2 (mul_nonneg (zero_le_one.trans he) hA)
  · exact ((cone_c (l := 0) hn).continuousAt.eventually ((hg.of_le le_add_self).eventually (by simp))).mono
      fun _ hw => up_d hw

def powerCost (k M : ℕ) (n : V 3) : ℝ :=
  liftCost k M * coneCost k n

lemma powerCost_pos (k M : ℕ) (n : V 3) : 0 < powerCost k M n :=
  mul_pos (liftCost_pos ..) (coneCost_pos ..)

lemma powerCost_cont (k M : ℕ) (hn : n ≠ 0) : ContinuousAt (powerCost k M) n :=
  continuousAt_const.mul (coneCost_cont k hn)

lemma interior_bound (hp : PowerOK k M α) (ha : OK M a)
    (hx : x (projects M a) ∈ Ioc 0 1)
    (hg : ContDiffAt ℝ (k+2) g (projects M a)) (h : bnorm2 k α g (projects M a) ≤ A) :
    JBound k (gw g ∘ projects M) a (powerCost k M a.2.1 * A) := by
  rw [x_projects ha] at hx
  have hy : a.2.2 ≠ 0 := fun he => hx.1.ne' (by rw [he, zero_pow hp.pos.ne'])
  have hj := dyadic_cone (p := (a.2.2^M, a.1, a.2.1)) hp.nonneg ha.1 hx hg h le_rfl
  rw [powerCost, mul_assoc]
  exact jb_linear_one (x := a) (g := (gw g ∘ cone) ∘ squash M)
    turn (hj.bound hp hx.2 hy) turn_norm

end

/-!
## From conormal control to regularity

We prove `Co k M` for the reflected metric at a boundary point, assuming
the weighted order-(k + two) norm in a neighborhood on the physical side.
The assumption can be relative to a smooth metric.
-/

section

open _root_.Filter
open scoped Topology _root_.ContDiff

variable {k M : ℕ} {g f : V 4 → Mat 4 4} {z : V 4} {a : PCoord} {α A : ℝ}

/-- Local one-sided extension property, tested in power parameters. -/
structure Admits (k M : ℕ) (g : V 4 → Mat 4 4) (z : V 4) : Prop where
  diff : ∀ᶠ w in 𝓝 z, 0 < x w → DifferentiableAt ℝ g w
  lift (a : PCoord) : OK M a → projects M a = z →
    ∃ p : PCoord → GW, ContDiffAt ℝ k p a ∧
      ∀ᶠ b in 𝓝 a, 0 < x (projects M b) → gw g (projects M b) = p b

lemma gw_cont (h : ContDiffAt ℝ 1 g z) : ContinuousAt (gw g) z :=
  h.continuousAt.prodMk (h.continuousAt_fderiv one_ne_zero)

lemma Co.admits (h : Co k M g z) : Admits k M g z :=
  ⟨(h.base.eventually (by simp)).mono fun _ hw _ => hw.differentiableAt one_ne_zero,
    fun _ ha e => ⟨_, h.power _ ha e, .of_forall fun _ _ => rfl⟩⟩

lemma OK.tendsto (ha : OK M a) : Tendsto (projects M) (𝓝 a) (𝓝 (projects M a)) :=
  (contDiffAt_projects (j := 0) ha).continuousAt

lemma Admits.add (hg : Admits k M g z) (hf : Admits k M f z) :
    Admits k M (g + f) z := by
  refine ⟨(hg.diff.and hf.diff).mono fun _ hw hp => (hw.1 hp).add (hw.2 hp), ?_⟩
  rintro a ha rfl
  obtain ⟨p, hp, ep⟩ := hg.lift _ ha rfl
  obtain ⟨q, hq, eq⟩ := hf.lift _ ha rfl
  refine ⟨_, hp.add hq, ?_⟩
  filter_upwards [ep, eq, ha.tendsto.eventually (hg.diff.and hf.diff)] with b hpb hqb hd hb
  rw [← hpb hb, ← hqb hb]
  exact Prod.ext rfl (fderiv_add (hd.1 hb) (hd.2 hb))

lemma Admits.congr (hg : Admits k M g z) (he : ∀ᶠ w in 𝓝 z, 0 < x w → f w = g w) :
    Admits k M f z := by
  refine ⟨(hg.diff.and (within_pos_congr he)).mono fun _ hw hp =>
    (hw.1 hp).congr_of_eventuallyEq (hw.2 hp), ?_⟩
  rintro a ha rfl
  obtain ⟨p, hp, ep⟩ := hg.lift _ ha rfl
  exact ⟨_, hp, (ep.and (ha.tendsto.eventually (within_pos_congr he))).mono fun _ hb hp =>
    (gw_congr (hb.2 hp)).eq_of_nhds.trans (hb.1 hp)⟩

/-- Approach vertically by points of nonzero power coordinate. -/
def trail (a : PCoord) : Filter PCoord :=
  map (fun y => (a.1, a.2.1, y)) (𝓝[{0}ᶜ] a.2.2)

instance (a : PCoord) : (trail a).NeBot :=
  (mem_closure_iff_nhdsWithin_neBot.mp (dense_compl_singleton 0 a.2.2)).map _

lemma trail_le (a : PCoord) : trail a ≤ 𝓝 a :=
  ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto a.2.2).mono_left
    nhdsWithin_le_nhds

lemma OK.trail_props (ha : OK M a) (he : Even M) :
    ∀ᶠ b in trail a, OK M b ∧ 0 < x (projects M b) ∧ b.1 = a.1 ∧ b.2.1 = a.2.1 := by
  have h : ∀ᶠ b in trail a, b.2.2 ≠ 0 ∧ b.1 = a.1 ∧ b.2.1 = a.2.1 :=
    eventually_map.mpr (by
      filter_upwards [self_mem_nhdsWithin] with _ hy using ⟨hy, rfl, rfl⟩)
  have hv : ∀ᶠ b in 𝓝 a, OK M b := (isOpen_OK M).mem_nhds ha
  exact ((hv.filter_mono (trail_le a)).and h).mono fun b hb =>
    ⟨hb.1, (x_projects hb.1).trans_gt (he.pow_pos hb.2.1), hb.2.2⟩

lemma Admits.of_C1 (hg : Admits k M g z) (he : Even M) (hc : ContDiffAt ℝ 1 g z) :
    Co k M g z := by
  refine ⟨hc, ?_⟩
  rintro a ha rfl
  obtain ⟨p, hp, ep⟩ := hg.lift _ ha rfl
  refine hp.congr_of_eventuallyEq ?_
  have hv : ∀ᶠ b in 𝓝 a, OK M b := (isOpen_OK M).mem_nhds ha
  filter_upwards [hp.eventually (by simp), ep.eventually_nhds, hv,
    ha.tendsto.eventually (hc.eventually (by simp))] with b hp ep hb hc
  refine tendsto_nhds_unique_of_eventuallyEq
    (((gw_cont hc).tendsto.comp hb.tendsto).mono_left (trail_le b))
    (hp.continuousAt.tendsto.mono_left (trail_le b)) ?_
  exact ((ep.filter_mono (trail_le b)).and (hb.trail_props he)).mono fun _ hd => hd.1 hd.2.2.1

lemma Admits.extend_co (hg : Admits k M g z) (hz : x z = 0) (hp : 0 < M) (he : Even M) :
    Co k M (extend g) z := by
  -- To identify the extension in each choice of power parameters it
  -- suffices to verify C¹ on a neighborhood, by density. To verify C¹
  -- it's enough to have *some* continuous choice from the positive side.
  apply (hg.congr (.of_forall fun _ => extend_pos g)).of_C1 he
  have hz' := hz.trans_lt zero_lt_two
  obtain ⟨p, hp', ep⟩ := hg.lift _ (ok_raises hp hz.ge hz') (projects_raises hp hz.ge hz')
  refine reflect_calculus (f := fun w => (p (raises M w)).1)
    (A := fun w => (p (raises M w)).2) hz ?_
  filter_upwards [hg.diff, continuous_x.continuousAt.eventually (gt_mem_nhds hz'),
    (continuousAt_raises M hz').eventually ((hp'.eventually (by simp)).and ep)] with w hd hw h
  have hc := h.1.continuousAt.comp (continuousAt_raises M hw)
  refine ⟨hc.fst, hc.snd, fun hw' => ?_⟩
  rw [projects_raises hp hw'.le hw] at h
  rw [← h.2 hw']
  exact ⟨rfl, (hd hw').hasFDerivAt⟩

lemma admits_of_bnorm (hp : PowerOK k M α) (hz : x z = 0)
    (h : ∀ᶠ w in 𝓝 z, 0 < x w → ContDiffAt ℝ (k+2) g w ∧ bnorm2 k α g w ≤ A) :
    Admits k M g z := by
  refine ⟨h.mono fun _ hw hw' => (hw hw').1.differentiableAt (by simp), ?_⟩
  rintro ⟨t, n, y⟩ ha rfl
  have hy : y = 0 := by
    by_contra hy
    exact (hp.even.pow_pos hy).ne' ((x_projects ha).symm.trans hz)
  subst y
  have hn : n ≠ 0 := ha.1
  rw [projects, zero_pow hp.pos.ne'] at h
  obtain ⟨B, hB⟩ := exists_gt (coneCost k n)
  have H : ∀ᶠ p in 𝓝 ((0:ℝ), t, n), 0 < p.1 →
      DyadicJet k α (gw g ∘ cone) (up g) p (B*A) := by
    have hn₀ : ContinuousAt (fun p => p.2.2) ((0:ℝ), t, n) := continuous_snd.snd.continuousAt
    have hc : ContinuousAt cone ((0:ℝ), t, n) := (cone_c (l := 0) hn).continuousAt
    have hcc : ContinuousAt (fun p => coneCost k p.2.2) ((0:ℝ), t, n) :=
      (coneCost_cont k hn).comp (x := ((0:ℝ), t, n)) (f := fun p : BCoord => p.2.2) hn₀
    filter_upwards [hn₀.eventually_ne hn, hc.eventually h,
      hcc.eventually (ge_mem_nhds hB), (continuous_fst.continuousAt
        (x := ((0:ℝ), t, n))).eventually (ge_mem_nhds zero_lt_one)]
      with p hn' hd hb hl hx
    change p.1 ≤ 1 at hl
    obtain ⟨hg, hnorm⟩ := hd ((x_cone hn' (hl.trans_lt one_lt_two)).trans_gt hx)
    exact dyadic_cone hp.nonneg hn' ⟨hx, hl⟩ hg hnorm hb
  obtain ⟨p, hp', ep⟩ := hp.extension H
  refine ⟨_, hp'.comp (f := turn) (t, n, 0) turn.contDiff.contDiffAt, ?_⟩
  have hok : ∀ᶠ b in 𝓝 (t, n, 0), OK M b := (isOpen_OK M).mem_nhds ha
  filter_upwards [hok, (turn.continuous.tendsto (t, n, 0)).eventually ep] with b hb he hx
  have hb' : b.2.2 ≠ 0 := fun h0 => hx.ne' (by rw [x_projects hb, h0, zero_pow hp.pos.ne'])
  exact (he hb').symm

lemma canonical (hp : PowerOK k M α) (hz : x z = 0)
    (hf : ContDiffAt ℝ (k+2) f z)
    (h : ∀ᶠ w in 𝓝 z, 0 < x w →
      ContDiffAt ℝ (k+2) g w ∧ bnorm2 k α (g - f) w ≤ A) :
    Co k M (extend g) z := by
  have hk : (k : ℕ∞ω) + 2 = ((k+2 : ℕ) : ℕ∞ω) := by norm_cast
  have ha : Admits k M (g - f) z := by
    refine admits_of_bnorm (A := A) hp hz ?_
    exact (h.and (hf.eventually (by rw [hk]; generalize k+2 = j; simp))).mono fun _ hw hp =>
      ⟨(hw.1 hp).1.sub hw.2, (hw.1 hp).2⟩
  have hb := ha.add (Co.of_smooth M (hf.of_le (add_le_add le_rfl (by decide)))).admits
  rw [sub_add_cancel] at hb
  exact hb.extend_co hz hp.pos hp.even

end

/-!
## Local estimates up to the face

Given two metrics with qualitative regularity and a bound for the
difference in the interior (at one time), we pass estimates to the
pullback at the face. In particular the estimate uses the same jet
order and is linear in the bound.
-/

section

open _root_.Filter
open scoped Topology _root_.ContDiff

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {ι : Type} {l : Filter ι} {p : ι → E} {p₀ : E}
  {f g : ι → E → F} {f₀ : E → F} {η : ι → ℝ} {A : ℝ}

lemma tj_bound [l.NeBot] (hf : TendsJet k l f p f₀ p₀)
    (h : ∀ᶠ i in l, JBound k (f i) (p i) A) :
    JBound k f₀ p₀ A :=
  ⟨hf.cd, jnorm_le_iff.mpr fun j hj => le_of_tendsto (hf.iter j hj).norm
    (h.mono fun _ hi => jnorm_le_iff.mp hi.bound j hj)⟩

lemma tj_zero (hη : Tendsto η l (𝓝 0))
    (h : ∀ᶠ i in l, JBound k (f i) (p i) (η i)) :
    TendsJet k l f p (fun _ => 0) p₀ :=
  ⟨contDiffAt_const, h.mono fun _ hi => hi.cd, fun j hj => by
    rw [iteratedFDeriv_fun_zero, Pi.zero_apply]
    exact squeeze_zero_norm' (h.mono fun _ hi => jnorm_le_iff.mp hi.bound j hj) hη⟩

lemma tj_close (hf : TendsJet k l f p f₀ p₀) (hη : Tendsto η l (𝓝 0))
    (h : ∀ᶠ i in l, JBound k (g i - f i) (p i) (η i)) :
    TendsJet k l g p f₀ p₀ := by
  have hd : TendsJet k l (fun i => g i - f i) p (fun _ => 0) p₀ := tj_zero hη h
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using hd.add hf

lemma tj_joint (h : TendsJet k (l ×ˢ 𝓝 p₀) (fun i => f i.1) Prod.snd f₀ p₀) :
    TendsCAt k l f f₀ p₀ :=
  ⟨h.cd, fun hj _ => h.eventually_cd.mono fun _ hi => hi.of_le hj,
    fun j hj => h.iter j (Nat.cast_le.mp hj)⟩

end

variable {k M : ℕ} {g f : V 4 → Mat 4 4} {z : V 4} {a : PCoord} {α A : ℝ}

structure Compare (k M : ℕ) (α : ℝ) (g f : V 4 → Mat 4 4) (z : V 4) (A : ℝ) : Prop where
  hp : PowerOK k M α
  small : x z < 1
  left : Co k M g z
  right : Co k M f z
  close : ∀ᶠ w in 𝓝 z, w 0 = z 0 → 0 < x w →
    ContDiffAt ℝ (k+2) (g - f) w ∧ bnorm2 k α (g - f) w ≤ A

lemma gw_sub (hg : ContDiffAt ℝ 1 g z) (hf : ContDiffAt ℝ 1 f z) :
    gw (g - f) =ᶠ[𝓝 z] gw g - gw f := by
  filter_upwards [hg.eventually (by simp), hf.eventually (by simp)] with w hg hf
  exact Prod.ext rfl (fderiv_sub (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero))

lemma Compare.estimate (h : Compare k M α g f (projects M a) A) (ha : OK M a) :
    JBound k (gw g ∘ projects M - gw f ∘ projects M) a (powerCost k M a.2.1 * A) := by
  have ht : Tendsto id (trail a) (𝓝 a) := tendsto_id.mono_left (trail_le a)
  have hu := ha.tendsto.mono_left (trail_le a)
  have hc := (h.left.power _ ha rfl).sub (h.right.power _ ha rfl)
  refine tj_bound (hc.tendsJet ht) ?_
  filter_upwards [ha.trail_props h.hp.even, hu.eventually h.close,
    hu.eventually (gw_sub h.left.base h.right.base).eventuallyEq_nhds,
    hu.eventually (continuous_x.continuousAt.eventually (ge_mem_nhds h.small))]
    with b hb hcl he hx
  obtain ⟨hd, hn⟩ := hcl hb.2.2.1 hb.2.1
  rw [← hb.2.2.2]
  exact (interior_bound h.hp hb.1 ⟨hb.2.1, hx⟩ hd hn).congr (he.symm.comp_tendsto hb.1.tendsto)

open ContinuousLinearMap in
lemma angle_interior (ha : OK M a) (hg : ContDiffAt ℝ k g (projects M a))
    (h : bnorm k g (projects M a) ≤ A) :
    JBound k (fun n => g (projects M (a.1, n, a.2.2))) a.2.1 (angleCost k a.2.1 * A) := by
  have hj := jb_cone (p := (a.2.2 ^ M, a.1, a.2.1)) ha.1 ha.2 hg h
  let L : V 3 →L[ℝ] BCoord := (0 : V 3 →L[ℝ] ℝ).prod (inr ℝ ℝ (V 3))
  have hl (v : V 3) : ‖L v‖ ≤ ‖v‖ :=
    max_le (norm_zero.trans_le (norm_nonneg _)) (max_le (norm_zero.trans_le (norm_nonneg _)) le_rfl)
  refine (jb_affine_one (x := a.2.1) L hj hl).congr (.of_forall fun n => ?_)
  change g (cone (a.2.2^M, a.1, n)) = g (cone (a.2.2^M * (0+1), 0+a.1, n-a.2.1+a.2.1))
  rw [zero_add, zero_add, sub_add_cancel, mul_one]

/-- Face matrix as a degree-zero function. -/
def surface (g : V 4 → Mat 4 4) (t : ℝ) (n : V 3) := g (face (t, n))

lemma surface_estimate (hp : 0 < M) (he : Even M) {p : ℝ × V 3} (hn : p.2 ≠ 0)
    (hg : Co k M g (face p)) (hf : Co k M f (face p))
    (h : ∀ᶠ w in 𝓝 (face p), w 0 = p.1 → 0 < x w →
      ContDiffAt ℝ k (g - f) w ∧ bnorm k (g - f) w ≤ A) :
    JBound k (surface g p.1 - surface f p.1) p.2 (angleCost k p.2 * A) := by
  let a : PCoord := (p.1, p.2, 0)
  have ha : OK M a := ok_face hp hn
  have ht : Tendsto id (trail a) (𝓝 a) := tendsto_id.mono_left (trail_le a)
  have hu : Tendsto (projects M) (trail a) (𝓝 (face p)) := by
    rw [← projects_face hp p]
    exact ha.tendsto.mono_left (trail_le a)
  have hs : TendsJet k (trail a) (fun b n => (b.1, n, b.2.2)) (fun b => b.2.1)
      (fun n => (p.1, n, (0:ℝ))) p.2 :=
    (TendsJet.const ht.fst_nhds).prodMk
      ((TendsJet.id ht.snd_nhds.fst_nhds).prodMk (TendsJet.const ht.snd_nhds.snd_nhds))
  have hc : ContDiffAt ℝ k ((g - f) ∘ projects M) a :=
    (hg.power _ ha (projects_face hp p)).fst.sub (hf.power _ ha (projects_face hp p)).fst
  have heq : surface g p.1 - surface f p.1 =
      fun n => ((g - f) ∘ projects M) (p.1, n, (0:ℝ)) :=
    funext fun n => congrArg (g - f) (projects_face hp (p.1, n)).symm
  rw [heq]
  refine tj_bound (hs.post hc) ?_
  filter_upwards [ha.trail_props he, hu.eventually h] with b hb hb'
  obtain ⟨hd, hb'⟩ := hb' hb.2.2.1 hb.2.1
  rw [← show b.2.1 = p.2 from hb.2.2.2]
  exact angle_interior hb.1 hd hb'

variable {ι : Type} {l : Filter ι} {p : ι → PCoord} {g' f' : ι → V 4 → Mat 4 4} {η : ι → ℝ}

lemma tj_compared (ha : OK M a) (hp : Tendsto p l (𝓝 a)) (hη : Tendsto η l (𝓝 0))
    (hf : TendsJet k l (fun i => gw (f' i) ∘ projects M) p (gw f ∘ projects M) a)
    (h : ∀ᶠ i in l, Compare k M α (g' i) (f' i) (projects M (p i)) (η i)) :
    TendsJet k l (fun i => gw (g' i) ∘ projects M) p (gw f ∘ projects M) a := by
  have ht := ((powerCost_cont k M ha.1).tendsto.comp hp.snd_nhds.fst_nhds).mul hη
  rw [mul_zero] at ht
  refine tj_close hf ht ?_
  have hv : ∀ᶠ b in 𝓝 a, OK M b := (isOpen_OK M).mem_nhds ha
  exact (h.and (hp.eventually hv)).mono fun _ hi => hi.1.estimate hi.2

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
