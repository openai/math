module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalCBG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalCap

import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalCap -- for Cap.complete
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# A cap inside any valid collar

Following II, Recovery and uniqueness / A common Cauchy surface.
The inherited `Cap` implements retarded evolution and uniqueness using
a Cauchy surface cut out within the collar hit by all inextendible causal
curves (in the competitor too), applying CBG. To get a `Cap` (with its
parametrized surface) starting only with the collar of an arbitrary retarded
solution, we use the same construction. An `IsBarrier` gives the temporal
barrier L; cut at L = topTime − t. The radial property makes this a smooth
graph on timelike (for η) directions, parametrized here using the standard
unit hyperboloid. `Cap`'s completeness argument then also gives past
completeness for the original and the universal solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation

set_option autoImplicit false

noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.NP SmoothBranching.News _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Radial coordinates on the open cone -/

variable {z : V 4}

def depth (z : V 4) : ℝ := z 0 ^ 2 - rad (sp z) ^ 2

lemma time_pos (hz : z ∈ inside) : 0 < z 0 :=
  (rad_nonneg _).trans_lt hz.1

lemma depth_pos (hz : z ∈ inside) : 0 < depth z :=
  sub_pos.mpr ((sq_lt_sq₀ (rad_nonneg _) (time_pos hz).le).mpr hz.1)

lemma depth_scale (t : ℝ) (z : V 4) :
    depth (t • z) = t ^ 2 * depth z := by
  rw [depth, Pi.smul_apply, smul_eq_mul, sp_smul, rad_smul,
    mul_pow, mul_pow, sq_abs, ← mul_sub, depth]

def vel (p : V 3) : V 4 := tx (√(1 + rad p ^ 2)) p

lemma vel_cd : ContDiff ℝ ∞ vel :=
  ((contDiff_const.add contDiff_sq_rad).sqrt (fun _ => by positivity)).tx contDiff_id

lemma vel_pos (p : V 3) : 0 < vel p 0 := by
  rw [vel, tx_zero]
  positivity

lemma vel_unit (p : V 3) : depth (vel p) = 1 := by
  rw [depth, vel, tx_zero, sp_tx, Real.sq_sqrt (by positivity), add_sub_cancel_right]

lemma vel_sp (hz : depth z = 1) (ht : 0 < z 0) :
    vel (sp z) = z := by
  rw [vel, ← sub_eq_iff_eq_add.mp hz, Real.sqrt_sq ht.le, tx_sp]

def proj (z : V 4) : V 3 := sp ((√(depth z))⁻¹ • z)

lemma proj_vel (p : V 3) {t : ℝ} (ht : 0 < t) :
    proj (t • vel p) = p := by
  rw [proj, depth_scale, vel_unit, mul_one, Real.sqrt_sq ht.le,
    inv_smul_smul₀ ht.ne', vel, sp_tx]

lemma proj_cd (hz : z ∈ inside) : ContDiffAt ℝ ∞ proj z := by
  have h : ContDiff ℝ ∞ depth :=
    ((contDiff_apply ℝ ℝ 0).pow _).sub (contDiff_sq_rad.comp contDiff_sp)
  have hp := depth_pos hz
  exact contDiff_sp.contDiffAt.comp z
    (((h.contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne').smul contDiffAt_id)

lemma proj_surj (hz : z ∈ inside) :
    ∃ (p : V 3) (t : ℝ), 0 < t ∧ z = t • vel p := by
  have hp := depth_pos hz
  have ht := Real.sqrt_pos.2 hp
  refine ⟨proj z, _, ht, ?_⟩
  rw [proj, vel_sp _ (mul_pos (inv_pos.mpr ht) (time_pos hz)),
    smul_inv_smul₀ ht.ne']
  rw [depth_scale, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

/-! ## Cutting at L(z) = topTime − z₀ -/

lemma top_pos : 0 < topTime := by norm_num [topTime]

variable {p : V 3} {t : ℝ}

def limT (p : V 3) : ℝ := topTime / vel p 0

lemma limT_pos (p : V 3) : 0 < limT p :=
  div_pos top_pos (vel_pos p)

lemma limT_iff :
    t < limT p ↔ (t • vel p) 0 < topTime :=
  lt_div_iff₀ (vel_pos _)

lemma vel_inside (ht : t ∈ Ioo 0 (limT p)) :
    t • vel p ∈ inside := by
  have hp : 0 < depth (t • vel p) := by
    rw [depth_scale, vel_unit, mul_one]
    exact sq_pos_of_pos ht.1
  have hpos : 0 < (t • vel p) 0 := mul_pos ht.1 (vel_pos p)
  exact ⟨(sq_lt_sq₀ (rad_nonneg _) hpos.le).mp (sub_pos.mp hp),
    limT_iff.mp ht.2⟩

variable {L : V 4 → ℝ} {X : Collar} (h : IsBarrier X.g X.U L)

def residual (L : V 4 → ℝ) (a : V 3 × ℝ) :=
  L (a.2 • vel a.1) + (a.2 • vel a.1) 0 - topTime

section
include h

lemma residual_cd (ht : t < limT p) : ContDiffAt ℝ ∞ (residual L) (p, t) := by
  have v : ContDiff ℝ ∞ (fun a : V 3 × ℝ => a.2 • vel a.1) :=
    contDiff_snd.smul (vel_cd.comp contDiff_fst)
  exact (((h.cd _ (limT_iff.mp ht)).comp (p, t) v.contDiffAt).add
    ((contDiff_apply ℝ ℝ 0).comp v).contDiffAt).sub contDiffAt_const

lemma radial_deriv (ht : t ∈ Ioo 0 (limT p)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s : ℝ => L (s • vel p)) d t := by
  have dh := ((h.cd _ (limT_iff.mp ht.2)).differentiableAt (by simp)).hasFDerivAt
  have hr := (hasDerivAt_id' t).smul_const (vel p)
  rw [one_smul] at hr
  refine ⟨_, ?_, dh.comp_hasDerivAt t hr⟩
  have pos := h.radial _ (vel_inside ht)
  rw [map_smul, smul_eq_mul] at pos
  exact pos_of_mul_pos_right pos ht.1.le

lemma radial_mono (p : V 3) :
    StrictMonoOn (fun t : ℝ => L (t • vel p)) (Ioo 0 (limT p)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo ..) ?_ ?_
  · exact fun _ ht => (radial_deriv h ht).choose_spec.2.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d, hd, hdt⟩ := radial_deriv h (interior_subset ht)
    rwa [hdt.deriv]

lemma residual_deriv (ht : t ∈ Ioo 0 (limT p)) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => residual L (p, s)) d t := by
  obtain ⟨d, hd, dh⟩ := radial_deriv h ht
  have dr := (hasDerivAt_id' t).mul_const (vel p 0)
  rw [one_mul] at dr
  exact ⟨_, add_pos hd (vel_pos p), (dh.add dr).sub_const topTime⟩

lemma residual_mono (p : V 3) :
    StrictMonoOn (fun t => residual L (p, t)) (Ioo 0 (limT p)) :=
  fun _ ht _ hu htu => sub_lt_sub_right
    (add_lt_add (radial_mono h p ht hu htu)
      (mul_lt_mul_of_pos_right htu (vel_pos p))) topTime

lemma residual_pos (p : V 3) : ∃ s ∈ Ioo 0 (limT p), 0 < residual L (p, s) := by
  obtain ⟨t, ht⟩ := exists_between (limT_pos p)
  have hp := h.pos _ (vel_inside ht)
  have hm : (topTime - L (t • vel p)) / vel p 0 < limT p :=
    div_lt_div_of_pos_right (sub_lt_self _ hp) (vel_pos p)
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt ht.2 hm)
  obtain ⟨hts, hms⟩ := max_lt_iff.mp hs
  have hi : s ∈ Ioo 0 (limT p) := ⟨ht.1.trans hts, hs'⟩
  refine ⟨s, hi, sub_pos.mpr ?_⟩
  have ha : topTime < L (t • vel p) + (s • vel p) 0 :=
    sub_lt_iff_lt_add'.mp ((div_lt_iff₀ (vel_pos p)).mp hms)
  exact ha.trans (add_lt_add_left (radial_mono h p ht hi hts) _)

lemma exists_root (p : V 3) : ∃ t ∈ Ioo 0 (limT p), residual L (p, t) = 0 := by
  obtain ⟨s, hs, hpos⟩ := residual_pos h p
  have hc : ContinuousOn (fun t => residual L (p, t)) (Icc 0 s) := fun t ht =>
    ((residual_cd h (ht.2.trans_lt hs.2)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hneg : residual L (p, 0) < 0 := by
    rw [residual, zero_smul, h.zero _ News.zero_scri,
      Pi.zero_apply, add_zero]
    exact sub_neg.mpr top_pos
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hs.1.le hc ⟨hneg, hpos⟩
  exact ⟨_, ⟨ht.1, ht.2.trans hs.2⟩, he⟩

lemma roots_cd {s : V 3 → ℝ}
    (hs : ∀ p, s p ∈ Ioo 0 (limT p) ∧ residual L (p, s p) = 0) :
    ContDiff ℝ ∞ s := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  obtain ⟨hp, he⟩ := hs p
  obtain ⟨d, hd, dh⟩ := residual_deriv h hp
  have hi : (fderiv ℝ (fun t => residual L (p, t)) (s p)).IsInvertible := by
    rw [dh.hasFDerivAt.fderiv]
    exact .of_inverse (g := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹)
      (ContinuousLinearMap.ext fun t => inv_mul_cancel_right₀ hd.ne' t)
      (ContinuousLinearMap.ext fun t => mul_inv_cancel_right₀ hd.ne' t)
  have ct := (residual_cd h hp.2).tendsCAt (l := pure ())
  obtain ⟨_, u, cu, eu, -, ez, -⟩ := ct.exists_implicit (by simp) he hi
  refine cu.contDiffAt.congr_of_eventuallyEq ?_
  have uc := cu.contDiffAt.continuousAt
  rw [← eu] at hp
  have hc : Continuous limT := continuous_const.div
    ((continuous_apply 0).comp vel_cd.continuous) (fun p => (vel_pos p).ne')
  filter_upwards [uc.eventually (lt_mem_nhds hp.1),
    uc.eventually_lt hc.continuousAt hp.2, ez] with p hlo hhi he
  exact (residual_mono h p).injOn (hs p).1 ⟨hlo, hhi⟩ ((hs p).2.trans he.symm)

lemma exists_surface :
    ∃ σ : V 3 → V 4, ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧
      (∀ p, Function.Injective (fderiv ℝ σ p)) ∧
      range σ = {z | z ∈ inside ∧ L z + z 0 = topTime} := by
  choose s hs using exists_root h
  let σ (p) := s p • vel p
  have cd : ContDiff ℝ ∞ σ := (roots_cd h hs).smul vel_cd
  have m (p) : σ p ∈ inside := vel_inside (hs p).1
  have e (p) : proj (σ p) = p := proj_vel p (hs p).1.1
  refine ⟨σ, cd, ?_, ?_, ?_⟩
  · have c : ContinuousOn proj inside :=
      fun _ hx => (proj_cd hx).continuousAt.continuousWithinAt
    have hs' : IsEmbedding (fun p => (⟨σ p, m p⟩ : inside)) :=
      .of_leftInverse (fun p => e p)
        (continuousOn_iff_continuous_domRestrict.mp c)
        (cd.continuous.subtype_mk m)
    exact IsEmbedding.subtypeVal.comp hs'
  · intro p
    have chain := fderiv_comp p ((proj_cd (m p)).differentiableAt (by simp))
      (cd.differentiable (by simp) p)
    rw [show proj ∘ σ = id from funext e, fderiv_id] at chain
    have inv : Function.LeftInverse (fderiv ℝ proj (σ p)) (fderiv ℝ σ p) :=
      fun x => DFunLike.congr_fun chain.symm x
    exact inv.injective
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨m p, sub_eq_zero.mp (hs p).2⟩
    · rintro ⟨hz, he⟩
      obtain ⟨p, t, ht, rfl⟩ := proj_surj hz
      have eq : residual L (p, t) = 0 := sub_eq_zero.mpr he
      have st : s p = t := (residual_mono h p).injOn
        (hs p).1 ⟨ht, limT_iff.mpr hz.2⟩ ((hs p).2.trans eq.symm)
      rw [← st]
      exact mem_range_self p

end

/-! ## Truncating the collar just after the cut -/

/-- The slice is at F=0; we truncate at F=−1. -/
def height (L : V 4 → ℝ) (z : V 4) := 1 - L z * (topTime - z 0)⁻¹

def cap (L : V 4 → ℝ) : Set (V 4) :=
  {z | rad (sp z) ≤ z 0 ∧ z 0 < topTime ∧ -1 ≤ height L z}

def restrict (X : Collar) (L : V 4 → ℝ) : Collar :=
  { X with U := X.U ∩ {z | z 0 < topTime ∧ -1 < height L z} }

lemma height_zero_iff (ht : z 0 < topTime) :
    height L z = 0 ↔ L z + z 0 = topTime := by
  rw [height, sub_eq_zero, eq_comm, ← div_eq_mul_inv,
    div_eq_one_iff_eq (sub_pos.mpr ht).ne', eq_sub_iff_add_eq]

lemma cap_decay (hz : z ∈ cap L) : L z ≤ 2 * (topTime - z 0) := by
  rw [← div_le_iff₀ (sub_pos.mpr hz.2.1), div_eq_mul_inv]
  exact (le_sub_comm.mp hz.2.2).trans (by norm_num)

lemma cap_small (hz : z ∈ cap L) : L z ≤ 2 :=
  (cap_decay hz).trans <| mul_le_of_le_one_right (by norm_num) <|
    (sub_le_self _ ((rad_nonneg _).trans hz.1)).trans (by norm_num [topTime])

lemma cap_split (hz : z ∈ cap L) : z ∈ inside ∨ z ∈ scri :=
  (lt_or_eq_of_le hz.1).imp (fun hi => ⟨hi, hz.2.1⟩) (fun he => ⟨he, hz.2.1⟩)

lemma body_sub : (restrict X L).body ⊆ X.body :=
  fun _ hz => ⟨hz.1.1, hz.2⟩

lemma body_cap : (restrict X L).body ⊆ cap L :=
  fun _ hz => ⟨hz.2.1.le, hz.2.2, hz.1.2.2.le⟩

section
include h

lemma height_cd (ht : z 0 < topTime) : ContDiffAt ℝ 1 (height L) z :=
  contDiffAt_const.sub (((h.cd _ ht).of_le (by simp)).mul
    ((contDiffAt_const.sub (contDiff_apply ℝ ℝ 0).contDiffAt).inv (sub_pos.mpr ht).ne'))

lemma height_scri (hz : z ∈ scri) : 0 < height L z := by
  rw [height, h.zero _ hz, zero_mul, sub_zero]
  exact zero_lt_one

lemma cap_inside (hz : z ∈ cap L) (hf : height L z ≤ 0) : z ∈ inside :=
  (cap_split hz).resolve_right (fun hs => hf.not_gt (height_scri h hs))

lemma cap_surface :
    {z | z ∈ inside ∧ L z + z 0 = topTime} = cap L ∩ {z | height L z = 0} := by
  ext z
  constructor
  · rintro ⟨hz, eq⟩
    have e := (height_zero_iff hz.2).mpr eq
    exact ⟨⟨hz.1.le, hz.2, e.symm ▸ neg_one_lt_zero.le⟩, e⟩
  · rintro ⟨hz, he : height L z = 0⟩
    exact ⟨cap_inside h hz he.le, (height_zero_iff hz.2.1).mp he⟩

lemma cap_compact {b : ℝ} (hb : b < topTime) :
    IsCompact (cap L ∩ {z | z 0 ≤ b}) := by
  have eq : cap L ∩ {z | z 0 ≤ b} =
      {z | (rad (sp z) ≤ z 0 ∧ z 0 ≤ b) ∧ -1 ≤ height L z} :=
    Set.ext fun _ =>
      ⟨fun hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2.2⟩,
       fun hz => ⟨⟨hz.1.1, hz.1.2.trans_lt hb, hz.2⟩, hz.1.2⟩⟩
  rw [eq]
  refine (compact_cap b).of_isClosed_subset ?_ (fun _ hz => hz.1)
  exact (compact_cap b).isClosed.isClosed_le continuousOn_const
    (fun _ hz => (height_cd h (hz.2.trans_lt hb)).continuousAt.continuousWithinAt)

lemma cap_deriv (hz : z ∈ cap L) (hf : height L z ≤ 0)
    (v : V 4) (hv : (Cone.ofSlice (X.g z)).causal v) (hn : v ≠ 0) (ht : 0 < v 0) :
    fderiv ℝ (height L) z v < 0 := by
  have hi := cap_inside h hz hf
  have hp := h.pos _ hi
  have hg := sub_pos.mpr hi.2
  have di := (hasDerivAt_inv hg.ne').hasFDerivAt.comp z
    ((hasFDerivAt_apply (𝕜 := ℝ) 0 z).const_sub topTime)
  have dl := ((h.cd z hi.2).differentiableAt (by simp)).hasFDerivAt
  rw [show fderiv ℝ (height L) z = _ from ((dl.mul di).const_sub 1).fderiv]
  change - (L z * (-v 0 * (-((topTime - z 0) ^ 2)⁻¹)) +
    (topTime - z 0)⁻¹ * fderiv ℝ L z v) < 0
  rw [neg_mul_neg, neg_lt_zero]
  have := h.time _ hi (cap_small hz) v hv hn
  positivity

variable {f : News} (hx : X.Valid f)
include hx

lemma restrict_valid : (restrict X L).Valid f where
  isOpen := by
    refine hx.isOpen.inter (isOpen_iff_mem_nhds.mpr fun z hz => ?_)
    exact inter_mem ((continuous_apply 0).continuousAt (gt_mem_nhds hz.1))
      ((height_cd h hz.1).continuousAt (lt_mem_nhds hz.2))
  sub := fun _ hz => ⟨hx.sub hz, hz.2, neg_one_lt_zero.trans (height_scri h hz)⟩
  cdG := hx.cdG.mono inter_subset_left
  sliced := fun _ hz => hx.sliced _ hz.1
  cdΩ := hx.cdΩ.mono inter_subset_left
  positive := fun _ hz => hx.positive _ (body_sub hz)
  zero := hx.zero
  flat := hx.flat
  critical := hx.critical
  hessian := hx.hessian
  vacuum := fun _ hz => hx.vacuum _ (body_sub hz)
  parametrizes := hx.parametrizes
  mark := hx.mark

lemma cap_sub : cap L ⊆ X.U := fun _ hz =>
  (cap_split hz).elim (fun hi => h.mem _ hi (cap_small hz)) (fun hs => hx.sub hs)

/-- A cap on the restricted collar. -/
lemma exists_cap : ∃ σ, (restrict X L).Cap f (cap L) (height L) σ 1 := by
  obtain ⟨σ, cd, emb, rank, surface⟩ := exists_surface h
  refine ⟨σ, {
    toValid := restrict_valid h hx
    lower := fun _ hz => ⟨hz.1.le, hz.2, (neg_one_lt_zero.trans (height_scri h hz)).le⟩
    body_sub := body_cap
    compact := fun _ hb => cap_compact h hb
    cont := hx.cdG.continuousOn.mono (cap_sub h hx)
    sliced_cap := fun _ hz => hx.sliced _ (cap_sub h hx hz)
    wall := zero_lt_one
    cdF := fun _ hz => height_cd h hz.2.1
    before := fun _ hz => hz.1.2.2
    F_pos := fun _ hz => height_scri h hz
    boundary := fun _ hz hw => (cap_split hz).elim
      (fun hi => .inr ⟨⟨cap_sub h hx hz, hz.2.1, hw⟩, hi⟩) .inl
    temporal := fun _ hz hf v hv hn => cap_deriv h hz hf v hv hn
      ((hx.sliced _ (cap_sub h hx hz)).causal_pos hv hn)
    end_barrier := ?_
    surface := surface.trans (cap_surface h)
    cd := cd
    embedding := emb
    rank := rank
  }⟩
  refine ⟨L, 0, top_pos, ?_, ?_⟩
  · intro z hz _
    exact ⟨h.pos z hz.2, hx.temporalAt (body_sub hz)
      ((h.cd z hz.2.2).of_le (by simp))
      (h.time z hz.2 (cap_small (body_cap hz)))⟩
  · intro ε hε
    refine ⟨topTime - ε / 2, sub_lt_self _ (half_pos hε), fun z hz ht =>
      (cap_decay (body_cap hz)).trans_lt ?_⟩
    linarith only [ht]

end

/-! ## Global consequences -/

lemma cut_sectionSet :
    {z | z ∈ inside ∧ L z + z 0 = topTime} = sectionSet L := by
  ext z
  refine ⟨fun hz => ⟨⟨hz.1, ?_⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  exact (lt_add_of_pos_right _ (time_pos hz.1)).trans
    (hz.2.trans_lt (by norm_num [topTime]))

variable [Lor.PathTheory] [Lor.LimitAPI] [Lor.GeoAPI] [CurvatureAPI] [Cau.CBG40] [UAPI]

theorem exists_thin {f : News} (hx : X.Valid f)
    {D : Set (V 4)} (ho : IsOpen D) (hd : scri ⊆ D) :
    ∃ B σ, ThinCap X f B σ ∧ B ⊆ D := by
  obtain ⟨L, h'⟩ := (hx.barrier_geometry (hx.isOpen.inter ho)
    (subset_inter hx.sub hd) inter_subset_left).exists_barrier
  have h : IsBarrier X.g X.U L := { h' with mem := fun z hz hl => (h'.mem z hz hl).1 }
  obtain ⟨σ, c⟩ := exists_cap h hx
  have hr : range σ = sectionSet L := by
    rw [c.surface, ← cap_surface h, cut_sectionSet]
  refine ⟨_, σ, {
    sub := body_sub
    germ := ?_
    dev := c.dev
    complete := c.complete
    retarded hg he := c.retarded hg he
    cauchy sol := by rw [hr]; exact (sol.thin h).cauchy
  }, fun z hz => (h'.mem z hz.2 (cap_small (body_cap hz))).2⟩
  intro z hz
  filter_upwards [c.isOpen.mem_nhds (c.sub hz)] with w hw hw' using ⟨hw, hw'.2⟩

public theorem universalAPI [Cau.CBG] : UniversalAPI where
  thin := exists_thin
  exists_universal hx := by
    obtain ⟨_, _, c, _⟩ := exists_thin hx isOpen_univ (subset_univ _)
    obtain ⟨N, g, σ, hg, he⟩ := c.dev.exists_mg
    exact ⟨N, g, σ, hg, c.retarded hg he⟩
  complete {N g M X e _} sol := by
    have hx := sol.collar
    obtain ⟨B, _, c, _⟩ := exists_thin hx isOpen_univ (subset_univ _)
    -- Test geodesics meeting the cut. Start the corresponding geodesic
    -- in the past-complete cap and map it to the given solution.
    have rg := sol.vacuum.toRegular.two
    apply (c.cauchy sol).pastComplete_self rg
    rintro q ⟨z, hz, he⟩ hq t ht
    have hz'' := c.dev.cauchy.subset hz
    have hz' := c.sub hz''
    let p : Tangent (flat 4) := ⟨z, (jac (flat 4) N e z)⁻¹ *ᵥ q.vec⟩
    have iso := sol.iso.toLocalIso.of_le (show 1 ≤ _ by simp)
    have eq : SmoothBranching.tangentMap (flat 4) N e p = q :=
      Tangent.ext he (mulVec_inv_mulVec₀ (iso.det z hz') q.vec)
    have hq' : g.IsCausal (SmoothBranching.tangentMap (flat 4) N e p) := eq.symm ▸ hq
    have hp : X.lor.IsCausal p := (iso.causal_iff hz').mp hq'
    have hl : X.lor.Lives B p t := c.complete p hz'' hp ht
    rw [← eq]
    exact iso.lives hx.regular_lor.two rg (hl.mono c.sub)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Assembly] attribute [instance] NullInfinity.Radiation.universalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation
