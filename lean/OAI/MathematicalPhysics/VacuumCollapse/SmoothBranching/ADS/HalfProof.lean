module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyHalf
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyStrip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
public import Mathlib.Tactic.ScopedNS

/-!
# Half-cylinder extension

We work uniformly with three faces (spatial or either temporal),
using a redundant tangential parameter (ambient spacetime variables)
in Seeley extension. Full jet estimate comes immediately by composition.
The estimate for pure time derivatives follows by testing on fields
modified to be spatially constant near the finitely many sample points.
We also prove the L² estimates by showing boundedness of an
auxiliary positive sampling operator in the normal coordinate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HalfProof

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

sb_fix_matrix

inductive Face
| wall
| late (b : ℝ)
| early (a : ℝ)

variable {k : ℕ∞ω} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ESU → F} {p : ESU} {a b : ℝ}

namespace Face
open SmoothBranching.Extensions

def z : Face → ESU → ℝ
  | wall => ESU.z
  | late b => fun p => b - p.1
  | early a => fun p => p.1 - a

def move : Face → ESU → ℝ → ESU
  | wall => fun p r => ESU.varyZ r p
  | late b => fun p r => (b-r,p.2)
  | early a => fun p r => (a+r,p.2)

variable (u : Face)

def L (f : ESU → F) (p : ESU) :=
  Seeley.line (fun r => f (u.move p r)) (u.z p)

lemma move_z (p : ESU) : u.move p (u.z p) = p := by
  cases u
  · exact ESU.varyZ_z p
  · simp [move, z]
  · simp [move, z]

lemma cm_z : Cm ESU k u.z := by
  cases u
  · exact ESU.cm_z
  · exact fun p => cmAt_const.sub (ESU.cm_fst p)
  · exact fun p => (ESU.cm_fst p).sub cmAt_const

lemma continuous_z : Continuous u.z := (u.cm_z (k := 0)).continuous

def Touch (p : ESU) := u.move p '' Seeley.touch (u.z p)

lemma finite_touch : (u.Touch p).Finite := (Seeley.touch_finite _).image _

lemma touch_pos (hz : 0 ≤ u.z p) : u.Touch p = {p} := by
  rw [Touch, Seeley.touch_nonneg hz, image_singleton, move_z]

lemma L_pos (hz : 0 ≤ u.z p) : u.L f p = f p := by
  rw [L, Seeley.line, ite_eq_left hz, move_z]

lemma L_congr {g : ESU → F} (h : EqOn f g (u.Touch p)) : u.L f p = u.L g p :=
  Seeley.line_congr fun _ hr => h (mem_image_of_mem _ hr)

lemma pos_near (hz : 0 < u.z p) (f : ESU → F) : u.L f =ᶠ[𝓝 p] f :=
  (u.continuous_z.continuousAt.eventually (eventually_gt_nhds hz)).mono
    fun _ h => u.L_pos h.le

local notation "Amb" => ℝ × V 4
local notation "AM" => (line ×ᵐ flat 4)
local notation "PM" => (AM ×ᵐ line)

def P (q : (Amb) × ℝ) : ESU := u.move (ESU.retract q.1) q.2

lemma P_incl (p : ESU) (r : ℝ) : u.P (ESU.incl p,r) = u.move p r := by
  rw [P, ESU.retract_incl]

lemma L_incl (f : ESU → F) : u.L f =
    Seeley.extend (f ∘ u.P) ∘ (fun p => (ESU.incl p,u.z p)) := by
  funext p
  simp only [L, Function.comp_apply, Seeley.extend, P_incl]

section
variable {r : ℝ}

lemma collar {z : ℝ} (hz : z ≤ 0) (hr : r ∈ Seeley.touch z) :
    |z| ≤ 1/8 ∧ 0 ≤ r ∧ r ≤ 1/8 := by
  rcases hz.eq_or_lt with rfl | hz
  · rw [Seeley.touch_nonneg le_rfl, mem_singleton_iff] at hr; rw [hr]; norm_num
  · have h := Seeley.touch_bounds hz hr
    rw [abs_of_neg hz]
    exact ⟨h.1.trans h.2.1, Seeley.nonneg_of_mem hr, h.2.1⟩

lemma P_cd (hz : |u.z p| ≤ 1/8) (hr : r ∈ Icc 0 (1/8)) :
    CdAt PM ESU k u.P (ESU.incl p,r) := by
  have h : CdAt PM ESU k (ESU.retract ∘ Prod.fst) (ESU.incl p,r) :=
    CdAt.comp _ (N := AM)
      (ESU.cdAt_retract (sph.incl_ne_zero p.2))
      ((cdAt_iff_contDiffAt PM AM).mpr contDiff_fst.contDiffAt)
  have hc : CmAt PM k Prod.snd (ESU.incl p,r) :=
    (cmAt_iff_contDiffAt PM).mpr contDiff_snd.contDiffAt
  cases u
  · refine ESU.cdAt_varyZ hc h ?_ ?_
    · change |r| < 1; rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt (by norm_num)
    · simp only [ESU.retract_incl]
      exact hz.trans_lt (by norm_num)
  · exact ((cmAt_const.sub hc).cdAt line).prodMk h.snd
  · exact ((cmAt_const.add hc).cdAt line).prodMk h.snd

lemma P_cd_touch (hz : u.z p ≤ 0) (hr : r ∈ Seeley.touch (u.z p)) :
    CdAt PM ESU k u.P (ESU.incl p,r) :=
  u.P_cd (collar hz hr).1 (collar hz hr).2

lemma cd_P (hz : u.z p ≤ 0) (hf : ∀ q ∈ u.Touch p, CmAt ESU k f q)
    (hr : r ∈ Seeley.touch (u.z p)) :
    ContDiffAt ℝ k (f ∘ u.P) (ESU.incl p,r) := by
  have hm : u.P (ESU.incl p,r) ∈ u.Touch p :=
    u.P_incl p r ▸ mem_image_of_mem _ hr
  exact (cmAt_iff_contDiffAt PM).mp ((hf _ hm).comp _ (u.P_cd_touch hz hr))

end

lemma cm [Seeley.Theory] (hk : k ≤ ∞)
    (hf : ∀ q ∈ u.Touch p, CmAt ESU k f q) :
    CmAt ESU k (u.L f) p := by
  rcases lt_or_ge 0 (u.z p) with hz | hz
  · rw [u.touch_pos hz.le] at hf
    exact (hf p rfl).congr_of_eventuallyEq (u.pos_near hz f)
  · rw [L_incl]
    exact ((ESU.cm_incl p).prodMk (u.cm_z p)).postcomp
      (Seeley.contDiffAt_extend hk (fun _ hr => (u.cd_P hz hf hr).contDiffWithinAt))

/-! ### Making an extension from CmOn

For any compact time slab of positive thickness (width may be small),
we can extend with genuine smoothness through all its boundaries.
Here we don't require estimates on the extension.
-/

section
variable [Seeley.Theory]

lemma cd_extendWithin (hk : k ≤ ∞) {s : Set (Amb)} (hs : UniqueDiffOn ℝ s)
    (hp : ESU.incl p ∈ s) (hz : u.z p ≤ 0)
    {t : Set ESU} (hf : CmOn ESU k f t)
    {d : ℝ} (hd : Seeley.touch (u.z p) ⊆ Iio d)
    (hm : MapsTo u.P (s ×ˢ Icc 0 d) t) :
    ContDiffWithinAt ℝ k (Seeley.extend (f ∘ u.P)) (s ×ˢ univ) (ESU.incl p,u.z p) := by
  refine Seeley.contDiffWithinAt_extend hk hs hp fun r hr => ?_
  have hrt : r < d := hd hr
  have ht : u.P (ESU.incl p,r) ∈ t :=
    hm ⟨hp,Seeley.nonneg_of_mem hr,hrt.le⟩
  have h := (hf _ ht).comp _ (u.P_cd_touch hz hr).cdWithinAt hm
  refine (cmWithinAt_iff_contDiffWithinAt PM).mp (h.mono_of_mem_nhdsWithin ?_)
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod self_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hrt)))

lemma cm_end (hk : k ≤ ∞) (hz : u.z p = 0)
    {t : Set ESU} (hf : CmOn ESU k f t) {d : ℝ} (hd : 0 < d)
    (hm : MapsTo u.P (univ ×ˢ Icc 0 d) t) :
    CmAt ESU k (u.L f) p := by
  have ht : Seeley.touch (u.z p) ⊆ Iio d := by
    rw [hz, Seeley.touch_nonneg le_rfl, singleton_subset_iff]; exact hd
  have h := u.cd_extendWithin hk uniqueDiffOn_univ (mem_univ _) hz.le hf ht hm
  rw [univ_prod_univ, contDiffWithinAt_univ] at h
  rw [L_incl]
  exact ((ESU.cm_incl p).prodMk (u.cm_z p)).postcomp h

lemma cm_wall (hk : k ≤ ∞) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hf : CmOn ESU k f (iSlab I)) :
    CmOn ESU k (wall.L f) (Slab I) := by
  intro p hp
  rcases lt_or_ge 0 (wall.z p) with hz | hz
  · have hi : iSlab I ∈ 𝓝[Slab I] p :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (wall.continuous_z.continuousAt (Ici_mem_nhds hz)))
    exact ((hf p ⟨hp,hz.le⟩).mono_of_mem_nhdsWithin hi).congr_of_eventuallyEq
      ((wall.pos_near hz f).filter_mono nhdsWithin_le_nhds) (wall.L_pos hz.le)
  · have hm : MapsTo wall.P ((I ×ˢ univ) ×ˢ Icc 0 1) (iSlab I) := by
      rintro ⟨x,r⟩ ⟨hx,hr⟩
      refine ⟨hx.1,?_⟩
      change 0 ≤ ESU.z (ESU.varyZ r _)
      rw [ESU.z_varyZ (by rw [abs_of_nonneg hr.1]; exact hr.2)]
      exact hr.1
    have ht : Seeley.touch (wall.z p) ⊆ Iio 1 :=
      fun _ hr => (collar hz hr).2.2.trans_lt (by norm_num)
    have h := wall.cd_extendWithin hk (hI.prod uniqueDiffOn_univ) ⟨hp,trivial⟩ hz hf ht hm
    rw [L_incl]
    exact ((ESU.cm_incl p).prodMk (wall.cm_z p)).cmWithinAt.postcompWithin h
      (fun _ hx => ⟨⟨hx,trivial⟩,trivial⟩)

lemma extend_full (hk : k ≤ ∞) (hab : a < b)
    (hf : CmOn ESU k f (Slab (Icc a b))) :
    ∃ g, EqOn g f (Slab (Icc a b)) ∧ ∀ p ∈ Slab (Icc a b), CmAt ESU k g p := by
  let g (p : ESU) := if p.1 < a then (early a).L f p else (late b).L f p
  have he {p : ESU} (hp : a ≤ p.1) : g p = (late b).L f p :=
    ite_eq_right hp.not_gt
  have heq : EqOn g f (Slab (Icc a b)) :=
    fun _ hp => (he hp.1).trans ((late b).L_pos (sub_nonneg.mpr hp.2))
  refine ⟨g,heq, fun p hp => ?_⟩
  rcases hp.1.eq_or_lt with ha | ha
  · have h : (early a).z p = 0 := sub_eq_zero.mpr ha.symm
    have hm : MapsTo (early a).P (univ ×ˢ Icc 0 (b-a)) (Slab (Icc a b)) :=
      fun q h => show a ≤ a+q.2 ∧ a+q.2 ≤ b from
        ⟨le_add_of_nonneg_right h.2.1, by linarith only [h.2.2]⟩
    refine ((early a).cm_end hk h hf (sub_pos.mpr hab) hm).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (eventually_lt_nhds (ha.symm.trans_lt hab))]
      with q hq
    rcases lt_or_ge q.1 a with h | h
    · exact ite_eq_left h
    · exact (heq ⟨h,hq.le⟩).trans ((early a).L_pos (sub_nonneg.mpr h)).symm
  rcases hp.2.eq_or_lt with hb | hb
  · have h : (late b).z p = 0 := sub_eq_zero.mpr hb.symm
    have hm : MapsTo (late b).P (univ ×ˢ Icc 0 (b-a)) (Slab (Icc a b)) :=
      fun q h => show a ≤ b-q.2 ∧ b-q.2 ≤ b from
        ⟨by linarith only [h.2.2], sub_le_self _ h.2.1⟩
    refine ((late b).cm_end hk h hf (sub_pos.mpr hab) hm).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (eventually_gt_nhds ha)] with q hq
    exact he hq.le
  · have hi : Slab (Icc a b) ∈ 𝓝 p := continuousAt_fst (Icc_mem_nhds ha hb)
    exact ((hf p hp).cmAt hi).congr_of_eventuallyEq (heq.eventuallyEq_of_mem hi)

lemma extend_half (hk : k ≤ ∞) (hab : a < b)
    (hf : CmOn ESU k f (iSlab (Icc a b))) :
    ∃ g, EqOn g f (iSlab (Icc a b)) ∧ ∀ p ∈ iSlab (Icc a b), CmAt ESU k g p := by
  obtain ⟨g,he,hg⟩ := extend_full hk hab (cm_wall hk (uniqueDiffOn_Icc hab) hf)
  exact ⟨g,fun _ hp => (he hp.1).trans (wall.L_pos hp.2), fun _ hp => hg _ hp.1⟩

end

/-! ### Uniform estimate for full jet -/

def R (f : ESU → ℝ) (p : ESU) :=
  Seeley.bound (fun r => f (u.move p r)) (u.z p)

lemma bound_mono {z C : ℝ} {f g : ℝ → ℝ} (h : ∀ t ∈ Seeley.touch z, f t ≤ C * g t) :
    Seeley.bound f z ≤ C * Seeley.bound g z := by
  unfold Seeley.bound
  split
  next hz => exact h z (by rw [Seeley.touch_nonneg hz]; exact rfl)
  next =>
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj => by
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (h _ (Seeley.sample_mem hj)) (Seeley.major_pos j).le)
      (by norm_num)

lemma R_mono {f g : ESU → ℝ} (h : ∀ q ∈ u.Touch p, f q ≤ g q) : u.R f p ≤ u.R g p := by
  rw [← one_mul (u.R g p)]
  exact bound_mono fun _ hr => by rw [one_mul]; exact h _ (mem_image_of_mem _ hr)

lemma R_nonneg {f : ESU → ℝ} (h : ∀ q ∈ u.Touch p, 0 ≤ f q) : 0 ≤ u.R f p := by
  have h0 : u.R (fun _ => 0) p = 0 := by simp [R, Seeley.bound]
  exact h0 ▸ u.R_mono h

lemma R_pos (hz : 0 ≤ u.z p) (f : ESU → ℝ) : u.R f p = f p := by
  rw [R, Seeley.bound, ite_eq_left hz, move_z]

def graph (x : Amb) := (x,u.z (ESU.retract x))

lemma graph_cd : ContDiffAt ℝ k u.graph (ESU.incl p) := by
  exact contDiffAt_id.prodMk ((cmAt_iff_contDiffAt AM).mp
    ((u.cm_z _).comp _ (ESU.cdAt_retract (sph.incl_ne_zero p.2))))

lemma graph_incl (p : ESU) : u.graph (ESU.incl p) = (ESU.incl p,u.z p) := by
  rw [graph, ESU.retract_incl]

/-- No normalization is needed on x itself. -/
lemma via_graph (f : ESU → F) :
    u.L f ∘ ESU.retract = Seeley.extend (f ∘ u.P) ∘ u.graph := rfl

lemma compact_comp {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {s : Set E} (hs : IsCompact s) {f : E → G}
    (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : G → F} {x : E},
      x ∈ s → ContDiffAt ℝ k g (f x) → jnorm k (g ∘ f) x ≤ C * jnorm k g (f x) := by
  have hc : ContinuousOn (fun x => (k.factorial : ℝ) * max 1 (jnorm k f x) ^ k) s :=
    fun x hx => (continuousAt_const.mul
      ((continuousAt_const.max (hf x hx).continuousAt_jnorm).pow _)).continuousWithinAt
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right .., ?_⟩
  intro F _ _ g x hx hg
  refine (jnorm_comp hg (hf x hx)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans (hC x hx)).trans (le_max_left ..))
    (jnorm_nonneg ..)

def Full (k : ℕ) (C : ℝ) (u : Face) (p : ESU) :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ESU → F},
    (∀ q ∈ u.Touch p, CmAt ESU k f q) →
    eNorm k (u.L f) p ≤ C * u.R (eNorm k f) p

lemma full_mono {A C : ℝ} {k : ℕ} (h : Full k A u p) (hle : A ≤ C) : Full k C u p :=
  fun hf => (h hf).trans (mul_le_mul_of_nonneg_right hle (u.R_nonneg fun _ _ => frNorm_nonneg))

def region := {p | |p.1| ≤ (1/8:ℝ) ∧ u.z p ∈ Icc (-(1/8)) 0}

lemma region_compact : IsCompact u.region := by
  have he : u.region =
      ((Icc (-(1/8)) (1/8)) ×ˢ univ) ∩ u.z ⁻¹' Icc (-(1/8)) 0 := by
    ext; simp [region, abs_le]
  rw [he]
  exact (isCompact_Icc.prod isCompact_univ).inter_right (isClosed_Icc.preimage u.continuous_z)

lemma le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma full_local [Seeley.Theory] (k : ℕ) :
    ∃ C, ∀ p ∈ u.region, Full k C u p := by
  have hc := u.region_compact.image (ESU.cm_incl (k := 0)).continuous
  obtain ⟨A,hA,hcmp⟩ := ESU.exists_compare_ambient.{0} k
  obtain ⟨G,hG,hgr⟩ := compact_comp (k := k) (f := u.graph) hc (by
    rintro _ ⟨p,_,rfl⟩; exact u.graph_cd)
  obtain ⟨B,hB,hmv⟩ := compact_comp (k := k) (f := ESU.incl ∘ u.P)
    (hc.prod (isCompact_Icc (a := 0) (b := 1/8))) (by
      rintro ⟨x,r⟩ ⟨⟨p,hp,rfl⟩,hr⟩
      have hz : |u.z p| ≤ 1/8 := abs_le.mpr ⟨hp.2.1,hp.2.2.trans (by norm_num)⟩
      exact (cmAt_iff_contDiffAt PM).mp ((ESU.cm_incl _).comp _ (u.P_cd hz hr)))
  refine ⟨A * G * Seeley.cost k * (B*A), ?_⟩
  intro p hp F _ _ f hf
  have hh (r : ℝ) (hr : r ∈ Seeley.touch (u.z p)) :=
    (u.cd_P hp.2.2 hf hr).contDiffWithinAt (s := univ ×ˢ Ici 0)
  have hg : ContDiffAt ℝ k (Seeley.extend (f ∘ u.P)) (u.graph (ESU.incl p)) :=
    (u.graph_incl p).symm ▸ Seeley.contDiffAt_extend (le_infty k) hh
  have hp' : ESU.incl p ∈ ESU.incl '' u.region := ⟨p,hp,rfl⟩
  refine (hcmp _ p (u.cm (le_infty k) hf)).1.trans ?_
  rw [u.via_graph, mul_assoc (_ * _ * _), mul_assoc (A*_), mul_assoc A]
  refine mul_le_mul_of_nonneg_left ((hgr hp' hg).trans (mul_le_mul_of_nonneg_left ?_ hG)) hA.le
  have hs := Seeley.cost_estimate k uniqueDiffOn_univ (mem_univ _) hh
  rw [univ_prod_univ, jnormWithin_univ] at hs
  rw [u.graph_incl]
  refine hs.trans (mul_le_mul_of_nonneg_left (bound_mono ?_)
    (zero_le_one.trans (Seeley.cost_one_le k)))
  intro r hr
  rw [jnormWithin_eq_jnorm (x := (ESU.incl p,r)) (s := univ ×ˢ Ici 0)
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
    ⟨trivial,Seeley.nonneg_of_mem hr⟩ (u.cd_P hp.2.2 hf hr), ← u.P_incl, mul_assoc]
  have hm : u.P (ESU.incl p,r) ∈ u.Touch p :=
    (u.P_incl p r).symm ▸ mem_image_of_mem _ hr
  have h := hmv (x := (ESU.incl p,r)) ⟨hp',(collar hp.2.2 hr).2⟩
    (g := f ∘ ESU.retract) (ESU.cmAt_iff_retract.mp (hf _ hm))
  rw [← Function.comp_assoc, ESU.comp_retract_incl] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hcmp _ _ (hf _ hm)).2 hB)

def centered : Face → Face
| wall => wall
| late _ => late 0
| early _ => early 0

lemma center (hz : u.z p ∈ Icc (-(1/8)) 0) :
    ∃ a : ℝ, ∃ x : ESU, ESU.shift a x = p ∧ |x.1| ≤ 1/8 ∧
      (∀ q, u.z (ESU.shift a q) = u.centered.z q) ∧
      ∀ q r, u.move (ESU.shift a q) r = ESU.shift a (u.centered.move q r) := by
  have hb : |u.z p| ≤ 1/8 := abs_le.mpr ⟨hz.1,hz.2.trans (by norm_num)⟩
  cases u with
  | wall =>
    exact ⟨p.1,(0,p.2),Prod.ext (zero_add _) rfl,by norm_num, fun _ => rfl, fun _ _ => rfl⟩
  | late b =>
    have h : |p.1-b| ≤ 1/8 := (abs_sub_comm _ _).trans_le hb
    refine ⟨b,(p.1-b,p.2),Prod.ext (sub_add_cancel ..) rfl,h,?_,?_⟩
    · intro q; change b-(q.1+b) = 0-q.1; ring
    · intro q r; refine Prod.ext ?_ rfl; change b-r = 0-r+b; ring
  | early a =>
    refine ⟨a,(p.1-a,p.2),Prod.ext (sub_add_cancel ..) rfl,hb,?_,?_⟩
    · intro q; change q.1+a-a = q.1-0; ring
    · intro q r; refine Prod.ext ?_ rfl; change a+r = 0+r+a; ring

lemma full_center {k : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ p ∈ u.centered.region, Full k C u.centered p) (p : ESU) :
    Full k C u p := by
  intro F _ _ f hf
  rcases lt_or_ge 0 (u.z p) with hp | hp
  · rw [u.R_pos hp.le]
    exact (frNorm_congr (u.pos_near hp f)).trans_le
      (le_mul_of_one_le_left frNorm_nonneg hC)
  rcases lt_or_ge (u.z p) (-(1/8)) with hp' | hp'
  · have he : u.L f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [u.continuous_z.continuousAt.eventually (eventually_lt_nhds hp')] with q hq
      rw [L_incl]
      exact Seeley.extend_far hq
    exact ((frNorm_congr he).trans frNorm_zero_fun).trans_le
      (mul_nonneg (zero_le_one.trans hC) (u.R_nonneg fun _ _ => frNorm_nonneg))
  obtain ⟨a,x,rfl,hx,hz,hm⟩ := u.center (p := p) ⟨hp',hp⟩
  have he : u.centered.L (fun q => f (ESU.shift a q)) = (fun q => u.L f (ESU.shift a q)) := by
    funext q
    simp only [L, hz, hm]
  have hx' : x ∈ u.centered.region := ⟨hx,by rw [← hz]; exact ⟨hp',hp⟩⟩
  have hc : ∀ q ∈ u.centered.Touch x, CmAt ESU k (fun q => f (ESU.shift a q)) q := by
    rintro _ ⟨r,hr,rfl⟩
    exact (hf _ ⟨r,by rw [hz]; exact hr,hm ..⟩).comp _ (ESU.cd_shift a _)
  have ht := h x hx' hc
  rw [he, eNorm_shift] at ht
  simpa only [R, hz, hm, eNorm_shift] using ht

variable [Seeley.Theory]

lemma exists_full (k : ℕ) : ∃ C, 1 ≤ C ∧ ∀ u p, Full k C u p := by
  obtain ⟨A,hA⟩ := wall.full_local k
  obtain ⟨B,hB⟩ := (late 0).full_local k
  obtain ⟨C,hC⟩ := (early 0).full_local k
  let D := max (max 1 A) (max B C)
  have hD : 1 ≤ D := le_max_of_le_left (le_max_left ..)
  refine ⟨D,hD,fun u => u.full_center hD (fun p hp => ?_)⟩
  cases u
  · exact wall.full_mono (hA p hp) (le_max_of_le_left (le_max_right ..))
  · exact (late 0).full_mono (hB p hp) (le_max_of_le_right (le_max_left ..))
  · exact (early 0).full_mono (hC p hp) (le_max_of_le_right (le_max_right ..))

def K (k : ℕ) := (exists_full k).choose

lemma K_one (k : ℕ) : 1 ≤ K k := (exists_full k).choose_spec.1

lemma K_nonneg (k : ℕ) : 0 ≤ K k := zero_le_one.trans (K_one k)

lemma full {k : ℕ} (hf : ∀ q ∈ u.Touch p, CmAt ESU k f q) :
    eNorm k (u.L f) p ≤ K k * u.R (eNorm k f) p :=
  (exists_full k).choose_spec.2 u p hf

/-! ### Pure time and zero-order estimates -/

omit [Seeley.Theory] in
lemma nearby_fix {X : Type} [MetricSpace X] {s : Set X} (hs : s.Finite) :
    ∃ g : X → X, ∀ x ∈ s, g =ᶠ[𝓝 x] fun _ => x := by
  classical
  let P (z x : X) := ∀ y ∈ s, y ≠ x → dist z x < dist z y
  let g (z : X) := if h : ∃ x ∈ s, P z x then h.choose else z
  refine ⟨g, fun x hx => ?_⟩
  have hP : ∀ᶠ z in 𝓝 x, P z x := by
    refine (eventually_all_finite hs).mpr fun y _ => ?_
    rcases eq_or_ne y x with he | he
    · exact .of_forall fun _ h => (h he).elim
    · have hd : dist x x < dist x y := by simpa using he.symm
      exact (isOpen_lt (continuous_id.dist continuous_const)
          (continuous_id.dist continuous_const) |>.eventually_mem hd).mono
        fun _ h _ => h
  filter_upwards [hP] with z hz
  have h : ∃ x ∈ s, P z x := ⟨x,hx,hz⟩
  refine (dite_eq_left h).trans (by_contra fun hn => ?_)
  exact (hz _ h.choose_spec.1 hn).not_gt (h.choose_spec.2 _ hx (Ne.symm hn))

lemma value (f : ESU → F) (p : ESU) :
    ‖u.L f p‖ ≤ K 0 * u.R (fun q => ‖f q‖) p := by
  obtain ⟨g,h⟩ := nearby_fix (u.finite_touch (p := p))
  have hc (x) (hx : x ∈ u.Touch p) : CmAt ESU (0:ℕ) (f ∘ g) x :=
    cmAt_const.congr_of_eventuallyEq ((h x hx).fun_comp f)
  have he : EqOn f (f ∘ g) (u.Touch p) :=
    fun x hx => congrArg f (h x hx).eq_of_nhds.symm
  rw [u.L_congr he, ← frNorm_zero (fr := ESU.frame)]
  exact (u.full hc).trans (mul_le_mul_of_nonneg_left
    (u.R_mono (fun x hx => (frNorm_zero.trans (congrArg _ (he hx).symm)).le))
    (K_nonneg _))

def tSum (k : ℕ) (f : ESU → F) (p : ESU) :=
  ∑ j ∈ Finset.range (k+1), ‖Ederivs (List.replicate j 0) f p‖

omit [Seeley.Theory] in
lemma tSum_nonneg (k : ℕ) (f : ESU → F) (p : ESU) : 0 ≤ tSum k f p :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [Seeley.Theory] in
lemma frozen {k : ℕ} (hf : CmAt ESU k f p) :
    CmAt ESU k (fun q => f (q.1,p.2)) p ∧
      eNorm k (fun q => f (q.1,p.2)) p ≤ tSum k f p := by
  obtain ⟨t,x⟩ := p
  let g (q : ESU) := f (q.1,x)
  have hc (y : S3) : CmAt ESU k g (t,y) :=
    hf.comp (M := ESU) (N := ESU) (p := fun q => (q.1,x)) (t,y)
      (((ESU.cm_fst _).cdAt line).prodMk cdAt_const)
  refine ⟨hc _, (ESU.isCylFrame.frNorm_le_iff_slice (hc x)).mpr fun j hj => ?_⟩
  have h (y : S3) : Ederivs (List.replicate j 0) g (t,y) =
      Ederivs (List.replicate j 0) f (t,x) :=
    (Ederivs_time j ((hc y).of_le (Nat.cast_le.mpr hj))).trans
      (Ederivs_time j (hf.of_le (Nat.cast_le.mpr hj))).symm
  change qNorm _ (fun y => Ederivs _ _ _) _ ≤ _
  rw [funext h]
  exact (frNorm_const _).le.trans (Finset.single_le_sum
    (f := fun j => ‖Ederivs (List.replicate j 0) f (t,x)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

lemma time {k j : ℕ} (hj : j ≤ k)
    (hf : ∀ q ∈ u.Touch p, CmAt ESU k f q) :
    ‖Ederivs (List.replicate j 0) (u.L f) p‖ ≤ K k * u.R (tSum k f) p := by
  obtain ⟨t,x⟩ := p
  -- Freeze spatially near each of the finitely many sample locations,
  -- simultaneously. This doesn't change the extended function along
  -- our time line (possible sample spatial positions there are the
  -- same for a wall face, or just x for a temporal face).
  let s := insert x (Prod.snd '' u.Touch (t,x))
  obtain ⟨a,ha⟩ := nearby_fix (s := s) ((u.finite_touch.image _).insert _)
  let g (p : ESU) := f (p.1,a p.2)
  have hc (p) (hp : p ∈ u.Touch (t,x)) : CmAt ESU k g p ∧ eNorm k g p ≤ tSum k f p := by
    have hm : p.2 ∈ s := mem_insert_of_mem _ (mem_image_of_mem _ hp)
    have he : g =ᶠ[𝓝 p] fun q => f (q.1,p.2) := by
      filter_upwards [continuousAt_snd.eventually (ha p.2 hm)] with q hq
      dsimp only [g]
      rw [hq]
    obtain ⟨h1,h2⟩ := frozen (hf _ hp)
    exact ⟨h1.congr_of_eventuallyEq he,(frNorm_congr he).trans_le h2⟩
  have hg : ∀ p ∈ u.Touch (t,x), CmAt ESU k g p := fun p hp => (hc p hp).1
  have he (v : ℝ) : u.L f (v,x) = u.L g (v,x) := by
    apply u.L_congr
    intro p hp
    have hm : p.2 ∈ s := by
      obtain ⟨r,hr,rfl⟩ := hp
      cases u
      · exact mem_insert_of_mem _
          ⟨wall.move (t,x) r, ⟨r,hr,rfl⟩,rfl⟩
      · exact mem_insert ..
      · exact mem_insert ..
    exact congrArg f (Prod.ext rfl (ha _ hm).eq_of_nhds.symm)
  rw [Ederivs_time j ((u.cm (le_infty k) hf).of_le (Nat.cast_le.mpr hj)), funext he,
    ← Ederivs_time j ((u.cm (le_infty k) hg).of_le (Nat.cast_le.mpr hj))]
  exact (norm_frDs_le_frNorm (by simpa using hj)).trans ((u.full hg).trans
    (mul_le_mul_of_nonneg_left (u.R_mono (fun p hp => (hc p hp).2)) (K_nonneg _)))

end Face

/-! ### Measure bound for the sampling branches

On each active region the branch pushes volume to at most twice volume;
this uses only that in the normal coordinate the slope has modulus at
least one, and the bounded variation factor of the latitude density
in the small collar.
-/

open MeasureTheory

lemma sample_meas (j : ℕ) : Measurable (Seeley.sample j) :=
  measurable_const.mul measurable_id

lemma sample_vol (j : ℕ) : volume.map (Seeley.sample j) ≤ volume := by
  unfold Seeley.sample
  rw [Real.map_volume_mul_left (neg_ne_zero.mpr (Seeley.scale_pos j).ne')]
  have h : ENNReal.ofReal |(-Seeley.scale j)⁻¹| ≤ 1 := by
    rw [abs_inv, abs_neg, abs_of_pos (Seeley.scale_pos j), ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ (Seeley.scale_one_le j)
  exact Measure.le_iff'.mpr fun s => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left bot_le h

lemma active_meas (j : ℕ) : MeasurableSet {z | Seeley.Active z j} :=
  measurableSet_Iio.inter
    (measurableSet_le (measurable_const.mul measurable_id'.neg) measurable_const)

namespace Lat

local notation "μ" => volume.prod area2

def D (j : ℕ) := {x : S3 | Seeley.Active (S3.z x) j}

def T (j : ℕ) (x : S3) := S3.latitude (S3.foot x) (Seeley.sample j (S3.z x))

lemma zm : Measurable S3.z := (S3.cm_z (k := 0)).continuous.measurable

lemma dm (j : ℕ) : MeasurableSet (D j) := zm (active_meas j)

attribute [local irreducible] S3.xyz S3.latitude S3.foot
lemma foot_meas : Measurable S3.foot := by
  have h : Measurable (sph.toSph (n := 2)) :=
    measurable_of_continuousOn_compl_singleton 0 (fun x hx =>
      (sph.cdAt_toSph (v := x) (k := 0) hx).continuousAt.continuousWithinAt)
  unfold S3.foot
  exact h.comp (S3.cm_xyz (k := 0)).continuous.measurable

lemma tm (j : ℕ) : Measurable (T j) := by
  have h := S3.continuous_latitude.measurable.comp
    (((sample_meas j).comp zm).prodMk foot_meas)
  exact h

def band := Ioo (-1 : ℝ) 1 ×ˢ (@univ S2)

def dens (z : ℝ) := ENNReal.ofReal (Real.sqrt (1-z^2))

def pull (f : S3 → ENNReal) : ℝ × S2 → ENNReal :=
  band.indicator (fun p => dens p.1 * f (S3.latitude p.2 p.1))

variable {f : S3 → ENNReal}

lemma bm : MeasurableSet band := measurableSet_Ioo.prod .univ

lemma pull_m (hf : Measurable f) : Measurable (pull f) := by
  have hd : Continuous dens := ENNReal.continuous_ofReal.comp
    ((continuous_const.sub (continuous_id.pow 2)).sqrt)
  exact ((hd.measurable.comp measurable_fst).mul
    (hf.comp S3.continuous_latitude.measurable)).indicator bm

lemma integral_pull (hf : Measurable f) :
    ∫⁻ x, f x ∂area3 = ∫⁻ p, pull f p ∂μ := by
  rw [pull, lintegral_indicator bm]
  exact S3.change_latitude.push _ hf

lemma dens_le (z : ℝ) {w : ℝ} (hw : w ∈ Icc 0 (1/8)) :
    dens z ≤ 2 * dens w := by
  have hz : dens z ≤ 1 := by
    rw [dens, ENNReal.ofReal_le_one, Real.sqrt_le_iff]
    exact ⟨zero_le_one, by linarith [sq_nonneg z]⟩
  have h : 1/2 ≤ Real.sqrt (1-w^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hw.1,hw.2])
  have e : (1:ENNReal) = 2 * ENNReal.ofReal (1/2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact hz.trans (e.trans_le
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal h) bot_le))

lemma point (j : ℕ) (p : ℝ × S2) :
    pull ((D j).indicator (fun x => f (T j x))) p ≤
      2 * pull f (Prod.map (Seeley.sample j) id p) := by
  obtain ⟨z,y⟩ := p
  by_cases hb : (z,y) ∈ band
  · rw [pull, indicator_of_mem hb]
    by_cases h : S3.latitude y z ∈ D j
    · have hz : S3.z (S3.latitude y z) = z := S3.z_latitude y (Ioo_subset_Icc_self hb.1)
      have he : S3.foot (S3.latitude y z) = y := by
        have ha := S3.latitude_foot (S3.latitude y z)
        rw [hz] at ha
        have hmm : (z, S3.foot (S3.latitude y z)) ∈ band := ⟨hb.1,trivial⟩
        exact (Prod.mk.inj (S3.change_latitude.inj hmm hb ha)).2
      rw [indicator_of_mem h, T, hz, he]
      have ha : Seeley.Active z j := by rw [← hz]; exact h
      have hw := (Face.collar ha.1.le (Seeley.sample_mem (Seeley.mem_nodes.mpr ha))).2
      have hm : Prod.map (Seeley.sample j) id (z,y) ∈ band :=
        ⟨⟨by exact (by norm_num : (-1:ℝ) < 0).trans_le hw.1, hw.2.trans_lt (by norm_num)⟩,trivial⟩
      rw [pull, indicator_of_mem hm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (dens_le z hw) bot_le
    · rw [indicator_of_notMem h, mul_zero]; exact bot_le
  · rw [pull, indicator_of_notMem hb]; exact bot_le

lemma estimate (j : ℕ) (hf : Measurable f) :
    ∫⁻ x, f x ∂(area3.restrict (D j)).map (T j) ≤ 2 * ∫⁻ x, f x ∂area3 := by
  let A := Prod.map (Seeley.sample j) (id : S2 → S2)
  have ma : Measurable A := (sample_meas j).prodMap measurable_id
  have ha : (μ).map A ≤ μ := by
    unfold A
    rw [← Measure.map_prod_map _ _ (sample_meas j) measurable_id, Measure.map_id]
    exact Measure.prod_mono (sample_vol j) le_rfl
  rw [lintegral_map hf (tm j), ← lintegral_indicator (dm j),
    integral_pull ((show Measurable (fun a => f (T j a)) from hf.comp (tm j)).indicator (dm j)),
    integral_pull hf]
  calc
    _ ≤ ∫⁻ p, 2 * pull f (A p) ∂μ := lintegral_mono (point j)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (by simp), ← lintegral_map (pull_m hf) ma]
      exact mul_le_mul_of_nonneg_left (lintegral_mono' ha le_rfl) bot_le

lemma map_le (j : ℕ) :
    (area3.restrict (D j)).map (T j) ≤ area3 + area3 := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have h := estimate j ((measurable_const (a := 1)).indicator hs)
  simpa [lintegral_indicator hs, two_mul] using h

end Lat

namespace Face

variable (u : Face)

def D (j : ℕ) := {p | Seeley.Active (u.z p) j}
def T (j : ℕ) (p : ESU) := u.move p (Seeley.sample j (u.z p))

lemma dm (j : ℕ) : MeasurableSet (u.D j) := u.continuous_z.measurable (active_meas j)

lemma map_time (j : ℕ) (c : ℝ)
    (he : u.T j = Prod.map (fun x => c + Seeley.sample j x) id) :
    Measurable (u.T j) ∧
      (volESU.restrict (u.D j)).map (u.T j) ≤ volESU + volESU := by
  have hm : Measurable (fun x => c + Seeley.sample j x) :=
    measurable_const.add (sample_meas j)
  have mt : Measurable (u.T j) := he.symm ▸ hm.prodMap measurable_id
  refine ⟨mt,(Measure.map_mono Measure.restrict_le_self mt).trans
    (le_trans ?_ (le_add_of_nonneg_right (Measure.zero_le _)))⟩
  rw [he, volESU, ← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  apply Measure.prod_mono _ le_rfl
  have hm' : Measurable (fun x => c + x) := measurable_const.add measurable_id
  rw [show (fun x => c + Seeley.sample j x) = (fun x => c + x) ∘ Seeley.sample j from rfl,
    ← Measure.map_map hm' (sample_meas j)]
  exact (Measure.map_mono (sample_vol j) hm').trans_eq (map_add_left_eq_self volume _)

lemma map_good (j : ℕ) :
    Measurable (u.T j) ∧
      (volESU.restrict (u.D j)).map (u.T j) ≤ volESU + volESU := by
  cases u with
  | late b =>
    refine map_time _ j (b - Seeley.sample j b) ?_
    funext p
    refine Prod.ext ?_ rfl
    change b-Seeley.sample j (b-p.1) = b-Seeley.sample j b+Seeley.sample j p.1
    unfold Seeley.sample; ring
  | early a =>
    refine map_time _ j (a - Seeley.sample j a) ?_
    funext p
    refine Prod.ext ?_ rfl
    change a+Seeley.sample j (p.1-a) = a-Seeley.sample j a+Seeley.sample j p.1
    unfold Seeley.sample; ring
  | wall =>
    have hT : wall.T j = Prod.map id (Lat.T j) := rfl
    have hD : wall.D j = univ ×ˢ Lat.D j := Set.ext fun p =>
      ⟨fun h => ⟨trivial,h⟩, fun h => h.2⟩
    rw [hT, hD]
    refine ⟨measurable_id.prodMap (Lat.tm j), ?_⟩
    rw [volESU, ← Measure.prod_restrict, Measure.restrict_univ,
      ← Measure.map_prod_map _ _ measurable_id (Lat.tm j), Measure.map_id, ← Measure.prod_add]
    exact Measure.prod_mono le_rfl (Lat.map_le j)

end Face

/-! ### L² bound for the positive sampling operator -/

def Two (μ : Measure ESU) (f : ESU → ℝ) (C : ℝ) :=
  MemLp f 2 μ ∧ lpNorm f 2 μ ≤ C

namespace Two

variable {f g : ESU → ℝ} {C C' : ℝ} {μ ν : Measure ESU}

lemma mono (h : Two μ f C) (hc : C ≤ C') : Two μ f C' :=
  ⟨h.1,h.2.trans hc⟩

lemma nonneg (h : Two μ f C) : 0 ≤ C := lpNorm_nonneg.trans h.2

lemma add (h : Two μ f C) (h' : Two μ g C') :
    Two μ (f + g) (C+C') :=
  ⟨h.1.add h'.1,(lpNorm_add_le h.1 (by norm_num)).trans (add_le_add h.2 h'.2)⟩

lemma sum {ι : Type} (s : Finset ι) {f : ι → ESU → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ s, Two μ (f i) (C i)) :
    Two μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, C i) := by
  refine ⟨memLp_finsetSum _ (fun i hi => (h i hi).1),?_⟩
  rw [show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from funext fun x => (Finset.sum_apply ..).symm]
  exact (lpNorm_sum_le (fun i hi => (h i hi).1) (by norm_num)).trans
    (Finset.sum_le_sum fun i hi => (h i hi).2)

lemma smul (h : Two μ f C) {c : ℝ} (hc : 0 ≤ c) :
    Two μ (fun x => c * f x) (c * C) := by
  change Two μ (c • f) _
  refine ⟨h.1.const_smul c, ?_⟩
  rw [ltwo_smul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h.2 hc

lemma mono_measure (h : Two μ f C) (hle : ν ≤ μ) : Two ν f C :=
  ⟨h.1.mono_measure hle,(ltwo_mono_measure h.1 hle).trans h.2⟩

lemma congr (h : Two μ f C) (he : f =ᵐ[μ] g) : Two μ g C :=
  ⟨h.1.ae_eq he,(ltwo_congr he).symm.trans_le h.2⟩

lemma doub (h : Two μ f C) : Two (μ+μ) f (2*C) :=
  ⟨(eltwo_add_measure.trans_lt
      (ENNReal.add_lt_top.mpr ⟨h.1.eLpNorm_lt_top,h.1.eLpNorm_lt_top⟩)),
    (ltwo_add_measure h.1 h.1).trans (by rw [two_mul]; exact add_le_add h.2 h.2)⟩

lemma indicator {s : Set ESU} (hs : MeasurableSet s) (h : Two (μ.restrict s) f C) :
    Two μ (s.indicator f) C := by
  have h' := (memLp_indicator_iff_restrict hs).mpr h.1
  refine ⟨h',?_⟩
  rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hs, toReal_eLpNorm]
  exact h.2

lemma comp {A : ESU → ESU} (h : Two ν f C) (ma : Measurable A) (hle : μ.map A ≤ ν) :
    Two μ (f ∘ A) C := by
  have h' := h.mono_measure hle
  have hm : MeasurePreserving A μ (μ.map A) := ⟨ma,rfl⟩
  exact ⟨h'.1.comp_measurePreserving hm, (ltwo_comp h'.1 hm).trans_le h'.2⟩

lemma limit {g : ℕ → ESU → ℝ} (h : ∀ n, Two μ (g n) C)
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : Two μ f C := by
  have hm n := (h n).1.aestronglyMeasurable
  have mf := aestronglyMeasurable_of_tendsto_ae _ hm (.of_forall ht)
  have he : eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm f mf (.of_forall ht)).trans
      (liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun n => ?_)))
    rw [ENNReal.le_ofReal_iff_toReal_le (h n).1.eLpNorm_lt_top.ne (h n).nonneg,toReal_eLpNorm]
    exact (h n).2
  refine ⟨(he.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [← toReal_eLpNorm]
  exact ENNReal.toReal_le_of_le_ofReal (h 0).nonneg he

end Two

namespace Face

variable (u : Face)

lemma two_R {f : ESU → ℝ} {C : ℝ} (hf : Two volESU f C) :
    Two volESU (u.R f) (3*C) := by
  let s := {p | 0 ≤ u.z p}
  have hs : MeasurableSet s := measurableSet_le measurable_const u.continuous_z.measurable
  let g (j : ℕ) := (u.D j).indicator (f ∘ u.T j)
  let b (j : ℕ) (p) := Seeley.major j * g j p
  let seq (n : ℕ) (p) := s.indicator f p + (1/2) * ∑ j ∈ Finset.range n, b j p
  apply Two.limit (g := seq)
  · intro n
    have hb (j : ℕ) : Two volESU (b j) (Seeley.major j * (2*C)) :=
      (Two.indicator (u.dm j) (hf.doub.comp (u.map_good j).1 (u.map_good j).2)).smul
        (Seeley.major_pos j).le
    refine ((Two.indicator hs (hf.mono_measure Measure.restrict_le_self)).add
      ((Two.sum (Finset.range n) (fun j _ => hb j)).smul (c := 1/2) (by norm_num))).mono ?_
    rw [← Finset.sum_mul, show 3 * C = C + 1/2 * (2 * (2 * C)) by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (sum_le_hasSum _ (fun j _ => (Seeley.major_pos j).le) Seeley.major_sum)
        (mul_nonneg (by norm_num) hf.nonneg)) (by norm_num))
  · intro p
    have hh : HasSum (fun j => b j p) (∑ j ∈ Seeley.nodes (u.z p), b j p) := by
      refine hasSum_sum_of_ne_finset_zero ?_
      intro j hj
      have hn : p ∉ u.D j := fun h => hj (Seeley.mem_nodes.mpr h)
      simp [b, g, hn]
    have he : u.R f p = s.indicator f p + 1/2 * ∑ j ∈ Seeley.nodes (u.z p), b j p := by
      by_cases hp : 0 ≤ u.z p
      · have hem : Seeley.nodes (u.z p) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun j hj => (Seeley.mem_nodes.mp hj).1.not_ge hp
        rw [u.R_pos hp, indicator_of_mem (show p ∈ s from hp), hem,
          Finset.sum_empty, mul_zero, add_zero]
      · rw [indicator_of_notMem (show p ∉ s from hp), zero_add, R, Seeley.bound, ite_eq_right hp,
          div_mul_eq_mul_div, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by
          have h : p ∈ u.D j := Seeley.mem_nodes.mp hj
          simp only [b, g, indicator_of_mem h]
          rfl
    rw [he]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hh.tendsto_sum_nat)

lemma two_restrict {s t : Set ESU} (ms : MeasurableSet s) (mt : MeasurableSet t)
    (h : ∀ p ∈ t, u.Touch p ⊆ s)
    {f : ESU → ℝ} {C : ℝ} (hf : Two (volESU.restrict s) f C) :
    Two (volESU.restrict t) (u.R f) (3*C) := by
  refine ((u.two_R (Two.indicator ms hf)).mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem mt] with p hp
  exact le_antisymm (u.R_mono fun q hq => (indicator_of_mem (h p hp hq) _).le)
    (u.R_mono fun q hq => (indicator_of_mem (h p hp hq) _).ge)
end Face

/-! ### Iterating

We do estimates on data that are genuinely smooth (`CmAt`,
not within) on their slab; at the very end we'll downgrade
the hypothesis to `CmOn`.
-/

open Face

variable [Seeley.Theory]

def fee (k : ℕ) :=
  max (K k) (max ((frameWords k).card * K k * 3) (((k+1:ℕ):ℝ) * (K k * 3)))

lemma fee_K (k : ℕ) : K k ≤ fee k := le_max_left ..

lemma fee_one (k : ℕ) : 1 ≤ fee k := (K_one k).trans (fee_K k)

lemma fee_pow (k n : ℕ) : 0 ≤ fee k ^ n :=
  pow_nonneg (zero_le_one.trans (fee_one k)) _

local notation "vol(" s ")" => volESU.restrict s

def Near (s : Set ESU) (k : ℕ∞ω) (f : ESU → F) := ∀ x ∈ s, CmAt ESU k f x

structure Link (n : ℕ) (s t : Set ESU) (U : (ESU → F) → ESU → F) : Prop where
  congr {f g} : EqOn f g s → EqOn (U f) (U g) t
  cm {k : ℕ∞ω} {f} : k ≤ ∞ → Near s k f → Near t k (U f)
  sup {B f} : 0 ≤ B → (∀ x ∈ s, ‖f x‖ ≤ B) → ∀ x ∈ t, ‖U f x‖ ≤ fee 0 ^ n * B
  ds {k : ℕ} {f B} : Near s k f → 0 ≤ B → DSup k f s B → DSup k (U f) t (fee k ^ n * B)
  norm {k : ℕ} {f} : Near s k f → DGood k vol(s) f →
    DGood k vol(t) (U f) ∧
    dNorm k vol(t) (U f) ≤ fee k ^ n * dNorm k vol(s) f ∧
    dTimeNorm k vol(t) (U f) ≤ fee k ^ n * dTimeNorm k vol(s) f

variable {s t : Set ESU} {n : ℕ} {U : (ESU → F) → ESU → F}

lemma Link.comp {m : ℕ} {v : Set ESU} {W : (ESU → F) → ESU → F}
    (h : Link n s t U) (g : Link m t v W) : Link (m+n) s v (W ∘ U) where
  congr he := g.congr (h.congr he)
  cm hk hf := g.cm hk (h.cm hk hf)
  sup hB hb := by
    rw [pow_add, mul_assoc]
    exact g.sup (mul_nonneg (fee_pow ..) hB) (h.sup hB hb)
  ds hf hB hb := by
    rw [pow_add, mul_assoc]
    exact g.ds (h.cm (le_infty _) hf) (mul_nonneg (fee_pow ..) hB) (h.ds hf hB hb)
  norm hf fd := by
    rw [pow_add, mul_assoc, mul_assoc]
    obtain ⟨fd',hd,ht⟩ := h.norm hf fd
    obtain ⟨fd'',hd',ht'⟩ := g.norm (h.cm (le_infty _) hf) fd'
    exact ⟨fd'',hd'.trans (mul_le_mul_of_nonneg_left hd (fee_pow ..)),
      ht'.trans (mul_le_mul_of_nonneg_left ht (fee_pow ..))⟩

omit [Seeley.Theory] in
lemma t_nonneg {k : ℕ} {μ : Measure ESU} : 0 ≤ dTimeNorm k μ f :=
  Finset.sum_nonneg fun _ _ => lpNorm_nonneg

omit [Seeley.Theory] in
lemma t_two {k : ℕ} {μ : Measure ESU} (hf : DGood k μ f) :
    Two μ (tSum k f) (dTimeNorm k μ f) := by
  unfold tSum dTimeNorm
  refine Two.sum _ fun j hj => ?_
  have h := hf.fits (List.replicate j 0)
    (by rw [List.length_replicate]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  exact ⟨h.norm,(lpNorm_norm h.aestronglyMeasurable _).le⟩

variable (F) in
lemma link (ms : MeasurableSet s) (mt : MeasurableSet t)
    (u : Face) (h : ∀ p ∈ t, u.Touch p ⊆ s) :
    Link 1 s t (u.L (F := F)) where
  congr he _ hp := u.L_congr (he.mono (h _ hp))
  cm hk hf _ hp := u.cm hk (fun _ hq => hf _ (h _ hp hq))
  sup hb hf p hp := by
    rw [pow_one]
    exact (u.value _ _).trans ((mul_le_mul_of_nonneg_left
      (Seeley.bound_le hb (fun _ hr => hf _ (h p hp (mem_image_of_mem _ hr)))) (K_nonneg 0)).trans
      (mul_le_mul_of_nonneg_right (fee_K _) hb))
  ds {k f B} hf hb he w hw p hp := by
    have hr : u.R (eNorm k f) p ≤ B :=
      Seeley.bound_le hb (fun _ hr =>
        frNorm_le_iff.mpr (fun _ hv => he _ hv _ (h p hp (mem_image_of_mem _ hr))))
    rw [pow_one]
    exact (norm_frDs_le_frNorm hw).trans
      ((u.full (fun _ hq => hf _ (h _ hp hq))).trans
        ((mul_le_mul_of_nonneg_left hr (K_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (fee_K _) hb)))
  norm {k f} hf hg := by
    have hc := fun p hp q hq => hf q (h p hp hq)
    have he := u.two_restrict ms mt h ⟨hg.mem_eNorm,hg.ltwo_eNorm⟩
    have ha := ae_restrict_mem (μ := volESU) mt
    obtain ⟨gd,hd⟩ := DGood.compare
      (ha.mono fun p hp => u.cm (le_infty _) (hc p hp))
      (K_nonneg k) he.1 he.2
      (ha.mono fun p hp => u.full (hc p hp))
    rw [pow_one]
    rw [← mul_assoc] at hd
    refine ⟨gd, hd.trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left ..)) dNorm_nonneg), ?_⟩
    have ht := (u.two_restrict ms mt h (t_two hg)).smul (K_nonneg k)
    calc
      _ ≤ ∑ _j ∈ Finset.range (k+1), K k * (3 * dTimeNorm k vol(s) f) := by
        refine Finset.sum_le_sum fun j hj => (ltwo_mono ht.1 ?_).trans ht.2
        have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact ha.mono fun p hp => (u.time hj' (hc p hp)).trans (le_abs_self _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← mul_assoc (K k), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) t_nonneg

structure Solid (s : Set ESU) : Prop where
  ms : MeasurableSet s
  thick : ∀ᵐ x ∂volESU, x ∈ s → s ∈ 𝓝 x

section
omit [Seeley.Theory]

lemma Solid.univ : Solid univ := ⟨.univ, .of_forall (fun _ _ => univ_mem)⟩

lemma Solid.inter (hs : Solid s) (ht : Solid t) : Solid (s ∩ t) :=
  ⟨hs.ms.inter ht.ms, (hs.thick.and ht.thick).mono (fun _ h hx => inter_mem (h.1 hx.1) (h.2 hx.2))⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma Solid.germ (hs : Solid s) {f g : ESU → F} (he : EqOn f g s) :
    ∀ᵐ x ∂vol(s), f =ᶠ[𝓝 x] g := by
  filter_upwards [ae_restrict_mem hs.ms, ae_restrict_of_ae hs.thick] with _ hx h
  exact he.eventuallyEq_of_mem (h hx)

lemma half : Solid ESU.half := by
  have h : ∀ᵐ p ∂volESU, ESU.z p ≠ 0 := by simpa [ae_iff] using SlabLaw.vol_wall
  exact ⟨SlabLaw.closed_half.measurableSet, h.mono (fun _ hne hp =>
    SlabLaw.continuous_z.continuousAt (Ici_mem_nhds (lt_of_le_of_ne hp hne.symm)))⟩

lemma ae_time (a : ℝ) : ∀ᵐ p ∂volESU, p.1 ≠ a := by
  rw [ae_iff]
  simp only [not_not]
  rw [show {p : ESU | p.1 = a} = {a} ×ˢ univ from
      Set.ext fun _ => ⟨fun h => ⟨h,trivial⟩, fun h => h.1⟩,
    volESU, Measure.prod_prod, measure_singleton, zero_mul]

lemma top_solid : Solid (Slab (Ici a)) :=
  ⟨SlabLaw.ms_slab measurableSet_Ici, (ae_time a).mono (fun _ hne hp =>
    continuousAt_fst (Ici_mem_nhds (lt_of_le_of_ne hp hne.symm)))⟩

lemma slab : Solid (Slab (Icc a b)) :=
  ⟨SlabLaw.ms_slab measurableSet_Icc, ((ae_time a).and (ae_time b)).mono (fun _ h hp =>
    continuousAt_fst (Icc_mem_nhds (lt_of_le_of_ne hp.1 h.1.symm) (lt_of_le_of_ne hp.2 h.2)))⟩

lemma islab : Solid (iSlab (Icc a b)) := slab.inter half

lemma itop : Solid (iSlab (Ici a)) := top_solid.inter half

lemma time_congr {μ : Measure ESU} {g : ESU → F} {k : ℕ} (h : ∀ᵐ x ∂μ, f =ᶠ[𝓝 x] g) :
    dTimeNorm k μ f = dTimeNorm k μ g :=
  Finset.sum_congr rfl fun _ _ => ltwo_congr (h.mono fun _ he => frDs_congr _ _ he)

end

variable (F) in
structure Source (s : Set ESU) : Prop where
  solid : Solid s
  compact : IsCompact s
  extend {f : ESU → F} {k : ℕ∞ω} : k ≤ ∞ → CmOn ESU k f s →
    ∃ g, EqOn g f s ∧ Near s k g

lemma source (hab : a < b) : Source F (Slab (Icc a b)) :=
  ⟨slab,SlabLaw.compact_slab isCompact_Icc,fun hk => extend_full hk hab⟩

lemma isource (hab : a < b) : Source F (iSlab (Icc a b)) :=
  ⟨islab,SlabLaw.compact_half isCompact_Icc,fun hk => extend_half hk hab⟩

def C (k : ℕ) := fee k ^ 3

lemma Link.slab_extension (h : Link n s t U) (hn : n ≤ 3) (hs : Source F s) (ht : Solid t) :
    SlabExtension C U s t vol(s) vol(t) := by
  have hc (k : ℕ) : fee k ^ n ≤ C k := pow_le_pow_right₀ (fee_one k) hn
  have hnorm {k : ℕ} {f : ESU → F} (hf : CmOn ESU k f s) :
      dFits k vol(t) (U f) ∧
      dNorm k vol(t) (U f) ≤ C k * dNorm k vol(s) f ∧
      dTimeNorm k vol(t) (U f) ≤ C k * dTimeNorm k vol(s) f := by
    obtain ⟨g,he,hg⟩ := hs.extend (le_infty _) hf
    obtain ⟨gd,hd,htm⟩ := h.norm hg (DGood.of_compact hs.compact hg)
    have ha := hs.solid.germ he.symm
    have hb := ht.germ (h.congr he.symm)
    rw [dNorm_congr ha, dNorm_congr hb, time_congr ha, time_congr hb]
    exact ⟨(gd.congr hb).fits,
      hd.trans (mul_le_mul_of_nonneg_right (hc _) dNorm_nonneg),
      htm.trans (mul_le_mul_of_nonneg_right (hc _) t_nonneg)⟩
  exact {
    congr := h.congr
    cmOn := by
      intro f k hk hf
      obtain ⟨g,he,hg⟩ := hs.extend hk hf
      have hm := h.cm hk hg
      exact CmOn.congr (fun x hx => (hm x hx).cmWithinAt) (h.congr he.symm)
    cmAt := fun hk hf => h.cm hk hf
    fits := fun hf => (hnorm hf).1
    norm_le := fun hf => (hnorm hf).2.1
    time_le := fun hf => (hnorm hf).2.2
    sup_le := fun hb hf p hp =>
      (h.sup hb hf p hp).trans (mul_le_mul_of_nonneg_right (hc _) hb)
    dSup_le := fun hf _ hb he w hw p hp =>
      (h.ds hf hb he w hw p hp).trans (mul_le_mul_of_nonneg_right (hc _) hb)
  }

/-! ### The actual stages -/

omit [Seeley.Theory] in
lemma late_time (hab : a + 1/4 ≤ b) (hp : p ∈ Slab (Ici a)) :
    (late b).Touch p ⊆ Slab (Icc a b) := by
  rcases le_or_gt 0 ((late b).z p) with hz | hz
  · rw [touch_pos _ hz, singleton_subset_iff]
    exact ⟨hp, sub_nonneg.mp hz⟩
  · rintro _ ⟨r,hr,rfl⟩
    have h := collar hz.le hr
    exact ⟨show a ≤ b-r by linarith only [hab,h.2.2], sub_le_self _ h.2.1⟩

omit [Seeley.Theory] in
lemma early_time : (early a).Touch p ⊆ Slab (Ici a) := by
  rintro _ ⟨r,hr,rfl⟩
  exact le_add_of_nonneg_right (Seeley.nonneg_of_mem hr)

lemma wall_link : Link 1 (iSlab (Icc a b)) (Slab (Icc a b)) (halfExt (F := F)) := by
  refine link F islab.ms slab.ms wall (fun p hp => ?_)
  rcases le_or_gt 0 (wall.z p) with hz | hz
  · rw [touch_pos _ hz, singleton_subset_iff]
    exact ⟨hp,hz⟩
  · rintro _ ⟨r,hr,rfl⟩
    refine ⟨hp, ?_⟩
    have h := collar hz.le hr
    have hb : |r| ≤ 1 := by rw [abs_of_nonneg h.2.1]; exact h.2.2.trans (by norm_num)
    change 0 ≤ ESU.z (ESU.varyZ r p)
    rw [ESU.z_varyZ hb]; exact h.2.1

lemma late_link (hab : a + 1/4 ≤ b) :
    Link 1 (Slab (Icc a b)) (Slab (Ici a)) (timeExt (F := F) b) :=
  link F slab.ms top_solid.ms (late b) (fun _ hp => late_time hab hp)

lemma late_link_i (hab : a + 1/4 ≤ b) :
    Link 1 (iSlab (Icc a b)) (iSlab (Ici a)) (timeExt (F := F) b) :=
  link F islab.ms itop.ms (late b) (fun _ hp _ hq =>
    ⟨late_time hab hp.1 hq, by obtain ⟨r,_,rfl⟩ := hq; exact hp.2⟩)

lemma both (hab : a + 1/4 ≤ b) :
    Link 2 (Slab (Icc a b)) univ (slabExt (F := F) a b) :=
  (late_link hab).comp (link F top_solid.ms .univ (early a) (fun _ _ => early_time))

lemma both_i (hab : a + 1/4 ≤ b) :
    Link 2 (iSlab (Icc a b)) ESU.half (slabExt (F := F) a b) :=
  (late_link_i hab).comp (link F itop.ms half.ms (early a) (fun _ hp _ hq =>
    ⟨early_time hq, by obtain ⟨r,_,rfl⟩ := hq; exact hp⟩))

lemma all_faces (hab : a + 1/4 ≤ b) :
    Link 3 (iSlab (Icc a b)) univ (iSlabExt (F := F) a b) :=
  wall_link.comp (both hab)

omit [Seeley.Theory] in
lemma thick (hab : a + 1/4 ≤ b) : a < b := by linarith

public section

opaque makeHalfTheory : HalfTheory := {
  extCost := C
  extCost_one_le k := one_le_pow₀ (fee_one k)
  halfExtension h := wall_link.slab_extension (by decide) (isource h) slab
  timeExtension h := (late_link h).slab_extension (by decide) (source (thick h)) top_solid
  timeExtension_i h := (late_link_i h).slab_extension (by decide) (isource (thick h)) itop
  slabExtension h := by
    simpa only [Measure.restrict_univ, slabVol] using
      (both h).slab_extension (by decide) (source (thick h)) .univ
  slabExtension_i h := (both_i h).slab_extension (by decide) (isource (thick h)) half
  iSlabExtension h := by
    simpa only [Measure.restrict_univ, iSlabVol] using
      (all_faces h).slab_extension (by decide) (isource (thick h)) .univ
}

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.HalfProof.makeHalfTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HalfProof
