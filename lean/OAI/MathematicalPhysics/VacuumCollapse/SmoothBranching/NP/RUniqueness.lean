module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RUAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.NewsGYMDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RSky
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Extend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalBarrier

/-!
# Uniqueness of the marked solution

## Cone identification and horizontal extension

Given two marked collars with the same news:
* lift the identification over the boundary to tractors by aligning
the marked frames, getting a gauge with a unique limit at the tip;
* integrate out from the tip to extend both the map and the gauge by
requiring them to intertwine the connections along rays;
* also check uniqueness (germ) if given conformal identifications.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching.Extensions
open _root_.Set _root_.Filter Cartan _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
local notation "seg" => Icc (0 : ℝ) 1

namespace Identification
open News G

public structure Rep (σ : News) where
  c : Collar
  f : News
  valid : c.Valid f
  A : Conn
  I : V 4 → V 6
  reg {x : V 4} : x ∈ c.U → Regular A ∞ x
  smooth {x : V 4} : x ∈ c.U → ContDiffAt ℝ ∞ I x
  met {x : V 4} : x ∈ c.U → metric (A x) = c.g x
  scale : omegaOf I = c.Ω
  vacuum {x : V 4} : x ∈ c.U → x ∈ cone → x 0 < topTime → Vac A I 0 x
  ym0 {x : V 4} : x ∈ c.U → x ∈ cone → x 0 < topTime → ym A x = 0
  P : V 4 → Mat 6 6
  w : V 4 → ℝ
  v : V 4 → V 4
  T : SkyFrame
  tr : Traced A I P c.z w v T σ

variable {σ f : News} {c : Collar} {x p : V 4}

lemma openInside : IsOpen inside :=
  (isOpen_lt (continuous_rad.comp continuous_sp) (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const)

lemma approach (hx : x ∈ cone) (ht : x 0 < topTime) :
    x ∈ closure inside := by
  have l : Tendsto (fun t => tx t (sp x)) (𝓝[>] (x 0)) (𝓝 x) :=
    by
      rw [show 𝓝 x = 𝓝 (tx (x 0) (sp x)) by rw [tx_sp]]
      exact (hasDerivAt_tx_left' ..).continuousAt.continuousWithinAt
  refine mem_closure_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with t ht
  exact ⟨by rw [sp_tx]; exact lt_of_le_of_lt hx ht.1, ht.2⟩

lemma initial (h : c.Valid f) {m} (hg : Framed c.g m ∞ 0) :
    ∃ a : ℝ, 0 < a ∧ canonI c.g m c.Ω 0 = a • X := by
  obtain ⟨a, ha, e⟩ := h.hessian
  have j := hg.isMetricAt
  have d i : pd i c.Ω 0 = 0 := by rw [pd, h.critical]; rfl
  refine ⟨-a, neg_pos.mpr ha, canonI_apex j.isSymm j.det_ne (h.zero _ Face.apex) d ?_⟩
  ext i k; simp [Coord.hessian, d, e, h.flat]

lemma simple (h : c.Valid f) (hx : x ∈ scri) (hn : x ≠ 0) : fderiv ℝ c.Ω x ≠ 0 := by
  obtain ⟨w, v, _, r, _⟩ := h.mark
  obtain ⟨p, hp, rfl⟩ := h.parametrizes.bij.2.2 ⟨hx, hn⟩
  have hs := (h.sliced _ (h.sub hx))
  have a := r p hp
  intro z
  have k := a.gradient (v p)
  rw [z, bil_comm hs.isSymm] at k
  have b := a.transverse
  rw [pow_two, mul_assoc, ← k] at b; simp at b

lemma ruled (h : c.Valid f) (hx : x ∈ scri) : bil (c.g x) x x = 0 := by
  by_cases e : x = 0
  · rw [e, bil_zero_left]
  obtain ⟨p, hp, rfl⟩ := h.parametrizes.bij.2.2 ⟨hx, e⟩
  have k := (h.generator hp).1
  set g := c.g (c.z p)
  rw [Face.radial_pd0 h.parametrizes hp, bil_smul_left, bil_smul_right, k, mul_zero, mul_zero]

lemma primitive (h : c.Valid f) : ∃ σ, Angular σ ∧ Primitive σ f := by
  obtain ⟨_, _, σ, _, hs, hp⟩ := h.mark
  exact ⟨σ, fun _ hy => (hs _ hy).1, hp⟩

section
variable [GeometryAPI] [GAPI] (h : c.Valid f)
include h

omit [GAPI] in
lemma mark {A I P w v} (d : Developed A I P) (met : ∀ x ∈ c.U, metric (A x) = c.g x)
    (sc : omegaOf I = c.Ω) (r : Round c.g c.Ω c.z w v) (hp : p ∈ cyl) :
    MarkAt A c.g c.Ω I c.z w v p := by
  have hx := (h.parametrizes.bij.1 hp).1
  have hi := h.sub hx
  have e : c.g =ᶠ[𝓝 (c.z p)] toMetric A :=
    mem_of_superset (h.isOpen.mem_nhds hi) (fun _ hy => (met _ hy).symm)
  have s : Matches A c.g c.Ω (c.z p) (I (c.z p)) :=
    ⟨(met _ hi).symm, by
       change _ = Coord.christ (toMetric A) _
       funext i j k
       simp only [Coord.christ, e.eq_of_nhds, e.pd_eq],
     by rw [← sc]; exact d.scale hx⟩
  have orth : pair (I (c.z p)) X = 0 := by rw [pair_X_right]; exact d.zero hx
  exact ⟨r _ hp, d.reg hx, h.parametrizes.cd _ hp, d.cdI hx,
    (h.cdΩ.contDiffAt (h.isOpen.mem_nhds hi)).differentiableAt (by decide),
    s, h.zero _ hx, orth, (d.vacuum hx).parallel, d.K_eq hx, d.F_shape hx⟩

public theorem represent [YMAPI] (hs : Angular σ) (hp : Primitive σ f) :
    ∃ r : Rep σ, c = r.c := by
  let m := fun x => sliceCoframe (c.g x)
  let A := canon c.g m
  let I := canonI c.g m c.Ω
  have framed {x : V 4} (hx : x ∈ c.U) : Framed c.g m ∞ x :=
    .slice (h.cdG.contDiffAt (h.isOpen.mem_nhds hx))
      (mem_of_superset (h.isOpen.mem_nhds hx) (fun _ hy => h.sliced _ hy))
  have cm {x : V 4} (hx : x ∈ c.U) := h.cdΩ.contDiffAt (h.isOpen.mem_nhds hx)
  have reg x (hx : x ∈ c.U) : Regular A ∞ x := regular_canon ((framed hx).of_le (by decide))
  have ci x (hx : x ∈ c.U) : ContDiffAt ℝ ∞ I x :=
    cd_canonI ((framed hx).of_le (by decide)) ((cm hx).of_le (by decide))
  have met x (hx : x ∈ c.U) : metric (A x) = c.g x := (framed hx).canon_metric
  have sc : omegaOf I = c.Ω := omegaOf_canonI ..
  have vac x (hi : x ∈ c.U) (hx : x ∈ cone) (ht : x 0 < topTime) : x ∈ vacClosure A I 0 := by
    refine mem_vacClosure_canon ((framed hi).of_le (by decide)) ((cm hi).of_le (by decide)) ?_
    refine closure_mono ?_ (h.isOpen.inter_closure ⟨hi, approach hx ht⟩)
    refine (h.isOpen.inter openInside).subset_interior_iff.mpr fun y hy =>
      ⟨(h.positive y hy).ne', ?_⟩
    rw [mul_zero, zero_smul]; exact h.vacuum y hy
  have z := h.sub Face.apex
  obtain ⟨P, d⟩ := develop h.isOpen h.sub reg (fun _ hx => ci _ (h.sub hx))
    (fun _ hx => vac _ (h.sub hx) hx.1.le hx.2)
    (fun x hx => (met x (h.sub hx)).symm ▸ h.sliced x (h.sub hx))
    (by rw [sc]; exact h.zero)
    (by rw [sc]; exact fun _ => simple h)
    (fun _ hx => (met _ (h.sub hx)).symm ▸ ruled h hx)
    ((met _ z).trans h.flat) (initial h (framed z))
  obtain ⟨w, v, τ, r, sh, hτ⟩ := h.mark
  let T := canonical A c.z w v
  have both {p : V 4} (hc : p ∈ cyl) :=
    config_of_shear hc
      (mem_of_superset self_mem_nhdsWithin (fun _ => mark h d met sc r))
      (mem_of_superset self_mem_nhdsWithin (fun _ => sh _))
  have k : Traced A I P c.z w v T τ :=
    ⟨d, h.parametrizes, fun hc => (both hc).1, fun hc => (both hc).2⟩
  exact ⟨⟨c, f, h, A, I, reg _, ci _, met _, sc,
   fun hi hx ht => (closure_vac (reg _ hi) (ci _ hi) (vac _ hi hx ht)).1,
   fun hi hx ht => closure_ym (reg _ hi) (ci _ hi) (vac _ hi hx ht),
   P, w, v, T, k.change hs (primitive_unique k.angular_σ hs hτ hp)⟩, rfl⟩
end

variable (a b : Rep σ)

def identify := b.T.map a.T

section Alignment
variable [GAPI]

lemma frame (hp : p ∈ cyl) : IsOrtho (identify a b p) ∧ FrameMapAt b.T a.T (identify a b p) p :=
  GAPI.frame_map (b.tr.config hp).basis (a.tr.config hp).basis

lemma gauge (hp : p ∈ cyl) : IsGauge (identify a b p) ∧ 0 < factor (identify a b p) := by
  obtain ⟨g, k⟩ := frame a b hp
  have s := (a.tr.config hp).adapted
  have t := (b.tr.config hp).adapted
  have h := k.ξ
  rw [t.ξ, s.ξ, mulVec_smul] at h
  have e : identify a b p *ᵥ X = ( (b.w p)⁻¹ * a.w p) • X := by
    rw [mul_smul, ← h, inv_smul_smul₀ t.positive.ne']
  exact ⟨⟨g, _, e⟩, (factor_eq e).symm ▸ inv_pos.mpr (mul_pos (inv_pos.mpr t.positive) s.positive)⟩

lemma mapI (hp : p ∈ cyl) :
    identify a b p *ᵥ b.I (b.c.z p) = a.I (a.c.z p) := by
  rw [← b.tr.L hp, ← a.tr.L hp]
  exact (frame a b hp).2.L

lemma intertwines (hp : p ∈ cyl) : IntertwinesAt b.A b.c.z a.A a.c.z (identify a b) p :=
  GAPI.map_intertwines hp
    (mem_of_superset self_mem_nhdsWithin fun _ => b.tr.config)
    (mem_of_superset self_mem_nhdsWithin fun _ => a.tr.config)

omit [GAPI] in
lemma someSky : sky.Nonempty := by
  refine ⟨Pi.single 0 1, ?_⟩
  simp [sky, rad]

lemma smooth_id (hp : p ∈ cyl) : ContDiffAt ℝ ∞ (identify a b) p :=
  GAPI.cd_map (b.tr.config hp).smooth (a.tr.config hp).smooth

lemma initialGauge :
    ∃ h₀, IsGauge h₀ ∧ 0 < factor h₀ ∧ h₀ *ᵥ b.I 0 = a.I 0 ∧
    ∀ n ∈ sky, Tendsto (fun t => identify a b (tx t n)) atTop (𝓝 h₀) := by
  obtain ⟨h, g, m⟩ := align isOpen_univ (fun _ _ _ _ => trivial) univ_nonempty
    a.tr.angular_σ b.tr.table a.tr.table
  let h₀ := (a.P 0)⁻¹ * h * b.P 0
  have hx : h *ᵥ X = X := by
    obtain ⟨n, hn⟩ := someSky
    have hp : tx 0 n ∈ cyl := tx_mem_cyl.mpr hn
    simpa only [a.tr.chart_L hp, b.tr.chart_L hp] using (m _ hp trivial).1.L
  have oa := a.tr.dev.ortho Face.apex
  have eq : h₀ *ᵥ b.I 0 = a.I 0 := by
    unfold h₀
    rw [← mulVec_mulVec, ← mulVec_mulVec, b.tr.dev.PI Face.apex, hx, ← a.tr.dev.PI Face.apex,
      inv_mulVec_mulVec₀ oa.det_ne]
  obtain ⟨u, hu, eu, _⟩ := a.tr.dev.tip
  obtain ⟨v, hv, ev, _⟩ := b.tr.dev.tip
  have e : h₀ *ᵥ X = (v⁻¹ * u) • X := by
    rw [mul_smul, ← eu, ← eq, ev, mulVec_smul, inv_smul_smul₀ hv.ne']
  have o := (oa.inv.mul g).mul (b.tr.dev.ortho Face.apex)
  refine ⟨h₀, ⟨o, _, e⟩, (factor_eq e).symm ▸ inv_pos.mpr (mul_pos (inv_pos.mpr hv) hu),
    eq, fun n hn => ?_⟩
  refine (((a.tr.limitP_inv hn).matrix_mul tendsto_const_nhds).matrix_mul
    (b.tr.limitP hn)).congr fun t => ?_
  have hp : tx t n ∈ cyl := tx_mem_cyl.mpr hn
  have f := (m _ hp trivial).1
  generalize tx t n = p at *
  have r {x y} (e : h *ᵥ (b.P (b.c.z p) *ᵥ x) = a.P (a.c.z p) *ᵥ y) :
      ((a.P (a.c.z p))⁻¹ * h * b.P (b.c.z p)) *ᵥ x = y := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, e, inv_mulVec_mulVec₀ (a.tr.ortho hp).det_ne]
  exact GAPI.eq_frame_map (b.tr.config hp).basis ⟨r f.ξ, r f.L, fun i => r (f.E i), r f.Y, r f.N⟩
end Alignment

open Horizontal

lemma extendRay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (V 4 × E)} {R : (V 4 × E) × V 4 → E} {init : E} {x : V 4}
    (hr : ContinuousAt R ((0, init), x)) (hi : (0, init) ∈ S)
    (v : ℝ → ℝ) (w : ℝ → E) (t : ℝ)
    (one : v t = 1) (pos : ∀ t, 0 < v t)
    (anti : StrictAnti v) (ran : Ioc 0 1 ⊆ interior (range v))
    (mem : ∀ u, (v u • x, w u) ∈ S)
    (lim : Tendsto w atTop (𝓝 init))
    (eqn : ∀ u, ∃ d < 0, HasDerivAt v d u ∧ HasDerivAt w (d • R ((v u • x, w u), x)) u) :
    ∃ f, Sol S R init x f ∧ f 1 = w t := by
  let g := Function.invFun v
  have inv {s} (hs : s ∈ range v) : v (g s) = s := Function.invFun_eq hs
  let f := Function.update (w ∘ g) 0 init
  have fe {s} (hs : s ≠ 0) : f s = w (g s) := Function.update_of_ne hs ..
  have fz : f 0 = init := Function.update_self ..
  have ran' := ran.trans interior_subset
  have df (s) (hs : s ∈ Ioc (0 : ℝ) 1) : HasDerivAt f (R ((s • x, f s), x)) s := by
    have eq : ∀ᶠ y in 𝓝 s, v (g y) = y :=
      mem_of_superset (mem_interior_iff_mem_nhds.mp (ran hs)) (fun _ => inv)
    have e := eq.self_of_nhds
    have c : ContinuousAt g s := by
      refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
      · filter_upwards [eq, gt_mem_nhds (e ▸ anti hb)] with y ey hy
        exact anti.lt_iff_gt.mp (ey.trans_lt hy)
      · filter_upwards [eq, lt_mem_nhds (e ▸ anti hb)] with y ey hy
        exact anti.lt_iff_gt.mp (hy.trans_eq ey.symm)
    obtain ⟨d, hn, dv, dw⟩ := eqn (g s)
    have dg := HasDerivAt.of_local_left_inverse c dv hn.ne eq
    have h := dw.scomp s dg
    rw [inv_smul_smul₀ hn.ne, e, ← fe hs.1.ne'] at h
    exact h.congr_of_eventuallyEq ((eventually_ne_nhds hs.1.ne').mono fun _ => fe)
  have n := Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)
  have lg : Tendsto g (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [n, Ioo_mem_nhdsGT (pos b)] with y hy hy'
    exact (anti.lt_iff_gt.mp ((inv (ran' hy)).trans_lt hy'.2)).le
  have lf : Tendsto f (𝓝[>] 0) (𝓝 init) :=
    (lim.comp lg).congr' (mem_of_superset n fun _ hy => (fe hy.1.ne').symm)
  refine ⟨f, ⟨fz, fun s hs => ?_, fun s hs => ?_⟩, ?_⟩
  · rcases hs.1.eq_or_lt with rfl|hp
    · simpa [fz]
    · simpa only [inv (ran' ⟨hp, hs.2⟩), ← fe hp.ne'] using mem (g s)
  · rcases hs.1.eq_or_lt with rfl|hp
    · rw [zero_smul, fz]
      refine (hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun s hs => (df s hs).differentiableAt.differentiableWithinAt)
        ?_ n ?_).mono Icc_subset_Ici_self
      · unfold ContinuousWithinAt
        rw [fz]
        exact lf.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
      · have l : Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝 0) := by
          have lt : Tendsto (fun s => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using lt.smul (tendsto_const_nhds (x := x))
        exact (hr.tendsto.comp ((l.prodMk_nhds lf).prodMk_nhds tendsto_const_nhds)).congr'
          (mem_of_superset n fun s hs => (df s hs).deriv.symm)
    · exact (df _ ⟨hp, hs.2⟩).hasDerivWithinAt
  · rw [fe one_ne_zero, anti.injective ((inv ⟨t, one⟩).trans one.symm)]

def dom := a.c.U ∩ a.tr.dev.dom ∩ {x | x 0 < topTime}

lemma openDom : IsOpen (dom a) :=
  (a.valid.isOpen.inter a.tr.dev.par.open').inter (isOpen_lt (continuous_apply 0) continuous_const)

lemma sub : scri ⊆ dom a := fun _ hx =>
  ⟨⟨a.valid.sub hx, a.tr.dev.mem hx⟩, hx.2⟩

namespace Flow
abbrev State := V 4 × Mat 6 6

def zone : Set (V 4 × State) := dom a ×ˢ (dom b ×ˢ univ)

lemma openZone : IsOpen (zone a b) :=
  (openDom a).prod ((openDom b).prod isOpen_univ)

def field (p : (V 4 × State) × V 4) :=
  cartanField (b.A p.1.2.1) (evalOne (a.A p.1.1) p.2) p.1.2.2

lemma cd (p) (hp : p.1 ∈ zone a b) : ContDiffAt ℝ ∞ (field a b) p := by
  have ha := a.reg hp.1.1.1
  have hb := b.reg hp.2.1.1.1
  exact cd_cartanField (hb.cd.comp p contDiffAt_fst.snd.fst) hb.good.det_coframe
    (cd_evalOne (ha.cd.comp p contDiffAt_fst.fst) contDiffAt_snd) contDiffAt_fst.snd.snd

lemma linear (p v) (t : ℝ) : field a b (p, t • v) = t • field a b (p, v) := by
  simp only [field, cartanField, cartanVel, evalOne_smul, mul_smul_comm, smul_mul_assoc,
    smul_mulVec,
    middle_smul, mulVec_smul, ← smul_sub]; rfl

variable [GaugeAPI]

lemma driven {s : Set ℝ} {u : ℝ} (hu : u ∈ s) (un : UniqueDiffWithinAt ℝ s u)
    {x : V 4} (ha : x ∈ a.c.U) (v : V 4)
    {f : ℝ → State} (hb : (f u).1 ∈ b.c.U)
    (g : ∀ᶠ r in 𝓝[s] u, IsGauge (f r).2)
    (y : V 4)
    (df : HasDerivWithinAt f
      (y, (f u).2 * evalOne (b.A (f u).1) y - evalOne (a.A x) v * (f u).2) s u) :
    HasDerivWithinAt f (field a b ((x, f u), v)) s u := by
  have h := eq_cartanVel hu un (b.reg hb).good (skew_evalOne _ (a.reg ha).good.sk v) g df.snd
  rw [h] at df
  exact df

variable [GAPI] {n : V 3}

def skyState (p) := (b.c.z p, identify a b p)

lemma skyD (hn : n ∈ sky) (u : ℝ) :
    let p := tx u n
    HasDerivAt (fun u => skyState a b (tx u n))
      (field a b ((a.c.z p, skyState a b p), pd 0 a.c.z p)) u := by
  intro p; rw [← hasDerivWithinAt_univ]
  have m (t) : tx t n ∈ cyl := tx_mem_cyl.mpr hn
  refine driven a b (mem_univ u) uniqueDiffWithinAt_univ (a.valid.sub (a.tr.mem (m u))) _
    (b.valid.sub (b.tr.mem (m u))) (Eventually.of_forall fun r => (gauge a b (m r)).1)
    (pd 0 b.c.z p) ?_
  have r := eq_sub_of_add_eq (intertwines a b (m u)).l
  have dz := hasDerivAt_tx_left ((b.tr.par.cd _ (m u)).differentiableAt (by decide))
  have di := hasDerivAt_tx_left ((smooth_id a b (m u)).differentiableAt (by decide))
  rw [r] at di
  exact (dz.prodMk di).hasDerivWithinAt

lemma skySol {h : Mat 6 6}
    (hn : n ∈ sky) (lim : Tendsto (fun t => identify a b (tx t n)) atTop (𝓝 h)) (t : ℝ) :
    ∃ f, Sol (zone a b) (field a b) (0, h) (a.c.z (tx t n)) f ∧ f 1 = skyState a b (tx t n) := by
  let z (u : ℝ) := a.c.z (tx u n)
  have m (t) : tx t n ∈ cyl := tx_mem_cyl.mpr hn
  have times := Face.timeRange a.tr.par hn
  have ran (t) : z t 0 ∈ Ioo 0 topTime := times ▸ mem_range_self t
  have c := (ran t).1
  let v (u) := z u 0 / z t 0
  obtain ⟨ψ, _, ang⟩ := a.tr.par.angle
  have shape (u) : z u = tx (z u 0) (z u 0 • ψ n) := by
    have e : sp (z u) = z u 0 • ψ n := by simpa using ang _ (m u)
    rw [← e, tx_sp]
  have line (u) : v u • z t = z u := by
    rw [shape t, ← tx_smul, smul_smul, show v u * z t 0 = z u 0 from div_mul_cancel₀ _ c.ne']
    exact (shape u).symm
  have i : ((0, (0, h))) ∈ zone a b :=
    ⟨sub a Face.apex, sub b Face.apex, trivial⟩
  refine extendRay (x := z t) ((cd a b _ i).continuousAt) i v (fun u => skyState a b (tx u n)) t
    (div_self c.ne') (fun u => div_pos (ran u).1 c)
    (fun _ _ e => (div_lt_div_iff_of_pos_right c).mpr (Face.decreasing a.tr.par hn e))
    ?_ ?_ ((Face.limit b.tr.par hn).prodMk_nhds lim) ?_
  · intro s hs
    have e : s * z t 0 ∈ Ioo 0 topTime :=
      ⟨mul_pos hs.1 c, (mul_le_of_le_one_left c.le hs.2).trans_lt (ran t).2⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(continuousAt_id.mul_const (z t 0)).tendsto (isOpen_Ioo.mem_nhds e)] with y hy
    have q : y * z t 0 ∈ Ioo 0 topTime := hy
    rw [← times] at q
    obtain ⟨u, hu⟩ := q
    exact ⟨u, (div_eq_iff c.ne').mpr hu⟩
  · intro u; rw [line]
    exact ⟨sub a (a.tr.mem (m u)), sub b (b.tr.mem (m u)), trivial⟩
  · intro u
    have dv := (Face.speed a.tr.par hn u).div_const (z t 0)
    refine ⟨_, div_neg_of_neg_of_pos (a.tr.par.decreasing _ (m u)) c, dv, ?_⟩
    have ds := dv.smul_const (z t)
    change HasDerivAt (fun u => v u • z t) _ u at ds
    rw [funext line] at ds
    have de := ds.unique (hasDerivAt_tx_left ((a.tr.par.cd _ (m u)).differentiableAt (by decide)))
    rw [line, ← linear, de]
    exact skyD a b hn u
end Flow

structure Bridge (D : Set (V 4)) (y : V 4 → V 4) (h : V 4 → Mat 6 6) : Prop where
  isOpen : IsOpen D
  sub : scri ⊆ D
  radial {x : V 4} : x ∈ D → ∀ {t}, t ∈ seg → t • x ∈ D
  src : D ⊆ dom a
  dst : MapsTo y D (dom b)
  cy {x : V 4} : x ∈ D → ContDiffAt ℝ ∞ y x
  ch {x : V 4} : x ∈ D → ContDiffAt ℝ ∞ h x
  eqn {x : V 4} : x ∈ D → fderiv ℝ h x x =
    h x * evalOne (b.A (y x)) (fderiv ℝ y x x) - evalOne (a.A x) x * h x
  gauge {x : V 4} : x ∈ D → IsGauge (h x)
  positive {x : V 4} : x ∈ scri → 0 < factor (h x)
  tip : y 0 = 0
  apex : h 0 *ᵥ b.I 0 = a.I 0
  mark {p : V 4} : p ∈ cyl → y (a.c.z p) = b.c.z p
  id {p : V 4} : p ∈ cyl → h (a.c.z p) = identify a b p

open Flow

lemma bridge [GaugeAPI] [GAPI] : ∃ D y h, Bridge a b D y h := by
  obtain ⟨init, g, pos, tip, lim⟩ := initialGauge a b
  obtain ⟨D, u, lift⟩ := exists_lift (openZone a b) (cd a b) (linear a b) (0, init)
  have test p (hp : p ∈ cyl) : a.c.z p ∈ D ∧ u (a.c.z p) = skyState a b p := by
    obtain ⟨v, s, e⟩ := skySol a b hp (lim _ hp) (p 0)
    rw [tx_sp] at s e
    rw [← e]
    exact lift.test s
  have z : (0 : V 4) ∈ D := by
    obtain ⟨n, hn⟩ := someSky
    simpa using lift.radial _ (test (tx 0 n) (tx_mem_cyl.mpr hn)).1 0 (by simp)
  have e := lift.start _ z
  have cover x (hx : x ∈ scri) : x ∈ D ∧ 0 < factor (u x).2 := by
    by_cases he : x = 0
    · subst x; rw [e]; exact ⟨z, pos⟩
    obtain ⟨p, hp, rfl⟩ := a.tr.par.bij.2.2 ⟨hx, he⟩
    rw [(test p hp).2]
    exact ⟨(test p hp).1, (gauge a b hp).2⟩
  refine ⟨D, fun x => (u x).1, fun x => (u x).2, lift.open', fun _ hx => (cover _ hx).1,
    fun hx _ => lift.radial _ hx _, fun _ hx => (lift.mem _ hx).1, fun _ hx => (lift.mem _ hx).2.1,
    fun hx => (lift.cd _ hx).fst, fun hx => (lift.cd _ hx).snd,
    ?_, ?_, fun hx => (cover _ hx).2, congrArg Prod.fst e, ?_,
    fun hp => congrArg Prod.fst (test _ hp).2, fun hp => congrArg Prod.snd (test _ hp).2⟩
  · intro x hx
    have d := (lift.cd _ hx).differentiableAt (by decide)
    have h := lift.eqn _ hx 1 (by simp)
    rw [one_smul] at h
    rw [fderiv.snd d, fderiv.fst d]
    simp only [ContinuousLinearMap.comp_apply, h]
    rfl
  · intro x hx
    have r := lift.radial _ hx
    let A := fun t : ℝ => b.A (u (t • x)).1
    let B := fun t : ℝ => evalOne (a.A (t • x)) x
    let H := fun t : ℝ => (u (t • x)).2
    have ra t ht := a.reg (lift.mem _ (r t ht)).1.1.1
    have rb t ht := b.reg (lift.mem _ (r t ht)).2.1.1.1
    have g0 : IsGauge (H 0) := by simpa [H, e]
    have c (t : ℝ) : ContDiffAt ℝ ∞ (fun t => t • x) t := contDiffAt_id.smul contDiffAt_const
    suffices IsGauge (H 1) from by simpa [H]
    refine isGauge_of_ode (s := seg) (a := A) (B := B) ordConnected_Icc
      ?_ ?_ (fun t ht => (rb t ht).good) (fun t ht => skew_evalOne _ (ra t ht).good.sk _)
      ?_ (by simp) g0 1 (by simp)
    · intro t ht
      have cy := (lift.cd _ (r t ht)).comp t (c t)
      have ca := (rb t ht).cd.comp t cy.fst
      exact ca.continuousAt.continuousWithinAt
    · intro t ht
      have cb := cd_evalOne ((ra t ht).cd.comp t (c t)) (contDiffAt_const (c := x))
      exact cb.continuousAt.continuousWithinAt
    · intro t ht
      have d := ray_deriv ((lift.cd _ (r t ht)).differentiableAt (by decide))
      rw [lift.eqn _ hx t ht] at d
      exact d.hasDerivWithinAt.snd
  · simpa [e]

variable {y : V 4 → V 4} {h : V 4 → Mat 6 6}

def link (y : V 4 → V 4) (h : V 4 → Mat 6 6) :=
  changeGauge (pullback b.A y) h

lemma chain (e : (h x).det ≠ 0) (v) :
    fderiv ℝ h x v + evalOne (link b y h x) v * h x =
      h x * evalOne (b.A (y x)) (fderiv ℝ y x v) := by
  rw [← jacmat_mulVec, ← evalOne_pullback, fderiv_apply_eq_sum_pd, link]
  simp only [evalOne, Finset.sum_mul, smul_mul_assoc, changeGauge_mul e, smul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm]
  abel

lemma da_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (df : DifferentiableAt ℝ f (y p)) (dy : DifferentiableAt ℝ y p) (i) :
    da i (f ∘ y) p = fderiv ℝ f (y p) (da i y p) := by
  rw [da, fderiv_comp _ df dy]; rfl

lemma intertwines_link (hp : p ∈ cyl)
    (mark : ∀ p ∈ cyl, y (a.c.z p) = b.c.z p)
    (dy : DifferentiableAt ℝ y (a.c.z p)) (dh : DifferentiableAt ℝ h (a.c.z p))
    (det : (h (a.c.z p)).det ≠ 0)
    {C : Conn} (he : link b y h (a.c.z p) = C (a.c.z p)) :
    IntertwinesAt b.A b.c.z C a.c.z (h ∘ a.c.z) p := by
  have e : y ∘ a.c.z =ᶠ[𝓝[cyl] p] b.c.z := mem_of_superset self_mem_nhdsWithin fun _ => mark _
  have d := (a.tr.par.cd _ hp).differentiableAt (by decide)
  have k := (b.tr.par.cd _ hp).differentiableAt (by decide)
  constructor
  · rw [pd_comp dh d, Function.comp_apply, alongL, ← he, chain b det,
      ← pd_comp dy d, pd0_congr hp e (dy.comp p d) k, mark _ hp]; rfl
  · intro i
    rw [da_comp dh d, Function.comp_apply, alongE, ← he, chain b det,
      ← da_comp dy d, da_congr hp e (dy.comp p d) k, mark _ hp]; rfl

lemma cancel {A B H : Mat 6 6} (d : H.det ≠ 0) (e : A * H = B * H) : A = B := by
  rw [← mul_nonsing_inv_cancel_right H A (isUnit_iff_ne_zero.mpr d), e,
    mul_nonsing_inv_cancel_right H B (isUnit_iff_ne_zero.mpr d)]

namespace Bridge
variable {a b} {D : Set (V 4)} (l : Bridge a b D y h)
include l

lemma euler (hx : x ∈ D) : evalOne (link b y h x) x = evalOne (a.A x) x := by
  apply cancel (l.gauge hx).det_ne
  have k := chain (y := y) b (l.gauge hx).det_ne x
  rw [l.eqn hx] at k
  exact add_left_cancel (k.trans (sub_add_cancel _ _).symm)

lemma tangent [GAPI] (hp : p ∈ cyl) :
    alongL (link b y h) a.c.z p = alongL a.A a.c.z p ∧
    alongE (link b y h) a.c.z p = alongE a.A a.c.z p := by
  have hx := l.sub (a.tr.mem hp)
  have dy := (l.cy hx).differentiableAt (by decide)
  have dh := (l.ch hx).differentiableAt (by decide)
  have g := (l.gauge hx).det_ne
  have e : h ∘ a.c.z =ᶠ[𝓝[cyl] p] identify a b := mem_of_superset self_mem_nhdsWithin fun _ => l.id
  have d := dh.comp p ((a.tr.par.cd _ hp).differentiableAt (by decide))
  have di := (smooth_id a b hp).differentiableAt (by decide)
  have r := intertwines_link a b hp (fun _ => l.mark) dy dh g rfl
  have t := intertwines a b hp
  have he := l.id hp
  constructor
  · apply cancel g
    apply add_left_cancel (a := pd 0 (h ∘ a.c.z) p)
    rw [show h (a.c.z p) = (h ∘ a.c.z) p from rfl, r.l, pd0_congr hp e d di,
      Function.comp_apply, he, t.l]
  · funext i
    apply cancel g
    apply add_left_cancel (a := da i (h ∘ a.c.z) p)
    rw [show h (a.c.z p) = (h ∘ a.c.z) p from rfl, r.angular, da_congr hp e d di,
      Function.comp_apply, he, t.angular]
end Bridge

/-! ### Uniqueness of marked conformal map germs -/

def bulk := scri ∪ a.c.body

lemma bulk_iff :
    x ∈ bulk a ↔ x ∈ a.c.U ∧ x ∈ cone ∧ x 0 < topTime := by
  constructor
  · rintro (m|m)
    · exact ⟨a.valid.sub m, m.1.le, m.2⟩
    · exact ⟨m.1, m.2.1.le, m.2.2⟩
  · rintro ⟨hu, hc, ht⟩
    rcases eq_or_lt_of_le (show rad (sp x) ≤ x 0 from hc) with e|e
    · exact Or.inl ⟨e, ht⟩
    · exact Or.inr ⟨hu, e, ht⟩

lemma density {S} (o : IsOpen S) (hx : x ∈ S ∩ bulk a) :
    x ∈ closure (S ∩ a.c.body) :=
  have m := (bulk_iff a).mp hx.2
  o.inter_closure ⟨hx.1, a.valid.isOpen.inter_closure ⟨m.1, approach m.2.1 m.2.2⟩⟩

def isoGauge (y : V 4 → V 4) (r : V 4 → ℝ) :=
  gaugeLift (pullback b.A y) a.A (fun x => (r x)⁻¹)

variable {a b} {S : Set (V 4)} {r : V 4 → ℝ} (k : a.c.Identifies b.c S y r)
include k

lemma maps (hx : x ∈ S ∩ bulk a) : y x ∈ bulk b := by
  rcases hx with ⟨hs, m|m⟩
  · by_cases e : x = 0
    · rw [e, k.tip]; exact Or.inl Face.apex
    obtain ⟨p, hp, rfl⟩ := a.tr.par.bij.2.2 ⟨m, e⟩
    rw [k.mark _ hp]; exact Or.inl (b.tr.mem hp)
  · exact Or.inr (k.inside ⟨hs, m⟩)

lemma dif (hx : x ∈ S ∩ bulk a) : ContDiffAt ℝ ∞ y x := k.cd.contDiffAt (k.isOpen.mem_nhds hx.1)

lemma conform (hx : x ∈ S ∩ bulk a) :
    metric (a.A x) = (r x)⁻¹ ^ 2 • metric (pullback b.A y x) := by
  have ha := ((bulk_iff a).mp hx.2).1
  have hb := ((bulk_iff b).mp (maps k hx)).1
  rw [a.met ha, metric_pullback, b.met hb, ← Coord.pullback, k.conformal _ hx,
    inv_pow, inv_smul_smul₀ (pow_ne_zero 2 (k.positive _ hx.1).ne')]

lemma det (hx : x ∈ S ∩ bulk a) : (jacmat y x).det ≠ 0 := by
  intro e
  apply (a.reg (((bulk_iff a).mp hx.2).1)).good.det
  rw [conform k hx, metric_pullback, det_smul, det_pull, e]
  simp

lemma good [GaugeAPI] (hx : x ∈ S ∩ bulk a) :
    let h := isoGauge a b y r
    ContDiffAt ℝ ∞ h x ∧ IsGauge (h x) ∧ 0 < factor (h x) ∧ link b y h x = a.A x := by
  have ha := ((bulk_iff a).mp hx.2).1
  have hb := ((bulk_iff b).mp (maps k hx)).1
  have ca := a.reg ha
  have cb := (b.reg hb).pullback ((dif k hx).of_le (by decide)) (det k hx)
  have ci := (b.smooth hb).comp x (dif k hx)
  have p := k.positive _ hx.1
  have cr := (k.cdA.contDiffAt (k.isOpen.mem_nhds hx.1)).inv p.ne'
  have n := (inv_pos.mpr p).ne'
  refine ⟨cd_gaugeLift cb ca (cr.of_le (by decide)) n, ?_⟩
  have L := lift_vac (κ := 0)
    (cb.of_le (by decide)) (ca.of_le (by decide)) (ci.of_le (by decide))
    ((a.smooth ha).of_le (by decide)) (cr.of_le (by decide)) n
  refine (fun s => ⟨s.1, s.2.1.symm ▸ inv_pos.mpr p, s.2.2.1⟩) (L ?_)
  · refine closure_mono ?_ (density a k.isOpen hx)
    have o := k.isOpen.inter (a.valid.isOpen.inter openInside)
    apply o.subset_interior_iff.mpr
    intro z hz
    have h : z ∈ S ∩ bulk a := ⟨hz.1, Or.inr hz.2⟩
    obtain ⟨ma, xa, ta⟩ := (bulk_iff a).mp h.2
    obtain ⟨mb, xb, tb⟩ := (bulk_iff b).mp (maps k h)
    refine ⟨vac_pullback ((b.reg mb).of_le (by decide))
      ((b.smooth mb).differentiableAt (by decide)) ((dif k h).of_le (by decide)) (det k h)
      (b.vacuum mb xb tb),
      a.vacuum ma xa ta, conform k h, ?_⟩
    change omegaOf _ z = (r z)⁻¹ * omegaOf b.I (y z)
    rw [a.scale, b.scale, k.scale _ h, inv_mul_cancel_left₀ (k.positive _ h.1).ne']

variable [GaugeAPI]

lemma iso_face [GAPI] (hp : p ∈ cyl) : isoGauge a b y r (a.c.z p) = identify a b p := by
  refine GAPI.map_unique (H := isoGauge a b y r ∘ a.c.z) hp
    (mem_of_superset self_mem_nhdsWithin fun _ => b.tr.config)
    (mem_of_superset self_mem_nhdsWithin fun _ => a.tr.config) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hx := a.tr.mem hp
  have hx' : a.c.z p ∈ S ∩ bulk a := ⟨k.sub hx, Or.inl hx⟩
  obtain ⟨d, g, f, e⟩ := good k hx'
  have dh := d.differentiableAt (by decide)
  exact ⟨g, f, dh.comp p ((a.tr.par.cd _ hp).differentiableAt (by decide)),
    intertwines_link a b hp k.mark ((dif k hx').differentiableAt (by decide)) dh g.det_ne e⟩

def initialState (a b : Rep σ) y r := ((0 : V 4), isoGauge a b y r 0)

lemma iso_ray (hx : ∀ t ∈ seg, (t • x ∈ S ∩ bulk a) ∧
    t • x ∈ dom a ∧ y (t • x) ∈ dom b) :
    Sol (Flow.zone a b) (field a b) (initialState a b y r) x
      (fun t => (y (t • x), isoGauge a b y r (t • x))) := by
  refine ⟨by simp [k.tip, initialState], fun t ht => ⟨(hx t ht).2.1, (hx t ht).2.2, trivial⟩,
    fun t ht => ?_⟩
  obtain ⟨m, ha, hb⟩ := hx t ht
  obtain ⟨d, g, f, e⟩ := good k m
  have v := chain b g.det_ne (y := y) x
  rw [e] at v
  have u := ray_deriv (d.differentiableAt (by decide))
  rw [eq_sub_of_add_eq v] at u
  exact driven a b ht (uniqueDiffOn_Icc zero_lt_one t ht) ha.1.1 x hb.1.1
    (mem_of_superset self_mem_nhdsWithin fun s hs => (good k (hx s hs).1).2.1) _
    ((ray_deriv ((dif k m).differentiableAt (by decide))).prodMk u).hasDerivWithinAt

omit k [GaugeAPI] in
lemma small {X : Set (V 4)} (o : X ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 0, ∀ t ∈ seg, t • x ∈ X := by
  obtain ⟨d, hd, h⟩ := Metric.mem_nhds_iff.mp o
  filter_upwards [Metric.ball_mem_nhds 0 hd] with x hx t ht
  apply h
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx

omit k [GaugeAPI] in
lemma coneSmul (hx : x ∈ cone) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ cone := by
  change rad _ ≤ _
  rw [sp_smul, rad_smul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hx ht

lemma iso_lift {D u}
    (l : Lift (Flow.zone a b) (field a b) (initialState a b y r) D u) :
    y =ᶠ[𝓝[a.c.body] 0] (fun x => (u x).1) := by
  have s := k.isOpen.mem_nhds (k.sub Face.apex)
  have cy := (k.cd.contDiffAt s).continuousAt
  have dst := cy.tendsto ((openDom b).mem_nhds (by rw [k.tip]; exact sub b Face.apex))
  have n := inter_mem s (inter_mem ((openDom a).mem_nhds (sub a Face.apex)) dst)
  filter_upwards [(small n).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx mx
  have e := l.test (iso_ray k (x := x) (fun t ht =>
    let p := hx t ht
    ⟨⟨p.1, (bulk_iff a).mpr ⟨p.2.1.1.1, coneSmul mx.2.1.le ht.1, p.2.1.2⟩⟩, p.2⟩))
  rw [e.2, one_smul]

lemma tip_limit [GAPI] {n : V 3} (hn : n ∈ sky) :
    Tendsto (fun t => identify a b (tx t n)) atTop (𝓝 (isoGauge a b y r 0)) :=
  ((good k ⟨k.sub Face.apex, Or.inl Face.apex⟩).1.continuousAt.tendsto.comp
    (Face.limit a.tr.par hn)).congr fun _ => iso_face k (tx_mem_cyl.mpr hn)

lemma unique [GAPI] {S' y' r'} (k' : a.c.Identifies b.c S' y' r') :
    y =ᶠ[𝓝[a.c.body] 0] y' := by
  obtain ⟨n, hn⟩ := someSky
  have e : initialState a b y r = initialState a b y' r' :=
    Prod.ext rfl (tendsto_nhds_unique (tip_limit k hn) (tip_limit k' hn))
  obtain ⟨D, u, l⟩ := exists_lift (openZone a b) (cd a b) (linear a b) (initialState a b y r)
  exact (iso_lift k l).trans (iso_lift k' (e ▸ l)).symm

end Identification

/-!
## Comparing two vacuum solutions by Maxwell energy

Assume torsion, Yang–Mills current both vanish.
Compare curvatures in orthonormal coframes, to avoid losing derivatives:
when simply subtracting two Maxwell equations, the difference of Christoffels
costs one derivative on the gauge field itself. Instead subtract from the
unknown a linearized cumulative change of coframe; the Christoffels are
given by differentiated coframe plus lower order expressions.

This closes an energy argument in radial gauges (or when radial components
just agree), since then the differences of connection potentials themselves
are controlled by radial transport.
-/

namespace Compare
open Forms Asymptotics

abbrev Two := Fin 4 → Fiber

def act (v : Fin 4 → V 4) (f : Two) : Two :=
  fun j k => (∑ l, v j l • f l k) + ∑ l, v k l • f j l

def realize {E F' : Type} [NormedAddCommGroup E] [NormedAddCommGroup F']
    [NormedSpace ℝ E] [NormedSpace ℝ F'] [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] F') :
    E →L[ℝ] F' := ⟨f, f.continuous_of_finiteDimensional⟩

def W (a : Fiber) (f : Two) : Frame →L[ℝ] Two :=
  realize {
    toFun := fun d => act (fun j => (coframe a)⁻¹ *ᵥ middle (d j)) f
    map_add' := by
      intros; funext j k
      simp [act, middle_add, mulVec_add, add_smul, Finset.sum_add_distrib]; abel
    map_smul' := by
      intros; funext j k
      simp [act, middle_smul, mulVec_smul, smul_add, Finset.smul_sum, mul_smul] }

def low (a : Fiber) (i : Fin 4) : Frame :=
  fun j => a i *ᵥ e a j + metric a i j • Y a

def ad (a : Fiber) (f : Two) (i : Fin 4) : Two :=
  fun j k => f j k * a i - a i * f j k

def solder (A : Conn) : V 4 → Frame := fun x => e (A x)

def Wt (A : Conn) (x : V 4) := W (A x) (F A x)

def R (a : Fiber) (f : Two) (d : Frame) (i : Fin 4) : Two :=
  W a f (d + low a i) + ad a f i

variable {A B : Conn} {x : V 4}

lemma principal [GeometryAPI] (ha : Regular A ∞ x) (hk : K A x = 0) (i : Fin 4) :
    pd i (F A) x = nablaF A x i + R (A x) (F A x) (pd i (solder A) x) i := by
  have hg (j) : (coframe (A x))⁻¹ *ᵥ middle ((pd i (solder A) x + low (A x) i) j) =
      fun l => Gamma A x l i j := by
    have h := GeometryAPI.D_e_of_K (ha.of_le (by decide)) hk i j
    have hd : DifferentiableAt ℝ (solder A) x := (cd_e ha.cd).differentiableAt (by decide)
    rw [D] at h
    change pd i (fun z => solder A z j) x + _ = _ at h
    rw [pd_apply hd] at h
    rw [Pi.add_apply, low, ← add_assoc, h, sub_right_comm, sub_add_cancel, middle_sub,
      middle_smul, middle_X, smul_zero,
      sub_zero, ← coframe_mulVec, inv_mulVec_mulVec₀ ha.good.det_coframe]
    rfl
  have hw : W (A x) (F A x) (pd i (solder A) x + low (A x) i) =
      act (fun j l => Gamma A x l i j) (F A x) := by
    rw [← funext hg]; rfl
  rw [R, hw]; funext j k; simp only [nablaF, act, ad, Pi.add_apply]; abel

section
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {a : S → Fiber} {f : S → Two} {s : S}
  (ha : ContDiffAt ℝ ∞ a s) (hf : ContDiffAt ℝ ∞ f s) (hg : Good (a s))
include ha hf hg

lemma cdW : ContDiffAt ℝ ∞ (fun z => W (a z) (f z)) s := by
  let g := fun p : Fiber × Two => W p.1 p.2
  have h : ContDiffOn ℝ ∞ g {p | (coframe p.1).det ≠ 0} := by
    refine contDiffOn_clm_apply.mpr fun d p hp => ContDiffAt.contDiffWithinAt ?_
    let v := fun j (q : Fiber × Two) => (coframe q.1)⁻¹ *ᵥ middle (d j)
    change ContDiffAt ℝ ∞ (fun q => act (fun j => v j q) q.2) p
    have hv (j) : ContDiffAt ℝ ∞ (v j) p :=
      ((cd_coframe contDiffAt_fst).matrix_inv hp).matrix_mulVec contDiffAt_const
    have hc (i j) : ContDiffAt ℝ ∞ (fun q => q.2 i j) p :=
      contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_snd i) j
    exact contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
      (ContDiffAt.sum fun l _ => (contDiffAt_pi.mp (hv j) l).smul (hc l k)).add
        (ContDiffAt.sum fun l _ => (contDiffAt_pi.mp (hv k) l).smul (hc j l))
  have he :=
    (cd_coframe (x := (a s, f s)) (k := ∞) contDiffAt_fst).continuousAt.matrix_det.eventually_ne
      hg.det_coframe
  exact ((h.contDiffAt he).comp s (ha.prodMk hf) : ContDiffAt ℝ ∞ (g ∘ (fun z => (a z, f z))) s)

lemma cdR {d : S → Frame} (hd : ContDiffAt ℝ ∞ d s) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => R (a z) (f z) (d z) i) s := by
  have hu := contDiffAt_pi.mp ha i
  have hl : ContDiffAt ℝ ∞ (fun z => low (a z) i) s :=
    contDiffAt_pi.mpr fun j => (hu.matrix_mulVec (contDiffAt_pi.mp (cd_e ha) j)).add
      (((cd_metric ha).matrix_elem i j).smul (cd_Y ha hg.det))
  have h : ContDiffAt ℝ ∞ (fun z => ad (a z) (f z) i) s :=
    contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
      let w := contDiffAt_pi.mp (contDiffAt_pi.mp hf j) k
      (w.matrix_mul hu).sub (hu.matrix_mul w)
  exact ((cdW ha hf hg).clm_apply (hd.add hl)).add h

end

lemma cF (ha : Regular A ∞ x) : ContDiffAt ℝ ∞ (F A) x := cd_F (by simpa using ha.cd)

lemma cw (ha : Regular A ∞ x) : ContDiffAt ℝ ∞ (Wt A) x :=
  cdW ha.cd (cF ha) ha.good

def gap (A B : Conn) : V 4 → Two :=
  F A - F B - fun y => Wt A y ((solder A - solder B) y)

lemma cg (ha : Regular A ∞ x) (hb : Regular B ∞ x) : ContDiffAt ℝ ∞ (gap A B) x :=
  ((cF ha).sub (cF hb)).sub ((cw ha).clm_apply ((cd_e ha.cd).sub (cd_e hb.cd)))

section Bounds
variable {U V' E : Type} [NormedAddCommGroup U] [NormedAddCommGroup V'] [NormedAddCommGroup E]
  {q : V 4 → E}

/-- Continuous pair whose difference is bounded by q near the point. -/
structure Soft (x : V 4) (q : V 4 → E) (a b : V 4 → U) : Prop where
  ca : ContinuousAt a x
  cb : ContinuousAt b x
  bound : (a - b) =O[𝓝 x] q

namespace Soft
variable {a b : V 4 → U} {c d : V 4 → V'}

lemma same (ha : ContinuousAt a x) : Soft x q a a :=
  ⟨ha, ha, by rw [sub_self]; exact isBigO_zero ..⟩

lemma pair (h : Soft x q a b) (k : Soft x q c d) :
    Soft x q (fun y => (a y, c y)) (fun y => (b y, d y)) :=
  ⟨h.ca.prodMk_nhds k.ca, h.cb.prodMk_nhds k.cb, h.bound.prod_left k.bound⟩

variable [NormedSpace ℝ U] [NormedSpace ℝ V']

lemma map (h : Soft x q a b) (f : U → V')
    (ha : ContDiffAt ℝ ∞ f (a x)) (hb : ContDiffAt ℝ ∞ f (b x)) :
    Soft x q (fun y => f (a y)) (fun y => f (b y)) := by
  have l := ha.continuousAt.tendsto.comp h.ca
  have r := hb.continuousAt.tendsto.comp h.cb
  refine ⟨l, r, IsBigO.trans ?_ h.bound⟩
  by_cases he : a x = b x
  · exact (ha.hasStrictFDerivAt (by decide)).isBigO_sub.comp_tendsto
      (h.ca.tendsto.prodMk_nhds (he.symm ▸ h.cb.tendsto))
  · refine ((l.sub r).isBigO_one ℝ).trans ?_
    obtain ⟨c, hc, hc'⟩ := exists_between (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [(h.ca.sub h.cb).norm.tendsto.eventually (lt_mem_nhds hc')] with y hy
    rw [norm_one, le_inv_mul_iff₀ hc, mul_one]
    exact hy.le

lemma clm (h : Soft x q a b) {L : V 4 → U →L[ℝ] V'} (hl : ContinuousAt L x) :
    (fun y => L y ((a - b) y)) =O[𝓝 x] q := by
  have hm := ((same hl).pair h).map (fun p => p.1 p.2)
    (contDiffAt_fst.clm_apply contDiffAt_snd) (contDiffAt_fst.clm_apply contDiffAt_snd)
  exact hm.bound.congr_left fun y => (map_sub (L y) _ _).symm

end Soft
end Bounds

abbrev Slot := Fin 6 × Fin 6

def box : Mat 6 6 →L[ℝ] Form0 Slot :=
  realize ⟨⟨fun m i => m i.1 i.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def box1 : Fiber →L[ℝ] Form1 Slot := realize
  ⟨⟨fun m i => box (m i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def box2 : Two →L[ℝ] Form2 Slot := realize
  ⟨⟨fun m i => box1 (m i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def unbox1 : Form1 Slot →L[ℝ] Fiber := realize
  ⟨⟨fun u i => Matrix.of (fun j k => u i (j, k)), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def unbox2 : Form2 Slot →L[ℝ] Two := realize
  ⟨⟨fun u i => unbox1 (u i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def charge (A B : Conn) (y : V 4) := (box2 (gap A B y), box1 ((A - B) y))

section
variable (ha : Regular A ∞ x) (hb : Regular B ∞ x)
include ha hb

lemma pots : Soft x (charge A B) A B :=
  ⟨ha.cd.continuousAt, hb.cd.continuousAt,
   (unbox1.comp (ContinuousLinearMap.snd ..)).isBigO_comp (charge A B) _⟩

lemma solderSoft : Soft x (charge A B) (solder A) (solder B) :=
  (pots ha hb).map e (cd_e contDiffAt_id) (cd_e contDiffAt_id)

lemma fields : Soft x (charge A B) (F A) (F B) := by
  have z : gap A B =O[𝓝 x] charge A B :=
    (unbox2.comp (ContinuousLinearMap.fst ..)).isBigO_comp (charge A B) _
  have w := (solderSoft ha hb).clm (cw ha).continuousAt
  refine ⟨(cF ha).continuousAt, (cF hb).continuousAt, (z.add w).congr_left fun y => ?_⟩
  simp [gap]

lemma main (i : Fin 4) :
    Soft x (charge A B)
      (fun y => R (A y) (F A y) (pd i (solder B) y) i)
      (fun y => R (B y) (F B y) (pd i (solder B) y) i) := by
  have ce : ContDiffAt ℝ ∞ (solder B) x := cd_e hb.cd
  have h : ContDiffAt ℝ ∞ (pd i (solder B)) x := ce.pd i (by simp)
  have p := (pots ha hb).pair ((fields ha hb).pair (Soft.same h.continuousAt))
  exact p.map (fun y => R y.1 y.2.1 y.2.2 i)
    (cdR contDiffAt_fst contDiffAt_snd.fst ha.good contDiffAt_snd.snd i)
    (cdR contDiffAt_fst contDiffAt_snd.fst hb.good contDiffAt_snd.snd i)
end

def rem (A B : Conn) (i : Fin 4) (x : V 4) :=
  pd i (F B) x - R (A x) (F A x) (pd i (solder B) x) i +
    pd i (Wt A) x ((solder A - solder B) x)

def rem0 (B : Conn) (i : Fin 4) (x : V 4) :=
  pd i (F B) x - R (B x) (F B x) (pd i (solder B) x) i

lemma softRem (ha : Regular A ∞ x) (hb : Regular B ∞ x) (i : Fin 4) :
    Soft x (charge A B) (rem A B i) (rem0 B i) := by
  have h := main ha hb i
  have e := solderSoft ha hb
  have d : ContDiffAt ℝ ∞ (pd i (F B)) x := (cF hb).pd i (by simp)
  have dw : ContDiffAt ℝ ∞ (pd i (Wt A)) x := (cw ha).pd i (by simp)
  have a := d.continuousAt
  have b := dw.continuousAt
  refine ⟨(a.sub h.ca).add (b.clm_apply (e.ca.sub e.cb)), a.sub h.cb,
    ((e.clm b).sub h.bound).congr_left fun y => ?_⟩
  simp only [Pi.sub_apply, rem, rem0]; abel

structure Shared (S : Set (V 4)) (g : V 4 → Mat 4 4) (A B : Conn) : Prop where
  ra : ∀ x ∈ S, Regular A ∞ x
  rb : ∀ x ∈ S, Regular B ∞ x
  ka : ∀ x ∈ S, K A x = 0
  kb : ∀ x ∈ S, K B x = 0
  ya : ∀ x ∈ S, ym A x = 0
  yb : ∀ x ∈ S, ym B x = 0
  metric : ∀ x ∈ S, g x = Cartan.metric (A x)
  radial : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, evalOne (A y) y = evalOne (B y) y
  boundary : ∀ x ∈ S, rad (sp x) = x 0 → e (A x) = e (B x) ∧ F A x = F B x

namespace Shared
variable {S : Set (V 4)} {g : V 4 → Mat 4 4} (h : Shared S g A B)
include h
section
variable [GeometryAPI]

lemma remB (hx : x ∈ S) (i : Fin 4) : rem0 B i x = nablaF B x i := by
  rw [rem0, principal (h.rb x hx) (h.kb x hx), add_sub_cancel_right]

lemma remA (hx : x ∈ S) (i : Fin 4) :
    rem A B i x = nablaF A x i - pd i (gap A B) x := by
  have ha := h.ra _ hx
  have hb := h.rb _ hx
  have fa := (cF ha).differentiableAt (by decide)
  have fb := (cF hb).differentiableAt (by decide)
  have da : DifferentiableAt ℝ (solder A) x := (cd_e ha.cd).differentiableAt (by decide)
  have db : DifferentiableAt ℝ (solder B) x := (cd_e hb.cd).differentiableAt (by decide)
  have w := (cw ha).differentiableAt (by decide)
  rw [rem, gap, pd_sub (fa.sub fb) (w.clm_apply (da.sub db)), pd_sub fa fb,
    pd_clm_apply w (da.sub db),
    pd_sub da db, principal ha (h.ka _ hx)]
  simp only [R, Wt, map_add, map_sub]
  abel

lemma curl0 [YMAPI] (hx : x ∈ S) (i j k : Fin 4) :
    (fun y => pd i (gap A B) y j k + pd j (gap A B) y k i + pd k (gap A B) y i j)
       =O[𝓝[S] x] charge A B := by
  have p (i j k : Fin 4) :=
    isBigO_pi.mp (isBigO_pi.mp (softRem (h.ra _ hx) (h.rb _ hx) i).bound j) k
  have m := (((p i j k).add (p j k i)).add (p k i j)).neg_left
  refine (m.mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Pi.sub_apply, h.remA hy, h.remB hy]
  rw [sub_add_sub_comm, sub_add_sub_comm, sub_add_sub_comm (nablaF A y i _ _), sub_add_sub_comm,
    YMAPI.bianchi ((h.rb _ hy).of_le (by decide)) i j k,
    YMAPI.bianchi ((h.ra _ hy).of_le (by decide)) i j k, sub_zero, zero_sub, neg_neg]

lemma div0 (hx : x ∈ S) (k : Fin 4) :
    (fun y => ∑ i, ∑ j, (g y)⁻¹ i j • pd i (gap A B) y j k)
       =O[𝓝[S] x] charge A B := by
  have ha := h.ra _ hx
  have hb := h.rb _ hx
  have m : (fun y => ∑ i, ∑ j, (gInv A y i j • rem A B i y j k -
      gInv B y i j • rem0 B i y j k)) =O[𝓝 x] charge A B := by
    have t : Soft x (charge A B) (gInv A) (gInv B) :=
      (pots ha hb).map (fun a => (Cartan.metric a)⁻¹)
        ((cd_metric contDiffAt_id).matrix_inv ha.good.det)
        ((cd_metric contDiffAt_id).matrix_inv hb.good.det)
    refine IsBigO.fun_sum fun i _ => IsBigO.fun_sum fun j _ => ?_
    let f := fun y : Mat 4 4 × Two => y.1 i j • y.2 j k
    have d z : ContDiffAt ℝ ∞ f z :=
      (contDiffAt_fst.matrix_elem i j).smul (contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_snd j) k)
    exact ((t.pair (softRem ha hb i)).map f (d _) (d _)).bound
  refine (m.neg_left.mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [h.remA hy, h.remB hy, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [← ym, ← ym, h.ya _ hy, h.yb _ hy, h.metric _ hy, Pi.zero_apply, sub_zero, zero_sub, neg_neg]

  rfl

end

lemma da (hx : x ∈ S) : DifferentiableAt ℝ A x := (h.ra _ hx).cd.differentiableAt (by decide)
lemma db (hx : x ∈ S) : DifferentiableAt ℝ B x := (h.rb _ hx).cd.differentiableAt (by decide)
lemma dg (hx : x ∈ S) : DifferentiableAt ℝ (gap A B) x :=
  (cg (h.ra _ hx) (h.rb _ hx)).differentiableAt (by decide)

lemma transport0 (hx : x ∈ S) :
    (fun y => (A - B) y + fderiv ℝ (A - B) y y) =O[𝓝[S] x] (fun y => ‖y‖ • charge A B y) := by
  have a := pots (h.ra _ hx) (h.rb _ hx)
  have p := (fields (h.ra _ hx) (h.rb _ hx)).pair (a.pair (Soft.same a.ca))
  refine isBigO_pi.mpr fun i => ?_
  let g := fun j (t : Two × Fiber × Fiber) => t.1 j i - t.2.2 j * t.2.1 i + t.2.1 i * t.2.2 j
  have d (j) t : ContDiffAt ℝ ∞ (g j) t :=
    let di := contDiffAt_pi.mp (contDiffAt_snd (p := t) (n := ∞) (𝕜 := ℝ)).fst i
    let dj := contDiffAt_pi.mp (contDiffAt_snd (p := t) (n := ∞) (𝕜 := ℝ)).snd j
    ((contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_fst j) i).sub (dj.matrix_mul di)).add
      (di.matrix_mul dj)
  have idj j : (fun y => y j) =O[𝓝 x] (fun y => ‖y‖) :=
    isBigO_pi.mp (isBigO_refl id _).norm_right j
  have w := IsBigO.fun_sum (s := Finset.univ)
    (fun j _ => (idj j).smul (p.map (g j) (d _ _) (d _ _)).bound)
  refine (w.mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Pi.add_apply, radial_sub (h.da hy) (h.db hy) (h.radial _ hy)]
  simp only [g, evalOne, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_mul, Finset.mul_sum,
    mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  abel

omit h in
lemma flip (i j : Fin 4) : gap A B x i j = -gap A B x j i := by
  have hF (A : Conn) (i j) : F A x i j = -F A x j i := by unfold F; abel
  have hv (v : Fin 4 → V 4) : act v (F A x) i j = -act v (F A x) j i := by
    rw [act, act, neg_add_rev, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> rw [hF, smul_neg]
  have w d : Wt A x d i j = -(Wt A x d j i) := hv (fun l => (coframe (A x))⁻¹ *ᵥ middle (d l))
  simp only [gap, Pi.sub_apply]; rw [hF A i j, hF B i j, w]; abel

variable [GeometryAPI] [YMAPI]

lemma bounds : RadialBounds S g (fun x => box2 (gap A B x)) (fun x => box1 ((A - B) x)) where
  df _ hx := box2.differentiableAt.comp _ (h.dg hx)
  da _ hx := box1.differentiableAt.comp _ ((h.da hx).sub (h.db hx))
  boundary x hx hb := by
    obtain ⟨he, hf⟩ := h.boundary _ hx hb
    simp [gap, solder, he, hf]
  af _ _ := Eventually.of_forall fun y i j =>
    show box (gap A B y i j) = -box (gap A B y j i) from by rw [flip, map_neg]
  curl x hx := by
    refine isBigO_pi.mpr fun i => isBigO_pi.mpr fun j => isBigO_pi.mpr fun k => ?_
    refine (IsBigO.trans (box.isBigO_comp _ _) (h.curl0 hx i j k)).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [d2, pd_clm_comp box2 (h.dg hy)]
    rfl
  div x hx := by
    refine isBigO_pi.mpr fun i =>
      (IsBigO.trans (box.isBigO_comp _ _) (h.div0 hx i)).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [div2, pd_clm_comp box2 (h.dg hy), Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
    rfl
  transport x hx := by
    refine (IsBigO.trans (box1.isBigO_comp _ _) (h.transport0 hx)).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    change _ = _ + fderiv ℝ (box1 ∘ (A - B)) y y
    rw [(box1.hasFDerivAt.comp y ((h.da hy).sub (h.db hy)).hasFDerivAt).fderiv]
    rfl

lemma eq [EnergyAPI] (base : EnergyBase S g) {c : V 4 → ℝ}
    (cut : Cut S g c) (hx : x ∈ S) (hp : 0 < c x) : A x = B x := by
  have z := (EnergyAPI.radial base cut h.bounds _ hx hp).2
  exact sub_eq_zero.mp (congrArg unbox1 z)

end Shared
end Compare

/-! ## Applying the energy comparison -/

namespace Identification
open News G

variable {x : V 4}

lemma timelike (hn : 0 ≤ x 0) :
    rad (sp x) < x 0 ↔ bil (eta 4) x x < 0 := by
  rw [bil_eta, ← rad_sq]
  exact (sq_lt_sq₀ (rad_nonneg _) hn).symm.trans (by constructor <;> intro h <;> linarith)

lemma positive (g : V 4 →L[ℝ] V 4) (hx : x ∈ cone)
    (h : ∀ n ∈ sky, 0 ≤ g (tx 1 n) 0) : 0 ≤ g x 0 := by
  obtain ⟨n, hn, e⟩ : ∃ n ∈ sky, rad (sp x) • n = sp x := by
    by_cases z : sp x = 0
    · obtain ⟨n, hn⟩ := someSky; exact ⟨n, hn, by simp [z]⟩
    · exact ⟨_, rad_dir z, rad_smul_dir _⟩
  have b := sub_nonneg.mpr (show rad (sp x) ≤ x 0 from hx)
  have h0 := rad_nonneg (sp x)
  have a : 0 ≤ x 0 + rad (sp x) := by linarith
  have d : (x 0 + rad (sp x)) • tx 1 n + (x 0 - rad (sp x)) • tx 1 (-n) = (2 : ℝ) • x := by
    rw [← tx_smul, ← tx_smul, ← tx_add]
    conv_rhs => rw [← tx_sp x, ← tx_smul]
    congr 1
    · ring
    · rw [smul_neg, ← sub_eq_add_neg, ← sub_smul,
        show x 0 + _ - (x 0 - rad (sp x)) = 2 * rad (sp x) by ring,
        mul_smul, e]
  have k : 0 ≤ g ((2 : ℝ) • x) 0 := by
    rw [← d, map_add, map_smul, map_smul]
    exact add_nonneg (mul_nonneg a (h n hn)) (mul_nonneg b (h _ ((rad_neg n).trans hn)))
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at k
  linarith

/-- From the tip, timelike directions map to timelike directions. Propagate
inside the cone along a segment on which one can rule out hitting the boundary. -/
lemma stay {y : V 4 → V 4} (tip : y 0 = 0) (d : DifferentiableAt ℝ y 0)
    (future : ∀ n ∈ sky, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ y (t • tx 1 n) 0)
    (hx : x ∈ cone)
    (tim : bil (eta 4) (fderiv ℝ y 0 x) (fderiv ℝ y 0 x) < 0)
    (c : ∀ t ∈ seg, ContinuousAt y (t • x))
    (safe : ∀ t ∈ Ioc (0 : ℝ) 1, (∀ s ∈ Icc 0 t, y (s • x) ∈ cone) → y (t • x) ∈ inside) :
    ∀ t ∈ seg, y (t • x) ∈ cone := by
  have L (v) : Tendsto (fun t : ℝ => t⁻¹ • y (t • v)) (𝓝[>] 0) (𝓝 (fderiv ℝ y 0 v)) := by
    have dv : DifferentiableAt ℝ y ((0 : ℝ) • v) := by simpa only [zero_smul] using d
    have k := (ray_deriv dv).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
    rw [zero_smul] at k
    exact k.congr fun t => by simp [slope_def_module, tip]
  have ct (t) (ht : t ∈ seg) : ContinuousAt (fun t => y (t • x)) t :=
    (c _ ht).comp (f := fun t => t • x) (continuousAt_id.smul continuousAt_const)
  let S := (fun t : ℝ => y (t • x)) ⁻¹' cone
  have cl : IsClosed (S ∩ seg) := by
    rw [inter_comm]
    exact ContinuousOn.preimage_isClosed_of_isClosed
      (fun _ ht => (ct _ ht).continuousWithinAt) isClosed_Icc
      (isClosed_le (continuous_rad.comp continuous_sp) (continuous_apply 0))
  suffices seg ⊆ S from fun _ h => this h
  refine cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ ?_
  · simp [S, tip, cone]
  intro t ht hist
  rcases ht.1.eq_or_lt with rfl | hp
  · have pos := positive (fderiv ℝ y 0) hx fun n hn =>
      ge_of_tendsto (tendsto_pi_nhds.mp (L (tx 1 n)) 0) (by
        filter_upwards [self_mem_nhdsWithin, future n hn] with t ht ht'
        exact mul_nonneg (inv_pos.mpr ht).le ht')
    have o := isOpen_lt (continuous_rad.comp continuous_sp)
      (@continuous_apply (Fin 4) (fun _ => ℝ) _ 0)
    filter_upwards [(L x) (o.mem_nhds ((timelike pos).mpr tim)), self_mem_nhdsWithin] with t ht pt
    change y (t • x) ∈ cone
    change 0 < t at pt
    change rad (sp _) < _ at ht
    simpa only [smul_inv_smul₀ pt.ne'] using coneSmul ht.le pt.le
  · filter_upwards [nhdsWithin_le_nhds ((ct _ ⟨ht.1, ht.2.le⟩)
      (openInside.mem_nhds (safe _ ⟨hp, ht.2.le⟩ hist)))] with s hs
    exact hs.1.le

variable {σ : News}

namespace Rep

variable {a : Rep σ}

lemma vacuum' (hx : x ∈ dom a) (m : x ∈ cone) : Vac a.A a.I 0 x :=
  a.vacuum hx.1.1 m hx.2

lemma PI (m : x ∈ cone) (ray : ∀ t ∈ seg, t • x ∈ dom a) :
    a.P x *ᵥ a.I x = X := by
  have hx : x ∈ dom a := by simpa using ray 1 (by simp)
  rw [← a.tr.dev.PI Face.apex]
  refine a.tr.dev.par.const hx.1.2
    (fun t ht => (a.smooth (ray t ht).1.1).differentiableAt (by decide)) ?_
  intro t ht
  rw [(vacuum' (ray t ⟨ht.1.le, ht.2⟩) (coneSmul m ht.1.le)).parallel]
  simp [evalOne]

end Rep

def star (b : Rep σ) (y : V 4 → V 4) (h : V 4 → Mat 6 6) (x : V 4) :=
  h x *ᵥ (b.I ∘ y) x

variable {a b : Rep σ}

namespace Bridge
variable {S : Set (V 4)} {y : V 4 → V 4} {h : V 4 → Mat 6 6}
  (l : Bridge a b S y h)
include l

lemma dy (hx : x ∈ S) : DifferentiableAt ℝ y x := (l.cy hx).differentiableAt (by decide)
lemma dh (hx : x ∈ S) : DifferentiableAt ℝ h x := (l.ch hx).differentiableAt (by decide)

lemma reg (hx : x ∈ S) : Regular b.A ∞ (y x) := b.reg (l.dst hx).1.1

lemma cp (hx : x ∈ S) : ContDiffAt ℝ ∞ (pullback b.A y) x :=
  cd_pullback (l.reg hx).cd ((l.cy hx).of_le (by decide))

lemma neigh (hx : x ∈ S) : ∀ᶠ z in 𝓝 x, IsGauge (h z) :=
  mem_of_superset (l.isOpen.mem_nhds hx) (fun _ => l.gauge)

lemma cl (hx : x ∈ S) : ContDiffAt ℝ ∞ (link b y h) x :=
  cd_changeGauge (l.cp hx) ((l.ch hx).of_le (by decide)) (l.gauge hx).det_ne

lemma ci (hx : x ∈ S) : ContDiffAt ℝ ∞ (b.I ∘ y) x :=
  (b.smooth (l.dst hx).1.1).comp x (l.cy hx)

lemma cs (hx : x ∈ S) : ContDiffAt ℝ ∞ (star b y h) x :=
  (l.ch hx).matrix_mulVec (l.ci hx)

lemma pf (hx : x ∈ S) (n : y x ∈ cone) :
    D (link b y h) (star b y h) x = 0 := by
  funext i
  unfold star
  rw [link, D_changeGauge (l.gauge hx).det_ne (l.dh hx) ((l.ci hx).differentiableAt (by decide)),
    D_pullback (l.dy hx) ((b.smooth (l.dst hx).1.1).differentiableAt (by decide)),
    (Rep.vacuum' (l.dst hx) n).parallel]
  simp [evalOne]

lemma star_eq (hx : x ∈ S) (m : x ∈ cone) (ray : ∀ t ∈ seg, y (t • x) ∈ cone) :
    star b y h x = a.I x := by
  have p := (l.src hx).1.2
  apply a.tr.dev.par.inj p
  rw [Rep.PI m (fun _ ht => l.src (l.radial hx ht)), ← a.tr.dev.PI Face.apex,
    a.tr.dev.par.const (u := star b y h) p]
  · simp only [star, Function.comp_apply, l.tip, l.apex]
  · exact fun _ ht => (l.cs (l.radial hx ht)).differentiableAt (by decide)
  · intro t ht
    have it : t ∈ seg := ⟨ht.1.le, ht.2⟩
    have mx := l.radial hx it
    rw [eval_D, ← l.euler mx, ← eval_D, l.pf mx (ray _ it)]
    simp [evalOne]

lemma maps : MapsTo y scri scri := by
  intro x hx
  by_cases h : x = 0
  · rw [h, l.tip]; exact Face.apex
  obtain ⟨p, hp, rfl⟩ := a.tr.par.bij.2.2 ⟨hx, h⟩
  rw [l.mark hp]
  exact b.tr.mem hp

lemma euler_n (hx : x ∈ S) : ∀ᶠ z in 𝓝 x, evalOne (a.A z) z = evalOne (link b y h z) z :=
  mem_of_superset (l.isOpen.mem_nhds hx) (fun _ hz => (l.euler hz).symm)

variable [GaugeAPI]

lemma curv (hx : x ∈ S) (i j : Fin 4) :
    F (link b y h) x i j =
    h x * (∑ k, ∑ r, (jacmat y x k i * jacmat y x r j) • F b.A (y x) k r) * (h x)⁻¹ := by
  rw [link, F_changeGauge ((l.cp hx).differentiableAt (by decide))
    ((l.ch hx).of_le (by decide)) (l.gauge hx).det_ne,
    F_pullback ((l.reg hx).cd.differentiableAt (by decide)) ((l.cy hx).of_le (by decide))]

lemma killed (mx : x ∈ scri) :
    K (link b y h) x = 0 ∧ ∀ i j, F (link b y h) x i j *ᵥ a.I x = 0 := by
  have nx := l.maps mx
  have hx := l.sub mx
  have g := l.gauge hx
  have fi := b.tr.dev.FI nx
  have k i j : F b.A (y x) i j *ᵥ X = 0 :=
    congrFun (congrFun (b.tr.dev.K_eq nx) i) j
  constructor
  · funext i j
    rw [K, l.curv hx, ← mulVec_mulVec, g.inv.map_X, mulVec_smul, ← mulVec_mulVec]
    simp [sum_mulVec, smul_mulVec, k]
  · intro i j
    rw [l.curv hx, ← l.star_eq hx mx.1.le (fun _ ht => (l.maps (Face.smul mx ht)).1.le),
      star, ← mulVec_mulVec, inv_mulVec_mulVec₀ g.det_ne, ← mulVec_mulVec]
    simp [sum_mulVec, smul_mulVec, fi]

lemma solder (mx : x ∈ scri) : e (a.A x) = e (link b y h x) :=
  a.tr.dev.same_e
    (fun _ m => (l.cl (l.sub m)).differentiableAt (by decide))
    (fun _ m => l.euler_n (l.sub m)) (fun _ => l.killed) mx

omit [GaugeAPI] in
lemma metric (hx : x ∈ S) (e : Cartan.metric (link b y h x) = Cartan.metric (a.A x)) :
    Coord.pullback y b.c.g x = (factor (h x))⁻¹ ^ 2 • a.c.g x := by
  have k := metric_changeGauge (skew_pullback (l.reg hx).good.sk) (l.dh hx) (l.neigh hx)
  rw [metric_pullback, b.met (l.dst hx).1.1] at k
  rw [← a.met (l.src hx).1.1, ← e, link, k, inv_pow,
    inv_smul_smul₀ (pow_ne_zero _ (l.gauge hx).factor_ne)]; rfl

lemma boundary_metric (mx : x ∈ scri) :
    Coord.pullback y b.c.g x = (factor (h x))⁻¹ ^ 2 • a.c.g x :=
  l.metric (l.sub mx) (congrArg gram (l.solder mx).symm)

lemma jac (mx : x ∈ scri) : (jacmat y x).det ≠ 0 := by
  have t := congrArg Matrix.det (l.boundary_metric mx)
  intro e
  rw [Coord.pullback, det_pull, e, sq, zero_mul, zero_mul, det_smul] at t
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero (l.gauge (l.sub mx)).factor_ne)))
    (a.valid.sliced _ (a.valid.sub mx)).det_ne t.symm

omit [GaugeAPI] in
lemma ratio (hx : x ∈ S) (m : x ∈ cone) (ray : ∀ t ∈ seg, y (t • x) ∈ cone) :
    b.c.Ω (y x) = (factor (h x))⁻¹ * a.c.Ω x := by
  rw [← a.scale, ← b.scale, omegaOf, omegaOf, ← l.star_eq hx m ray, star,
    (l.gauge hx).top, inv_mul_cancel_left₀ (l.gauge hx).factor_ne]
  rfl

lemma advance (hx : x ∈ S) (m : x ∈ inside) :
    y x ∈ inside ∧ ∀ t ∈ seg, y (t • x) ∈ cone := by
  have future n (hn : n ∈ sky) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ y (t • tx 1 n) 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < topTime by norm_num [topTime])] with t ht
    rw [← tx_smul, mul_one]
    have k := l.maps (Face.along ht hn).mem
    rw [← k.1]; exact rad_nonneg _
  have e := l.boundary_metric Face.apex
  rw [Coord.pullback, l.tip, a.valid.flat, b.valid.flat] at e
  have tm : bil (eta 4) (fderiv ℝ y 0 x) (fderiv ℝ y 0 x) < 0 := by
    rw [← jacmat_mulVec, ← bil_pull, e, smul_bil]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr (l.positive Face.apex)))
      ((timelike ((rad_nonneg _).trans m.1.le)).mp m.1)
  have safe t (ht : t ∈ Ioc (0 : ℝ) 1) (ray : ∀ s ∈ Icc 0 t, y (s • x) ∈ cone) :
      y (t • x) ∈ inside := by
    have h := l.radial hx (show t ∈ seg from ⟨ht.1.le, ht.2⟩)
    have i : t • x ∈ inside := by
      refine ⟨?_, (l.src h).2⟩
      rw [sp_smul, rad_smul, abs_of_pos ht.1]
      exact mul_lt_mul_of_pos_left m.1 ht.1
    have k := l.ratio h i.1.le (fun s hs => by
      rw [smul_smul]
      exact ray _ ⟨mul_nonneg hs.1 ht.1.le, mul_le_of_le_one_left ht.1.le hs.2⟩)
    have pos := a.valid.positive _ ⟨(l.src h).1.1, i⟩
    refine ⟨lt_of_le_of_ne (ray t ⟨ht.1.le, le_rfl⟩) (fun e => ?_), (l.dst h).2⟩
    exact mul_ne_zero (inv_ne_zero (l.gauge h).factor_ne) pos.ne'
      (k.symm.trans (b.valid.zero _ ⟨e, (l.dst h).2⟩))
  have r := stay l.tip (l.dy (l.sub Face.apex)) future m.1.le tm
    (fun _ ht => (l.dy (l.radial hx ht)).continuousAt) safe
  exact ⟨by simpa using safe 1 (by simp) r, r⟩

lemma carry (hx : x ∈ S) (m : x ∈ cone) :
    y x ∈ cone ∧ b.c.Ω (y x) = (factor (h x))⁻¹ * a.c.Ω x := by
  have ray t (ht : t ∈ seg) : y (t • x) ∈ cone := by
    rcases eq_or_lt_of_le (show rad (sp x) ≤ x 0 from m) with e|i
    · exact (l.maps (Face.smul ⟨e, (l.src hx).2⟩ ht)).1.le
    · exact (l.advance hx ⟨i, (l.src hx).2⟩).2 t ht
  exact ⟨by simpa using ray 1 (by simp), l.ratio hx m ray⟩

end Bridge

structure Rival (a : Rep σ) (s : Set ℝ) (C : Conn) (O : Set (V 4)) : Prop where
  isOpen : IsOpen O
  sub : scri ⊆ O
  dom : O ⊆ dom a
  reg {x : V 4} : x ∈ O → Regular C ∞ x
  k {x : V 4} : x ∈ O → x ∈ cone → K C x = 0
  ym0 {x : V 4} : x ∈ O → x ∈ cone → ym C x = 0
  zero : F C 0 = 0
  euler {x : V 4} : x ∈ O → evalOne (C x) x = evalOne (a.A x) x
  solder {x : V 4} : x ∈ scri → e (C x) = e (a.A x)
  tangent {p : V 4} : p ∈ cyl → p 0 ∈ s →
    alongL C a.c.z p = alongL a.A a.c.z p ∧ alongE C a.c.z p = alongE a.A a.c.z p

namespace Rival
variable [GeometryAPI] [YMAPI] [GAPI]
variable {s : Set ℝ} {C : Conn} {O : Set (V 4)}
  (r : Rival a s C O) (so : IsOpen s) (up : IsUpperSet s)
include r so up

lemma boundary {p : V 4} (hp : p ∈ cyl) (ht : p 0 ∈ s) :
    F a.A (a.c.z p) = F C (a.c.z p) := by
  refine GAPI.trace_curvature so up (a.tr.solution_self s)
    (a.tr.solution (r.reg (r.sub Face.apex)) r.zero ?_) (a.tr.transport s) p hp ht
  intro p hp ht
  obtain ⟨u, v⟩ := r.tangent hp ht
  have m := a.tr.mem hp
  have i := r.sub m
  exact ⟨(a.tr.config hp).copy (r.reg i) (r.solder m) u v, r.k i m.1.le, r.ym0 i m.1.le⟩

lemma local_eq [EnergyAPI] {T : ℝ} (ht : T ≤ topTime)
    (cover : ∀ p ∈ cyl, a.c.z p 0 < T → p 0 ∈ s)
    (mx : x ∈ scri) (tx : x 0 < T) :
    ∀ᶠ z in 𝓝 x, z ∈ cone → a.A z = C z := by
  obtain ⟨c, cut, pos⟩ := a.valid.barrier_collar ht r.isOpen (fun _ m _ => r.sub m) mx tx
  let B := O ∩ cone ∩ {x | x 0 < T}
  have d {x} (m : x ∈ B) := r.dom m.1.1
  have i {x} (m : x ∈ B) := (d m).1.1
  have sh : Compare.Shared B a.c.g a.A C := by
    refine ⟨fun _ m => a.reg (i m), fun _ m => r.reg m.1.1,
      fun _ m => (Rep.vacuum' (d m) m.1.2).normal.1, fun _ m => r.k m.1.1 m.1.2,
      fun _ m => a.ym0 (i m) m.1.2 (d m).2, fun _ m => r.ym0 m.1.1 m.1.2,
      fun _ m => (a.met (i m)).symm,
      fun _ m => mem_of_superset (r.isOpen.mem_nhds m.1.1) (fun _ z => (r.euler z).symm),
      fun z m e => ?_⟩
    have hx : z ∈ scri := ⟨e, (d m).2⟩
    refine ⟨(r.solder hx).symm, ?_⟩
    by_cases hz : z = 0
    · rw [hz, r.zero, a.tr.dev.F_tip]
    obtain ⟨p, hp, rfl⟩ := a.tr.par.bij.2.2 ⟨hx, hz⟩
    exact r.boundary so up hp (cover p hp m.2)
  have base : EnergyBase B a.c.g := by
    refine ⟨fun _ m => m.1.2, ⟨fun x => coframe (a.A x), fun x m => ?_⟩,
      fun _ m => (a.valid.sliced _ (i m)).inv_neg, fun _ m e => a.valid.char ⟨e, (d m).2⟩⟩
    have ha := a.reg (i m)
    exact ⟨(cd_coframe ha.cd).of_le (by decide), ha.good.det_coframe,
      (a.met (i m)).symm.trans (metric_eq ha.good.sk)⟩
  filter_upwards [r.isOpen.mem_nhds (r.sub mx),
    (continuous_apply 0).continuousAt.tendsto (gt_mem_nhds tx),
    cut.cd.continuous.continuousAt.tendsto (lt_mem_nhds pos)] with z hz tz p m
  exact sh.eq base cut ⟨⟨hz, m⟩, tz⟩ p
end Rival

namespace Bridge
variable {S : Set (V 4)} {y : V 4 → V 4} {h : V 4 → Mat 6 6}
  (l : Bridge a b S y h)
include l

variable [GaugeAPI]

lemma vac (m : x ∈ S) (hx : x ∈ cone) (hd : (jacmat y x).det ≠ 0) :
    Vac (link b y h) (star b y h) 0 x :=
  vac_changeGauge ((l.reg m).of_le (by decide) |>.pullback ((l.cy m).of_le (by decide)) hd)
    ((l.ci m).differentiableAt (by decide)) ((l.ch m).of_le (by decide)) (l.neigh m)
    (vac_pullback ((l.reg m).of_le (by decide))
      ((b.smooth (l.dst m).1.1).differentiableAt (by decide))
      ((l.cy m).of_le (by decide)) hd
      (Rep.vacuum' (l.dst m) (l.carry m hx).1))

variable [GeometryAPI] [YMAPI] [GAPI]

lemma rival : ∃ O, Rival a univ (link b y h) O := by
  let O := S ∩ {x | (jacmat y x).det ≠ 0}
  have op : IsOpen O := isOpen_iff_mem_nhds.mpr fun _ m => inter_mem (l.isOpen.mem_nhds m.1)
    (((l.cy m.1).jacmat (r := ∞) (by decide)).continuousAt.matrix_det.eventually_ne m.2)
  have reg {x} (m : x ∈ O) : Regular (link b y h) ∞ x :=
    ((l.reg m.1).pullback ((l.cy m.1).of_le (by decide)) m.2).changeGauge
      ((l.ch m.1).of_le (by decide)) (l.neigh m.1)
  refine ⟨O, op, fun _ mx => ⟨l.sub mx, l.jac mx⟩, fun _ m => l.src m.1, reg,
    fun m hx => (l.vac m.1 hx m.2).normal.1, fun {x} m hx => ?_, ?_,
    fun m => l.euler m.1, fun mx => (l.solder mx).symm, fun hp _ => l.tangent hp⟩
  · refine closure_ym (reg m) (l.cs m.1)
      (closure_mono ?_ (op.inter_closure ⟨m, approach hx (l.src m.1).2⟩))
    refine (op.inter openInside).subset_interior_iff.mpr ?_
    rintro z ⟨⟨k, e⟩, u⟩
    refine ⟨?_, l.vac k u.1.le e⟩
    rw [omegaOf, star, (l.gauge k).top]
    refine mul_ne_zero (l.gauge k).factor_ne ?_
    change omegaOf b.I (y z) ≠ 0
    rw [b.scale]
    exact (b.valid.positive _ ⟨(l.dst k).1.1, (l.advance k u).1⟩).ne'
  · funext i j
    simp only [l.curv (l.sub Face.apex), l.tip, b.tr.dev.F_tip, Pi.zero_apply,
      smul_zero, Finset.sum_const_zero, mul_zero, zero_mul]

lemma identifies [EnergyAPI] : ∃ U r, a.c.Identifies b.c U y r := by
  obtain ⟨O, r⟩ := l.rival
  let T := {x | x ∈ S ∧ 0 < factor (h x) ∧ (x ∈ cone → a.A x = link b y h x)}
  have cf {x} (m : x ∈ S) := cd_factor (l.ch m) (l.gauge m).factor_ne
  refine ⟨interior T, fun x => (factor (h x))⁻¹, isOpen_interior, ?_,
    fun _ m => (l.cy (interior_subset m).1).contDiffWithinAt,
    fun _ m => ((cf (interior_subset m).1).inv (interior_subset m).2.1.ne').contDiffWithinAt,
    fun _ m => inv_pos.mpr (interior_subset m).2.1, l.tip, fun _ => l.mark,
    fun _ m => ⟨(l.dst (interior_subset m.1).1).1.1, (l.advance (interior_subset m.1).1 m.2.2).1⟩,
    fun _ m => ?_, fun _ m => (l.carry (interior_subset m.1).1 ((bulk_iff a).mp m.2).2.1).2⟩
  · intro x mx
    have s := l.sub mx
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (l.isOpen.mem_nhds s)
      (inter_mem ((cf s).continuousAt (lt_mem_nhds (l.positive mx)))
        (r.local_eq isOpen_univ (fun _ _ _ _ => trivial) le_rfl (fun _ _ _ => trivial) mx mx.2)))
  · obtain ⟨s, _, e⟩ := interior_subset m.1
    exact l.metric s (congrArg Cartan.metric (e ((bulk_iff a).mp m.2).2.1).symm)

end Bridge

lemma identifies [GeometryAPI] [GaugeAPI] [YMAPI] [GAPI] [EnergyAPI] (a b : Rep σ) :
    ∃ S y r, a.c.Identifies b.c S y r := by
  obtain ⟨_, _, _, l⟩ := bridge a b
  obtain ⟨_, _, k⟩ := l.identifies
  exact ⟨_, _, _, k⟩

end Identification

/-!
## Early Minkowski region

For temporally compact news, align against the zero-shear model so
the parallel frame is covariantly constant along the entire early
boundary (not just radially). Then the pure gauge connection obtained
by prescribing this parallelism everywhere has the same characteristic
data there, so the preceding comparison applies. Read off Minkowski
inversion coordinates with the standard marking.
-/

namespace Identification
open News G

namespace Early
variable {σ : News} {a : Rep σ} {x p : V 4} {h : Mat 6 6} {R : ℝ}

structure Aligned (a : Rep σ) (h : Mat 6 6) (R : ℝ) : Prop where
  iso : IsOrtho h
  fixed : h *ᵥ X = X
  angle {p : V 4} : p ∈ cyl → R < p 0 →
      alongE (pureConn a.P) a.c.z p = alongE a.A a.c.z p
  pos {p : V 4} : p ∈ cyl → R < p 0 →
      a.w p • (h *ᵥ position a.P (a.c.z p)) = RoundModel.pos p

lemma aligned [GAPI] (a : Rep σ) (hz : ∀ p ∈ cyl, R ≤ p 0 → σ p = 0) :
    ∃ h, Aligned a h R := by
  have t : Table (Ioi R) 0 (Traced.chart a.P a.c.z a.T) (Traced.angular a.A a.P a.c.z) := by
    refine ⟨fun hp => a.tr.smooth hp, fun hp => a.tr.basis hp, a.tr.limitAngular,
      fun {p} hp ht => a.tr.rows_of hp (GAPI.config_congr (a.tr.config hp) (angularAt_zero p) ?_)⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_apply 0).continuousAt (isOpen_Ioi.mem_nhds ht))] with q hq (tq : R < q 0)
    exact hz q hq tq.le
  obtain ⟨h, hh, m⟩ := align isOpen_Ioi (isUpperSet_Ioi R) (exists_gt R)
    (fun p _ => angularAt_zero p) t (RoundModel.table _)
  refine ⟨h, hh, ?_, fun {p} hp ht => ?_, fun {p} hp ht => ?_⟩
  · obtain ⟨n, hn⟩ := someSky
    obtain ⟨u, hu⟩ := exists_gt R
    have hp : tx u n ∈ cyl := tx_mem_cyl.mpr hn
    have k := (m _ hp hu).1.L
    rwa [a.tr.chart_L hp] at k
  · funext i; symm
    have d := (a.tr.ortho hp).det_ne
    have k :=
      congrArg (fun v => (a.P (a.c.z p))⁻¹ * (h⁻¹ * v) * a.P (a.c.z p)) ((m _ hp ht).2 i).symm
    dsimp only [Traced.angular] at k
    rw [zero_mul, mul_zero, mul_zero, zero_mul, ← mul_assoc h⁻¹, mat_inv_mul hh.det_ne, one_mul,
      mul_assoc, mul_assoc, mat_inv_mul d, mul_one, ← mul_assoc, mat_inv_mul d, one_mul] at k
    exact sub_eq_zero.mp k
  · have k := (m _ hp ht).1.ξ
    change h *ᵥ a.P (a.c.z p) *ᵥ a.T.ξ p = _ at k
    rwa [(a.tr.config hp).adapted.ξ, mulVec_smul, mulVec_smul] at k

lemma Aligned.rival (m : Aligned a h R) : ∃ O, Rival a (Ioi R) (pureConn a.P) O := by
  have d := a.tr.dev.par
  let O := dom a ∩ interior {x | Good (pureConn a.P x)}
  refine ⟨O, (openDom a).inter isOpen_interior,
    fun _ mx => ⟨sub a mx,
      mem_interior_iff_mem_nhds.mpr (a.tr.dev.pure_regular mx).eventually_good⟩,
    inter_subset_left,
    fun i => ⟨d.pure_cd i.1.1.2, mem_interior_iff_mem_nhds.mp i.2⟩,
    fun i _ => ?_, fun {x} i _ => ?_, d.pure_F (sub a Face.apex).1.2,
    fun i => (d.pure_radial i.1.1.2).symm, fun mx => a.tr.dev.pure_e mx,
    fun hp ht => ⟨a.tr.radial hp, m.angle hp ht⟩⟩
  · funext j k; simp [K, d.pure_F i.1.1.2]
  · have e : F (pureConn a.P) =ᶠ[𝓝 x] (fun _ => 0) :=
      mem_of_superset (d.open'.mem_nhds i.1.1.2) (fun _ => d.pure_F)
    funext j; simp [ym, nablaF, pd_const, e.pd_eq, d.pure_F i.1.1.2]

lemma compact_sky : IsCompact sky := isCompact_rad_eq _

section
variable (a)
lemma timeC (t : ℝ) : ContinuousOn (fun n => a.c.z (tx t n) 0) sky := by
  intro n hn
  have k := (a.tr.par.cd (tx t n) (tx_mem_cyl.mpr hn)).continuousAt
  exact (continuousAt_pi.mp (k.comp (continuousAt_const.tx continuousAt_id)) 0).continuousWithinAt

lemma early {U : Set (V 4)} (o : U ∈ 𝓝 0) :
    ∀ᶠ t in atTop, ∀ n ∈ sky, a.c.z (tx t n) ∈ U := by
  obtain ⟨d, hd, s⟩ := Metric.mem_nhds_iff.mp o
  refine compact_sky.induction_on (p := fun W => ∀ᶠ t in atTop, ∀ n ∈ W, a.c.z (tx t n) ∈ U)
    (by simp) (fun _ _ h k => k.mono fun _ f _ m => f _ (h m))
    (fun _ _ h k => (h.and k).mono fun _ i n hn => hn.elim (i.1 n) (i.2 n))
    (fun n hn => ?_)
  obtain ⟨t, ht⟩ :=
    ((tendsto_pi_nhds.mp (Face.limit a.tr.par hn) 0).eventually (gt_mem_nhds hd)).exists
  refine ⟨_, inter_mem self_mem_nhdsWithin (timeC a t n hn (gt_mem_nhds ht)), ?_⟩
  filter_upwards [eventually_gt_atTop t] with u hu n hn
  apply s
  set x := a.c.z (tx u n)
  have mx : x ∈ scri := a.tr.mem (tx_mem_cyl.mpr hn.1)
  have l : x 0 < d := (Face.decreasing a.tr.par hn.1 hu).trans hn.2
  rw [Metric.mem_ball, dist_zero_right, ← tx_sp x, norm_tx,
    Real.norm_of_nonneg ((rad_nonneg _).trans mx.1.le)]
  exact max_lt l ((norm_le_rad _).trans_lt (mx.1.le.trans_lt l))
end

variable (m : Aligned a h R)
include m

lemma flat [GeometryAPI] [YMAPI] [EnergyAPI] [GAPI] :
    ∀ᶠ x in 𝓝 0, x ∈ cone → a.A x = pureConn a.P x := by
  obtain ⟨_, r⟩ := m.rival
  obtain ⟨n, hn, l⟩ := compact_sky.exists_isMinOn someSky (timeC a R)
  have t : a.c.z (tx R n) 0 ∈ Ioo 0 topTime := by
    rw [← Face.timeRange a.tr.par hn]; exact mem_range_self R
  refine r.local_eq isOpen_Ioi (isUpperSet_Ioi R) t.2.le (fun p hp ht => ?_) Face.apex t.1
  apply (Face.decreasing a.tr.par hp).lt_iff_gt.mp
  simpa only [tx_sp] using ht.trans_le (l hp)

omit m
variable (a h) in
def ξ (x : V 4) := h *ᵥ position a.P x
variable (a h) in
def α (x : V 4) := ξ a h x 1
variable (a h) in
def lift : V 4 → V 6 := (α a h)⁻¹ • ξ a h
variable (a h) in
def y (x : V 4) := middle (lift a h x)

variable (a h) in
def patch := dom a ∩ {x | 0 < α a h x}

lemma cξ (h : Mat 6 6) (mx : x ∈ dom a) : ContDiffAt ℝ ∞ (ξ a h) x :=
  contDiffAt_const.matrix_mulVec ((a.tr.dev.par.cd mx.1.2).matrix_mulVec contDiffAt_const)
lemma cα (h : Mat 6 6) (mx : x ∈ dom a) : ContDiffAt ℝ ∞ (α a h) x :=
  contDiffAt_pi.mp (cξ h mx) 1
lemma cl (mx : x ∈ patch a h) : ContDiffAt ℝ ∞ (lift a h) x :=
  ((cα h mx.1).inv (ne_of_gt mx.2)).smul (cξ h mx.1)
lemma cy (mx : x ∈ patch a h) : ContDiffAt ℝ ∞ (y a h) x := cd_middle (cl mx)
lemma one (mx : x ∈ patch a h) : lift a h x 1 = 1 := inv_mul_cancel₀ (ne_of_gt mx.2)

lemma neigh (mx : x ∈ patch a h) : patch a h ∈ 𝓝 x :=
  inter_mem ((openDom a).mem_nhds mx.1) ((cα h mx.1).continuousAt (lt_mem_nhds mx.2))

lemma scale_lift (mx : x ∈ patch a h) : ξ a h x = α a h x • lift a h x :=
  (smul_inv_smul₀ (ne_of_gt mx.2) _).symm

lemma dy (mx : x ∈ patch a h) i :
    (jacmat (y a h) x).col i = middle (pd i (lift a h) x) := by
  change pd i (y a h) x = _
  funext k
  rw [← pd_apply ((cy mx).differentiableAt (by decide)), middle_apply]
  exact pd_apply ((cl mx).differentiableAt (by decide)) _

include m

lemma tip : 0 ∈ patch a h ∧ y a h 0 = 0 := by
  obtain ⟨c, hc, _, e⟩ := a.tr.dev.tip
  have e' : ξ a h 0 = c⁻¹ • X := by rw [ξ, e, mulVec_smul, m.fixed]
  refine ⟨⟨sub a Face.apex, show 0 < ξ a h 0 1 from ?_⟩, ?_⟩
  · rw [e']; exact mul_pos (inv_pos.mpr hc) zero_lt_one
  · simp [y, lift, e', middle_smul]

lemma null (mx : x ∈ patch a h) : pair (lift a h x) (lift a h x) = 0 := by
  simp [lift, pair_smul_left, pair_smul_right, ξ, m.iso.pair_map, position, -mulVec_mulVec,
    (a.tr.dev.par.ortho mx.1.1.2).pair_map, pair_X_left]

lemma model (mx : x ∈ patch a h) (i j : Fin 4) :
    pair (pd i (ξ a h) x) (pd j (ξ a h) x) =
      (α a h x ^ 2 • pull (eta 4) (jacmat (y a h) x)) i j := by
  have d := (cl mx).differentiableAt (by decide)
  have n := neigh mx
  have o k : pair (pd k (lift a h) x) (lift a h x) = 0 := by
    have e : (fun z => pair (lift a h z) (lift a h z)) =ᶠ[𝓝 x] fun _ => 0 :=
      mem_of_superset n (fun _ => null m)
    have r := pd_pair (i := k) d d
    rw [e.pd_eq, pd_const, Cartan.pair_comm (lift _ _ _)] at r
    linarith
  have z k : pd k (lift a h) x 1 = 0 := by
    have e : (fun z => lift a h z 1) =ᶠ[𝓝 x] fun _ => 1 :=
      mem_of_superset n (fun _ => one)
    rw [← pd_apply d, e.pd_eq, pd_const]
  have s : ξ a h =ᶠ[𝓝 x] α a h • lift a h :=
    mem_of_superset n (fun _ => scale_lift)
  simp only [s.pd_eq, pd_smul ((cα h mx.1).differentiableAt (by decide)) d,
    pair_add_left, pair_add_right, pair_smul_left, pair_smul_right, o, null m mx, Matrix.smul_apply,
    smul_eq_mul, pull_apply, dy mx]
  rw [Cartan.pair_comm (lift _ _ _), o, pair_slots, z, z]
  ring

def Q (x : V 4) := (x 0 ^ 2 - rad (sp x) ^ 2) / 2

lemma scale (mx : x ∈ patch a h) (hx : x ∈ cone) (ray : ∀ t ∈ seg, t • x ∈ dom a) :
    a.c.Ω x = α a h x * Q (y a h x) := by
  have e : h *ᵥ a.P x *ᵥ a.I x = X := by rw [Rep.PI hx ray, m.fixed]
  have z : ξ a h x 0 = a.c.Ω x := by
    rw [← pair_X_left (ξ a h x), ← e, ξ, m.iso.pair_map, position,
      (a.tr.dev.par.ortho mx.1.1.2).pair_map, pair_X_right, ← a.scale]
    rfl
  rw [← z, scale_lift mx, Pi.smul_apply, smul_eq_mul]
  congr 1
  have k := null m mx
  rw [pair_slots, one mx, bil_eta, ← rad_sq] at k
  unfold Q y; linarith

lemma real_metric (mx : x ∈ patch a h) (e : a.A x = pureConn a.P x) :
    a.c.g x = α a h x ^ 2 • pull (eta 4) (jacmat (y a h) x) := by
  have d := a.tr.dev.par
  have k := mx.1.1.2
  have der i : pd i (ξ a h) x = h *ᵥ a.P x *ᵥ Cartan.e (a.A x) i := by
    have dp : DifferentiableAt ℝ (position a.P) x :=
      (d.diff k).matrix_mulVec (differentiableAt_const _)
    unfold ξ
    rw [pd_matrix_mulVec (differentiableAt_const _) dp, pd_const, zero_mulVec, zero_add]
    unfold position
    rw [d.pure_D k (differentiableAt_const _), D_const, e]
    rfl
  ext i j; rw [← model m mx, der, der, m.iso.pair_map, (d.ortho k).pair_map,
    ← a.met mx.1.1.1]
  rfl

lemma mark {u : ℝ} {n : V 3} (hn : n ∈ sky) (ht : R < u) (hu : 0 < u)
    (mx : a.c.z (tx u n) ∈ patch a h) :
    y a h (a.c.z (tx u n)) = tx u⁻¹ (u⁻¹ • n) := by
  have k := m.pos (p := tx u n) (tx_mem_cyl.mpr hn) ht
  rw [← ξ, scale_lift mx, smul_smul, RoundModel.pos, tx_zero, sp_tx] at k
  have e : a.w (tx u n) * α a h (a.c.z (tx u n)) = u := by
    have z := congrFun k 1
    change _ = (_ + (ofMiddle _)) 1 at z
    simpa [one mx] using z
  rw [e] at k
  have z := congrArg middle k
  change _ = middle (_ + ofMiddle _) at z
  rw [middle_smul, middle_add, middle_smul, middle_X, middle_ofMiddle, smul_zero, zero_add] at z
  rw [y, ← inv_smul_smul₀ hu.ne' (middle (lift a h _)), z,
    ← tx_smul, mul_one]

omit m in
-- Local inversion on the patch, as in News.SE.Pair Change.
lemma invAt (mx : x ∈ patch a h) (det : (jacmat (y a h) x).det ≠ 0) :
    ∃ L : V 4 ≃L[ℝ] V 4, HasFDerivAt (y a h) (L : V 4 →L[ℝ] V 4) x := by
  have k : (fderiv ℝ (y a h) x).det ≠ 0 := by
    change LinearMap.det _ ≠ _
    rw [← LinearMap.det_toMatrix']
    exact det
  exact ⟨(fderiv ℝ (y a h) x).toContinuousLinearEquivOfDetNeZero k,
    ((cy mx).differentiableAt (by decide)).hasFDerivAt⟩

variable [GeometryAPI] [YMAPI] [EnergyAPI] [GAPI]

lemma inverse :
    ∃ z : V 4 → V 4, z 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ z x ∧ y a h (z x) = x) ∧
      (∀ᶠ x in 𝓝 0, z (y a h x) = x) := by
  obtain ⟨mx, t⟩ := tip m
  have c := cy mx
  have d : (jacmat (y a h) 0).det ≠ 0 := by
    intro e
    have k := real_metric m mx ((flat m).self_of_nhds Face.apex.1.le)
    apply (a.valid.sliced _ mx.1.1.1).det_ne
    rw [k, det_smul, det_pull, e]; simp
  obtain ⟨L, l⟩ := invAt mx d
  have n : (∞ : ℕ∞ω) ≠ 0 := by decide
  let f := c.toOpenPartialHomeomorph _ l n
  have s : 0 ∈ f.source := c.mem_toOpenPartialHomeomorph_source l n
  have t' : f 0 = 0 := t
  have k := f.map_source s
  have z := f.left_inv s
  rw [t'] at k z
  have lim := (f.continuousAt_symm k).tendsto
  rw [z] at lim
  refine ⟨_, z, ?_, (f.open_source.eventually_mem s).mono fun _ => f.left_inv⟩
  filter_upwards [f.open_target.mem_nhds k, lim (neigh mx), lim
    (((c.jacmat (r := ∞) (by decide)).continuousAt.matrix_det.eventually_ne d))]
    with u hu i j
  obtain ⟨M, r⟩ := invAt i j
  exact ⟨f.contDiffAt_symm hu r (cy i), f.right_inv hu⟩

structure Scene (C : Collar) (z : V 4 → V 4) (b : V 4 → ℝ) (x : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ z x
  cb : ContDiffAt ℝ ∞ b x
  pos : 0 < b x
  dst : z x ∈ C.U
  time : z x 0 < topTime
  met : z x ∈ cone → Coord.pullback z C.g x = b x ^ 2 • eta 4
  scale : z x ∈ cone → C.Ω (z x) = b x * Q x

def Marks (C : Collar) (z : V 4 → V 4) :=
  ∀ᶠ t : ℝ in atTop, ∀ n ∈ sky,
    z (tx t⁻¹ (t⁻¹ • n)) = C.z (tx t n)

lemma scene :
    ∃ z b, z 0 = 0 ∧ Marks a.c z ∧ ∀ᶠ x in 𝓝 0, Scene a.c z b x := by
  obtain ⟨z, t, r, l⟩ := inverse m
  have k := neigh (tip m).1
  refine ⟨z, α a h ∘ z, t, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop R, eventually_gt_atTop 0, early a (inter_mem k l)]
      with u hu up e n hn
    obtain ⟨i, j⟩ := e n hn
    rw [← mark m hn hu up i]
    exact j
  have c := r.self_of_nhds.1.continuousAt.tendsto
  rw [t] at c
  have d := (openDom a).mem_nhds (sub a Face.apex)
  have e : y a h ∘ z =ᶠ[𝓝 0] id := r.mono fun _ => And.right
  filter_upwards [r, c k, c (small d), e.eventuallyEq_nhds, c (flat m)]
    with x u i j eqn f
  refine ⟨u.1, (cα h i.1).comp x u.1, i.2, i.1.1.1, i.1.2, fun hx => ?_, fun hx => ?_⟩
  · rw [Coord.pullback, real_metric m i (f hx), smul_pull, ← pull_mul,
      ← jacmat_comp ((cy i).differentiableAt (by decide)) (u.1.differentiableAt (by decide)),
      eqn.jacmat_eq, jacmat_id, pull_one]
    rfl
  · rw [scale m i hx j, u.2]; rfl

lemma minkowski : a.c.EarlyMinkowski := by
  obtain ⟨z, b, t, u, g⟩ := scene m
  have i := g.self_of_nhds
  obtain ⟨O, k, o, n⟩ := mem_nhds_iff.mp (inter_mem g (small g))
  refine ⟨O, z, b, o, n, fun _ hx => (k hx).1.cd.contDiffWithinAt,
    fun _ hx => (k hx).1.cb.contDiffWithinAt, i.pos, t, ?_, u⟩
  have future n (hn : n ∈ sky) : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 ≤ z (s • tx 1 n) 0 := by
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually u] with s hs
    have j := hs n hn
    rw [inv_inv] at j
    rw [← tx_smul, mul_one, j, ← (a.tr.mem (tx_mem_cyl.mpr hn)).1]
    exact rad_nonneg _
  rintro x ⟨mx, hx⟩
  obtain ⟨ix, r⟩ := k mx
  have safe s (hs : s ∈ Ioc (0 : ℝ) 1) (m : z (s • x) ∈ cone) : z (s • x) ∈ inside := by
    have j := r s ⟨hs.1.le, hs.2⟩
    refine ⟨lt_of_le_of_ne m (fun e => ?_), j.time⟩
    have l : rad (sp (s • x)) < (s • x) 0 := by
      rw [sp_smul, rad_smul, abs_of_pos hs.1]; exact mul_lt_mul_of_pos_left hx.1 hs.1
    have p : 0 < Q (s • x) :=
      div_pos (sub_pos.mpr (pow_lt_pow_left₀ l (rad_nonneg _) (by decide))) (by norm_num)
    have zero := (j.scale m).symm.trans (a.valid.zero _ ⟨e, j.time⟩)
    exact (mul_pos j.pos p).ne' zero
  have y := i.met (by rw [t]; exact Face.apex.1.le)
  rw [Coord.pullback, t, a.valid.flat] at y
  have tm : bil (eta 4) (fderiv ℝ z 0 x) (fderiv ℝ z 0 x) < 0 := by
    rw [← jacmat_mulVec, ← bil_pull, y, smul_bil]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos i.pos)
      ((timelike ((rad_nonneg _).trans hx.1.le)).mp hx.1)
  have run := stay t (i.cd.differentiableAt (by decide)) future hx.1.le tm
    (fun _ hs => (r _ hs).cd.continuousAt)
    (fun s hs h => safe s hs (h _ ⟨hs.1.le, le_rfl⟩))
  have j : z x ∈ inside := by simpa using safe 1 (by simp) (run 1 (by simp))
  exact ⟨⟨ix.dst, j⟩, ix.met j.1.le, ix.scale j.1.le⟩

end Early

public theorem API [GeometryAPI] [GaugeAPI] [YMAPI] [GAPI] [EnergyAPI] : UAPI where
  identifies h k := by
    obtain ⟨_, s, p⟩ := primitive h
    obtain ⟨a, rfl⟩ := represent h s p
    obtain ⟨b, rfl⟩ := represent k s p
    exact identifies a b
  unique h k := by
    obtain ⟨_, s, p⟩ := primitive h
    obtain ⟨a, rfl⟩ := represent h s p
    obtain ⟨b, rfl⟩ := represent k s p
    exact fun j i => unique j i
  early h hf := by
    obtain ⟨_, s, p⟩ := primitive h
    obtain ⟨a, rfl⟩ := represent h s p
    obtain ⟨_, e⟩ := primitive_zero_early s p hf
    obtain ⟨_, m⟩ := Early.aligned a e
    exact Early.minkowski m

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Identification.API

end Identification

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
