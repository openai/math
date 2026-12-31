module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cure

/-!
# Stress through both chambers

Passage between physical density and chamber solvability.
See Ha5 and Af1.2. Implements `TwRunAPI`, `SmoothAccelAPI`, and `CureAPI`.

* Twisted fields: periodic compactness bridges qualitative
  smoothness and quantitative cylinder control; belt extension;
  smoothing the acceleration.
* Equation correspondence: the portal between physical and
  chamber metrics, stresses and solutions in the relevant
  smoothness classes. `Route` is the standing condition for a pair
  of chambers, `Step` its linearization. In particular `Route.fitStep`
  identifies the linearized Einstein operator across the frames.
  `Stress` and `Direction` manage the extensions and restrictions.
* Passage of linear solves down to chambers, and in reverse
  recovering density and regularity. In particular `Route.defect`
  ensures chamber approximation errors jointly fit the global
  defect in the equation region.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Ha

open Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro _root_.Set _root_.Filter
open scoped Topology SmoothBranching.FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ} {z : ℂ} {k : ℕ} {f : Cx (Ground E)}

/-! ## Bounds from a compact set -/

def window (P : ℝ) : Set (V 4) := Metric.closedBall 0 (max P (1/2))

lemma compact_window : IsCompact (window P) := isCompact_closedBall ..

lemma cover_window (hP : 0 < P) (x : V 4) :
    ∃ y ∈ window P, ∃ (m : ℤ) (l : Λ 3), x = y + tx (m*P) (grid l) := by
  obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico hP (x 0) 0).exists
  rw [zero_add, zsmul_eq_mul] at hm
  obtain ⟨l, hl⟩ := exists_norm_add_grid_le (sp x)
  refine ⟨tx (x 0 - m*P) (sp x + grid l), ?_, m, -l, ?_⟩
  · rw [window, Metric.mem_closedBall, dist_zero_right, norm_tx, Real.norm_of_nonneg hm.1]
    exact max_le_max hm.2.le hl
  · rw [← tx_add, grid_neg, add_neg_cancel_right, sub_add_cancel, tx_sp]

lemma jnorm_unit (hc : ∀ w, ContDiff ℝ k (f w).uncurry) (x) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    jnorm k (f w).uncurry x ≤
      jnorm k f.re.uncurry x + jnorm k f.im.uncurry x := by
  have hr : ContDiffAt ℝ k f.re.uncurry x := (hc _).contDiffAt
  have hi : ContDiffAt ℝ k f.im.uncurry x := (hc _).contDiffAt
  rw [f.formula]
  change jnorm k (w.re • f.re.uncurry - w.im • f.im.uncurry) x ≤ _
  refine (jnorm_sub (contDiffAt_const.smul hr) (contDiffAt_const.smul hi)).trans ?_
  change jnorm k (w.re • f.re.uncurry) x + jnorm k (w.im • f.im.uncurry) x ≤ _
  rw [jnorm_const_smul _ hr, jnorm_const_smul _ hi]
  exact add_le_add
    (mul_le_of_le_one_left (jnorm_nonneg ..) ((Complex.abs_re_le_norm w).trans hw))
    (mul_le_of_le_one_left (jnorm_nonneg ..) ((Complex.abs_im_le_norm w).trans hw))

lemma bound (hP : 0 < P) (hz : ‖z‖ = 1) (hf : TwRun P z f)
    (hp : ∀ w, (f w).Per univ) (hc : ∀ w, ContDiff ℝ k (f w).uncurry)
    {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ y ∈ window P, jnorm k f.re.uncurry y + jnorm k f.im.uncurry y ≤ r) :
    (Iso k univ).cx f r := by
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  refine Iso_valid.cx_unit_iff.mpr fun w hw => ?_
  rw [Iso_jnorm_iff .univ (fun _ _ _ => (hc w).contDiffAt)]
  refine ⟨hr, fun x _ => ?_⟩
  obtain ⟨y, hy, m, l, rfl⟩ := cover_window hP x
  have shift : (fun x => (f w).uncurry (x + tx (m*P) (grid l))) = (f (w * z^m)).uncurry := by
    funext x
    rw [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, hp w _ (mem_univ _),
      hf.int_time hz' m]
    rfl
  rw [← jnorm_comp_add_right, shift]
  exact (jnorm_unit hc _ (by rw [norm_mul, norm_zpow, hz, one_zpow, mul_one]; exact hw)).trans
    (hb y hy)

lemma field (hP : 0 < P) (hz : ‖z‖ = 1) (hf : TwRun P z f)
    (hp : ∀ w, (f w).Per univ) (hc : ∀ w, ContDiff ℝ k (f w).uncurry) :
    TwField P z k f := by
  obtain ⟨C, hC⟩ := (compact_window (P := P)).bddAbove_image
    (((hc 1).continuous_jnorm.add (hc (-Complex.I)).continuous_jnorm).continuousOn)
  have hb := bound hP hz hf hp hc (le_max_left 0 C) fun x hx =>
    le_max_of_le_right (hC ⟨x, hx, rfl⟩)
  exact ⟨hf, hp, fun w => ⟨_, Gauge.cx_apply hb w⟩⟩

lemma eventually_bound {ι : Type*} {l : Filter ι} {F : ι → Cx (Ground E)}
    (hP : 0 < P) (hz : ‖z‖ = 1) (hf : ∀ i, TwRun P z (F i))
    (hp : ∀ i w, (F i w).Per univ) (hc : ∀ i w, ContDiff ℝ k (F i w).uncurry)
    (hv : ∀ w x, TendsCAt k l (fun i => (F i w).uncurry) 0 x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (Iso k univ).cx (F i) ε := by
  have step (w) : ∀ᶠ i in l, ∀ x ∈ window P, jnorm k (F i w).uncurry x ≤ ε / 2 := by
    have hv' : TendsCOn k l (fun i => (F i w).uncurry) 0 (window P) :=
      fun x _ => hv w x
    have h := (hv'.tendsto_jnorm_sub compact_window le_rfl).eventually_le_const (half_pos he)
    simp only [sub_zero] at h
    obtain ⟨_, hi, _, hx, hh⟩ := eventually_prod_iff.mp h
    exact hi.mono fun _ hi' _ hx' => hh hi' (subset_of_mem_nhdsSet hx hx')
  filter_upwards [step 1, step (-Complex.I)] with i hi hi'
  exact bound hP hz (hf i) (hp i) (hc i) he.le fun x hx =>
    (add_le_add (hi x hx) (hi' x hx)).trans (add_halves _).le

/-! ## Projection -/

lemma project [FiniteDimensional ℝ E]
    {m : ℕ} {K : Set (V 3)} {cut : (V 3 → E) →ₗ[ℝ] (V 3 → E)}
    (h : Projects K cut)
    (hf : TwField P z k f) (hm : m + 20 ≤ k) :
    ∃ g : Cx (Ground E), TwField P z m g ∧ (∀ w t, cut (g w t) = g w t) ∧
      ∀ w t x, x ∈ K → g w t x = f w t x := by
  have hv := hf.of_le (m := m+6) (by omega)
  have hp (w) := h.iso (hv.iso w) (hv.per w)
  exact ⟨Cx.map (cut.compLeft ℝ) f, ⟨fun w t => congrArg cut (hf.shift w t),
    fun w => (hp w).2.1, fun w => (hp w).1⟩, fun w t => (hp w).2.2.2 t trivial,
    fun w t _ hx => (hp w).2.2.1 t trivial hx⟩

public theorem twRunAPI [PanelAPI] : TwRunAPI where
  field hP := field hP
  canonical_i := project PanelAPI.projectsI
  canonical_e hr := project (PanelAPI.projectsE
    (Icc_subset_Icc (by norm_num) (by norm_num) hr))

/-! ## Prolongation

Extend from a core by composing with a periodic wrap (identity on the core).
Mask the range of the wrap so that only values in the prescribed surrounding
set need be smooth. Results preserve time twist and qualitative smallness.
-/

section

open scoped _root_.ContDiff

structure Belt (K O : Set (V 3)) where
  wrap : V 3 → V 3
  per : TPer wrap
  smooth : ContDiff ℝ ∞ wrap
  core : EqOn wrap id K
  mask : V 3 → ℝ
  reg : ContDiff ℝ ∞ mask
  one : ∀ x ∈ K, mask x = 1
  out : ∀ x ∉ O, mask =ᶠ[𝓝 x] 0

variable {K O : Set (V 3)}

lemma Belt.exists_of (hK : IsClosed K) (hb : ∀ x ∈ K, ‖x‖ ≤ 0.4)
    (hO : IsOpen O) (hs : K ⊆ O) : Nonempty (Belt K O) := by
  obtain ⟨w, wp, wc, _, wi⟩ := PDE.exists_contDiff_periodic_local_id_ball 0
    (by norm_num : (0.4 : ℝ) < 1 / 2) zero_lt_one (by norm_num)
  obtain ⟨a, ac, _, ai, ao⟩ := PDE.exists_contDiff_cutoff_of_isClosed hK hO.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hs)
  refine ⟨⟨w, wp, wc, wi.mono ?_, a, ac, ?_, ?_⟩⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hb x hx
  · exact fun _ hx => subset_of_mem_nhdsSet ai hx
  · exact fun x hx => ao.filter_mono (nhds_le_nhdsSet (show x ∈ Oᶜ from hx))

def Influx (O : Set (V 3)) (P : ℝ) (z : ℂ) (k : ℕ) (h : Cx (V 4 → E)) : Prop :=
  ∀ w x, sp x ∈ O →
    h w (x + tx P 0) = h (w*z) x ∧ ContDiffAt ℝ k (h w) x

def Extension (K : Set (V 3)) (h : Cx (V 4 → E)) (g : Cx (Ground E)) : Prop :=
  ∀ w x, sp x ∈ K → (g w).uncurry x = h w x

namespace Belt

variable (b : Belt K O)

def dress : (V 4 → E) →ₗ[ℝ] Ground E where
  toFun g t x := b.mask (b.wrap x) • g (tx t (b.wrap x))
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => funext fun _ => smul_comm ..

def extend := Cx.map (b.dress (E := E))

lemma extension (h : Cx (V 4 → E)) : Extension K h (b.extend h) := by
  intro w x hx
  change b.mask _ • h w _ = _
  rw [b.core hx, id_eq, b.one _ hx, one_smul, tx_sp]

lemma periodic (g : V 4 → E) : (b.dress g).Per univ := by
  intro t _ x n
  change b.mask _ • g _ = b.mask _ • g _
  rw [b.per]

lemma twist {h : Cx (V 4 → E)} (hf : Influx O P z k h) :
    TwRun P z (b.extend h) := by
  intro w t
  funext x
  change b.mask _ • h w _ = b.mask _ • h (w*z) _
  by_cases hx : b.wrap x ∈ O
  · rw [← (hf w (tx t (b.wrap x)) (by rwa [sp_tx])).1, ← tx_add, add_zero]
  · rw [(b.out _ hx).eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul]

lemma tends {ι : Type*} {l : Filter ι} {G : ι → V 4 → E} {g : V 4 → E}
    (h : ∀ y, sp y ∈ O → TendsCAt k l G g y) (x) :
    TendsCAt k l (fun i => (b.dress (G i)).uncurry) (b.dress g).uncurry x := by
  have hw : ContDiffAt ℝ k (fun x : V 4 => b.wrap (sp x)) x :=
    ((b.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp (spCLM 3).contDiff).contDiffAt
  by_cases hx : b.wrap (sp x) ∈ O
  · have hw' : ContDiffAt ℝ k (fun x => tx (x 0) (b.wrap (sp x))) x :=
      (txCLE 3).contDiff.comp_contDiffAt x ((contDiff_apply ℝ ℝ 0).contDiffAt.prodMk hw)
    exact ((b.reg.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffAt x hw).tendsCAt.smul
      (hw'.tendsCAt.andThen (h _ (by rwa [sp_tx])))
  · have ev : ∀ᶠ y in 𝓝 x, ∀ u : V 4 → E, 0 = (b.dress u).uncurry y := by
      filter_upwards [hw.continuousAt.eventually (b.out _ hx)] with y hy u
      exact (smul_eq_zero_of_left hy _).symm
    exact tendsCAt_fixed.congr
      ((tendsto_snd.eventually ev).mono fun _ e => e _) (ev.mono fun _ e => e _)

lemma cd {h : Cx (V 4 → E)} (hf : Influx O P z k h) (w) :
    ContDiff ℝ k (b.extend h w).uncurry :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (b.tends (l := (⊤ : Filter Unit)) (fun y hy => (hf w y hy).2.tendsCAt) x).contDiffAt

lemma twField {h : Cx (V 4 → E)} (hP : 0 < P) (hz : ‖z‖ = 1) (hf : Influx O P z k h) :
    TwField P z k (b.extend h) :=
  field hP hz (b.twist hf) (fun w => b.periodic (h w)) (b.cd hf)

lemma tends_zero {ι : Type*} {l : Filter ι} {G : ι → V 4 → E}
    (h : ∀ y, sp y ∈ O → TendsCAt k l G 0 y) (x) :
    TendsCAt k l (fun i => (b.dress (G i)).uncurry) 0 x := by
  have H := b.tends h x
  rw [map_zero] at H
  exact H

lemma small {ι : Type*} {l : Filter ι} {G : ι → Cx (V 4 → E)}
    (hP : 0 < P) (hz : ‖z‖ = 1) (hf : ∀ i, Influx O P z k (G i))
    (h : ∀ w x, sp x ∈ O → TendsCAt k l (fun i => G i w) 0 x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (Iso k univ).cx (b.extend (G i)) ε :=
  eventually_bound hP hz (fun i => b.twist (hf i)) (fun i w => b.periodic (G i w))
    (fun i => b.cd (hf i)) (fun w => b.tends_zero (h w)) he

end Belt
end

open scoped _root_.ContDiff

/-! ## Smooth approximation with twist -/

structure Hue (P : ℝ) (z : ℂ) (k : ℕ∞ω) (f : Cx (Ground E)) : Prop where
  shift : TwRun P z f
  per (w) : (f w).Per univ
  cd (w) : ContDiff ℝ k (f w).uncurry

lemma mod_formula (r : ℝ → ℂ) (f : Cx (Ground E)) (w : ℂ) :
    (Ground.uncurry (Cx.modulate r f w)) = fun x =>
      (w * r (x 0)).re • f.re.uncurry x - (w * r (x 0)).im • f.im.uncurry x := by
  funext x; rw [Ground.uncurry, Cx.modulate_apply, f.formula]; rfl

lemma mod_cd {r : ℝ → ℂ} {n : ℕ∞ω} (hr : ContDiff ℝ n r)
    (hc : ∀ w, ContDiff ℝ n (f w).uncurry) (w) :
    ContDiff ℝ n (Ground.uncurry (Cx.modulate r f w)) := by
  rw [mod_formula]
  have hs : ContDiff ℝ n (fun x : V 4 => w * r (x 0)) :=
    contDiff_const.mul (hr.comp (contDiff_apply ℝ ℝ _))
  exact ((Complex.reCLM.contDiff.comp hs).smul (hc _)).sub
    ((Complex.imCLM.contDiff.comp hs).smul (hc _))

lemma mod_tends {r : ℝ → ℂ} {n : ℕ∞ω} (hr : ContDiff ℝ n r)
    {g : ℕ → Cx (Ground E)} {x}
    (hc : ∀ w, TendsCAt n atTop (fun i => (g i w).uncurry) (f w).uncurry x) (w) :
    TendsCAt n atTop (fun i => Ground.uncurry (Cx.modulate r (g i) w))
      (Ground.uncurry (Cx.modulate r f w)) x := by
  simp_rw [mod_formula]
  have hs : ContDiff ℝ n (fun x : V 4 => w * r (x 0)) :=
    contDiff_const.mul (hr.comp (contDiff_apply ℝ ℝ _))
  exact ((Complex.reCLM.contDiff.comp hs).contDiffAt.tendsCAt.smul (hc _)).sub
    ((Complex.imCLM.contDiff.comp hs).contDiffAt.tendsCAt.smul (hc _))

lemma mono_approx [CompleteSpace E] {u : Ground E} (hu : Function.Periodic u P)
    (hp : u.Per univ) (hc : ContDiff ℝ k u.uncurry) :
    ∃ v : ℕ → Ground E, (∀ i, Function.Periodic (v i) P ∧ (v i).Per univ ∧
      ContDiff ℝ ∞ (v i).uncurry) ∧
      ∀ x, TendsCAt k atTop (fun i => (v i).uncurry) u.uncurry x := by
  obtain ⟨g, h, h', pe⟩ := PDE.smoothApprox (n := k) hc
  refine ⟨fun i => Ground.curry (g i), fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t
    funext x
    have hh : Function.Periodic u.uncurry (tx P 0) :=
      fun y => by rw [uncurry, sp_add, sp_tx, Pi.add_apply, tx_zero, hu, add_zero]; rfl
    simpa [Ground.curry, ← tx_add] using pe i _ hh (tx t x)
  · intro t _ x l
    have hh : Function.Periodic u.uncurry (tx 0 (grid l)) :=
      fun y => by rw [uncurry, sp_add, sp_tx, Pi.add_apply, tx_zero, add_zero, hp _ trivial]; rfl
    simpa [Ground.curry, ← tx_add] using pe i _ hh (tx t x)
  · simpa using h i
  · intro x
    simpa using h' x trivial

lemma hue_one [CompleteSpace E] (hf : Hue P 1 k f) :
    ∃ g : ℕ → Cx (Ground E), (∀ i, Hue P 1 ∞ (g i)) ∧
      ∀ w x, TendsCAt k atTop (fun i => (g i w).uncurry) (f w).uncurry x := by
  have sh := Cx.twist_one_iff.mp hf.shift
  obtain ⟨a, ha, h⟩ := mono_approx (sh 1) (hf.per _) (hf.cd _)
  obtain ⟨b, hb, h'⟩ := mono_approx (sh (-Complex.I)) (hf.per _) (hf.cd _)
  refine ⟨fun i => Cx.pair (a i) (b i), fun i => ⟨?_,?_,?_⟩, fun w x => ?_⟩
  · intro w t
    rw [mul_one, Cx.pair_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      (ha i).1, (hb i).1]
    rfl
  · intro w t ht
    exact (((ha i).2.1 t ht).const_smul w.re).sub (((hb i).2.1 t ht).const_smul w.im)
  · intro w
    exact ((contDiff_const (c := w.re)).smul (ha i).2.2).sub
      ((contDiff_const (c := w.im)).smul (hb i).2.2)
  · rw [f.formula]
    exact ((tendsCAt_fixed (c := w.re)).smul (h x)).sub
      ((tendsCAt_fixed (c := w.im)).smul (h' x))

lemma smooth [CompleteSpace E] (hP : 0 < P) (hz : ‖z‖ = 1)
    (hf : Hue P z k f) :
    ∃ g : ℕ → Cx (Ground E), (∀ i l, TwField P z l (g i)) ∧
      ∀ w x, TendsCAt k atTop (fun i => (g i w).uncurry) (f w).uncurry x := by
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hc : ContDiff ℝ ∞ (Cx.phase P z) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const P)).mul contDiff_const).cexp
  have hr := hc.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hh := Cx.Twist.inv_phase hf.shift hP.ne' hz
  rw [mul_inv_cancel₀ ne] at hh
  obtain ⟨g, hg, ht⟩ := hue_one ⟨hh, fun _ t => hf.per _ t,
    mod_cd (hr.inv (Cx.phase_ne _ _)) hf.cd⟩
  refine ⟨fun i => Cx.modulate (Cx.phase P z) (g i), fun i l =>
    field hP hz ?_ (fun _ t => (hg i).per _ t)
      (fun w => (mod_cd hc (hg i).cd w).of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  · have h := Cx.Twist.phase (hg i).shift hP.ne' hz
    rwa [one_mul] at h
  · intro w x
    simpa only [Cx.phase_cancel] using mod_tends hr (fun w => ht w x) w

/-! ## Smoothing acceleration -/

open Branching.EAlg SmoothBranching.EAlg _root_.Matrix SmoothBranching.World
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- A periodic open condition holds on a chamber with some uniform margin. -/
lemma margin {K : Set (V 3)} {W : V 4 → Prop}
    (hK : IsCompact K) (hW : IsOpen {x | W x})
    (h : ∀ x, sp x ∈ K → W x) (hP : 0 < P) (hp : Function.Periodic W (tx P 0)) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ x, sp x ∈ O → W x := by
  have hp' : Function.Periodic (fun t => fun x => W (tx t x)) P := by
    intro t
    funext x
    simpa only [← tx_add, add_zero] using hp (tx t x)
  obtain ⟨_, O, _, ho, ho₁, ho₂, ho₃⟩ := generalized_tube_lemma
    (isCompact_Icc (a := 0) (b := P)) hK (hW.preimage (txCLE 3).continuous)
    (fun ⟨t, x⟩ hx => h (tx t x) (by rw [sp_tx]; exact hx.2))
  refine ⟨O, ho, ho₂, fun y hy => ?_⟩
  obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico hP (y 0) 0).exists
  rw [zero_add] at hm
  have he := congrFun (hp'.zsmul m (y 0 - m • P)) (sp y)
  simp only [sub_add_cancel, tx_sp] at he
  rw [he]
  exact ho₃ (show (y 0 - m • P, sp y) ∈ _ from ⟨ho₁ ⟨hm.1, hm.2.le⟩, hy⟩)

local notation "G" => Ten ℝ
local notation "N" => Mat 10 10
local notation "U" => Ground G

variable {O : Set (V 3)} {s : Cx U}

def spin (A : V 4 → N) (φ : V 4 → V 4) : U →ₗ[ℝ] (V 4 → G) where
  toFun h x := A x *ᵥ h.uncurry (φ x)
  map_add' _ _ := funext fun _ => mulVec_add ..
  map_smul' r h := funext fun x => mulVec_smul _ r (h.uncurry (φ x))

lemma influx_spin {A : V 4 → N} (hp : Function.Periodic A (tx P 0))
    (ha : ∀ x, sp x ∈ O → ContDiffAt ℝ k A x)
    (hs : TwRun P z s) (hc : ∀ w, ContDiff ℝ k (s w).uncurry) :
    Influx O P z k (Cx.map (spin A id) s) := by
  intro w x hx
  refine ⟨?_, (ha x hx).matrix_mulVec (hc w).contDiffAt⟩
  exact congrArg₂ Matrix.mulVec (hp x) (hs.uncurry w x)

lemma spin_tends {A : V 4 → N} {φ : V 4 → V 4} {x : V 4}
    (ha : ContDiffAt ℝ k A x) (hp : ContDiffAt ℝ k φ x)
    {g : ℕ → U} (hg : TendsCAt k atTop (fun i => (g i).uncurry) 0 (φ x)) :
    TendsCAt k atTop (fun i => spin A φ (g i)) 0 x := by
  have hc : ContDiff ℝ k (fun p : N × G => p.1 *ᵥ p.2) :=
    contDiff_fst.matrix_mulVec contDiff_snd
  simpa using! (ha.tendsCAt.prodMk (hp.tendsCAt.andThen hg)).andThen hc.contDiffAt.tendsCAt

def sheet (x : V 4) : N := weigh (jacmat switchF x)

lemma sheet_cd {x : V 4} (hx : OnBelt (radF (sp x))) : ContDiffAt ℝ k sheet x := by
  have h : ContDiffAt ℝ ∞ sheet x :=
    weigh_cd (contDiff_switchF.contDiffAt.jacmat (by simp)) (Cyl.over_eiP hx).det
  exact h.of_le (WithTop.coe_le_coe.mpr le_top)

lemma influx_switchF (hz : z ≠ 0) (hs : TwRun P z s)
    (hc : ∀ w, ContDiff ℝ k (s w).uncurry) :
    Influx (radF ⁻¹' Ioo 0.111 0.141) P z⁻¹ k (Cx.map (spin sheet switchF) s) := by
  intro w x hx
  have ce := contDiff_switchF.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  refine ⟨?_, (sheet_cd hx).matrix_mulVec ((hc w).comp ce).contDiffAt⟩
  change sheet _ *ᵥ (s w).uncurry (switchF _) = sheet _ *ᵥ (s _).uncurry _
  have he : sheet (x + tx P 0) = sheet x := by
    unfold sheet jacmat pd
    rw [fderiv_switchF_eq (show sp (x + tx P 0) = sp x by rw [sp_add, sp_tx, add_zero])]
  rw [he, switchF_add (by simp), ← (hs.neg_time hz).uncurry w (switchF x)]
  rw [sub_eq_add_neg, ← tx_neg, neg_zero]

lemma sew {g : ℕ → Cx (V 4 → G)} {ε : ℝ}
    (hP : 0 < P) (hz : ‖z‖ = 1) (b : Belt ki O)
    (hg : ∀ i, Influx O P z k (g i))
    (ht : ∀ w x, sp x ∈ O → TendsCAt k atTop (fun i => g i w) 0 x)
    (he : 0 < ε) :
    ∃ (i : ℕ) (h h' : Cx U), Extension ki (g i) h ∧
      TwField P z k h ∧ TwField P z⁻¹ k h' ∧
      (∀ w, Seamless (h w) (h' w)) ∧
      (Iso k univ).cx h ε ∧ (Iso k univ).cx h' ε := by
  have ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hi : ‖z⁻¹‖ = 1 := by simp [hz]
  have hg' (i) := influx_switchF ne (b.twist (hg i)) (b.cd (hg i))
  have ms := contDiff_switchF.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨d⟩ : Nonempty (Belt (radF ⁻¹' Icc 0.123 0.133) (radF ⁻¹' Ioo 0.111 0.141)) :=
    Belt.exists_of (isClosed_Icc.preimage continuous_radF)
      (fun x hx => (norm_le_rad x).trans
        (((le_radF_iff (by norm_num) (by norm_num)).mp hx.1).trans (by norm_num [rflip])))
      (isOpen_Ioo.preimage continuous_radF)
      (preimage_mono (Icc_subset_Ioo (by norm_num) (by norm_num)))
  have small := d.small hP hi hg'
    (fun w x hx => spin_tends (sheet_cd hx) ms.contDiffAt (b.tends_zero (ht w) _)) he
  obtain ⟨i, h, h'⟩ := ((b.small hP hz hg ht he).and small).exists
  exact ⟨i, _, _, b.extension _, b.twField hP hz (hg i), d.twField hP hi (hg' i),
    fun w _ hx => d.extension _ w _ hx, h, h'⟩

public theorem accelAPI : SmoothAccelAPI where
  approximate {u f P z k m ε} hP hz hf hu hc hg hm he := by
    have pu : Function.Periodic u.uncurry (tx P 0) := Mantle.uncurry_shift hu
    have cu : ContDiff ℝ m u.uncurry :=
      let ⟨_, h⟩ := hc
      contDiff_iff_contDiffAt.mpr fun _ =>
        (Iso_class (Iso_of_le h (show m + 1 ≤ k from hm)) isOpen_univ).at trivial
    obtain ⟨O, ho, hk, hi⟩ := margin isCompact_ki (Reduced.isOpen_good.preimage cu.continuous)
      (fun _ hx => hg _ _ hx) hP (fun _ => congrArg Reduced.Good (pu _))
    obtain ⟨b⟩ := Belt.exists_of isCompact_ki.isClosed
      (fun x hx => (norm_le_rad x).trans (le_trans (show rad x ≤ 0.133 from hx) (by norm_num)))
      ho hk
    let A := fun x => Reduced.normE (u.uncurry x)
    let D := fun x => (A x)⁻¹
    have pa : Function.Periodic A (tx P 0) := fun _ => congrArg Reduced.normE (pu _)
    have pd : Function.Periodic D (tx P 0) := fun _ => congrArg Inv.inv (pa _)
    have ca (x) (hx : sp x ∈ O) : ContDiffAt ℝ m A x :=
      Reduced.normE_cd cu.contDiffAt (hi x hx)
    have det (x) (hx : sp x ∈ O) : (A x).det ≠ 0 := (hi x hx).normE_det
    have hd := influx_spin pd (fun x hx => (ca x hx).matrix_inv (det x hx)) hf.shift (hf.cd hm)
    -- Extend the acceleration, then mollify.
    let a := b.extend (Cx.map (spin D id) f)
    have ha : Hue P z m a := ⟨b.twist hd, fun _ => b.periodic _, b.cd hd⟩
    obtain ⟨v, hv, ht⟩ := smooth hP hz ha
    -- The local stress increments.
    let g := fun i => Cx.map (spin A id) (v i - a)
    have hg' (i) : Influx O P z m (g i) :=
      influx_spin pa ca ((hv i k).shift.sub ha.shift)
        (fun w => ((hv i k).cd hm w).sub (ha.cd w))
    have small (w x) : TendsCAt m atTop (fun i => ((v i - a) w).uncurry) 0 x := by
      simpa using! (ht w x).sub ((ha.cd w).contDiffAt.tendsCAt)
    obtain ⟨i, h, h', hh, hs⟩ := sew hP hz b hg'
      (fun w x hx => spin_tends (ca x hx) contDiffAt_id (small w x)) he
    refine ⟨v i, h, h', hv i, fun w t x hx => ?_, hs⟩
    have hx' : sp (tx t x) ∈ ki := by rwa [sp_tx]
    have eq : (a w).uncurry (tx t x) = (A (tx t x))⁻¹ *ᵥ (f w).uncurry (tx t x) :=
      b.extension _ w _ hx'
    have val := hh w _ hx'
    change _ = A _ *ᵥ ((v i w).uncurry _ - (a w).uncurry _) at val
    rw [id_eq, eq, mulVec_sub, mv_inv (det _ (hk hx'))] at val
    rw [add_comm]
    simpa [A] using (sub_eq_iff_eq_add.mp val.symm)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Cure.twRunAPI Stabilization.Branching.Ha.Cure.accelAPI

section
open scoped SmoothBranching.SmoothAt
open SmoothBranching SmoothBranching.Ha

open _root_.Matrix _root_.Set _root_.Filter SmoothBranching.Cyl Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg SmoothBranching.Render Mantle
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "Z" => V 4
local notation "N" => Mat 10 10
local notation "Room" => Icc (0.193 : ℝ) 0.202

variable {r : ℝ} {p k m : ℕ} {z : ℂ} {c : Ch}
  {g dg : Fabric} {u v du dv : U}

/-! ## Making copies -/

lemma fin (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

def wx := {y : V 3 | rad y < 0.14}
def ex := {y : V 3 | 0.112 < radF y}

lemma ki_wx : ki ⊆ wx :=
  fun _ h => lt_of_le_of_lt (show _ ≤ (0.133 : ℝ) from h) (by norm_num)
lemma ke_ex : ke r ⊆ ex :=
  fun _ h => lt_of_lt_of_le (by norm_num) h.1

structure Copy (p : ℕ) (z : ℂ) (k : ℕ) (f : Cx U) : Prop where
  field : TwField (shift p) z k f
  cd (w) : ContDiff ℝ k (f w).uncurry

lemma copies (hr : r ∈ Room) (hp : 0 < p)
    {z' : ℂ} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1) {A B : Cx Fabric}
    {I J : Set (V 3)} (hi : IsOpen I ∧ ki ⊆ I) (hj : IsOpen J ∧ ke r ⊆ J)
    (ha : Influx I (shift p) z k A)
    (hb : Influx J (shift p) z' k B) :
    ∃ f g, Copy p z k f ∧ Copy p z' k g ∧
      Extension ki A f ∧ Extension (ke r) B g := by
  obtain ⟨b⟩ := Belt.exists_of isCompact_ki.isClosed
    (fun _ h => (norm_le_rad _).trans
      ((show _ ≤ (0.133 : ℝ) from h).trans (by norm_num)))
    hi.1 hi.2
  obtain ⟨c⟩ := Belt.exists_of (isCompact_ke r).isClosed
    (fun _ h => (norm_le_rad _).trans (by
      rw [ke_eq (le_trans (by norm_num) hr.1)] at h
      exact le_trans h (by norm_num [rflip])))
    hj.1 hj.2
  have hp' : 0 < shift p := shift_pos (by exact_mod_cast hp)
  exact ⟨_,_, ⟨b.twField hp' hz ha, b.cd ha⟩, ⟨c.twField hp' hz' hb, c.cd hb⟩,
    b.extension _, c.extension _⟩

def Draft (O : Set (V 3)) (p k : ℕ) (A : Fabric) : Prop :=
  Function.Periodic A (tx (shift p) 0) ∧
    ∀ x, sp x ∈ O → ContDiffAt ℝ k A x

lemma Draft.influx {O : Set (V 3)} {A : Fabric} (h : Draft O p k A) :
    Influx O (shift p) 1 k (Cx.single A) := by
  intro w x hx
  simp only [Cx.single_apply, mul_one, Pi.smul_apply]
  exact ⟨congrArg _ (h.1 x), (h.2 x hx).const_smul w.re⟩

lemma time {F : Cx U} (h : TwField (shift p) 1 m F) :
    Function.Periodic (F 1) (shift p) := by
  intro t
  rw [h.shift, mul_one]

lemma pair [TwRunAPI] (hr : r ∈ Room) (hp : 0 < p) (h : m + 20 ≤ k)
    {I J : Set (V 3)} (hi : IsOpen I ∧ ki ⊆ I) (hj : IsOpen J ∧ ke r ⊆ J)
    {A B : Fabric} (ha : Draft I p k A) (hb : Draft J p k B) :
    ∃ u v, ChamberCopies r p m u v ∧
      (∀ x, sp x ∈ ki → u.uncurry x = A x) ∧
      ∀ x, sp x ∈ ke r → v.uncurry x = B x := by
  obtain ⟨_,_, f,g,e,d⟩ := copies hr hp norm_one norm_one hi hj ha.influx hb.influx
  obtain ⟨_, tf, cf, af⟩ := TwRunAPI.canonical_i f.field h
  obtain ⟨_, tg, cg, ag⟩ := TwRunAPI.canonical_e hr g.field h
  refine ⟨_,_, ⟨time tf, time tg, tf.per _, tg.per _, tf.iso _, tg.iso _, cf _, cg _⟩,
    fun x hx => (af 1 _ _ hx).trans ?_, fun x hx => (ag 1 _ _ hx).trans ?_⟩
  · simpa [uncurry, Cx.single_apply] using e 1 x hx
  · simpa [uncurry, Cx.single_apply] using d 1 x hx

open EAlg.Reduced

lemma make [TwRunAPI] (hr : r ∈ Room) (hp : 0 < p) (h : m + 20 ≤ k)
    (hb : Base g) (he : Echo p g) (hc : IsCd k g) :
    ∃ u v, Mantle r g u v ∧ ChamberCopies r p m u v := by
  have lift {c O} (hs : ∀ x, sp x ∈ O → Sliced (back c g x)) :
      Draft O p k (fun x => encode (back c g x)) :=
    ⟨fun _ => congrArg _ (he.back _ _), fun _ hx =>
      encode_cd (contDiffAt_back (fin k) (hc.contDiffAt (place_ne _ _)))
        (hs _ hx)⟩
  have a (x) (hx : sp x ∈ wx) := hb.sliced_i (x := x) (le_of_lt hx)
  have b (x) (hx : sp x ∈ ex) := hb.sliced_eP (x := x) (le_of_lt hx)
  obtain ⟨u,v,c,i,e⟩ := pair hr hp h
    ⟨isOpen_lt continuous_rad continuous_const, ki_wx⟩
    ⟨isOpen_lt continuous_const continuous_radF, ke_ex⟩
    (lift (c := .i) a) (lift (c := .f) b)
  refine ⟨u,v, ⟨fun x hx => ?_, fun x hx => ?_⟩, c⟩
  · rw [i x hx]; exact (decode_encode_sliced (a _ (ki_wx hx))).symm
  · rw [e x hx]; exact (decode_encode_sliced (b _ (ke_ex hx))).symm

/-- Inverse decoder derivative. -/
def invert (c : Ch) (u : U) : Fabric →ₗ[ℝ] Fabric where
  toFun f x := Real.exp (-(2 * size (u.uncurry x))) •
    ((lift (u.uncurry x))⁻¹ *ᵥ ten (back c f x))
  map_add' f g := by
    funext x
    rw [back_add, Pi.add_apply, map_add, mulVec_add, smul_add]
    rfl
  map_smul' a f := by
    funext x
    rw [back_smul, Pi.smul_apply, map_smul, mulVec_smul, smul_comm]
    rfl

lemma invert_spec (c : Ch) (u : U) (f : Fabric) (x) (hg : Reduced.Good (u.uncurry x)) :
    back c f x = fderiv ℝ decode (u.uncurry x) (invert c u f x) := by
  simp only [invert, LinearMap.coe_mk, AddHom.coe_mk]
  rw [fderiv_decode, mulVec_smul, mulVec_mulVec, mul_inv_mat (lift_det hg), one_mulVec,
    map_smul, mat_ten_of_isSymm (back_symm ..), smul_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul]

lemma invert_cd (hu : ContDiff ℝ k u.uncurry) (hc : IsCd k dg) (x : Z)
    (hg : Reduced.Good (u.uncurry x)) :
    ContDiffAt ℝ k (invert c u dg) x := by
  simp only [invert, LinearMap.coe_mk, AddHom.coe_mk]
  have hb : ContDiffAt ℝ k (back c dg) x :=
    contDiffAt_back (fin k) (hc.contDiffAt (place_ne _ _))
  have hx : ContDiffAt ℝ k u.uncurry x := hu.contDiffAt
  smooth_at [size_cd, lift_cd]
  exact lift_det hg

lemma invert_shift (tu : Function.Periodic u (shift p)) (x : Z) {dg' : Fabric}
    (hb : back c dg (x + tx (shift p) 0) = back c dg' x) :
    invert c u dg (x + tx (shift p) 0) = invert c u dg' x := by
  simp only [invert, LinearMap.coe_mk, AddHom.coe_mk, hb, uncurry_shift tu]

lemma good_margin {K : Set (V 3)} (hK : IsCompact K) (hp : 0 < p)
    (tu : Function.Periodic u (shift p)) (hu : ContDiff ℝ k u.uncurry)
    (gu : ∀ z, sp z ∈ K → Reduced.Good (u.uncurry z)) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z, sp z ∈ O → Reduced.Good (u.uncurry z) :=
  margin hK (Reduced.isOpen_good.preimage hu.continuous) gu
    (shift_pos (by exact_mod_cast hp)) (fun _ => congrArg _ (uncurry_shift tu _))

lemma makeD [TwRunAPI] (hr : r ∈ Room) (hp : 0 < p) (h : m + 20 ≤ k)
    (he : Echo p dg) (hc : IsCd k dg)
    (tu : Function.Periodic u (shift p))
    (tv : Function.Periodic v (shift p))
    (hu : ContDiff ℝ k u.uncurry)
    (hv : ContDiff ℝ k v.uncurry)
    (gu : ∀ z, sp z ∈ ki → Reduced.Good (u.uncurry z))
    (gv : ∀ z, sp z ∈ ke r → Reduced.Good (v.uncurry z)) :
    ∃ du dv, DMantle r u v dg du dv ∧ ChamberCopies r p m du dv := by
  have prep {w : U} {O} (c) (t : Function.Periodic w (shift p))
      (hw : ContDiff ℝ k w.uncurry)
      (gw : ∀ z, sp z ∈ O → Reduced.Good (w.uncurry z)) : Draft O p k (invert c w dg) :=
    ⟨fun x => invert_shift t x (he.back c x), fun x hx => invert_cd hw hc _ (gw x hx)⟩
  obtain ⟨_, oi, hi, gi⟩ := good_margin isCompact_ki hp tu hu gu
  obtain ⟨_, oe, he', ge⟩ := good_margin (isCompact_ke r) hp tv hv gv
  obtain ⟨_,_, e,a,b⟩ := pair hr hp h ⟨oi, hi⟩ ⟨oe, he'⟩
    (prep .i tu hu gi) (prep .f tv hv ge)
  exact ⟨_,_, ⟨fun x hx => by rw [a x hx]; exact invert_spec .i _ _ _ (gu x hx),
    fun x hx => by rw [b x hx]; exact invert_spec .f _ _ _ (gv x hx)⟩, e⟩

/-! ## Testing by coverage -/

lemma low (hr : r ∈ Room) : 0.133 < r := lt_of_lt_of_le (by norm_num) hr.1
lemma high (hr : r ∈ Room) : r ≤ 0.203 := hr.2.trans (by norm_num)

open SmoothBranching.World in
lemma cap_iff {W : Type} [Zero W] (hr : r ∈ Room) {f : Z → W} :
    Cap (cutAll r) f ↔
      (∀ x, sp x ∈ ki → f (ofI x) = 0) ∧
      (∀ x, sp x ∈ ke r → f (ofF x) = 0) := by
  rw [Cap, region_full (cutAll_pos _)]
  constructor
  · exact fun h => ⟨fun _ _ => h _ (ofI_ne _), fun _ _ => h _ (ofF_ne _)⟩
  · rintro ⟨i, e⟩ x hx
    rcases pair_cover hx (r := 0.133) (by norm_num) (by norm_num) with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [← ofI_toI h]
      exact i _ h'
    · rw [← ofF_toF h]
      exact e _ ⟨le_trans (by norm_num) h', (radF_lt _).le.trans (le_trans (by norm_num) hr.1)⟩

lemma stress_zero (hr : r ∈ Room) {f a b : Fabric}
    (h : Fit stressFrame r f a b) :
    Cap (cutAll r) f ↔ (∀ x, sp x ∈ ki → a x = 0) ∧ (∀ x, sp x ∈ ke r → b x = 0) := by
  have point (c x y) : y = 0 ↔ stressFrame c x *ᵥ y = 0 :=
    (mv_inj (stressFrame_det c x)).eq_iff.symm.trans (by rw [mulVec_zero])
  rw [cap_iff hr]
  exact and_congr
    (forall₂_congr fun x hx => by rw [h.i x hx]; exact point _ _ _)
    (forall₂_congr fun x hx => by rw [h.e x hx]; exact point _ _ _)

/-! ## Equation correspondence -/

structure Route (r : ℝ) (g : Fabric) (u v : U) : Prop where
  room : r ∈ Room
  mantle : Mantle r g u v
  base : Base g
  cd : IsCd 2 g
  i : ContDiff ℝ 2 u.uncurry
  e : ContDiff ℝ 2 v.uncurry

structure Step (r : ℝ) (u v : U) (dg : Fabric) (du dv : U) : Prop where
  mantle : DMantle r u v dg du dv
  cd : IsCd 2 dg
  i : ContDiff ℝ 2 du.uncurry
  e : ContDiff ℝ 2 dv.uncurry

namespace Route

lemma frame_rad (c x f) :
    stressFrame c x *ᵥ (rad (place c x)^2 • f) = weigh (jacmat (place c) x) *ᵥ f := by
  rw [stressFrame, smul_mulVec, mulVec_smul,
    inv_smul_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr (place_ne _ _)).ne')]

def bare (f : Fabric) : Fabric := fun x => (rad x ^ 2)⁻¹ • f x

lemma bare_cd {f : Fabric} (hf : IsCd 1 f) {x} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (bare f) x :=
  (((contDiffAt_rad hx).pow 2).inv (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')).smul (hf.contDiffAt hx)

lemma bare_rad {f : Fabric} (hf : IsCd 1 f) : (fun y => rad y ^ 2 • bare f y) = f := by
  funext y
  obtain rfl | hy := eq_or_ne y 0
  · simp [hf.at_zero]
  rw [bare, smul_inv_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr hy).ne')]

lemma bare_frame (c x) {f : Fabric} (hf : IsCd 1 f) :
    weigh (jacmat (place c) x) *ᵥ bare f (place c x) = stressFrame c x *ᵥ f (place c x) := by
  rw [← frame_rad]
  rw [show _ = _ from congrFun (bare_rad hf) (place c x)]

variable (w : Route r g u v)
include w

lemma close {x} (hx : sp x ∈ ke r) :
    x ∈ closure (interior {y : Z | sp y ∈ ke r}) :=
  closure_sp_ke (le_trans (by norm_num) w.room.1) hx

lemma det (c x) : (mat (g (place c x))).det ≠ 0 := det_ne_of_good w.base.good (place_ne c x)

variable [CovarianceAPI]

section Patch
variable {y : U} {x : Z} {s : Set Z}
  (hy : ContDiff ℝ 2 y.uncurry)
  (he : ∀ a ∈ s, gland c y a = rawFrame c a *ᵥ g (place c a))
  (hx : x ∈ closure (interior s))
include hy he hx

lemma vacAt : weft c y x = stressFrame c x *ᵥ grav g (place c x) := by
  rw [grav_physical (place_ne c x), frame_rad, weft]
  exact ein_overlap ((contDiff_place c).of_le (by decide)).contDiffAt (jac_place_det c x)
    (w.cd.contDiffAt (place_ne c x)) (gland_cd c hy.contDiffAt) (w.det c x) hx (fun _ => he _) 0

lemma stepAt {dy : U} (hd : IsCd 2 dg) (hd' : ContDiff ℝ 2 dy.uncurry)
    (he' : ∀ a ∈ s, dGland c y dy a = rawFrame c a *ᵥ dg (place c a)) :
    dWeft c y dy x = stressFrame c x *ᵥ gravLin g dg (place c x) := by
  rw [gravLin_physical (place_ne c x) (w.det c x), frame_rad, dWeft]
  exact ein_lin_overlap ((contDiff_place c).of_le (by decide)).contDiffAt (jac_place_det c x)
    (w.cd.contDiffAt (place_ne c x)) (gland_cd c hy.contDiffAt) (w.det c x) hx (fun _ => he _)
    (hd.contDiffAt (place_ne c x)) (dGland_cd c hy.contDiffAt hd'.contDiffAt) (fun _ => he' _) 0

lemma divAt {f : Fabric} {a : U} (hf : IsCd 1 f) (ha : ContDiff ℝ 1 a.uncurry)
    (he' : ∀ t ∈ s, a.uncurry t = stressFrame c t *ᵥ f (place c t)) :
    divert g f (place c x) = 0 ↔ rip c y a x = 0 := by
  have hn := place_ne c x
  have hd := jac_place_det c x
  have heq := divert_physical hn g ((bare_cd hf hn).differentiableAt one_ne_zero)
  rw [bare_rad hf] at heq
  have h := dvg_overlap ((contDiff_place c).of_le (by decide)).contDiffAt hd
    ((w.cd.contDiffAt hn).of_le (by decide)) (gland_cd c (hy.contDiffAt.of_le (by decide)))
    (w.det c x) hx (fun _ => he _) (bare_cd hf hn) ha.contDiffAt
    (fun t ht => (he' t ht).trans (bare_frame _ _ hf).symm)
  rw [heq, rip, h, smul_eq_zero_iff_right (pow_ne_zero _ (rad_pos_iff.mpr hn).ne'),
    smul_eq_zero_iff_right (abs_ne_zero.mpr hd)]
  exact ⟨fun h => by rw [h, mulVec_zero], fun hz =>
    (mv_inv hd _).symm.trans (by rw [hz, mulVec_zero])⟩

end Patch

lemma fitVac : Fit stressFrame r (grav g) (weft .i u) (weft .e v) := by
  rw [show weft .e = weft .f by unfold weft; rfl]
  let hm := mantle_iff.mp w.mantle
  exact ⟨fun _ hx => w.vacAt w.i hm.i (closure_sp_ki hx),
    fun _ hx => w.vacAt (c := .f) w.e hm.e (w.close hx)⟩

lemma vac : Vac (cutAll r) g ↔ VacPair r u v :=
  (stress_zero w.room w.fitVac).trans
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

lemma fitStep (h : Step r u v dg du dv) :
    Fit stressFrame r (gravLin g dg) (dWeft .i u du) (dWeft .e v dv) := by
  rw [show dWeft .e = dWeft .f by unfold dWeft; rfl]
  let hm := mantle_iff.mp w.mantle
  let hd := dMantle_iff.mp h.mantle
  exact ⟨fun _ hx => w.stepAt w.i hm.i (closure_sp_ki hx) h.cd h.i hd.i,
    fun _ hx => w.stepAt (c := .f) w.e hm.e (w.close hx) h.cd h.e hd.e⟩

lemma variation (h : Step r u v dg du dv) :
    Cap (cutAll r) (gravLin g dg) ↔ VacVariation r u v du dv :=
  (stress_zero w.room (w.fitStep h)).trans
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

lemma conserved {f : Fabric} {a b : U}
    (h : Fit stressFrame r f a.uncurry b.uncurry)
    (hf : IsCd 1 f) (ha : ContDiff ℝ 1 a.uncurry) (hb : ContDiff ℝ 1 b.uncurry) :
    Cap (cutAll r) (divert g f) ↔
      (∀ x, sp x ∈ ki → rip .i u a x = 0) ∧
      (∀ x, sp x ∈ ke r → rip .e v b x = 0) := by
  rw [show rip .e = rip .f by unfold rip; rfl]
  have hm := mantle_iff.mp w.mantle
  exact (cap_iff w.room).trans (and_congr
    (forall₂_congr fun _ hx => w.divAt w.i hm.i (closure_sp_ki hx) hf ha h.i)
    (forall₂_congr fun _ hx => w.divAt (c := .f) w.e hm.e (w.close hx) hf hb h.e))

end Route

/-! ## Twists

Here `ζ` denotes the twist in physical dilation (hence also the eastern twist).
-/

variable {ζ : Circle} {f : Cx Fabric}

/-- Two real components of a physical field. -/
def probe : Fin 2 → ℂ := ![1, -Complex.I]

def parts (f : Cx Fabric) (i : Fin 2) : Fabric := f (probe i)

lemma pack (q : Fin 2 → Fabric) : ∃ f, parts f = q := by
  refine ⟨Cx.pair (q 0) (q 1), funext fun i => ?_⟩
  fin_cases i <;> simp [parts, probe, Cx.pair_apply]

lemma parts_scale (f : Cx Fabric) (w : ℂ) (i : Fin 2) :
    cscale w (parts f) i = f (probe i * w) := by
  conv_rhs => rw [Cx.formula]
  rw [cscale_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [cscaleMat, probe, parts, Cx.re, Cx.im, sub_eq_add_neg]

lemma parts_expand (f : Cx Fabric) (w) :
    f w = w.re • parts f 0 - w.im • parts f 1 :=
  Cx.formula _ _

lemma parts_linear {E : Type} [AddCommGroup E] [Module ℝ E]
    {j : ℕ∞ω} {D : Fabric → E} (h : Gravity.Linear j D)
    (hf : ∀ i, IsCd j (parts f i)) (w : ℂ) :
    D (f w) = w.re • D (parts f 0) - w.im • D (parts f 1) := by
  rw [parts_expand, h.sub ((hf _).const_smul _) ((hf _).const_smul _), h.smul, h.smul]

structure Pattern (p : ℕ) (ζ : Circle) (k : ℕ) (f : Cx Fabric) : Prop where
  roll (w x) : f w (dy p x) = f (w * ζ) x
  cd (w) : IsCd k (f w)

lemma pattern (h : LoopTwist p ζ (parts f)) (hf : ∀ i, IsCd k (parts f i)) :
    Pattern p ζ k f where
  roll w x := by
    have he (i) : parts f i (dy p x) = f (probe i * ζ) x := by
      rw [← parts_scale, ← h.eq]
      rfl
    have hl : f (w * ζ) =
        w.re • f (probe 0 * ζ) - w.im • f (probe 1 * ζ) :=
      Cx.formula ((ζ : ℂ) • f) w
    rw [hl, parts_expand]
    simp only [Pi.sub_apply, Pi.smul_apply, he]
  cd w := by
    rw [parts_expand]
    exact ((hf _).const_smul _).sub ((hf _).const_smul _)

lemma Pattern.twist (h : Pattern p ζ k f) :
    LoopTwist p ζ (parts f) := by
  intro i
  rw [parts_scale]
  exact funext (h.roll _)

lemma Pattern.solve [UpgradeAPI] (h : Pattern p ζ k f)
    (hc : Render.Reg (cutAll r) p g)
    (hk : coreLevel ≤ k) (hm : 2 ≤ m) (hl : 10000 + m ≤ k)
    (hg : IsCd k g) (hd : Damping.Damped k g)
    (hdiv : ∀ w, Cap (cutAll r) (divert g (f w))) :
    ∃ t, Pattern p ζ m t ∧ ∀ w, Cap (cutAll r) (gravLin g (t w) - f w) := by
  obtain ⟨q, ht, ha, he⟩ := UpgradeAPI.high_vac hc hk hl hg hd ζ (parts f)
    h.twist (fun _ => h.cd _) (fun _ => hdiv _)
  obtain ⟨t, rfl⟩ := pack q
  refine ⟨t, pattern ht ha, fun w x hx => ?_⟩
  have hx' (i) : gravLin g (parts t i) x = parts f i x :=
    sub_eq_zero.mp (he i x hx)
  rw [parts_linear (gravLin_linear _) (fun i => (ha i).of_le (by exact_mod_cast hm)),
    parts_expand f w]
  simp only [Pi.sub_apply, Pi.smul_apply, hx', sub_self]

/-! ## Passing through the chambers -/

variable {a b : Cx U}

structure Transit (p : ℕ) (ζ : Circle) (k : ℕ) (f : Cx Fabric) (a b : Cx U) : Prop where
  pattern : Pattern p ζ k f
  west : Copy p (ζ : ℂ)⁻¹ k a
  east : Copy p ζ k b

structure Stress (r : ℝ) (p : ℕ) (ζ : Circle) (k : ℕ) (f : Cx Fabric) (a b : Cx U) :
    Prop extends Transit p ζ k f a b where
  fit (w) : Fit stressFrame r (f w) (a w).uncurry (b w).uncurry

structure Direction (r : ℝ) (u v : U) (p : ℕ) (ζ : Circle) (k : ℕ)
    (f : Cx Fabric) (a b : Cx U) : Prop extends Transit p ζ k f a b where
  mantle (w) : DMantle r u v (f w) (a w) (b w)

structure Layer (u v : U) (p k : ℕ) : Prop where
  i : ContDiff ℝ k u.uncurry
  e : ContDiff ℝ k v.uncurry
  time_i : Function.Periodic u (shift p)
  time_e : Function.Periodic v (shift p)

lemma copy (h : TwField (shift p) z k a) (hm : m < k) :
    Copy p z m a :=
  ⟨h.of_le hm.le, h.cd hm⟩

def tone (ζ : Circle) : Ch → ℂ
  | .i => (ζ : ℂ)⁻¹
  | _ => ζ

def restrictStress (c : Ch) : Fabric →ₗ[ℝ] Fabric where
  toFun f x := stressFrame c x *ᵥ f (place c x)
  map_add' _ _ := funext fun _ => mulVec_add ..
  map_smul' a f := funext fun x => mulVec_smul _ a (f (place c x))

lemma tone_norm (c : Ch) : ‖tone ζ c‖ = 1 := by
  cases c <;> simp [tone]

namespace Pattern

variable (h : Pattern p ζ k f)
include h

lemma buzz (c : Ch) (w x) :
    f w (Real.exp (c.sgn * shift p) • x) = f (w * tone ζ c) x := by
  cases c <;> simp only [Ch.sgn, neg_mul, one_mul, ← shift_neg, exp_shift, tone]
  · change f w (dy (-(p : ℤ)) x) = _
    rw [← inv_mul_cancel_right₀ ζ.coe_ne_zero w, ← h.roll, dy_dy_neg,
      inv_mul_cancel_right₀ ζ.coe_ne_zero]
  · exact h.roll _ _
  · exact h.roll _ _

variable {O : Set (V 3)}

lemma influx_stress (c) :
    Influx O (shift p) (tone ζ c) k (Cx.map (restrictStress c) f) := by
  intro w x _
  constructor
  · change stressFrame _ _ *ᵥ f _ (place _ _) = _
    rw [place_shift, h.buzz, stressFrame_shift]
    rfl
  · exact ((stressFrame_cd c).of_le (fin k)).contDiffAt.matrix_mulVec
      (((h.cd w).contDiffAt (place_ne c x)).comp x
        (((contDiff_place c).of_le (fin k)).contDiffAt))

lemma influx_invert (c) (tu : Function.Periodic u (shift p)) (hu : ContDiff ℝ k u.uncurry)
    (gu : ∀ z, sp z ∈ O → Reduced.Good (u.uncurry z)) :
    Influx O (shift p) (tone ζ c) k (Cx.map (invert c u) f) := by
  intro w x hx
  refine ⟨invert_shift tu x ?_, invert_cd hu (h.cd w) x (gu x hx)⟩
  rw [back_shift]
  exact congrArg (fun g => back c g x) (funext (h.buzz c w))

lemma stress (hr : r ∈ Room) (hp : 0 < p) :
    ∃ a b, Stress r p ζ k f a b := by
  obtain ⟨_, _, a, b, i, e⟩ := copies hr hp (tone_norm _) (tone_norm _)
    ⟨isOpen_univ, subset_univ _⟩ ⟨isOpen_univ, subset_univ _⟩
    (h.influx_stress .i) (h.influx_stress .f)
  exact ⟨_, _, ⟨h, a, b⟩, fun w => ⟨i w, e w⟩⟩

lemma direction (hr : r ∈ Room) (hp : 0 < p) (hl : Layer u v p k)
    (gu : ∀ z, sp z ∈ ki → Reduced.Good (u.uncurry z))
    (gv : ∀ z, sp z ∈ ke r → Reduced.Good (v.uncurry z)) :
    ∃ a b, Direction r u v p ζ k f a b := by
  obtain ⟨_, oi, hi, gi⟩ := good_margin isCompact_ki hp hl.time_i hl.i gu
  obtain ⟨_, oe, he, ge⟩ := good_margin (isCompact_ke r) hp hl.time_e hl.e gv
  obtain ⟨_, _, a, b, i, e⟩ := copies hr hp (tone_norm _) (tone_norm _)
    ⟨oi, hi⟩ ⟨oe, he⟩ (h.influx_invert .i hl.time_i hl.i gi) (h.influx_invert .f hl.time_e hl.e ge)
  exact ⟨_, _, ⟨h, a, b⟩, fun w =>
    ⟨fun x hx => by rw [i w x hx]; exact invert_spec .i _ _ _ (gu x hx),
      fun x hx => by rw [e w x hx]; exact invert_spec .f _ _ _ (gv x hx)⟩⟩

end Pattern

def reshape : U →ₗ[ℝ] Fabric where
  toFun := Ground.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Globalize a pair of stress fields. -/
def spread (a b : Cx U) : Cx Fabric :=
  Cx.ofLinear ((glue stressFrame).comp
    ((reshape.comp a.toLinear).prod (reshape.comp b.toLinear)))

namespace Copy

lemma reverse (ha : Copy p (ζ : ℂ)⁻¹ k a) : TwRun (-shift p) ζ a := by
  simpa only [inv_inv] using ha.field.shift.neg_time (inv_ne_zero ζ.coe_ne_zero)

variable (ha : Copy p (ζ : ℂ)⁻¹ k a) (hb : Copy p ζ k b)
include ha hb

lemma spread_pattern : Pattern p ζ k (spread a b) where
  roll w := glue_shift _ stressFrame_shift (ha.reverse.uncurry w) (hb.field.shift.uncurry w)
  cd w := ⟨glue_origin .., fun hx =>
    (tendsCAt_glue (l := pure ()) (fin k) hx stressFrame_cd stressFrame_det
      (fun _ => (ha.cd w).contDiffAt.tendsCAt)
      (fun _ => (hb.cd w).contDiffAt.tendsCAt)).contDiffAt⟩

lemma direction (hr : r ∈ Room) (hl : Layer u v p k)
    (hc : ∀ w, DCuff u v (a w) (b w)) :
    ∃ f, Direction r u v p ζ k f a b :=
  ⟨Cx.ofLinear ((dPlant u v).comp (a.toLinear.prod b.toLinear)),
    ⟨⟨fun w => dPlant_shift _ hl.time_i.neg hl.time_e (ha.reverse w) (hb.field.shift w),
      fun w => isCd_dPlant (fin k) hl.i hl.e (ha.cd w) (hb.cd w)⟩, ha, hb⟩,
    fun w => (hc w).dmantle (high hr)⟩

end Copy

lemma spread_fit (hr : r ∈ Room) (w : ℂ) (hs : Seamless (a w) (b w)) :
    Fit stressFrame r (spread a b w) (a w).uncurry (b w).uncurry :=
  (seamless_tight.mp hs).fit_glue stressFrame_det (high hr)

lemma fit_cmp (hr : r ∈ Room) {f g a b c d : Fabric}
    (hf : Fit stressFrame r f a b) (hg : Fit stressFrame r g c d) :
    Cap (cutAll r) (f - g) ↔
      (∀ x, sp x ∈ ki → a x = c x) ∧ (∀ x, sp x ∈ ke r → b x = d x) := by
  have he : Fit stressFrame r (f - g) (a - c) (b - d) :=
    ⟨fun x hx => by simp only [Pi.sub_apply, mulVec_sub, hf.i x hx, hg.i x hx],
      fun x hx => by simp only [Pi.sub_apply, mulVec_sub, hf.e x hx, hg.e x hx]⟩
  simp only [stress_zero hr he, Pi.sub_apply, sub_eq_zero]

lemma exp1 (h : 1 ≤ k) : (1 : ℕ∞ω) ≤ k := by exact_mod_cast h
lemma exp2 (h : 2 ≤ k) : (2 : ℕ∞ω) ≤ k := by exact_mod_cast h

lemma Direction.step (ht : Direction r u v p ζ k f a b) (hk : 2 ≤ k) (w) :
    Step r u v (f w) (a w) (b w) :=
  ⟨ht.mantle w, (ht.pattern.cd w).of_le (exp2 hk),
    (ht.west.cd w).of_le (exp2 hk), (ht.east.cd w).of_le (exp2 hk)⟩

namespace Route

variable [CovarianceAPI] (w : Route r g u v)
include w

lemma charge (hf : Stress r p ζ k f a b) (hk : 1 ≤ k) (hm : m ≤ k) :
    (∀ t, Cap (cutAll r) (divert g (f t))) ↔ Charge r u v (shift p) (ζ : ℂ)⁻¹ m a b := by
  have eqn (t) := w.conserved (hf.fit t) ((hf.pattern.cd t).of_le (exp1 hk))
    ((hf.west.cd t).of_le (exp1 hk)) ((hf.east.cd t).of_le (exp1 hk))
  constructor
  · intro h
    exact ⟨hf.west.field.of_le hm, by rw [inv_inv]; exact hf.east.field.of_le hm,
      fun t => seamless_tight.mpr ((hf.fit t).tight stressFrame_det (low w.room).le),
      fun t => ((eqn t).mp (h t)).1, fun t => ((eqn t).mp (h t)).2⟩
  · exact fun h t => (eqn t).mpr ⟨h.i t, h.e t⟩

/-! ## Physical regularity implies chamber solves -/

lemma solve [UpgradeAPI] (hk : coreLevel < k) (hm : 2 ≤ m) (hkm : m + 10001 ≤ k)
    (hreg : Render.Reg (cutAll r) p g)
    (hc : IsCd k g) (hd : Damping.Damped k g)
    (hl : Layer u v p m)
    (ha : Charge r u v (shift p) (ζ : ℂ)⁻¹ k a b) :
    ∃ da db, Discharge r u v (shift p) (ζ : ℂ)⁻¹ m da db a b := by
  -- Give up one order, extend stress in both charts.
  have hle : k - 1 < k := by omega
  have west := copy ha.west hle
  have east := copy ha.east hle
  rw [inv_inv] at east
  have hf : Stress r p ζ (k-1) (spread a b) a b :=
    ⟨⟨west.spread_pattern east, west, east⟩, fun t => spread_fit w.room t (ha.seamless t)⟩
  have hdiv := (w.charge hf (by omega) le_rfl).mpr
    { ha with west := ha.west.of_le hle.le, east := ha.east.of_le hle.le }
  -- Solve and take back.
  obtain ⟨t, pat, he⟩ := hf.pattern.solve hreg (by omega) hm (by omega)
    (hc.of_le (Nat.cast_le.mpr hle.le)) (hd.of_le hle.le) hdiv
  obtain ⟨da, db, ht⟩ := pat.direction w.room hreg.hp hl
    (fun _ => w.mantle.good_i w.base) (fun _ => w.mantle.good_e w.base)
  have both (i) := (fit_cmp w.room (w.fitStep (ht.step hm i)) (hf.fit i)).mp (he i)
  exact ⟨da, db, ht.west.field, by rw [inv_inv]; exact ht.east.field,
    fun i => (ht.mantle i).dcuff (low w.room).le, fun i => (both i).1, fun i => (both i).2⟩

end Route

/-! ## Smallness transfer

For extending tiny defects to global stresses: local smallness of
twisted fields implies smallness in the physical norm, by checking
a compact fundamental band.
-/

lemma eventually_small_parts (hp : 0 < p)
    {ι : Type} {l : Filter ι} {F : ι → Cx Fabric}
    (h : ∀ i, Pattern p ζ k (F i))
    (ht : ∀ w, TendsCOn k l (fun i => F i w) 0 X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ j, cdGauge k (parts (F i) j) ε := by
  have hu : ∀ᶠ i in l, ∀ j, ∀ y ∈ Cyl.band 0 (0 + shift p),
      cnorm k (parts (F i) j) y ≤ ε / 2 := by
    refine eventually_all.mpr fun j => (isCompact_band _ _).eventually_all ?_
    intro x hx
    have ht := tendsto_cnorm hx.1 tendsto_snd ((ht (probe j) x hx.1).reindex tendsto_fst)
    exact ht.eventually_le_const (by rw [cnorm_zero_fun]; exact half_pos he)
  filter_upwards [hu] with i hi j
  have tw : Twists p ζ (parts (F i)) := (h i).twist
  have hc (j) : IsCd k (parts (F i) j) := (h i).cd _
  refine cdBall_of_band (a := 0) (Int.natCast_pos.mpr hp) (hc j).at_zero he.le
    (fun m y hy => ⟨((hc j).recenter _).contDiffAt hy.1, ?_⟩)
  rw [tw.int_mul m j]
  apply (cnorm_cscale_circle hc hy.1 _ j).trans
  rw [Fin.sum_univ_two]
  exact (add_le_add (hi 0 y hy) (hi 1 y hy)).trans (add_halves _).le

structure Tiny (p : ℕ) (z : ℂ) (k : ℕ) (a : Cx U) (r : ℝ) : Prop where
  field : TwField (shift p) z k a
  bound : (Iso k univ).cx a r

lemma tiny_tends {A : ℕ → Cx U}
    (h : ∀ i, Tiny p z m (A i) (1 / (i + 1))) (hk : k < m) (w) :
    TendsCOn k atTop (fun i => (A i w).uncurry) 0 univ := by
  intro x _
  have hi (i y) : jnorm k (A i w).uncurry y ≤ 1 / (i + 1) * ‖w‖ :=
    Iso_jnorm (Iso_of_le (Gauge.cx_apply (h i).bound w) hk) isOpen_univ trivial
  have hlim : Tendsto (fun i : ℕ => 1 / (i + 1) * ‖w‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖w‖
  exact TendsCAt.of_tendsto_jnorm
    (.of_forall fun t => ((h t.1).field.cd hk w).contDiffAt)
    (squeeze_zero (fun _ => jnorm_nonneg ..) (fun _ => hi _ _) (hlim.comp tendsto_fst))

lemma tiny_spread (hp : 0 < p) (ζ : Circle) (hk : k < m) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ a b, Tiny p (ζ : ℂ)⁻¹ m a δ → Tiny p ζ m b δ →
      ∀ j, cdGauge k (parts (spread a b) j) ε := by
  by_contra! h
  choose a b ha hb hn using fun i : ℕ => h (1 / (i + 1)) (by positivity)
  have ht (w) : TendsCOn k atTop (fun i => spread (a i) (b i) w) 0 X := by
    rw [← map_zero (glue stressFrame)]
    exact tendsCOn_glue (fin k) stressFrame_cd stressFrame_det
      (tiny_tends ha hk w) (tiny_tends hb hk w)
  obtain ⟨i, hi⟩ := (eventually_small_parts hp
    (fun i => (copy (ha i).field hk).spread_pattern (copy (hb i).field hk)) ht he).exists
  obtain ⟨j, hj⟩ := hn i
  exact hj (hi j)

/-! ## Chamber density implies physical regularity -/

namespace Route

variable [CovarianceAPI] (w : Route r g u v) {n : ℕ}
include w

/-- The compatible solution of the *perturbed* problem also
implies compatibility of the small increments themselves.
Spreading them gives a global physical defect. -/
lemma defect (hf : Stress r p ζ k f a b)
    {y y' da db : Cx U} {t : Cx Fabric}
    (ht : Direction r u v p ζ n t da db) (hn : 2 ≤ n)
    (hd : Discharge r u v (shift p) (ζ : ℂ)⁻¹ m da db (a + y) (b + y')) (i) :
    Cap (cutAll r) (gravLin g (t i) - f i - spread y y' i) := by
  have hs := ht.step hn i
  have he : Fit stressFrame r (gravLin g (t i) - f i) (y i).uncurry (y' i).uncurry := by
    constructor
    · intro x hx
      rw [Pi.sub_apply, mulVec_sub, ← (w.fitStep hs).i x hx, ← (hf.fit i).i x hx, hd.i i x hx]
      exact (add_sub_cancel_left ..).symm
    · intro x hx
      rw [Pi.sub_apply, mulVec_sub, ← (w.fitStep hs).e x hx, ← (hf.fit i).e x hx, hd.e i x hx]
      exact (add_sub_cancel_left ..).symm
  have hsv := seamless_tight.mpr (he.tight stressFrame_det (low w.room).le)
  exact (fit_cmp w.room he (spread_fit w.room i hsv)).mpr
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma dense (hp : 0 < p)
    (hk : k ≤ baseLevel + 1000000) (hm : baseLevel + 901 ≤ m)
    (hl : Layer u v p (900 + baseLevel))
    (hf : FaintCured r u v (shift p) k m) :
    PhysicalDenseVac (cutAll r) p g := by
  intro ζ R tw cd div ε he
  obtain ⟨f, rfl⟩ := pack R
  have pat := pattern tw cd
  have hz (w x) : divert g (f w) x = 0 := by
    rw [parts_linear (divert_linear g)
      (fun i => (cd i).of_le (exp1 (by omega))), div, div, smul_zero, smul_zero, sub_self]
    rfl
  -- Restrict the conserved stress.
  obtain ⟨a, b, hs⟩ := pat.stress w.room hp
  have hk' := le_trans hk (Nat.add_comm baseLevel 1000000).le
  have ha :=
    (w.charge hs (le_add_of_le_of_nonneg (by decide) (Nat.zero_le _)) hk').mp
      (fun w x _ => hz w x)
  -- Approximate solve in chambers and globalize the answer.
  have h₉ : 900 + baseLevel < m :=
    lt_of_lt_of_le (Nat.add_lt_add_right (by decide) baseLevel)
      ((Nat.add_comm 901 baseLevel).le.trans hm)
  have h₈ : 800 + baseLevel < m := lt_trans (Nat.add_lt_add_right (by decide) _) h₉
  obtain ⟨δ, hδ, hsml⟩ := tiny_spread hp ζ h₈ he
  obtain ⟨da, db, y, y', hd, h₁, h₂, s₁, s₂⟩ := hf _ (by simp) _ _ ha _ hδ
  have hb := hd.east
  rw [inv_inv] at hb h₂
  obtain ⟨t, ht⟩ := (copy hd.west h₉).direction (copy hb h₉) w.room hl hd.cuff
  have hy := (copy h₁ h₈).spread_pattern (copy h₂ h₈)
  exact ⟨parts t, parts (spread y y'), ht.pattern.twist, fun _ => ht.pattern.cd _,
    hy.twist, hsml y y' ⟨h₁, s₁⟩ ⟨h₂, s₂⟩,
    fun _ => w.defect hs ht (le_add_of_le_of_nonneg (by decide) (Nat.zero_le _)) hd _⟩

end Route

lemma asTone (hz : ‖z‖ = 1) : ∃ ζ : Circle, (ζ : ℂ)⁻¹ = z := by
  refine ⟨(⟨z, ?_⟩ : Circle)⁻¹, ?_⟩
  · simpa [Submonoid.unitSphere] using hz
  · erw [Circle.coe_inv, inv_inv]

public theorem provides [TwRunAPI] [CovarianceAPI] [UpgradeAPI] : CureAPI where
  make := make
  makeD := makeD
  vac_iff hr h hb hc hu hv := Route.vac ⟨hr, h, hb, hc, hu, hv⟩
  var_iff hr h hb hc hu hv hd hdg hdu hdv :=
    Route.variation ⟨hr, h, hb, hc, hu, hv⟩ ⟨hd, hdg, hdu, hdv⟩
  cured hr hk hm hkm h hb hreg hc hd tu tv hu hv := by
    intro z hz a b ha
    obtain ⟨ζ, rfl⟩ := asTone hz
    exact Route.solve
      ⟨hr, h, hb, hc.of_le (exp2 (by omega)), hu.of_le (exp2 hm), hv.of_le (exp2 hm)⟩
      hk hm hkm hreg hc hd ⟨hu, hv, tu, tv⟩ ha
  reg {r _ _ _ g u v} hr hp hk hm h hb he hc hd tu tv hu hv hvac hf := by
    have h₉ : 900 + baseLevel ≤ coreLevel := by rw [coreLevel_eq, baseLevel_eq]; decide
    have hle := Nat.cast_le (α := ℕ∞ω) |>.mpr h₉
    have h₂ := exp2 (k := coreLevel) (by omega)
    have w : Route r g u v := ⟨hr, h, hb, hc.of_le h₂, hu.of_le h₂, hv.of_le h₂⟩
    have hden := w.dense hp hk hm ⟨hu.of_le hle, hv.of_le hle, tu, tv⟩ hf
    exact hden.reg (.inr (cutAll_pos _)) hp he hc hd (w.vac.mpr hvac) (.inr (cutAll_pos _))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Cure.provides

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cure
