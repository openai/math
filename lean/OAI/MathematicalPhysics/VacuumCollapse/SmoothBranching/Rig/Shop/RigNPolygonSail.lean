module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shooting scaled short null legs

On a chamber with timelike vertical, shoot by spatial displacement.
Normalize the momentum via a starting null tangent, rather than unit Euclidean norm.
The fan mapping prescribed scaled spatial tangent to scaled displacement desingularizes
regularly at scale zero. We invert it to `sail` by prescribed scaled displacement.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Shop

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Null lifts -/

/-- Vertical vector in chamber coordinates. -/
def up : V 4 := Pi.single 0 1

lemma up0 : up 0 = 1 := rfl

structure Plumb (G : Mat 4 4) : Prop where
  sliced : Sliced G
  vert : G 0 0 < 0

/-- Future null lift. -/
def kite (G : Mat 4 4) (w : V 3) : V 4 := wav G⁻¹ w

@[simp] lemma sp_kite (G w) : sp (kite G w) = w := sp_wav ..

def height (G : Mat 4 4) (w : V 3) := kite G w 0

def puller (G : Mat 4 4) (w : V 3) := mom G (kite G w)

lemma Extensions.ContDiffAt.shopTick {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {h : E → V 4} {x : E} (hh : ContDiffAt ℝ m h x) :
    ContDiffAt ℝ m (fun y => h y 0) x :=
  contDiffAt_pi.mp hh 0

@[elab_without_expected_type]
lemma Extensions.ContDiffAt.shopAt {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {x : E} {g : F → G} {n : ℕ∞ω} {y : F}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g y) (he : f x = y := by rfl) :
    ContDiffAt ℝ n (fun z => g (f z)) x := by
  subst y
  exact hg.comp _ hf

open Shop.Extensions

namespace Plumb
variable {G : Mat 4 4} {w : V 3} (h : Plumb G)
include h

lemma time : (Cone.ofSlice G).time up :=
  ⟨by rw [up, bil_single]; exact h.vert, zero_lt_one⟩

lemma inv : Sliced G⁻¹ := ⟨h.sliced.inv, by rw [h.sliced.inv_inv]; exact h.vert⟩

lemma spec (hw : w ≠ 0) : Wav G⁻¹ (kite G w) := wav_spec h.inv hw

lemma null (hw : w ≠ 0) : bil G (kite G w) (kite G w) = 0 := by
  simpa only [h.sliced.inv_inv] using (h.spec hw).null

lemma causal (hw : w ≠ 0) : (Cone.ofSlice G).causal (kite G w) := by
  refine (h.sliced.good.causal_iff h.time).mpr ⟨(h.null hw).le, ?_⟩
  have he := (h.spec hw).neg
  rw [h.sliced.inv_inv] at he
  rw [up, Cone.ofSlice_g, bil, single_one_dotProduct]
  exact he.le

lemma pos (hw : w ≠ 0) : 0 < height G w :=
  h.sliced.causal_pos (h.causal hw) (h.spec hw).ne

lemma pull_ne (hw : w ≠ 0) : puller G w ≠ 0 := mom_ne h.sliced (h.null hw) (h.pos hw)

lemma pulled (hw : w ≠ 0) : height G w • tang G (puller G w) = kite G w :=
  tang_mom h.sliced (h.null hw) (h.pos hw)

lemma vel_pull (hw : w ≠ 0) : height G w • Bichar.vel G (puller G w) = w := by
  simpa only [sp_smul, sp_tang, sp_kite] using congrArg sp (h.pulled hw)

lemma wav_pos (hw : w ≠ 0) : 0 < wav G w 0 := by
  have q := wav_spec h.sliced hw
  simpa only [up, dotProduct_single_one] using
    h.sliced.good.mono_dot_pos (q.mono h.sliced) q.ne h.time

lemma dual {v : V 4} (hv : bil G v v = 0) (ht : 0 < v 0) : Wav G⁻¹ v := by
  constructor
  · rwa [h.sliced.inv_inv]
  rw [h.sliced.inv_inv]
  have he := h.sliced.good.bil_time_causal h.time (h.sliced.causal_iff.mpr ⟨hv.le, ht.le⟩)
    (fun h0 => ht.ne' (congrFun h0 0))
  rwa [up, Cone.ofSlice_g, bil, single_one_dotProduct] at he

lemma vel_ne (hw : w ≠ 0) : Bichar.vel G w ≠ 0 :=
  (h.dual (tang_null h.sliced hw) zero_lt_one).sp_ne h.inv

lemma vel_lift (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) :
    kite G (r • Bichar.vel G w) = r • tang G w := by
  simpa only [kite, sp_smul, sp_tang] using
    (((h.dual (tang_null h.sliced hw) zero_lt_one).smul hr).eq h.inv).symm

variable {n : ℕ∞ω}

lemma cd_kite (hw : w ≠ 0) : ContDiffAt ℝ n (fun y => kite y.1 y.2) (G, w) :=
  ((contDiffAt_fst (p := (G, w)) |>.matrix_inv h.sliced.det_ne).prodMk contDiffAt_snd).shopAt
    (cd_wav (n := n) h.inv hw)

lemma cd_height (hw : w ≠ 0) : ContDiffAt ℝ n (fun y => height y.1 y.2) (G, w) :=
  (h.cd_kite hw).shopTick

lemma cd_puller (hw : w ≠ 0) : ContDiffAt ℝ n (fun y => puller y.1 y.2) (G, w) :=
  (contDiffAt_fst.matrix_mulVec (h.cd_kite hw)).neg.sp

end Plumb

/-! ## Short ray flow and mean velocity -/

def fly (g : Met) (z : V 4) (d : ℝ) (p : V 3) :=
  ray g (z 0) (sp z, p) (z 0 + d)

def air (g : Met) (z : V 4) (d : ℝ) (p : V 3) :=
  Lives g (z 0) (sp z, p) (z 0 + d)

def flying (g : Met) (z : V 4) (d : ℝ) (p : V 3) :=
  Bichar.vel (g (tx (z 0 + d) (fly g z d p).1)) (fly g z d p).2

def wind (g : Met) (z : V 4) (d : ℝ) (p : V 3) :=
  ∫ t in (0:ℝ)..1, flying g z (t * d) p

@[simp] lemma fly_zero (g z p) : fly g z 0 p = (sp z, p) := by simp [fly]

@[simp] lemma wind_zero (g z p) : wind g z 0 p = Bichar.vel (g z) p := by simp [wind, flying]

lemma blown {g z d p} (ha : air g z d p) :
    d • wind g z d p = (fly g z d p).1 - sp z := by
  have hh (t) (ht : t ∈ uIcc (0:ℝ) 1) : Lives g (z 0) (sp z, p) (z 0 + t * d) := by
    apply Lives.sub ha
    rw [uIcc_of_le zero_le_one] at ht
    rw [← segment_eq_uIcc]
    exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel ..,
      by rw [smul_eq_mul, smul_eq_mul]; ring⟩
  let τ := fun t => z 0 + t * d
  have ht (t) : HasDerivAt τ d t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const d).const_add (z 0)
  have hc : ContinuousOn (fun t => d • flying g z (t * d) p) (uIcc 0 1) := by
    intro t ht'
    apply ContinuousAt.continuousWithinAt
    have hf := cd1_field (hh t ht').finish
    have hq := (ht t).continuousAt.tendsto
    exact tendsto_const_nhds.smul (hf.continuousAt.tendsto.comp
      (hq.prodMk_nhds ((hh t ht').deriv.continuousAt.tendsto.comp hq))).fst_nhds
  have hd (t) (ht' : t ∈ uIcc 0 1) :
      HasDerivAt (fun r => (fly g z (r * d) p).1) (d • flying g z (t * d) p) t :=
    (deriv_fst (hh t ht').deriv).scomp_of_eq t (ht t) rfl
  rw [wind, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
    zero_mul, one_mul, fly_zero]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A scene regular for shooting at `z` with station parameter `a`. -/
structure Scene (G : A → Met) (a : A) (z : V 4) : Prop where
  cd : ContDiffAt ℝ 2 (fun y => G y.1 y.2) (a, z)
  near : ∀ᶠ y in 𝓝 (a, z), Plumb (G y.1 y.2)

abbrev Data (A : Type) := A × V 4 × ℝ × V 3

def port (B : Data A) : A × V 4 := (B.1, B.2.1)

lemma cd_port (B : Data A) : ContDiffAt ℝ 1 port B :=
  contDiffAt_fst.prodMk contDiffAt_snd.fst

variable {G : A → Met} {a : A} {z : V 4}

namespace Scene
variable {p : V 3}
variable (h : Scene G a z)
include h

lemma cd1 : ContDiffAt ℝ 1 (fun y => G y.1 y.2) (a, z) := h.cd.of_le (by decide)

lemma eventually : ∀ᶠ y in 𝓝 (a, z), Scene G y.1 y.2 := by
  filter_upwards [h.cd.eventually (by decide), h.near.eventually_nhds] with y hy
  exact .mk hy

lemma plumb : Plumb (G a z) := h.near.self_of_nhds

lemma family : FamilyAt 2 G (a, z) :=
  ⟨h.cd, h.near.mono fun _ hy => hy.sliced⟩

lemma regular : Regular (G a) z :=
  (h.family.plot (l := pure ()) le_rfl).regular.self_of_nhds

lemma lives (hp : p ≠ 0) : Lives (G a) (z 0) (sp z, p) (z 0) :=
  lives_refl ⟨(tx_sp z).symm ▸ h.regular, hp⟩

lemma along (p) :
    Along (G a) (z 0) (sp z, p) (z 0) (fun u => FamilyAt 2 G (a, u)) := by
  intro t ht
  rw [uIcc_self, mem_singleton_iff] at ht
  rw [ht]
  simpa only [event, ray_self, tx_sp] using h.family

variable [CompleteSpace A]

lemma takeoff (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (fun y => fly (G y.1) y.2.1 y.2.2.1 y.2.2.2) (a, z, 0, p) ∧
    ∀ᶠ y in 𝓝 (a, z, 0, p), air (G y.1) y.2.1 y.2.2.1 y.2.2.2 := by
  let f (y : Data A) :=
    (y.1, y.2.1 0, (sp y.2.1, y.2.2.2), y.2.1 0 + y.2.2.1)
  have hf : ContDiffAt ℝ 1 f (a, z, 0, p) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.shopTick.prodMk
      ((contDiffAt_snd.fst.sp.prodMk contDiffAt_snd.snd.snd).prodMk
        (contDiffAt_snd.fst.shopTick.add contDiffAt_snd.snd.fst)))
  have he : f (a, z, 0, p) = (a, z 0, (sp z, p), z 0) := by dsimp [f]; rw [add_zero]
  have he' := hf.continuousAt.tendsto
  rw [he] at he'
  exact ⟨hf.shopAt ((h.lives hp).cd_param le_rfl (by decide) (h.along p)) he,
    he'.eventually ((h.lives hp).eventually_param (h.along p))⟩

lemma cd_flying (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (fun y => flying (G y.1) y.2.1 y.2.2.1 y.2.2.2) (a, z, 0, p) := by
  have hf := (h.takeoff hp).1
  have he : tx (z 0 + 0) (fly (G a) z 0 p).1 = z := by rw [add_zero, fly_zero, tx_sp]
  have ht := (contDiffAt_snd.fst.shopTick.add contDiffAt_snd.snd.fst).tx hf.fst
  have hm := (contDiffAt_fst.prodMk ht).shopAt h.cd1 (Prod.ext rfl he)
  exact (hm.prodMk hf.snd).shopAt (cd_vel h.plumb.sliced hp)
    (Prod.ext (congrArg (G a) he) (by dsimp; rw [fly_zero]))

lemma cd_wind (hp : p ≠ 0) :
    ContDiffAt ℝ 1 (fun y => wind (G y.1) y.2.1 y.2.2.1 y.2.2.2) (a, z, 0, p) := by
  refine contDiffAt_const.integral contDiffAt_const
    (a₀ := fun _ => 0) (b₀ := fun _ => 1) (x := (a, z, (0:ℝ), p))
    (r₀ := fun y => flying (G y.1.1) y.1.2.1 (y.2 * y.1.2.2.1) y.1.2.2.2) ?_ (by decide)
  intro t _
  have hf : ContDiffAt ℝ 1 Prod.fst ((a, z, (0:ℝ), p), t) := contDiffAt_fst
  exact (hf.fst.prodMk (hf.snd.fst.prodMk ((contDiffAt_snd.mul hf.snd.snd.fst).prodMk
    hf.snd.snd.snd))).shopAt (h.cd_flying hp) (by dsimp; rw [mul_zero])

end Scene

/-! ## Inverting a based chart -/

/-- Canonical choice of branch when close to the identity. -/
def nearest {E : Type} [PseudoMetricSpace E] (f : E → E) (y : E) : E :=
  letI : Nonempty E := ⟨y⟩
  Classical.epsilon fun x => f x = y ∧ ∀ z, f z = y → dist x y ≤ dist z y

lemma nearest_eq {E : Type} [PseudoMetricSpace E] {f : E → E} {x y : E}
    (hx : f x = y) (h : ∀ z, f z = y → dist z y ≤ dist x y → z = x) :
    nearest f y = x := by
  let : Nonempty E := ⟨y⟩
  have he : ∃ u, f u = y ∧ ∀ z, f z = y → dist u y ≤ dist z y := by
    refine ⟨x, hx, fun z hz => le_of_not_gt fun hd => ?_⟩
    rw [h z hz hd.le] at hd
    exact hd.false
  obtain ⟨ha, hb⟩ := Classical.epsilon_spec he
  exact h _ ha (hb x hx)

lemma near_based {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [CompleteSpace A] {F : A → E → E} {v : A → E} {b : A}
    (hf : ContDiffAt ℝ 1 (fun y => F y.1 y.2) (b, v b))
    (hv : ContDiffAt ℝ 1 v b)
    (hi : F b =ᶠ[𝓝 (v b)] id) :
    ContDiffAt ℝ 1 (fun x => nearest (F x) (v x)) b ∧
    nearest (F b) (v b) = v b ∧
    (∀ᶠ x in 𝓝 b, F x (nearest (F x) (v x)) = v x) ∧
    (∀ᶠ y in 𝓝 (b, v b), F y.1 y.2 = v y.1 → nearest (F y.1) (v y.1) = y.2) := by
  have hc := hf.sub (contDiffAt_fst.shopAt hv (x := (b, v b)))
  have hd : (fderiv ℝ (fun u => F b u - v b) (v b)).IsInvertible := by
    rw [fderiv_sub_const, hi.fderiv_eq, fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl .., rfl⟩
  obtain ⟨_, g, hg, hb, _, hs, _, hu⟩ :=
    (hc.tendsCAt (l := pure ())).exists_implicit le_rfl
      (sub_eq_zero.mpr hi.self_of_nhds) hd
  obtain ⟨r, hr, hu'⟩ := Metric.eventually_nhds_iff.mp hu
  have he := (hg.contDiffAt.continuousAt.tendsto.dist hv.continuousAt.tendsto).add
    (hv.continuousAt.tendsto.dist (tendsto_const_nhds (x := v b)))
  rw [hb, dist_self, add_zero] at he
  have hn : ∀ᶠ x in 𝓝 b, nearest (F x) (v x) = g x := by
    filter_upwards [Metric.ball_mem_nhds b hr, he.eventually (gt_mem_nhds hr), hs] with x hx hdist hs'
    apply nearest_eq (sub_eq_zero.mp hs')
    intro z hz hz'
    have hz'' := (dist_triangle z (v x) (v b)).trans_lt ((add_le_add_left hz' _).trans_lt hdist)
    have hd' : dist (x, z) (b, v b) < r := max_lt hx hz''
    exact hu' hd' (sub_eq_zero.mpr hz)
  refine ⟨hg.contDiffAt.congr_of_eventuallyEq hn, hn.self_of_nhds.trans hb, ?_, ?_⟩
  · filter_upwards [hn, hs] with x hx hs'
    rw [hx]; exact sub_eq_zero.mp hs'
  · filter_upwards [hu, (continuous_fst.tendsto _).eventually hn] with y hy hy' heq
    exact hy'.trans (hy (sub_eq_zero.mpr heq)).symm

/-! ## Sails -/

def fan (g : Met) (z : V 4) (d : ℝ) (w : V 3) :=
  height (g z) w • wind g z (d * height (g z) w) (puller (g z) w)

lemma fan_zero {g : Met} {w} (h : Plumb (g z)) (hw : w ≠ 0) :
    fan g z 0 w = w := by rw [fan, zero_mul, wind_zero, h.vel_pull hw]

def helm (g : Met) (z : V 4) (d : ℝ) (v : V 3) :=
  nearest (fan g z d) v

lemma helm_zero {g : Met} {w} (h : Plumb (g z)) (hw : w ≠ 0) :
    helm g z 0 w = w := by
  apply nearest_eq (fan_zero h hw)
  intro u _ hu
  rw [dist_self] at hu
  exact dist_le_zero.mp hu

abbrev Stroke := ℝ × V 4 × V 4

namespace Stroke

def r (s : Stroke) := s.1
def i (s : Stroke) := s.2.1
def j (s : Stroke) := s.2.2
def p (s : Stroke) := sp s.i
def q (s : Stroke) := sp s.j

structure Solves (s : Stroke) (g : Met) (x y : V 4) : Prop where
  lives : Lives g (x 0) (sp x, s.p) (y 0)
  exit : ray g (x 0) (sp x, s.p) (y 0) = (sp y, s.q)
  left : s.i = wav (g x) s.p
  right : s.j = wav (g y) s.q

def dest (s : Stroke) (x : V 4) (d : ℝ) (v : V 3) :=
  x + tx (d * s.r) (d • v)

end Stroke

def ice (M : Mat 4 4) (w : V 3) : Stroke :=
  let k := wav M (puller M w)
  (height M w, k, k)

lemma ice_r (M w) : (ice M w).r = height M w := rfl
lemma ice_p (M w) : (ice M w).p = puller M w := sp_wav ..
lemma ice_q (M w) : (ice M w).q = puller M w := sp_wav ..

def stroke (g : Met) (z : V 4) (d : ℝ) (w : V 3) : Stroke :=
  let r := height (g z) w
  let p := puller (g z) w
  let e := fly g z (d * r) p
  (r, wav (g z) p, wav (g (tx (z 0 + d * r) e.1)) e.2)

def sail (g : Met) (z : V 4) (d : ℝ) (v : V 3) :=
  stroke g z d (helm g z d v)

lemma sail_zero {g : Met} {v} (h : Plumb (g z)) (hv : v ≠ 0) :
    sail g z 0 v = ice (g z) v := by
  simp only [sail, helm_zero h hv, stroke, zero_mul, fly_zero, add_zero, tx_sp, ice]

lemma stroke_solves {g : Met} {d w}
    (ha : air g z (d * height (g z) w) (puller (g z) w)) :
    (stroke g z d w).Solves g z ((stroke g z d w).dest z d (fan g z d w)) := by
  let r := height (g z) w
  let p := puller (g z) w
  let e := fly g z (d * r) p
  have hp : (stroke g z d w).p = p := sp_wav ..
  have hq : (stroke g z d w).q = e.2 := sp_wav ..
  have he : (stroke g z d w).dest z d (fan g z d w) = tx (z 0 + d * r) e.1 := by
    rw [← tx_sp ((stroke g z d w).dest _ _ _), Stroke.dest, sp_add, sp_tx, fan,
      smul_smul, blown ha, add_sub_cancel]
    rfl
  rw [he]
  constructor
  · rw [hp]; exact ha
  · rw [hp, hq, sp_tx]; rfl
  · rw [hp]; rfl
  · rw [hq]; rfl

namespace Scene
variable [CompleteSpace A] (h : Scene G a z)
include h

lemma cd_stroke {w} (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (fun y => fan (G y.1) y.2.1 y.2.2.1 y.2.2.2) (a, z, 0, w) ∧
    ContDiffAt ℝ 1 (fun y => stroke (G y.1) y.2.1 y.2.2.1 y.2.2.2) (a, z, 0, w) ∧
    (∀ᶠ y in 𝓝 (a, z, 0, w),
      let g := G y.1
      let x := y.2.1
      let s := stroke g x y.2.2.1 y.2.2.2
      s.Solves g x (s.dest x y.2.2.1 (fan g x y.2.2.1 y.2.2.2))) := by
  have hm := (cd_port (a, z, 0, w)).shopAt h.cd1
  have hg := hm.prodMk contDiffAt_snd.snd.snd
  have hr := hg.shopAt (h.plumb.cd_height hw)
  have hp := hg.shopAt (h.plumb.cd_puller hw)
  have ht := contDiffAt_snd.snd.fst.mul hr
  let p := puller (G a z) w
  let f (y : Data A) : Data A := (y.1, y.2.1, y.2.2.1 * height (G y.1 y.2.1) y.2.2.2,
      puller (G y.1 y.2.1) y.2.2.2)
  have hf : ContDiffAt ℝ 1 f (a, z, 0, w) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (ht.prodMk hp))
  have he : f (a, z, 0, w) = (a, z, 0, p) :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext (zero_mul _) rfl))
  have hp0 : p ≠ 0 := h.plumb.pull_ne hw
  obtain ⟨hc, hl⟩ := h.takeoff hp0
  refine ⟨hr.smul (hf.shopAt (h.cd_wind hp0) he), ?_, ?_⟩
  · have hk := cd_wav (n := 1) h.plumb.sliced hp0
    have ha := hf.shopAt hc he
    have hy := (contDiffAt_snd.fst.shopTick.add ht).tx ha.fst
    have hu := (contDiffAt_fst.prodMk hy).shopAt h.cd1 (by simp [f])
    have hj := (hu.prodMk ha.snd).shopAt hk (by simp [f, p])
    exact hr.prodMk (((hm.prodMk hp).shopAt hk).prodMk hj)
  · have het := hf.continuousAt.tendsto
    rw [he] at het
    filter_upwards [het.eventually hl] with u hu
    exact stroke_solves hu

lemma launch {v} (hv : v ≠ 0) :
    ContDiffAt ℝ 1 (fun y => sail (G y.1) y.2.1 y.2.2.1 y.2.2.2) (a, z, 0, v) ∧
    (∀ᶠ y in 𝓝 (a, z, 0, v),
      let s := sail (G y.1) y.2.1 y.2.2.1 y.2.2.2
      s.Solves (G y.1) y.2.1 (s.dest y.2.1 y.2.2.1 y.2.2.2)) ∧
    ∀ᶠ yw in 𝓝 ((a, z, 0, v), v),
      fan (G yw.1.1) yw.1.2.1 yw.1.2.2.1 yw.2 = yw.1.2.2.2 →
        helm (G yw.1.1) yw.1.2.1 yw.1.2.2.1 yw.1.2.2.2 = yw.2 := by
  obtain ⟨hc, hs, hl⟩ := h.cd_stroke hv
  let F := fun y : Data A => fan (G y.1) y.2.1 y.2.2.1
  have hi : F (a, z, 0, v) =ᶠ[𝓝 v] id :=
    (eventually_ne_nhds hv).mono fun _ hw => fan_zero h.plumb hw
  have cf : ContDiffAt ℝ 1 Prod.fst ((a, z, (0:ℝ), v), v) := contDiffAt_fst
  obtain ⟨ch, he, hn, hr⟩ := near_based (v := fun y => y.2.2.2)
    ((cf.fst.prodMk (cf.snd.fst.prodMk (cf.snd.snd.fst.prodMk contDiffAt_snd))).shopAt hc)
    contDiffAt_snd.snd.snd hi (F := F)
  let f := fun y : Data A => (y.1, y.2.1, y.2.2.1, helm (G y.1) y.2.1 y.2.2.1 y.2.2.2)
  have hf : ContDiffAt ℝ 1 f (a, z, 0, v) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk ch))
  have he' : f (a, z, 0, v) = (a, z, 0, v) :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl he))
  refine ⟨hf.shopAt hs he', ?_, hr⟩
  have hh := hf.continuousAt.tendsto
  rw [he'] at hh
  filter_upwards [hh.eventually hl, hn] with y hy hy'
  dsimp only [f, helm] at hy
  dsimp only [F] at hy'
  rw [hy'] at hy
  exact hy

end Scene

/-! ## Time shifts -/

def post (a : ℝ) (x : V 4) := x + tx a 0

@[simp] lemma post_time (a x) : post a x 0 = x 0 + a := rfl
@[simp] lemma post_sp (a x) : sp (post a x) = sp x := by rw [post, sp_add, sp_tx, add_zero]

lemma post_add (a x y) : post a (x + y) = post a x + y := add_right_comm ..
lemma post_sub (a x y) : post a x - post a y = x - y := add_sub_add_right_eq_sub ..

lemma post_tx (a t v) : post a (tx t v) = tx (t + a) v := tx_shift ..

lemma shift_post {E : Type} (f : V 4 → E) (a x) : shift a f x = f (post a x) := rfl

section
variable (g : Met) (t : ℝ)

lemma fly_shift (x d p) : fly (shift t g) x d p = fly g (post t x) d p := by
  rw [fly, fly, ray_shift, post_time, post_sp, add_right_comm]

lemma air_shift (x d p) : air (shift t g) x d p ↔ air g (post t x) d p := by
  rw [air, air, lives_shift, post_time, post_sp, add_right_comm]

lemma flying_shift (x d p) : flying (shift t g) x d p = flying g (post t x) d p := by
  rw [flying, flying, fly_shift, shift_post, post_tx, post_time, add_right_comm]

lemma wind_shift (x d p) : wind (shift t g) x d p = wind g (post t x) d p := by
  simp only [wind, flying_shift]

lemma fan_shift (x d) : fan (shift t g) x d = fan g (post t x) d := by
  funext w; rw [fan, fan, wind_shift, shift_post]

lemma helm_shift (x d v) : helm (shift t g) x d v = helm g (post t x) d v := by
  rw [helm, helm, fan_shift]

lemma stroke_shift (x d w) : stroke (shift t g) x d w = stroke g (post t x) d w := by
  simp only [stroke, fly_shift, shift_post, post_tx, post_time]
  rw [add_right_comm]

lemma sail_shift (x d v) : sail (shift t g) x d v = sail g (post t x) d v := by
  rw [sail, sail, stroke_shift, helm_shift]

lemma post_dest (s : Stroke) (x d v) :
    post t (s.dest x d v) = s.dest (post t x) d v := post_add ..

lemma solves_shift (s : Stroke) (x y) :
    s.Solves (shift t g) x y → s.Solves g (post t x) (post t y) := by
  rintro ⟨hl, he, hx, hy⟩
  refine ⟨?_, ?_, hx, hy⟩
  · rwa [post_time, post_time, post_sp, ← lives_shift]
  · rwa [post_time, post_time, post_sp, post_sp, ← ray_shift]

end

/-! ## Recognizing a flight -/

section
variable {c : ℝ} (hc : 0 < c)
include hc

lemma fly_smul (g x d p) :
    fly g x d (c • p) = rescale c (fly g x d p) :=
  ray_rescale (g := g) (s := x 0) (t := x 0 + d) (e := (sp x, p)) hc

lemma flying_smul (g x d p) :
    flying g x d (c • p) = flying g x d p := by
  rw [flying, flying, fly_smul hc]
  exact vel_smul _ _ hc

lemma wind_smul (g x d p) : wind g x d (c • p) = wind g x d p := by
  simp only [wind, flying_smul hc]

end

lemma Plumb.recognize {g z} (h : Plumb (g z)) {p} (hp : p ≠ 0) {r} (hr : 0 < r) (d) :
    let w := r • Bichar.vel (g z) p
    fan g z d w = r • wind g z (d * r) p ∧ height (g z) w = r := by
  let w := r • Bichar.vel (g z) p
  have hw : w ≠ 0 := smul_ne_zero hr.ne' (h.vel_ne hp)
  have he : height (g z) w = r := by
    rw [height, h.vel_lift hp hr, Pi.smul_apply, tang_time, smul_eq_mul, mul_one]
  have hv : Bichar.vel (g z) (puller (g z) w) = Bichar.vel (g z) p :=
    smul_right_injective _ hr.ne' (by nth_rw 1 [← he]; exact h.vel_pull hw)
  refine ⟨?_, he⟩
  have aux {u} (hu : u ≠ 0) : wind g z (d * r) (dir u) = wind g z (d * r) u :=
    wind_smul (inv_pos.mpr (rad_pos_iff.mpr hu)) ..
  have hp' := h.pull_ne hw
  rw [fan, he, ← aux hp', (vel_eq_iff h.sliced hp' hp).mp hv, aux hp]

/-! ## Endpoint formulation -/

def throwV (d : ℝ) (x y : V 4) : V 3 := d⁻¹ • sp (y - x)

def serve (g : Met) (d : ℝ) (x y : V 4) := sail g x d (throwV d x y)

/-- Defect of a proposed step: positive if asserted arrival too late. -/
def late (g : Met) (d : ℝ) (x y : V 4) := y 0 - (x 0 + d * (serve g d x y).r)

lemma throw_shift (t d x y) : throwV d (post t x) (post t y) = throwV d x y := by
  rw [throwV, post_sub, throwV]

lemma serve_shift (t g d x y) : serve (shift t g) d x y = serve g d (post t x) (post t y) := by
  rw [serve, sail_shift, serve, throw_shift]

lemma late_shift (t g d x y) : late (shift t g) d x y = late g d (post t x) (post t y) := by
  rw [late, serve_shift, late, post_time, post_time]
  abel

lemma late_dest {d} (hd : d ≠ 0) (g x y) :
    (serve g d x y).dest x d (throwV d x y) = y - late g d x y • up := by
  have hs : sp up = 0 := by rw [up, ← tx_single_zero, sp_tx]
  rw [← tx_sp ((serve g d x y).dest _ _ _), ← tx_sp (y - _), sp_sub, sp_smul, hs,
    smul_zero, sub_zero, Stroke.dest, sp_add, sp_tx, throwV, smul_inv_smul₀ hd, sp_sub,
    add_sub_cancel, Pi.sub_apply, Pi.smul_apply, up0, smul_eq_mul, mul_one,
    late, sub_sub_cancel]
  rfl

lemma contactPath {x y : ℝ → V 4} {s : ℝ → Stroke} {t : ℝ} {a b}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (hs : DifferentiableAt ℝ s t)
    {g} (hl : ∀ᶠ r in 𝓝 t, (s r).Solves g (x r) (y r)) :
    (s t).j ⬝ᵥ b = (s t).i ⬝ᵥ a := by
  have ht := hl.self_of_nhds
  let ph := fun r => (sp (x r), (s r).p)
  have he : HasDerivAt (fun r => event g (x r 0) (ph r) (y r 0)) b t := by
    apply hy.congr_of_eventuallyEq
    filter_upwards [hl] with r hr
    rw [event, hr.exit]
    exact tx_sp _
  have H := Lives.contact_curve (e := ph) (s := fun r => x r 0) (t := fun r => y r 0)
    (x := t) ht.lives (hasDerivAt_pi.mp hx 0)
    (hx.sp.prodMk hs.snd.fst.sp.hasDerivAt) (hasDerivAt_pi.mp hy 0) he
  dsimp only [ph] at H
  rw [ht.exit] at H
  rw [ht.left, ht.right]
  simpa only [cov, tx_sp] using H

structure Green (g : Met) (x : V 4) (d : ℝ) (v : V 3) : Prop where
  cd : ContDiffAt ℝ 1 (fun y => sail g y.1 y.2.1 y.2.2) (x, d, v)
  solves : (sail g x d v).Solves g x ((sail g x d v).dest x d v)

lemma Scene.green [CompleteSpace A] (h : Scene G a z) {v} (hv : v ≠ 0) :
    ∀ᶠ y in 𝓝 (a, z, 0, v), Green (G y.1) y.2.1 y.2.2.1 y.2.2.2 := by
  filter_upwards [(h.launch hv).1.eventually (by decide), (h.launch hv).2.1] with y hy hl
  have hc : ContDiffAt ℝ 1 (fun _ => y.1) y.2 := contDiffAt_const
  exact ⟨(hc.prodMk contDiffAt_id).shopAt hy, hl⟩

lemma post_post_neg (t x) : post (-t) (post t x) = x := by
  rw [post, post, add_assoc, ← tx_add, add_neg_cancel, add_zero]
  simp

lemma post_neg_post (t x) : post t (post (-t) x) = x := by
  simpa only [neg_neg] using post_post_neg (-t) x

lemma Green.unshift {g x d v t} (h : Green (shift t g) x d v) :
    Green g (post t x) d v := by
  have hp : ContDiffAt ℝ 1 (fun y => post (-t) y.1) (post t x, d, v) :=
    contDiffAt_fst.add contDiffAt_const
  have hc := (hp.prodMk contDiffAt_snd).shopAt h.cd (Prod.ext (post_post_neg ..) rfl)
  simp only [sail_shift, post_neg_post] at hc
  have hs := solves_shift _ _ _ _ _ h.solves
  rw [sail_shift, post_dest] at hs
  exact ⟨hc, hs⟩

lemma green_exact {g x y d} (h : Green g x d (throwV d x y)) (hd : d ≠ 0)
    (he : late g d x y = 0) :
    (serve g d x y).Solves g x y := by
  nth_rw 2 [show y = (serve g d x y).dest x d (throwV d x y) by
    rw [late_dest hd, he, zero_smul, sub_zero]]
  exact h.solves

def walk (x x' : V 4) (t : ℝ) := x + t • (x' - x)

@[simp] lemma walk_zero (x x') : walk x x' 0 = x := by simp [walk]
@[simp] lemma walk_one (x x') : walk x x' 1 = x' := by simp [walk]

lemma walk_rate (x x' t) : HasDerivAt (walk x x') (x' - x) t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (x' - x)).const_add x

lemma walk_cd (x x' t) : ContDiffAt ℝ 1 (walk x x') t :=
  contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

lemma mean_late {g d x y x' y'} (hd : d ≠ 0)
    (hl : ∀ t ∈ Icc 0 1,
      Green g (walk x x' t) d (throwV d (walk x x' t) (walk y y' t))) :
    ∃ t ∈ Icc 0 1,
      let s := serve g d (walk x x' t) (walk y y' t)
      s.j 0 * (late g d x' y' - late g d x y) = s.j ⬝ᵥ (y' - y) - s.i ⬝ᵥ (x' - x) := by
  let s := fun t => serve g d (walk x x' t) (walk y y' t)
  let f := fun t => late g d (walk x x' t) (walk y y' t)
  have hs (t) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 1 s t := by
    have hx := walk_cd x x' t
    have hv : ContDiffAt ℝ 1 (fun u => throwV d (walk x x' u) (walk y y' u)) t :=
      (contDiffAt_const (c := d⁻¹)).smul (((walk_cd y y' t).sub hx).sp)
    exact (hx.prodMk ((contDiffAt_const (c := d)).prodMk hv)).shopAt (hl t ht).cd
  have hf (t) (ht : t ∈ Icc 0 1) : DifferentiableAt ℝ f t := by
    apply ContDiffAt.differentiableAt_one
    exact (walk_cd _ _ _).shopTick.sub ((walk_cd _ _ _).shopTick.add
      (contDiffAt_const.mul (hs t ht).fst))
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf u (Ioo_subset_Icc_self hu)).differentiableWithinAt)
  have hu := Ioo_subset_Icc_self ht
  have hloc : ∀ᶠ r in 𝓝 t, (s r).Solves g (walk x x' r) (walk y y' r - f r • up) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    dsimp only [f]
    rw [← late_dest hd]
    exact (hl r hr).solves
  have he' : deriv f t = late g d x' y' - late g d x y := by
    rw [he]; simp [f]
  have h := contactPath (walk_rate x x' t)
    ((walk_rate y y' t).sub ((hf t hu).hasDerivAt.smul_const up))
    (hs t hu).differentiableAt_one hloc
  rw [he', dotProduct_sub, dotProduct_smul, up, dotProduct_single_one, smul_eq_mul, mul_comm] at h
  refine ⟨t, hu, ?_⟩
  dsimp only
  rw [← h, sub_sub_cancel]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Shop
