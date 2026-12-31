module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Notice.NoticeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.IntegralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Faint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Ends
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Bridge

/-!
# News delivery

We control the AP signals used for perturbations in news topology.

* Record a waveform and its primitive (`acc`).
* For an additive change of this kind, transport it to the AP gauge (`radio`).
  This uses the *linear part* of the transformation law from the fixed marking.
* As the news change tends to zero, both the signal change and its compactified
  tail tend to zero in all derivatives on the needed compacts (`small_single`).
* Similarly for small late parametric perturbations supported in a common
  bounded time range (`small_late`).

We reuse SB's integrated data construction for the primitive. Here we need its
continuity on all finite time intervals and also control of the news near the
*late* end, after a gauge change. A common kernel for these uses
compactifies the waveform itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter AP AP.Scri
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

section

/-! ## Adding shear to arbitrary news -/

open SmoothBranching.NP.G MeasureTheory

public lemma Notice.Good.unique {x y : Notice} (hx : Good x) (hy : Good y)
    (h : x.f = y.f) : x = y := by
  have hs := primitive_unique hx.shear.angular hy.shear.angular hx.primitive
    (h.symm ▸ hy.primitive)
  refine Prod.ext h (show x.σ = y.σ from ?_)
  funext p
  rw [hx.shear.degree p, hy.shear.degree p]
  by_cases hp : sp p = 0
  · rw [hp, dir_zero, hx.shear.zero, hy.shear.zero]
  exact hs (NP.tx_mem_cyl.mpr (rad_dir hp))

namespace Post

@[expose] public def acc (s : News) : Notice := (s, dataS s)

variable {s : News}

lemma shift (p : V 4) (t : ℝ) :
    p + Pi.single 0 t = tx (p 0 + t) (sp p) := by
  have h := tx_add (p 0) t (sp p) 0
  rwa [tx_sp, tx_single_zero, add_zero, eq_comm] at h

public lemma acc_good [IntegralAPI] (hs : s.Schwartz) : (acc s).Good := by
  obtain ⟨ha, hp, -⟩ := IntegralAPI.integrate (.of_schwartz hs)
  refine ⟨hs.toSmooth, ⟨ha, ?_, ?_⟩, hp⟩
  · intro p
    change dataS s p = dataS s _
    rw [dataS_eq]
    unfold earlyIntegral
    refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun t => ?_))
    dsimp only
    rw [shift, shift, hs.degree, sp_tx, tx_zero, sp_tx, tx_zero]
  · intro t
    change dataS s _ = 0
    rw [dataS_eq]
    simp [earlyIntegral, shift, hs.zero]

public lemma acc_early (t : ℝ) (h : ∀ p : V 4, t ≤ p 0 → s p = 0)
    {q : V 4} (hq : t ≤ q 0) :
    (acc s).σ q = 0 := by
  change dataS s _ = 0
  rw [dataS_eq, earlyIntegral, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero (fun r hr => ?_)
  rw [shift, h, smul_zero]
  exact hq.trans (le_add_of_nonneg_right (le_of_lt hr))

end Post

end

open Ends

/-!
## News convergence of the shear

Recover shear by integrating on compactified arcs to the early end.
The (minus) Jacobian is absorbed in the kernel of power 2.
-/

namespace Post
open MeasureTheory

def arc (q : V 4 × ℝ) : X :=
  (q.2, 1 + q.2 * (q.1 0 - 1), sp q.1)

lemma arc_cd (q) : ContDiffAt ℝ ∞ arc q :=
  contDiffAt_snd.prodMk ((contDiffAt_const.add (contDiffAt_snd.mul
    (((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.comp _ contDiffAt_fst).sub
      contDiffAt_const))).prodMk contDiffAt_fst.sp)

lemma arc_ne (q) (h : (arc q).1 = 0) : (arc q).2.1 ≠ 0 := by
  change q.2 = 0 at h
  simp [arc, h]

def density (s : News) (q : V 4 × ℝ) : Mat 3 3 :=
  (2:ℝ)⁻¹ • value s 2 (arc q)

variable [NP.G.IntegralAPI]

lemma integral {p : V 4} (hp : sp p ≠ 0) {s : News} (hs : s.Schwartz) :
    ∫ t in (0:ℝ)..1, density s (p, t) = (acc s).σ p := by
  let n := dir (sp p)
  let U (t : ℝ) := t⁻¹ + (p 0 - 1)
  let F (t : ℝ) := (acc s).σ (tx (U t) n)
  have hn : n ∈ News.sky := rad_dir hp
  have hg := acc_good hs
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (density s (p, t)) t := by
    have hm : tx (U t) n ∈ NP.cyl := NP.tx_mem_cyl.mpr hn
    have hc := hasDerivAt_tx_left ((hg.shear.angular _ hm).cd.differentiableAt (by simp))
    have hu : HasDerivAt U (-(t^2)⁻¹) t := (hasDerivAt_inv ht.ne').add_const _
    refine (hc.scomp t hu).congr_deriv ?_
    have he : (1 + t * (p 0 - 1)) / t = U t := by dsimp [U]; field_simp
    have hv : s (tx (U t) n) = _ := hg.primitive.2 _ hm
    rw [density, value, arc, ite_eq_left ht, he, hv, smul_smul, smul_smul]
    congr 1
    rw [inv_pow]
    ring
  have he : (acc s).σ p = F 1 - 0 := by
    simpa [U, F, n] using hg.shear.degree p
  rw [he]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t ht => hd t ht.1) ?_ ?_
    (hd _ zero_lt_one).continuousAt.continuousWithinAt
  · refine ContinuousOn.intervalIntegrable fun t _ => ?_
    have h := value_cd hs 2 (p := arc (p, t)) hp (arc_ne _)
    have h' : ContDiffAt ℝ ∞ (density s) (p, t) :=
      (h.comp _ (arc_cd _)).const_smul (2:ℝ)⁻¹
    exact (h'.comp (f := fun t => (p, t)) _ (contDiffAt_const.prodMk
      contDiffAt_id)).continuousAt.continuousWithinAt
  · exact (hg.primitive.1 _ hn).comp (show Tendsto U (𝓝[>] 0) atTop from
      tendsto_atTop_add_const_right _ _ tendsto_inv_nhdsGT_zero)

end Post

/-! ## Transporting arbitrary news perturbations to AP gauge -/

namespace Post

@[expose] public def radio (B : Bridge) (T : Tilt) (x : Notice) : Beam :=
  B.via x.σ T

public structure Link (B : Bridge) (T : Tilt) : Prop where
  good : B.Good
  sweep : ∃ L, Sweep T L ∧ EqOn L level (Ioi 0)

variable {B : Bridge} {T L : Tilt} {p : Sky} {s : News}

-- Projection independent of the time and sweep.

def proj (B : Bridge) (M : Mat 3 3) (p : Sky) : ℂ :=
  B.via (fun _ => M) straight p

lemma pack_smul (c : ℝ) (q : Q) (M : Mat 3 3) :
    pack q (c • M) = c • pack q M := by
  simp [pack, Complex.real_smul, Finset.mul_sum, mul_assoc]

lemma proj_smul (B : Bridge) (c : ℝ) (M : Mat 3 3) (p : Sky) :
    proj B (c • M) p = c • proj B M p := by
  simp only [proj, Bridge.via, Matrix.mul_smul, Matrix.smul_mul, pack_smul,
    Complex.real_smul, mul_div_assoc]

lemma proj_zero (B : Bridge) (p : Sky) : proj B 0 p = 0 := by
  simpa using proj_smul B 0 0 p

public lemma radio_none {x : Notice} (h : x.σ (B.cast T p) = 0) : radio B T x p = 0 :=
  (congrArg (fun M => proj B M p) h).trans (proj_zero B p)

lemma sky_ne {x : V 3} (hx : rad x = 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

lemma radio_proj (B : Bridge) (T : Tilt) (x : Notice) (p : Sky) :
    radio B T x p = proj B (x.σ (B.cast T p)) p := rfl

lemma proj_cd (hB : B.Good) (M : Mat 3 3) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (proj B)) (M, p) :=
  hB.cd_via sweep_straight (f := Prod.fst) hp contDiffAt_fst

lemma late_affine (ht : Sweep T L) (hl : EqOn L level (Ioi 0)) {v : ℝ} (hv : 0 < v)
    (q : Q) : tilt T (v, q) = tilt T (1, q) + (v - 1) := by
  have hd {w : ℝ} (hw : w ∈ Ioi 0) : HasDerivAt (T - straight) 0 w :=
    ((ht.deriv w).sub (sweep_straight.deriv w)).congr_deriv (by rw [hl hw, sub_self])
  have e := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (f := T - straight)
    (fun _ hw => (hd hw).differentiableAt.differentiableWithinAt)
    (fun _ hw => (hd hw).deriv) hv (mem_Ioi.mpr zero_lt_one)
  have he : T v = T 1 + straight (v - 1) := by
    have hs : straight (v - 1) = straight v - straight 1 := by simp [straight]
    simp only [Pi.sub_apply] at e
    rw [hs, sub_eq_iff_eq_add.mp e]
    abel
  rw [tilt, he, aim_add, straight, aim_time]; rfl

def speed (B : Bridge) (p : Sky) : ℝ := B.R * B.ratio (n p.2)

lemma speed_pos (hB : B.Good) (hp : p.2 ≠ 0) : 0 < speed B p :=
  mul_pos hB.unit (hB.pos (rad_n hp))

lemma speed_cd (hB : B.Good) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (speed B) p := by
  have h : ContDiffAt ℝ ∞ (fun q : Sky => n q.2) p :=
    (contDiffAt_n hp).comp (f := Prod.snd) p contDiffAt_snd
  have hc := (hB.cd_ratio (rad_n hp)).comp (f := fun q : Sky => n q.2) p h
  exact (contDiffAt_const (c := B.R)).mul hc

def start (B : Bridge) (T : Tilt) (p : Sky) := B.cast T (1, p.2)

/-- Kernel arguments giving the tail: the cut at reciprocal AP time
has cylinder time affine in that AP time. -/
def far (B : Bridge) (T : Tilt) (p : Sky) : X :=
  (p.1, p.1 * (start B T p 0 + speed B p) - speed B p, sp (start B T p))

lemma far_cd (h : Link B T) (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (far B T) p := by
  obtain ⟨_, ht, -⟩ := h.sweep
  have hs : ContDiffAt ℝ ∞ (start B T) p :=
    (h.good.cd_cast ht (q := (1, p.2)) hp).comp
      (f := fun q : Sky => ((1:ℝ), q.2)) p (contDiffAt_const.prodMk contDiffAt_snd)
  have hb := speed_cd h.good hp
  have ha := (contDiff_apply ℝ ℝ (0:Fin 4)).contDiffAt.comp p hs
  exact contDiffAt_fst.prodMk (((contDiffAt_fst.mul (ha.add hb)).sub hb).prodMk hs.sp)

lemma far_ne (h : Link B T) (hp : p.2 ≠ 0) :
    (far B T p).2.2 ≠ 0 ∧ ((far B T p).1 = 0 → (far B T p).2.1 ≠ 0) := by
  refine ⟨sky_ne (h.good.cyl_cast T (q := (1, p.2)) hp), fun (h0 : p.1 = 0) => ?_⟩
  simp [far, h0, (speed_pos h.good hp).ne']

lemma far_arg (h : Link B T) (hp : p.2 ≠ 0) (hw : 0 < p.1) :
    tx ((far B T p).2.1 / (far B T p).1) (dir (far B T p).2.2) =
      B.cast T (p.1⁻¹, p.2) := by
  obtain ⟨_, ht, hl⟩ := h.sweep
  have hd : rad (far B T p).2.2 = 1 := h.good.cyl_cast T (q := (1, p.2)) hp
  rw [dir_eq hd]
  simp only [far, speed, start, Bridge.cast, Bridge.send, tx_zero, sp_tx]
  rw [late_affine ht hl (inv_pos.mpr hw)]
  congr 1
  field_simp
  ring

lemma dvS_radio (h : Link B T) {x : Notice} (hx : x.Good) (hp : p.2 ≠ 0) (hv : 0 < p.1) :
    dvS (radio B T x) p = (speed B p / 2) • proj B (x.f (B.cast T p)) p := by
  obtain ⟨L, ht, hl⟩ := h.sweep
  have hc := h.good.cyl_cast T hp
  have hd := (hx.shear.angular _ hc).cd.differentiableAt (by simp)
  have he : tilt L p = 1 := by rw [tilt, hl hv]; exact aim_time ..
  rw [radio, Bridge.dvS_via ht hd, hx.primitive.2 _ hc, proj_smul, he, mul_one]
  change -((speed B p : ℝ) : ℂ) * proj B _ p = _
  rw [smul_smul, Complex.real_smul, show speed B p / 2 * (-2) = -speed B p by ring,
    Complex.ofReal_neg]

def farVal (B : Bridge) (T : Tilt) (s : News) (p : Sky) : ℂ :=
  (speed B p / 2) • proj B (value s 8 (far B T p)) p

lemma tail_radio (h : Link B T) {x : Notice} (hx : x.Good) (hp : p.2 ≠ 0) :
    tail (radio B T x) p = farVal B T x.f p := by
  rw [farVal, value, tail]
  have hf : (far B T p).1 = p.1 := rfl
  by_cases hw : 0 < p.1
  · rw [ite_eq_left hw, ite_eq_left (hf.symm ▸ hw), far_arg h hp hw,
      dvS_radio h hx (p := (p.1⁻¹, p.2)) hp (inv_pos.mpr hw),
      proj_smul, hf, smul_comm (speed B p / 2), @Complex.real_smul (p.1⁻¹ ^ 8),
      Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, div_eq_inv_mul _ ((p.1 : ℂ) ^ 8)]
    rfl
  · rw [ite_eq_right hw, ite_eq_right (hf.symm ▸ hw), proj_zero, smul_zero]

end Post

/-! ## Smooth changes to the incoming signal -/

namespace Post
open Function

public structure Sound (V : Param → Beam) : Prop where
  spin (z) : Weight 2 (V z)
  cd (z) {p : Sky} : p.2 ≠ 0 → ContDiffAt ℝ ∞ (uncurry V) (z, p)
  end_cd (z) {p : Sky} : p.1 ∈ Icc 0 1 → p.2 ≠ 0 → ContDiffAt ℝ ∞ (uncurry (tail ∘ V)) (z, p)

public structure Small (k : ℕ) (v : ℕ → Param → Beam) : Prop where
  sound : ∀ᶠ i in atTop, Sound (v i)
  tends (z) {p : Sky} : p.2 ≠ 0 →
    TendsCAt k atTop (fun i => uncurry (v i)) (fun _ => 0) (z, p)
  end_tends (z) {p : Sky} : p.1 ∈ Icc 0 1 → p.2 ≠ 0 →
    TendsCAt k atTop (fun i => uncurry (tail ∘ v i)) (fun _ => 0) (z, p)

variable {V W : Param → Beam} {z : Param} {p : Sky}

public lemma Sound.cd_at (h : Sound V) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (V z) p :=
  (h.cd z hp).comp (f := fun q => (z, q)) p (contDiffAt_const.prodMk contDiffAt_id)

public lemma add_tail {S : Beam} (h : Sound V) (hp : p.2 ≠ 0)
    (hS : ∀ p : Sky, 0 < p.1 → p.2 ≠ 0 → ContDiffAt ℝ ∞ S p) :
    tail (S + V z) p = tail S p + tail (V z) p := by
  unfold tail
  split
  · rename_i hw
    have hp' : (p.1⁻¹, p.2).2 ≠ 0 := hp
    change dvS (fun q => S q + V z q) _ / _ = _
    rw [dvS_add ((hS _ (inv_pos.mpr hw) hp').differentiableAt (by simp))
      ((h.cd_at hp').differentiableAt (by simp)), add_div]
  · rw [add_zero]

lemma Sound.add (h : Sound V) (h' : Sound W) : Sound (V+W) where
  spin z := (h.spin z).add (h'.spin z)
  cd z _ hp := (h.cd z hp).add (h'.cd z hp)
  end_cd z p htime hp := by
    refine ((h.end_cd z htime hp).add (h'.end_cd z htime hp)).congr_of_eventuallyEq ?_
    filter_upwards [(show ContinuousAt (fun x : Param × Sky => x.2.2) (z, p) from
      continuousAt_snd.snd).eventually_ne hp] with x hx
    exact add_tail h' hx fun _ _ hq => h.cd_at hq

public lemma Small.add {v w : ℕ → Param → Beam} {k} (h : Small k v) (h' : Small k w) :
    Small k (v+w) where
  sound := (h.sound.and h'.sound).mono fun _ hv => hv.1.add hv.2
  tends z _ hp := by simpa only [add_zero] using! (h.tends z hp).add (h'.tends z hp)
  end_tends z p htime hp := by
    refine ((h.end_tends z htime hp).add (h'.end_tends z htime hp)).congr ?_ (by simp)
    have hu := (continuousAt_snd.snd (x := (z, p))).eventually_ne hp
    filter_upwards [tendsto_fst.eventually h.sound, tendsto_fst.eventually h'.sound,
      tendsto_snd.eventually hu] with y hv hw hq
    exact (add_tail hw hq fun _ _ hq' => hv.cd_at hq').symm

end Post

/-!
## The continuity criterion

We say waveforms are converging if they do on all the compactified
value charts used above. There is a coherence benefit to doing this
for general limits rather than the zero limit: we get regularity
of the transforms for each fixed waveform for free by using them
as the limit.
-/

namespace Post
open Function

abbrev Day := Param → News

def GoodDay (d : Day) := ∀ z, (d z).Schwartz

def across {α β : Type} (f : News → α → β) (d : Day) (x : Param × α) : β :=
  f (d x.1) x.2

def vals (k : ℕ) := across (fun s => value s k)

structure Current (u : ℕ → Day) (d : Day) : Prop where
  gd : GoodDay d
  gu : ∀ᶠ i in atTop, GoodDay (u i)
  tc (k) (z) {x : X} : x.2.2 ≠ 0 → (x.1 = 0 → x.2.1 ≠ 0) →
    TendsCAt ∞ atTop (vals k ∘ u) (vals k d) (z,x)

def Restless (u : ℕ → Day) : Prop :=
  Current u 0 ∧ ∀ᶠ i in atTop, Current (fun _ => u i) (u i)

namespace Current
variable {u : ℕ → Day} {d : Day} {B : Bridge} {T : Tilt} {p : Sky}

lemma density_flow (h : Current u d) {x : Param × V 4} (hp : sp x.2 ≠ 0) (t : ℝ) :
    TendsCAt ∞ atTop
      (fun i y => density (u i y.1.1) (y.1.2, y.2))
      (fun y => density (d y.1.1) (y.1.2, y.2)) (x,t) := by
  have hc : ContDiffAt ℝ ∞ (fun y => (y.1.1,arc (y.1.2,y.2))) (x,t) :=
    contDiffAt_fst.fst.prodMk ((arc_cd _).comp (x,t)
      (f := fun y : (Param × V 4) × ℝ => (y.1.2,y.2)) (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  exact (tendsCAt_fixed (c := (2:ℝ)⁻¹)).smul
    (hc.tendsCAt.andThen (h.tc 2 x.1 (x := arc (x.2,t)) hp (arc_ne _)))

variable [NP.G.IntegralAPI]

def primitives := across (fun s => (acc s).σ)

lemma shear (h : Current u d) {x : Param × V 4} (hp : sp x.2 ≠ 0) :
    TendsCAt ∞ atTop (primitives ∘ u) (primitives d) x := by
  have he : ∀ᶠ y in 𝓝 x, sp y.2 ≠ 0 := continuousAt_snd.sp.eventually_ne hp
  refine (TendsCAt.integral_unit (fun t _ => density_flow h hp t) (by simp)).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually he, tendsto_fst.eventually h.gu] with y hy hg
    exact integral hy (hg _)
  · filter_upwards [he] with y hy
    exact integral hy (h.gd _)

def signal (B : Bridge) (T : Tilt) (d : Day) (z : Param) := radio B T (acc (d z))
def trail (B : Bridge) (T : Tilt) (d : Day) := tail ∘ signal B T d

attribute [local irreducible] proj radio

lemma signal_flow (h : Current u d) (hl : Link B T) (z : Param) (hp : p.2 ≠ 0) :
    TendsCAt ∞ atTop
      (fun i => uncurry (signal B T (u i))) (uncurry (signal B T d)) (z,p) := by
  obtain ⟨_, ht, -⟩ := hl.sweep
  have hc : ContDiffAt ℝ ∞ (fun y => (y.1, B.cast T y.2)) (z,p) :=
    contDiffAt_fst.prodMk ((hl.good.cd_cast ht hp).comp (f := Prod.snd) (z,p) contDiffAt_snd)
  have hs := hc.tendsCAt.andThen (h.shear (sky_ne (hl.good.cyl_cast T hp)))
  refine ((hs.prodMk tendsCAt_snd).post (proj_cd hl.good _ hp)).congr ?_ ?_
  · exact .of_forall fun y => (radio_proj B T (acc (u y.1 y.2.1)) y.2.2).symm
  · exact .of_forall fun y => (radio_proj B T (acc (d y.1)) y.2).symm

lemma trail_flow (h : Current u d) (hl : Link B T) (z : Param) (hp : p.2 ≠ 0) :
    TendsCAt ∞ atTop
      (fun i => uncurry (trail B T (u i))) (uncurry (trail B T d)) (z,p) := by
  have hc : ContDiffAt ℝ ∞ (fun y => (y.1, far B T y.2)) (z,p) :=
    contDiffAt_fst.prodMk ((far_cd hl hp).comp (f := Prod.snd) (z,p) contDiffAt_snd)
  have hs := hc.tendsCAt.andThen (h.tc 8 z (far_ne hl hp).1 (far_ne hl hp).2)
  have hd := (hs.prodMk tendsCAt_snd).post (proj_cd hl.good _ hp)
  have he : ∀ᶠ y in 𝓝 (z,p), y.2.2 ≠ 0 := continuousAt_snd.snd.eventually_ne hp
  refine ((((speed_cd hl.good hp).div_const 2).comp (f := Prod.snd) (z,p) contDiffAt_snd).tendsCAt.smul hd).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually he, tendsto_fst.eventually h.gu] with y hy hg
    exact (tail_radio hl (acc_good (hg _)) hy).symm
  · filter_upwards [he] with y hy
    exact (tail_radio hl (acc_good (h.gd _)) hy).symm

end Current

open Current

lemma signal_zero (B : Bridge) (T : Tilt) : signal B T 0 = 0 :=
  funext fun _ => funext fun _ =>
    radio_none (acc_early (s := 0) _ (fun _ _ => rfl) le_rfl)

lemma trail_zero (B : Bridge) (T : Tilt) : trail B T 0 = 0 := by
  rw [trail, signal_zero]
  exact funext fun _ => tail_zero

lemma Restless.small [NP.G.IntegralAPI] {u : ℕ → Day}
    {B : Bridge} {T : Tilt} (h : Restless u) (hl : Link B T) (k : ℕ) :
    Small k (signal B T ∘ u) where
  sound := by
    filter_upwards [h.2] with i hi
    exact ⟨fun _ => B.weight_via _ _,
      fun z _ hp => (hi.signal_flow hl z hp).contDiffAt,
      fun z _ _ hp => (hi.trail_flow hl z hp).contDiffAt⟩
  tends z _ hp := by
    have H := h.1.signal_flow hl z hp
    rw [signal_zero] at H
    exact H.of_le (WithTop.coe_le_coe.mpr le_top)
  end_tends z _ _ hp := by
    have H := h.1.trail_flow hl z hp
    rw [trail_zero] at H
    exact H.of_le (WithTop.coe_le_coe.mpr le_top)

lemma vals_zero (k : ℕ) : vals k 0 = fun _ => 0 := by
  ext x : 1
  simp [vals, across, value]

public lemma small_single [NP.G.IntegralAPI] {B : Bridge} {T : Tilt}
    (hl : Link B T) {s : ℕ → News} (hs : Tendsto s atTop newsSmall) {k : ℕ} :
    Small k (fun i _ => radio B T (acc (s i))) := by
  have he := hs.eventually eventually_newsSmall_schwartz
  refine Restless.small (u := fun i _ => s i) ⟨?_, ?_⟩ hl k
  · refine ⟨fun _ => .zero', he.mono (fun _ h _ => h), fun l z x hn hx => ?_⟩
    rw [vals_zero]
    exact (tendsCAt_snd (p := (z,x))).andThen ((value_tends l hn hx).reindex hs)
  · filter_upwards [he] with i hi
    refine ⟨fun _ => hi, .of_forall (fun _ _ => hi), fun l z x hn hx => ?_⟩
    exact ((value_cd hi l hn hx).comp (f := Prod.snd) (z,x) contDiffAt_snd).tendsCAt

/-! ### Compactly confined families -/

def confined (I : Set ℝ) (d : Day) := ∀ z p, p 0 ∉ I → d z p = 0

lemma fades {x : X} (hx : x.1 = 0 → x.2.1 ≠ 0) (h : x.1 ≤ 0) (k : ℕ) (z : Param)
    (a b : ℝ) :
    ∀ᶠ y in 𝓝 (z,x), ∀ d : Day, confined (Icc a b) d → vals k d y = 0 := by
  have hc : ContinuousAt (fun y : Param × X => y.2.1) (z,x) := continuousAt_snd.fst
  suffices ∀ᶠ y in 𝓝 (z,x), 0 < y.2.1 → y.2.2.1 / y.2.1 ∉ Icc a b by
    filter_upwards [this] with y hy d hd
    unfold vals across value
    dsimp only
    split
    · rename_i h
      rw [hd _ _ (by rw [tx_zero]; exact hy h), smul_zero]
    · rfl
  rcases h.lt_or_eq with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy hy'
    exact False.elim (hy'.not_gt hy)
  have hc' : ContinuousAt (fun y : Param × X => y.2.2.1) (z,x) := continuousAt_snd.snd.fst
  rcases (hx h).lt_or_gt with h₁|h₁
  · filter_upwards [hc'.eventually_lt (hc.const_mul a) (by simpa [h])]
      with y hy hy' he
    exact he.1.not_gt ((div_lt_iff₀ hy').mpr hy)
  · filter_upwards [(hc.const_mul b).eventually_lt hc' (by simpa [h])]
      with y hy hy' he
    exact he.2.not_gt ((lt_div_iff₀ hy').mpr hy)

lemma vals_compact {a b : ℝ} {u : ℕ → Day} {d : Day}
    (hu : ∀ᶠ i in atTop, confined (Icc a b) (u i)) (hd : confined (Icc a b) d)
    (ht : ∀ z p, p ∈ NP.cyl →
      TendsCAt ∞ atTop (fun i => uncurry (u i)) (uncurry d) (z,p))
    (k : ℕ) (z : Param) {x : X} (hn : x.2.2 ≠ 0) (hx : x.1 = 0 → x.2.1 ≠ 0) :
    TendsCAt ∞ atTop (vals k ∘ u) (vals k d) (z,x) := by
  rcases le_or_gt x.1 0 with h|h
  · have hf := fades hx h k z a b
    refine (tendsCAt_fixed (c := (0 : Mat 3 3))).congr ?_ ?_
    · filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually hf]
        with y hy he
      exact (he _ hy).symm
    · exact hf.mono fun _ he => (he _ hd).symm
  have hc : ContDiffAt ℝ ∞ (fun y : Param × X => y.2.1) (z,x) := contDiffAt_snd.fst
  have hp := hc.continuousAt.eventually (lt_mem_nhds h)
  have hc' : ContDiffAt ℝ ∞ (fun y : Param × X => (y.1, arg y.2)) (z,x) :=
    contDiffAt_fst.prodMk ((contDiffAt_snd.snd.fst.div hc h.ne').tx
      ((contDiffAt_dir hn).comp (f := fun y : Param × X => y.2.2.2) (z,x) contDiffAt_snd.snd.snd))
  refine (((hc.inv h.ne').pow k).tendsCAt.smul (hc'.tendsCAt.andThen
    (ht z _ (arg_mem hn)))).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually hp] with y hy
    symm
    exact ite_eq_left hy
  · filter_upwards [hp] with y hy
    symm
    exact ite_eq_left hy

public lemma small_late [NP.G.IntegralAPI] {B : Bridge} {T : Tilt}
    (hl : Link B T) {u : ℕ → Param → News} {a : ℝ} (h : Faint a u) {k : ℕ} :
    Small k (fun i z => radio B T (acc (u i z))) := by
  obtain ⟨b,hb⟩ := h.confined
  refine Restless.small (u := u) ⟨?_, ?_⟩ hl k
  · exact ⟨fun _ => .zero',
      h.eventual.mono fun _ hf z => hf.schwartz (mem_univ z),
      vals_compact hb (fun _ _ _ => rfl) h.tends⟩
  · filter_upwards [hb,h.eventual] with i hi hf
    have hg z := hf.schwartz (mem_univ z)
    exact ⟨hg, .of_forall fun _ => hg,
      vals_compact (.of_forall fun _ => hi) hi
        (fun z p hp => (hf.cd z (mem_univ z) p hp).tendsCAt)⟩

end Post

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
