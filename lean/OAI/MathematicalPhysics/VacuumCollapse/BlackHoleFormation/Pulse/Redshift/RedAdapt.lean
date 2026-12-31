module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Redshift.RedScales
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchExact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCurvature

/-!
# The ideal solution following the first shell

* Solving in the adapted box
* Covering the full slab by gluing with the exterior
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Redshift

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed _root_.ContDiff
open _root_.Filter _root_.Set Topology AP AP.Gauge

/-! ## The adapted box

The model gives the AP solver both a reference solution and a
bottom boundary condition. There is even a whole sub-box, a band
of exact agreement between the solution and the model, thanks to a
buffer of agreement of the left data. This will permit gluing in
the exterior. -/

@[expose] public section

def box : Box := ⟨0, 1.02, fun _ => 4⁻¹, fun _ => 1.8⁻¹⟩

def band : Box := { box with top := fun _ => 3.5⁻¹ }

lemma box_good : box.Good :=
  ⟨show (0 : ℝ) < 1.02 by norm_num,
    fun _ _ => show (4 : ℝ)⁻¹ < 1.8⁻¹ by norm_num,
    fun _ _ => Eventually.of_forall fun _ => contDiffAt_const,
    fun _ _ => Eventually.of_forall fun _ => contDiffAt_const⟩

lemma band_good : band.Good :=
  ⟨box_good.time, fun _ _ => show (4 : ℝ)⁻¹ < 3.5⁻¹ by norm_num,
    box_good.cd_bot, fun _ _ => Eventually.of_forall fun _ => contDiffAt_const⟩

lemma band_subset : band.set ⊆ box.set :=
  fun _ hp => ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.trans
    (show (3.5 : ℝ)⁻¹ ≤ 1.8⁻¹ by norm_num)⟩, hp.2.2⟩

lemma box_mem {t x : ℝ} {u : Q} (ht : t ∈ Icc 0 1.02)
    (hx : x ∈ Icc 1.8 4) (hu : u ≠ 0) :
    ((t, x⁻¹), u) ∈ box.set :=
  ⟨ht, ⟨inv_anti₀ (lt_of_lt_of_le (by norm_num) hx.1) hx.2,
    inv_anti₀ (by norm_num) hx.1⟩, hu⟩

lemma box_more : box.set ⊆ (box.grow 0.01).set :=
  box.subset_grow (by norm_num)

variable {p : Pt}

lemma w_more (hp : p ∈ (box.grow 0.01).set) : 0 < p.w :=
  lt_of_lt_of_le (show (0 : ℝ) < 4⁻¹ by norm_num) hp.2.1.1

lemma box_w (hp : p ∈ box.set) : 0 < p.w := w_more (box_more hp)

namespace Patch

def problem (P : Patch) (L : Pt → ℂ) : Problem where
  e := 1
  l _ := P.lapse
  left := L
  bot := P.model

structure Buffered (P : Patch) (L : Pt → ℂ) : Prop extends P.Sound where
  spin (v w : ℝ) : Spin 2 (fun u => L ((v, w), u))
  left_zero {p : Pt} : 3.5 ≤ p.w⁻¹ → p.u ≠ 0 → L p = 0

variable {P : Patch} {k : ℕ∞ω}

namespace Sound
variable (h : P.Sound)
include h

lemma buffered : P.Buffered 0 :=
  ⟨h, fun _ _ _ _ _ _ => (mul_zero _).symm, fun _ _ => rfl⟩

lemma r_more (hp : p ∈ (box.grow 0.01).set) :
    0 < P.radius p.v p.w⁻¹ :=
  h.radius_more hp.1 ((le_inv_comm₀ (by norm_num) (w_more hp)).mpr
    (hp.2.1.2.trans (show (1.8 : ℝ)⁻¹ + 0.01 ≤ 1.7⁻¹ by norm_num)))

lemma r (hp : p ∈ box.set) : 0 < P.radius p.v p.w⁻¹ :=
  h.r_more (box_more hp)

lemma model_cd (hp : p ∈ (box.grow 0.01).set) :
    ContDiffAt ℝ k P.model p :=
  P.model_cd_spacetime p (w_more hp) (h.r_more hp)

lemma model_solves (hp : p ∈ (box.grow 0.01).set) {B : Box} {L : Pt → ℂ}
    (hz : L p = 0) : (P.problem L).SolvesAt B P.model p :=
  ⟨h.ok.model_full (w_more hp) (h.r_more hp) hp.2.2 (h.V hp.1).1,
    fun _ => (P.model_ψ p).trans hz.symm, fun _ => rfl⟩

lemma out (hp : p ∈ box.set) (hx : p.w⁻¹ ≠ 3) :
    0 < (P.model p).speed p.w P.lapse :=
  h.ok.model_out (box_w hp) (h.r hp) hx

lemma fenced : (P.problem 0).Fenced box P.model := by
  constructor
  · intro p hp hw
    simpa only [box, deriv_const] using! h.out hp (by rw [hw, box]; norm_num)
  · intro _ p hp hw
    simpa only [box, deriv_const] using! h.out hp (by rw [hw, box]; norm_num)

end Sound

namespace Buffered
variable {L : Pt → ℂ} (h : P.Buffered L)
include h

lemma model_solves_here (hp : p ∈ (box.grow 0.01).set) (hw : p.w ≤ 3.5⁻¹) {B} :
    (P.problem L).SolvesAt B P.model p :=
  h.toSound.model_solves hp (h.left_zero
    ((le_inv_comm₀ (by norm_num) (w_more hp)).mpr hw) hp.2.2)

lemma works : (P.problem L).Works k (box.grow 0.01) 0.01 := by
  have ne : (box.grow 0.01).bot ≠ 0 :=
    fun he => (show (4 : ℝ)⁻¹ ≠ 0 by norm_num) (congrFun he 0)
  refine ⟨fun _ _ _ _ => rfl, ?_, h.spin, P.model_equiv,
    fun he => (ne he).elim, fun he => (ne he).elim, ?_⟩
  · intro p _; simp [problem]
  · intro _ p hp hw
    exact h.model_solves_here hp ((sub_le_iff_le_add.mp hw).trans
      (show (0.01 : ℝ) + 4⁻¹ ≤ 3.5⁻¹ by norm_num))

lemma agrees [GoursatAPI] {s} (hs : (P.problem L).Solves 2 box s)
    (hp : p ∈ box.set) (hx : 3.5 ≤ p.w⁻¹) : s p = P.model p := by
  have hb : p ∈ band.set :=
    ⟨hp.1, ⟨hp.2.1.1, (le_inv_comm₀ (box_w hp) (by norm_num)).mpr hx⟩, hp.2.2⟩
  refine (GoursatAPI.unique band_good (fun _ _ => contDiffAt_const)
    ?_ ?_ (hs.mono rfl rfl band_subset) hb).symm
  · intro q hq hw
    simpa only [band, deriv_const] using! (h.toSound.out (band_subset hq)
      (by rw [hw, band]; norm_num)).le
  · exact ⟨P.model_equiv, fun _ hq => h.toSound.model_cd (box_more (band_subset hq)),
      fun _ hq => h.model_solves_here (box_more (band_subset hq)) hq.2.1.2⟩

end Buffered

lemma Sound.reference (h : P.Sound) (n) :
    Problem.Reference n K box (fun _ => P.problem 0) (fun _ => P.model) where
  cd x hx := (h.model_cd (box_more hx.2)).comp x contDiffAt_snd
  fence _ _ := h.fenced
  margin := ⟨0.01, by norm_num, Eventually.of_forall fun _ =>
    ⟨h.buffered.works, ⟨P.model_equiv, fun _ hp => h.model_cd hp,
      fun _ hp => h.model_solves hp rfl⟩, fun _ => rfl⟩⟩

end Patch

/-! ### The data in the box

The left datum is the pullback of the incoming datum (as if a pulse
of zero duration had already jumped the mass). The gain of b² from
the affine boost is crucial. -/

variable {D : Design} {k : ℕ}

namespace Scale
variable (i : Scale D) (z : Param)

def baseR (x : ℝ) := 2 * i.mass z - (i.P z).b * (3 - x)

def left (p : Pt) : ℂ :=
  let x := p.w⁻¹
  let r := i.baseR z x
  ((x / r) ^ 5 * (i.P z).b ^ 2) • i.c.inlet.left (r⁻¹, p.u)

def adapt := (i.P z).problem (i.left z)

lemma radius_zero (h : i.Balanced z) (x) :
    i.radius z 0 x = i.baseR z x := h.radius_eq 0 x

variable {i z}

lemma Balanced.baseR_ge (h : i.Balanced z) {x} (hx : 3.5 ≤ x) :
    2 * D.m ≤ i.baseR z x := by
  have hm : D.m - 0.01 * i.h ≤ i.mass z := h.mass.1
  rw [baseR]
  linarith only [hm, h.low, h.hp, mul_le_mul_of_nonneg_left hx (i.b_pos z).le]

lemma Ready.buffered (H : i.Ready k) (h : i.Balanced z) :
    (i.P z).Buffered (i.left z) := by
  refine ⟨h.sound, fun v w c u hc hu => ?_, fun {p} hx hu => ?_⟩
  · have e := H.good.inlet.spin ((i.baseR z w⁻¹)⁻¹) c u hc hu
    simp only [left, Pt.w, Pt.u]
    dsimp only at e
    rw [e, mul_smul_comm]
  · have hm : 0 < 2 * D.m := mul_pos (by norm_num) D.pos
    have b := h.baseR_ge hx
    simp only [left, H.quiet _ ⟨(inv_pos.mpr (hm.trans_le b)).le, inv_anti₀ hm b⟩ _ hu,
      smul_zero]

private lemma left_rewrite (h : 0 < i.h) :
    i.left z p = ((p.w⁻¹ / i.baseR z p.w⁻¹) ^ 5 * (i.ratio z) ^ 2) •
      i.c.scaled D.m i.h (i.ratio z * (3 - p.w⁻¹) - i.offset z, p.u) := by
  have e : 2 * D.m - i.h * (i.ratio z * (3 - p.w⁻¹) - i.offset z) = i.baseR z p.w⁻¹ := by
    rw [ratio, offset, mul_sub, ← mul_assoc, mul_div_cancel₀ _ h.ne',
      mul_div_cancel₀ _ h.ne', baseR]; ring
  simp only [left, Cargo.scaled, e, ← Complex.ofReal_pow, ← Complex.real_smul, smul_smul]
  rw [ratio, mul_assoc, ← mul_pow, div_mul_cancel₀ _ h.ne']

end Scale

namespace Approach
variable {l : Filter (Scale D)} (H : Approach k l)
include H

lemma patch_prod {n : ℕ∞ω} (y : Param × Pt) :
    TendsCAt n l (fun i x => i.P x.1) (fun _ => D.ref) y :=
  tendsCAt_fst.andThen (H.patch _)

lemma lapse {n : ℕ∞ω} (z : Param) :
    TendsCAt n l (fun i x => (i.P x).lapse) (fun _ => D.ref.lapse) z :=
  (tendsCAt_fixed.mul (H.patch z).fst).mul (tendsCAt_fixed.sub (H.patch z).snd)

private lemma left (y : Param × Pt) (hw : 0 < y.2.w) (hu : y.2.u ≠ 0) :
    TendsCAt k l (fun i x => i.left x.1 x.2) (fun _ => 0) y := by
  have tp := H.patch_prod (n := k) y
  have tx := (tendsCAt_snd (n := (k : ℕ∞ω)) (l := l) (p := y)).fst.snd.inv hw.ne'
  have ts := (tendsCAt_fixed (c := (3 : ℝ))).sub tx
  have tr := ((tendsCAt_fixed (c := (2 : ℝ))).mul tp.fst).sub (tp.snd.mul ts)
  have tq := (tendsCAt_fst (p := y)).andThen (H.ratio (n := k) _)
  have nz : 2 * D.m - 0 * (3 - y.2.w⁻¹) ≠ 0 := by
    rw [zero_mul, sub_zero]
    exact mul_ne_zero (by norm_num) D.pos.ne'
  have ta := (tq.mul ts).sub (tendsCAt_fst.andThen (H.offset _))
  have tl := (ta.prodMk tendsCAt_snd.snd).andThen (H.scaled hu)
  refine ((((tx.div tr nz).pow 5).mul (tq.pow 2)).smul tl).congr ?_ (by simp)
  exact (tendsto_fst.eventually H.ready).mono fun _ hi =>
    (Scale.left_rewrite hi.small.1).symm

lemma converges :
    Problem.Converges k l K box Scale.adapt (fun _ => D.ref.problem 0) := by
  refine ⟨fun _ _ => Eventually.of_forall fun _ => tendsCAt_fixed,
    fun _ _ => Eventually.of_forall fun _ => tendsCAt_fst.andThen (H.lapse _),
    fun y hy => ?_, fun y hy => ?_⟩
  · filter_upwards [continuousAt_snd.fst.snd.eventually (lt_mem_nhds (box_w hy.2.1)),
      continuousAt_snd.snd.eventually_ne hy.2.1.2.2] with x hw hu
    exact H.left x hw hu
  · have d : ContDiffAt ℝ k (fun x : Patch × Pt => x.1.model x.2) (D.ref, y.2) :=
      Patch.model_cd contDiffAt_fst contDiffAt_snd (box_w hy.2.1) (D.sound.r hy.2.1)
    filter_upwards [(continuousAt_const.prodMk continuousAt_snd).eventually
      (d.eventually (by simp))] with x dx
    exact ((H.patch_prod x).prodMk tendsCAt_snd).post dx

lemma buffered :
    ∀ᶠ y in l ×ˢ 𝓝ˢ K, (y.1.P y.2).Buffered (y.1.left y.2) := by
  filter_upwards [tendsto_fst.eventually H.ready, H.balanced] with _ hr hb
  exact hr.buffered hb

end Approach

/-! ### Solve, and extract uniform control on a set of parameters -/

abbrev Solution := Param → Pt → State

structure Scale.Adapted (i : Scale D) (k : ℕ) (s : Solution) (z : Param) : Prop where
  balanced : i.Balanced z
  solves : (i.adapt z).Solves k box (s z)
  joint {p : Pt} : p ∈ box.set → ContDiffAt ℝ k (Function.uncurry s) (z, p)
  out {p : Pt} : p ∈ box.set → p.w⁻¹ ≤ 2.2 →
    0 < (s z p).speed p.w (i.P z).lapse
  agrees {p : Pt} : p ∈ box.set → 3.5 ≤ p.w⁻¹ →
    s z p = (i.P z).model p

structure Adapts (k : ℕ) (l : Filter (Scale D)) (s : Scale D → Solution) : Prop where
  regular : ∀ᶠ y in l ×ˢ 𝓝ˢ K, y.1.Adapted k (s y.1) y.2
  tends (x : Param × Pt) : x ∈ K ×ˢ box.set →
    TendsCAt k l (fun i => Function.uncurry (s i)) (fun y => D.ref.model y.2) x

namespace Approach
variable {n : ℕ} {l : Filter (Scale D)} (H : Approach n l)
include H

variable {s : Scale D → Solution}
  (hs : ∀ᶠ y in l ×ˢ 𝓝ˢ K, (y.1.adapt y.2).Solves k box (s y.1 y.2))
  (ht : TendsCOn k l (fun i => Function.uncurry (s i)) (fun y => D.ref.model y.2) (K ×ˢ box.set))
include ht

private lemma out (x) (hx : x ∈ K ×ˢ box.set) :
    ∀ᶠ y in l ×ˢ 𝓝 x, y.2.2.w⁻¹ ≤ 2.2 →
      0 < (s y.1 y.2.1 y.2.2).speed y.2.2.w (y.1.P y.2.1).lapse := by
  have w : ContinuousAt (fun x : Param × Pt => x.2.w) x := continuousAt_snd.fst.snd
  by_cases e : x.2.w⁻¹ = 3
  · have b : 2.2 < x.2.w⁻¹ := e.symm ▸ by norm_num
    filter_upwards [tendsto_snd.eventually ((w.inv₀ (box_w hx.2).ne').eventually
      (lt_mem_nhds b))] with y hy hle
    exact (not_le.mpr hy hle).elim
  have tg := D.sound.ok.model_good (box_w hx.2) (D.sound.r hx.2)
  have ts := ((ht x hx).ap_speed tendsCAt_snd.fst.snd
    (tendsCAt_fst.andThen (H.lapse _)) tg).tendsto
  exact (ts.eventually (lt_mem_nhds (D.sound.out hx.2 e))).mono fun _ h _ => h

include hs

private lemma regular [GoursatAPI] (hk : 2 ≤ k) :
    ∀ᶠ y in l ×ˢ 𝓝ˢ K, y.1.Adapted k (s y.1) y.2 := by
  let P (i : Scale D) (z : Param) (p : Pt) :=
    ContDiffAt ℝ k (Function.uncurry (s i)) (z, p) ∧
      (p.w⁻¹ ≤ 2.2 → 0 < (s i z p).speed p.w (i.P z).lapse)
  -- Compactness is available up to positive scalings of the spinor.
  -- Show that P is locally eventual even with arbitrary such scaling.
  have test (x) (hx : x ∈ K ×ˢ box.set) :
      ∀ᶠ y in l ×ˢ 𝓝 x, ∀ r : ℝ, 0 < r → P y.1 y.2.1 (y.2.2.turn r) := by
    have radial : ∀ᶠ y in l ×ˢ 𝓝 x.1, RadialSpin (s y.1 y.2) :=
      ((tendsto_fst.prodMk (tendsto_snd.mono_right (nhds_le_nhdsSet hx.1))).eventually hs).mono
        fun _ h => h.equiv.radialSpin
    filter_upwards [(ht x hx).eventually_contDiffAt le_rfl (by simp), H.out ht x hx,
      (tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)).eventually
        radial.eventually_snd,
      tendsto_snd.eventually (continuousAt_snd.snd.eventually_ne hx.2.2.2)]
      with ⟨i, z, p⟩ cd out h hu r hr
    change ∀ᶠ y in 𝓝 z, RadialSpin (s i y) at h
    refine ⟨contDiffAt_joint_turn cd h hu hr, fun b => ?_⟩
    change 0 < (s i z (p.turn r)).speed p.w _
    rw [h.self_of_nhds p hu r hr]
    exact out b
  rw [box.set_eq] at test
  obtain ⟨V, hV, u⟩ := uniform_spin compact_K box_good.tidy.compact test
  filter_upwards [u, hs, H.balanced, H.buffered] with y hu sol hb bf
  have ok (p) (hp : p ∈ box.set) : P y.1 y.2 p := by
    rw [box.set_eq] at hp
    exact hu p ⟨subset_of_mem_nhdsSet hV hp.1, hp.2⟩
  exact ⟨hb, sol, fun hp => (ok _ hp).1, fun hp => (ok _ hp).2,
    fun hp => bf.agrees (sol.of_le (by exact_mod_cast hk)) hp⟩

omit hs ht in
theorem solve [GoursatAPI] (hk : 2 ≤ k) (hn : GoursatAPI.need k ≤ n) :
    ∃ s, Adapts k l s := by
  obtain ⟨s, strong, δ, hδ, sol⟩ := GoursatAPI.solve compact_K box_good (D.sound.reference _)
    (H.converges.of_le hn) ⟨0.01, by norm_num, H.buffered.mono fun _ h => h.works⟩
  have t := fun x hx => (strong x hx).self_of_nhds
  exact ⟨s, H.regular (sol.mono fun _ h => h.ungrow hδ.le) t hk, t⟩

end Approach

end

/-! ## Weave the adapted patch onto the exterior

Off the slab as well we define the field by a smooth taper.
This matters at the initial face: even in the overlap of exact
agreement between adapted solution and model, one would not know
agreement on the negative-time side. In that overlap the weave
will recover *either* choice exactly, in the slab. -/

namespace Patch
@[expose] public section
variable (P : Patch) (T : ℝ)

def cut (p : Pt) : ℝ :=
  if 0 < p.w then
    Real.smoothTransition (3 * (3.9 - (P.clock T).old p))
  else 0

def weave (s : Pt → State) (p : Pt) :=
  Sch.rest P.m p.w + P.cut T p • ((P.clock T).act s p - Sch.rest P.m p.w)

lemma weave_end (s : Pt → State) (w u) :
    P.weave T s ((T, w), u) = P.weave 0 s ((0, w), u) := by
  simp only [weave, cut, Clock.act, Clock.slot, Clock.map, Clock.old, clock,
    Pt.v, Pt.w, Pt.u, rise_end]

lemma weave_equiv {s} (hs : IsEquiv s) : IsEquiv (P.weave T s) := by
  intro p hp d hd
  let c := P.clock T
  have er : Sch.rest P.m (p.turn d).w = State.turnL d (Sch.rest P.m p.w) :=
    Sch.isEquiv_rest _ p hp d hd
  have ea : c.act s (p.turn d) = State.turnL d (c.act s p) := by
    change (c.slot p).act (s ((c.map p).turn d)) = _
    rw [hs (c.map p) hp d hd]
    exact Slot.act_turn ..
  unfold weave
  rw [← State.turnL_apply, map_add, map_smul, map_sub, er, ea]
  rfl

/-- In the exterior. -/
def Far (p : Pt) : Prop :=
  p.w * ((P.clock T).a p.v + (P.clock T).b p.v * 3.9) < 1

/-- In the central region, in particular in the adapted box.
We require strict bounds except on the initial time. -/
structure Central (p : Pt) : Prop where
  w : 0 < p.w
  x : (P.clock T).old p ∈ Ioo 1.8 4
  time : (P.clock T).T p.v ∈ Ico 0 1.02
  u : p.u ≠ 0

variable {P T} {p : Pt}

lemma Far.x (h : P.Far T p) (hw : 0 < p.w) :
    3.9 < (P.clock T).old p := by
  rw [Clock.old, clock_b, lt_div_iff₀ (rise_pos ..), lt_sub_iff_add_lt', mul_comm 3.9,
    ← one_div, lt_div_iff₀' hw]
  exact h

lemma Far.weave (h : P.Far T p) (s) : P.weave T s p = Sch.rest P.m p.w := by
  have hc : P.cut T p = 0 := by
    unfold cut
    split
    · next hw =>
        exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (by norm_num) (sub_nonpos.mpr (h.x hw).le))
    · rfl
  rw [Patch.weave, hc, zero_smul, add_zero]

lemma Far.near (h : P.Far T p) (ho : P.Ok) :
    ∀ᶠ y in 𝓝 (P, p), y.1.Far T y.2 := by
  have b := (rise_cd (n := 1) (z := (P, p)) T contDiffAt_fst.fst
    contDiffAt_snd.fst.fst ho.m).continuousAt
  exact (continuousAt_snd.fst.snd.mul (((continuousAt_const.mul continuousAt_fst.fst).sub
    (continuousAt_const.mul b)).add (b.mul continuousAt_const))).eventually (gt_mem_nhds h)

lemma far_or_central (h : P.Sound) (hp : P.Covered T p) (hu : p.u ≠ 0) :
    P.Far T p ∨ P.Central T p := by
  rw [Far, ← h.ok.radius_eq]
  have hr := h.radius (Ico_subset_Icc_self hp.time) (show 1.8 ≤ (3.9 : ℝ) by norm_num)
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hb := not_lt.mp hn
  have hw : 0 < p.w :=
    pos_of_mul_pos_left (zero_lt_one.trans_le hb) hr.le
  refine ⟨hw, ⟨hp.x h hw, ?_⟩, hp.time, hu⟩
  apply lt_of_le_of_lt _ (show (3.9 : ℝ) < 4 by norm_num)
  rw [← (h.ok.radius_mono T p.v).le_iff_le, h.ok.radius_old, ← one_div]
  exact (div_le_iff₀' hw).mpr hb

lemma Central.regular (hp : P.Central T p) (ho : P.Ok) :
    (P.clock T).Regular p :=
  ho.regular _ hp.w (lt_trans (by norm_num) hp.x.1)

lemma Central.mem (hp : P.Central T p) :
    (P.clock T).map p ∈ box.set :=
  box_mem (Ico_subset_Icc_self hp.time) (Ioo_subset_Icc_self hp.x) hp.u

lemma Central.near (hp : P.Central T p) (ho : P.Ok) :
    ∀ᶠ q in 𝓝 p, p.v ≤ q.v → P.Central T q := by
  have t := (time_cd (n := 1) (z := p) T contDiffAt_const contDiffAt_fst.fst ho).continuousAt
  have x := (old_cd (n := 1) T contDiffAt_const contDiffAt_id ho hp.w).continuousAt
  filter_upwards [t.eventually (gt_mem_nhds hp.time.2), x.eventually
      (isOpen_Ioo.mem_nhds hp.x), continuousAt_fst.snd.eventually (lt_mem_nhds hp.w),
      continuousAt_snd.eventually_ne hp.u] with q ht hx hw hu hv
  exact ⟨hw, hx, ⟨hp.time.1.trans ((ho.time_mono _).monotone hv), ht⟩, hu⟩

lemma cut_cd {k : ℕ} (ho : P.Ok) (hw : 0 < p.w) :
    ContDiffAt ℝ k (fun y : Patch × Pt => y.1.cut T y.2) (P, p) := by
  have x := old_cd (n := (k : ℕ∞ω)) (z := (P, p)) T contDiffAt_fst contDiffAt_snd ho hw
  have arg := (contDiffAt_const (c := (3 : ℝ))).mul
    ((contDiffAt_const (c := (3.9 : ℝ))).sub x)
  have d : ContDiff ℝ k Real.smoothTransition := Real.smoothTransition.contDiff
  exact (d.contDiffAt.comp _ arg).congr_of_eventuallyEq
    ((continuousAt_snd.fst.snd.eventually (lt_mem_nhds hw)).mono fun _ h => ite_eq_left h)

/-- Regularity of weaving for fixed time origin. Used both at a given
scale and for convergence on the final cut (translating the origin). -/
lemma weave_tends {ι : Type} {l : Filter ι} {k : ℕ} {z : Param}
    {A : ι → Param → Patch} {B : Param → Patch} {s : ι → Solution} {s₀ : Solution}
    (ho : (B z).Ok) (hp : (B z).Far T p ∨ (B z).Central T p)
    (ha : TendsCAt k l A B z)
    (hs : ∀ q ∈ box.set, TendsCAt k l (fun i => Function.uncurry (s i))
      (Function.uncurry s₀) (z, q)) :
    TendsCAt k l (fun i y => (A i y.1).weave T (s i y.1) y.2)
      (fun y => (B y.1).weave T (s₀ y.1) y.2) (z, p) := by
  have pair := ((tendsCAt_fst (p := (z, p))).andThen ha).prodMk tendsCAt_snd
  have rest := pair.post (Sch.cd_rest contDiffAt_fst.fst contDiffAt_snd.fst.snd)
  rcases hp with h|h
  · exact rest.congr ((pair.tendsto.eventually (h.near ho)).mono fun _ h => (h.weave _).symm)
      ((pair.contDiffAt.continuousAt.eventually (h.near ho)).mono fun _ h => (h.weave _).symm)
  · have r := h.regular ho
    have slot := pair.post (slot_cd T contDiffAt_fst contDiffAt_snd ho h.w)
    have map := pair.post (map_cd T contDiffAt_fst contDiffAt_snd ho h.w r.old)
    have act := (slot.prodMk ((tendsCAt_fst.prodMk map).andThen (hs _ h.mem))).post
      (Slot.act_cd r.valid)
    exact rest.add ((pair.post (cut_cd ho h.w)).smul (act.sub rest))

lemma model_weave (h : P.Sound) (hp : P.Covered T p) (hu : p.u ≠ 0) :
    P.weave T P.model p = Sch.rest P.m p.w := by
  rcases far_or_central h hp hu with h'|h'
  · exact h'.weave _
  · rw [weave, h.ok.model_act (h'.regular h.ok), sub_self, smul_zero, add_zero]

end
end Patch

variable {D : Design} {k : ℕ}

@[expose] public section
namespace Scale

/-- Field in ordinary coordinates for the quiet slab. -/
def field (i : Scale D) (s : Solution) (z : Param) :=
  (i.P z).weave i.T (s z)

namespace Adapted
variable {i : Scale D} {s : Solution} {z : Param}
  (H : i.Adapted k s z) {p : Pt}
include H

lemma equiv : IsEquiv (i.field s z) :=
  Patch.weave_equiv _ _ H.solves.equiv

lemma cd (hp : (i.P z).Far i.T p ∨ (i.P z).Central i.T p) :
    ContDiffAt ℝ k (Function.uncurry (i.field s)) (z, p) :=
  (Patch.weave_tends (l := pure ()) (s := fun _ => s) H.balanced.sound.ok hp
    (i.patch_cd H.balanced.m_pos).tendsCAt (fun _ h => (H.joint h).tendsCAt)).contDiffAt

lemma cd_covered (hp : (i.P z).Covered i.T p) (hu : p.u ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry (i.field s)) (z, p) :=
  H.cd (Patch.far_or_central H.balanced.sound hp hu)

lemma exact_act (hp : (i.P z).Central i.T p) :
    i.field s z p = (i.clock z).act (s z) p := by
  rw [field, Patch.weave, clock]
  let c := (i.P z).clock i.T
  by_cases h : 3.5 ≤ c.old p
  · have e : s z (c.map p) = (i.P z).model (c.map p) := by
      apply H.agrees hp.mem
      exact h.trans_eq (inv_inv _).symm
    have ok := H.balanced.sound.ok
    have a : c.act (s z) p = Sch.rest (i.P z).m p.w :=
      (congrArg (c.slot p).act e).trans (ok.model_act (hp.regular ok))
    rw [a, sub_self, smul_zero, add_zero]
  · rw [Patch.cut, ite_eq_left hp.w, Real.smoothTransition.one_of_one_le, one_smul,
      add_sub_cancel]
    change 1 ≤ 3 * (3.9 - c.old p)
    linarith only [h]

lemma central_good (hp : (i.P z).Central i.T p) :
    (i.field s z p).Good p.w 1 := by
  rw [H.exact_act hp, ← (i.clock z).slot_depth p]
  have ok := H.balanced.sound.ok
  have e : ((i.clock z).slot p).lapse (i.P z).lapse = 1 :=
    congrFun (ok.lapse_one _) p
  rw [← e]
  exact ((hp.regular ok).valid.good_iff ..).mpr
    (H.solves.onSet _ hp.mem).full.good

private lemma act_F (hk : 2 ≤ k) (hp : (i.P z).Central i.T p) :
    F 1 (fun _ => 1) ((i.clock z).act (s z)) p = 0 := by
  have ok := H.balanced.sound.ok
  have d := (H.solves.cd _ hp.mem).differentiableAt
    (by simp; omega)
  rw [clock, ← ok.lapse_one i.T]
  exact ((hp.regular ok).F_zero_iff _ d (differentiableAt_const _)).mpr
    (H.solves.onSet _ hp.mem).full.F_eq_zero

lemma full (hk : 2 ≤ k)
    (hp : (i.P z).Covered i.T p) (hu : p.u ≠ 0) :
    FullAt 1 (fun _ => 1) (i.field s z) p := by
  have ho := H.balanced.sound.ok
  rcases Patch.far_or_central H.balanced.sound hp hu with h|h
  · refine (Sch.fullAt_rest (i.P z).m hu).congr ?_ .rfl
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (h.near ho)]
      with q hq
    exact (hq.weave _).symm
  · refine full_of_F_right H.equiv (fun _ _ _ _ => rfl) ?_
    filter_upwards [h.near ho, (h.near ho).eventually_nhds] with q hq near hv
    have h' := hq hv
    refine ⟨h'.u, h'.w.ne', ((H.cd (.inr h')).of_le (by exact_mod_cast hk)).comp q
      (contDiffAt_const.prodMk contDiffAt_id), contDiffAt_const, H.central_good h', fun hlt => ?_⟩
    have germ : i.field s z =ᶠ[𝓝 q] (i.clock z).act (s z) := by
      filter_upwards [near, continuousAt_fst.fst.eventually (lt_mem_nhds hlt)]
        with q' hq' hv'
      exact H.exact_act (hq' (le_of_lt hv'))
    rw [F_congr germ .rfl]
    exact H.act_F hk h'

lemma top (hv : p.v ∈ Icc 0 i.T) (hw : p.w = i.top p.v) (hu : p.u ≠ 0) :
    deriv i.top p.v < (i.field s z p).speed p.w 1 := by
  have h := H.balanced
  have hx := h.x_top hv hw
  have hp : (i.P z).Central i.T p :=
    ⟨hw.symm ▸ h.top_pos hv.2,
     ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_lt (by norm_num)⟩,
     ⟨(h.time hv).1, (h.time hv).2.trans_lt (by norm_num)⟩, hu⟩
  rw [H.exact_act hp]
  exact h.top_speed hv hw _ (H.solves.onSet _ hp.mem).full.good
    (H.out hp.mem ((inv_inv _).trans_le hx.2))

omit H in
private lemma weight_cancel {g : Slot} (h : g.Valid) :
    g.weight 4 * ((g.x / g.r) ^ 5 * g.b ^ 2) = 1 := by
  rw [Slot.weight, Slot.σ]
  have := h.b
  have := h.x
  have := h.r
  field_simp

lemma axis_central (hp : (i.P z).Central i.T p) (hv : p.v = 0) :
    (i.field s z p).ψ 4 = i.c.inlet.left (p.w, p.u) := by
  let c := i.clock z
  let g := c.slot p
  have he : (c.map p).v = 0 := by
    change (i.clock z).T p.v = 0
    rw [hv, clock_zero]
  have hx : (c.map p).w⁻¹ = g.x := inv_inv _
  have hb : (i.P z).b = g.b := by
    change _ = rise _ _ p.v
    rw [hv]; rfl
  have ho := H.balanced.sound.ok
  have hr : i.baseR z g.x = g.r := by
    rw [← i.radius_zero z H.balanced, ← hv]
    exact ho.radius_old ..
  have data : (s z (c.map p)).ψ 4 = i.left z (c.map p) :=
    (H.solves.onSet _ hp.mem).left he
  rw [H.exact_act hp]
  change (g.act (s z (c.map p))).ψ 4 = _
  rw [Slot.act_ψ, data]
  simp only [left, hx, hr, hb]
  rw [smul_smul, weight_cancel (g := g) (hp.regular ho).valid, one_smul,
    show g.r⁻¹ = p.w from c.slot_depth p]
  rfl

lemma axis (h : i.c.Quiet D.m)
    (hp : (i.P z).Covered i.T p) (hu : p.u ≠ 0) (hv : p.v = 0) (hw : 0 ≤ p.w) :
    (i.field s z p).ψ 4 = i.c.inlet.left (p.w, p.u) := by
  rcases Patch.far_or_central H.balanced.sound hp hu with hf|hc
  · rw [field, hf.weave]
    suffices hb : p.w ≤ (2 * D.m)⁻¹ by
      rw [h _ ⟨hw, hb⟩ _ hu]; rfl
    have hm := mul_pos (show (0 : ℝ) < 2 by norm_num) D.pos
    rcases hw.eq_or_lt with e|hw
    · exact e.symm.trans_le (inv_pos.mpr hm).le
    rw [le_inv_comm₀ hw hm, ← H.balanced.sound.ok.radius_old i.T p]
    change _ ≤ i.radius z p.v _
    rw [hv, i.radius_zero z H.balanced]
    exact H.balanced.baseR_ge (le_trans (by norm_num) (hf.x hw).le)
  · exact H.axis_central hc hv

end Adapted

lemma bottom (i : Scale D) (s z) {p : Pt} (hw : p.w = 0) :
    i.field s z p = Sch.rest (i.mass z) p.w := by
  have hf : (i.P z).Far i.T p := by simp [Patch.Far, hw]
  exact hf.weave _

end Scale

/-- Convergence in ordinary gauge *at the final cut*, using that
weaving depends only on time relative to the endpoint and is regular
there, even in the limit. -/
lemma Adapts.end_tends {l : Filter (Scale D)} {s : Scale D → Solution} {n}
    (H : Adapts k l s) (h : Approach n l)
    (x : Param × (ℝ × Q)) (hz : x.1 ∈ K) (hw : x.2.1 < 1) (hu : x.2.2 ≠ 0) :
    TendsCAt k l (fun i y => i.field (s i) y.1 ((i.T, y.2.1), y.2.2))
      (fun y => Sch.rest D.m y.2.1) x := by
  have d : ContDiffAt ℝ k (fun y => (y.1, (((0 : ℝ), y.2.1), y.2.2))) x :=
    contDiffAt_fst.prodMk ((contDiffAt_const.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  have ht := Patch.weave_tends (s := s) (s₀ := fun _ => D.ref.model) D.sound.ok
    (Patch.far_or_central D.sound (Patch.covered_end D.sound 0 hw _) hu)
    (h.patch x.1) (fun _ hq => H.tends _ ⟨hz, hq⟩)
  refine (d.tendsCAt.andThen ht).congr
    (Eventually.of_forall fun _ => (Patch.weave_end ..).symm) ?_
  filter_upwards [continuousAt_snd.fst.eventually (gt_mem_nhds hw),
    continuousAt_snd.snd.eventually_ne hu] with y hw hu
  exact Patch.model_weave D.sound (Patch.covered_end D.sound 0 hw _) hu

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Redshift
