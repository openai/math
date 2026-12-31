module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Sweeps and markings -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open Kerr (x polar ang)
open SmoothBranching.NP (cyl)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

variable {T L : Tilt} {N : V 3} {p : V 4} {u : Q}

lemma sky_ne (hN : N ∈ News.sky) : N ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm hN))

lemma n_sky (hu : u ≠ 0) : n u ∈ News.sky := rad_n hu

lemma compact_sky : IsCompact News.sky := isCompact_rad_eq 1

lemma exists_n (hN : N ∈ News.sky) : ∃ u : Q, u ≠ 0 ∧ n u = N :=
  ⟨spinor N, spinor_ne_zero (sky_ne hN), (n_spinor (sky_ne hN)).trans (dir_eq hN)⟩

def aimL (N : V 3) : Shift →L[ℝ] ℝ :=
  let l : Shift →ₗ[ℝ] ℝ :=
    ⟨⟨fun b => aim b N, fun _ _ => aim_add _ _ _⟩, fun _ _ => aim_smul _ _ _⟩
  ⟨l,l.continuous_of_finiteDimensional⟩

lemma aim_level (v : ℝ) (N : V 3) : aim (level v) N = 1 := aim_time ..
lemma aim_straight (v : ℝ) (N : V 3) : aim (straight v) N = v := aim_time ..
lemma tilt_straight (p : Sky) : tilt straight p = p.1 := aim_time ..

lemma sweep_straight : Sweep straight level where
  cdL := contDiff_level
  pos _ _ _ := by rw [aim_level]; exact zero_lt_one
  deriv v := ((hasDerivAt_id' v).prodMk (hasDerivAt_const v (0 : V 3)) : _)
  early := .rfl
  late := .rfl

namespace Sweep

variable (h : Sweep T L)
include h

lemma cdT : ContDiff ℝ ∞ T := by
  have hd : _root_.deriv T = L := funext fun v => (h.deriv v).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun v => (h.deriv v).differentiableAt, h.cdL⟩

lemma difference (a b) : T b - T a = ∫ v in a..b, L v :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h.deriv v)
    (h.cdL.continuous.intervalIntegrable a b)).symm

lemma tail_formula {a b} (he : EqOn L level (uIcc a b)) :
    T b = (T a - straight a) + straight b := by
  rw [← sub_eq_iff_eq_add, sub_eq_sub_iff_sub_eq_sub, h.difference, sweep_straight.difference]
  exact intervalIntegral.integral_congr (fun _ hv => he hv)

lemma early_formula : ∃ c, T =ᶠ[atBot] (fun v => c + straight v) := by
  obtain ⟨a,ha⟩ := eventually_atBot.1 h.early
  refine ⟨_, eventually_atBot.2 ⟨a, fun b hb => h.tail_formula (a := a) ?_⟩⟩
  rw [uIcc_of_ge hb]
  exact fun v hv => ha v hv.2

lemma late_formula : ∃ c, T =ᶠ[atTop] (fun v => c + straight v) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 h.late
  refine ⟨_, eventually_atTop.2 ⟨a, fun b hb => h.tail_formula (a := a) ?_⟩⟩
  rw [uIcc_of_le hb]
  exact fun v hv => ha v hv.1

lemma deriv_aim (v N) : HasDerivAt (fun t => aim (T t) N) (aim (L v) N) v :=
  (aimL N).hasFDerivAt.comp_hasDerivAt v (h.deriv v)

lemma surj (N) : Function.Surjective (fun v => aim (T v) N) := by
  refine Continuous.surjective (continuous_iff_continuousAt.mpr
    (fun v => (h.deriv_aim v N).continuousAt)) ?_ ?_
  · obtain ⟨c,hc⟩ := h.late_formula
    refine (tendsto_atTop_add_const_left _ (aim c N) tendsto_id).congr' ?_
    filter_upwards [hc] with v hv
    simp only [hv, aim_add, aim_straight, id_eq]
  · obtain ⟨c,hc⟩ := h.early_formula
    refine (tendsto_atBot_add_const_left _ (aim c N) tendsto_id).congr' ?_
    filter_upwards [hc] with v hv
    simp only [hv, aim_add, aim_straight, id_eq]

lemma target (t N) : aim (T (readout T t N)) N = t := Classical.epsilon_spec (h.surj N t)

lemma mono' (hN : ∀ v, 0 < aim (L v) N) : StrictMono (fun v => aim (T v) N) :=
  strictMono_of_deriv_pos (fun v => (h.deriv_aim v N).deriv.symm ▸ hN v)

lemma mono (hN : N ∈ News.sky) : StrictMono (fun v => aim (T v) N) :=
  h.mono' fun v => h.pos v hN

lemma cut (v : ℝ) (hN : N ∈ News.sky) : readout T (aim (T v) N) N = v :=
  (h.mono hN).injective (h.target _ _)

lemma positive_near (hN : N ∈ News.sky) : ∀ᶠ M in 𝓝 N, ∀ v, 0 < aim (L v) M := by
  obtain ⟨a,ha⟩ := eventually_atBot.1 h.early
  obtain ⟨b,hb⟩ := eventually_atTop.1 h.late
  have ev : ∀ᶠ M in 𝓝 N, ∀ v ∈ uIcc a b, 0 < aim (L v) M := by
    refine ev_uIcc tendsto_const_nhds tendsto_const_nhds fun v _ => ?_
    have ht := ((contDiff_aim (k := 0)).continuous.tendsto (L v,N)).comp
      (((h.cdL.continuous.tendsto v).comp tendsto_snd).prodMk_nhds tendsto_fst)
    exact (ht.eventually (Ioi_mem_nhds (h.pos v hN))).mono fun _ h _ => h
  filter_upwards [ev] with M h v
  rcases le_total v a with va | av
  · rw [ha _ va, aim_level]; exact zero_lt_one
  rcases le_total b v with bv | vb
  · rw [hb _ bv, aim_level]; exact zero_lt_one
  exact h v (mem_uIcc_of_le av vb)

omit h in
private lemma scalar_implicit {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {f : P × ℝ → ℝ} {g : P → ℝ} {z : P} {c : ℝ}
    (hf : ContDiffAt ℝ ∞ f (z,g z)) (hd : HasDerivAt (fun t => f (z,t)) c (g z))
    (hc : c ≠ 0) (h0 : f (z, g z) = 0)
    (h : ∀ᶠ y in 𝓝 z, ∀ t, f (y,t) = 0 → g y = t) :
    ContDiffAt ℝ ∞ g z := by
  have pn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hi : ((fderiv ℝ f (z,g z)).comp (ContinuousLinearMap.inr ℝ P ℝ)).IsInvertible := by
    refine ⟨Units.mk0 c hc • ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext_ring ?_⟩
    change c * 1 = _
    rw [mul_one]
    exact hd.unique ((hf.differentiableAt pn).hasFDerivAt.comp_hasDerivAt (g z)
      ((hasDerivAt_const _ z).prodMk (hasDerivAt_id' _)))
  refine (hf.contDiffAt_implicitFunction pn hi).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually_apply_implicitFunction pn hi, h] with y he hy
  exact hy _ (he.trans h0)

lemma cd_readout (t) (hN : N ∈ News.sky) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V 3 => readout T p.1 p.2) (t,N) := by
  refine scalar_implicit (f := fun p => aim (T p.2) p.1.2 - p.1.1) ?_
    ((h.deriv_aim (readout T t N) N).sub_const t : _) (h.pos _ hN).ne'
    (sub_eq_zero.mpr (h.target t N)) ?_
  · exact (contDiff_aim.comp ((h.cdT.comp contDiff_snd).prodMk
      contDiff_fst.snd)).contDiffAt.sub contDiffAt_fst.fst
  · filter_upwards [continuousAt_snd.eventually (h.positive_near hN)] with p hp v hv
    exact (h.mono' hp).injective ((h.target p.1 p.2).trans (sub_eq_zero.mp hv).symm)

end Sweep

/-- Start in standard cuts and continue through a compact change of lapse. -/
lemma sweep_start {a : ℝ} (hd : ContDiff ℝ ∞ L)
    (hp : ∀ p : Sky, p.2 ≠ 0 → 0 < tilt L p)
    (he : EqOn L level (Iic a)) (hl : L =ᶠ[atTop] level) :
    ∃ T, Sweep T L ∧ EqOn T straight (Iic a) := by
  let T : Tilt := fun v => straight a + ∫ t in a..v, L t
  have hs : Sweep T L := by
    refine ⟨hd, ?_, fun v => ((hd.continuous.integral_hasStrictDerivAt a v).hasDerivAt.const_add
      (straight a) : _), eventually_atBot.2 ⟨a,fun _ hv => he hv⟩, hl⟩
    intro v N hN
    obtain ⟨u,hu,rfl⟩ := exists_n hN
    exact hp (v,u) hu
  have ha : T a = straight a := by simp only [T, intervalIntegral.integral_same, add_zero]
  refine ⟨T, hs, fun v hv => ?_⟩
  have hev : EqOn L level (uIcc a v) := by
    rw [uIcc_of_ge hv]
    exact fun w hw => he hw.2
  rw [hs.tail_formula hev, ha, sub_self, zero_add]

/-! ### Bridge: transmitting angles and affine parameters -/

namespace Bridge

/-- From AP scri coordinates to the marked cylinder. -/
def unmark (B : Bridge) (T : Tilt) (z : V 4) : V 4 :=
  B.send (aim (T (z 0)) (ang z)) (ang z)

variable {B : Bridge}

lemma send_time (B : Bridge) (v N) : B.send v N 0 = B.off N - B.R * B.ratio N * v := rfl
lemma sp_send (B : Bridge) (v N) : sp (B.send v N) = B.turn N := sp_tx ..

lemma ray_eq_of_dir_eq (B : Bridge) {q : V 4} (h : dir (sp p) = dir (sp q)) :
    B.ray p = B.ray q := by rw [ray, ray, h]

namespace Good
open SmoothBranching.Extensions

variable (h : B.Good)
include h

lemma turn_sky (hN : N ∈ News.sky) : B.turn N ∈ News.sky := h.diffeo.1 hN
lemma cd_turn (hN : N ∈ News.sky) : ContDiffAt ℝ ∞ B.turn N := h.diffeo.2.1 _ hN

lemma turn_inj : InjOn B.turn News.sky := by
  obtain ⟨_,_,_,hl,_⟩ := h.diffeo.2.2
  exact hl.injOn

lemma ray_spec (hp : sp p ≠ 0) :
    B.ray p ∈ News.sky ∧ B.turn (B.ray p) = dir (sp p) := by
  obtain ⟨χ, hm, _, _, hr⟩ := h.diffeo.2.2
  have hn : dir (sp p) ∈ News.sky := rad_dir hp
  exact Classical.epsilon_spec (p := fun N => N ∈ News.sky ∧ B.turn N = dir (sp p))
    ⟨χ _, hm hn, hr hn⟩

lemma sky_ray (hp : sp p ≠ 0) : B.ray p ∈ News.sky := (h.ray_spec hp).1

lemma turn_ray (hp : p ∈ cyl) : B.turn (B.ray p) = sp p :=
  (h.ray_spec (sky_ne hp)).2.trans (dir_eq hp)

lemma cd_ray (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ B.ray p := by
  obtain ⟨χ, _, cd, hl, _⟩ := h.diffeo.2.2
  refine ((cd _ (rad_dir hp)).comp (f := fun p => dir (sp p)) p
    ((contDiffAt_dir hp).comp p contDiff_sp.contDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_sp.continuousAt.eventually_ne hp] with q hq
  exact (hl (h.sky_ray hq)).symm.trans (congrArg χ (h.ray_spec hq).2)

lemma cyl_send (t) (hN : N ∈ News.sky) : B.send t N ∈ cyl := by
  change sp _ ∈ News.sky
  rw [sp_send]
  exact h.turn_sky hN

lemma ray_send (t) (hN : N ∈ News.sky) : B.ray (B.send t N) = N :=
  h.turn_inj (h.sky_ray (sky_ne (h.cyl_send t hN))) hN
    ((h.turn_ray (h.cyl_send t hN)).trans (sp_send ..))

lemma factor (hN : N ∈ News.sky) : 0 < B.R * B.ratio N := mul_pos h.unit (h.pos hN)

lemma decode_send (t) (hN : N ∈ News.sky) : B.decode (B.send t N 0) N = t := by
  rw [decode, send_time, sub_sub_cancel, mul_div_cancel_left₀ _ (h.factor hN).ne']

lemma decode_time (t) (hN : N ∈ News.sky) : B.send (B.decode t N) N 0 = t := by
  rw [send_time, decode, mul_div_cancel₀ _ (h.factor hN).ne', sub_sub_cancel]

lemma send_decode (hp : p ∈ cyl) : B.send (B.decode (p 0) (B.ray p)) (B.ray p) = p := by
  rw [← tx_sp (B.send _ _), h.decode_time _ (h.sky_ray (sky_ne hp)), sp_send, h.turn_ray hp, tx_sp]

lemma cd_send (v) (hN : N ∈ News.sky) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V 3 => B.send p.1 p.2) (v,N) :=
  (((h.cd_off hN).comp _ contDiffAt_snd).sub
    ((contDiffAt_const.mul ((h.cd_ratio hN).comp _ contDiffAt_snd)).mul contDiffAt_fst)).tx
    ((h.cd_turn hN).comp _ contDiffAt_snd)

lemma cd_decode (v) (hN : N ∈ News.sky) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V 3 => B.decode p.1 p.2) (v,N) :=
  (((h.cd_off hN).comp _ contDiffAt_snd).sub contDiffAt_fst).div
    (contDiffAt_const.mul ((h.cd_ratio hN).comp _ contDiffAt_snd)) (h.factor hN).ne'

lemma continuousOn_send_time (a) : ContinuousOn (fun N => B.send a N 0) News.sky := by
  intro N hN
  exact ((continuous_apply 0).continuousAt.comp
    ((h.cd_send a hN).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt

lemma anti (hN : N ∈ News.sky) : Antitone (fun v => B.send v N 0) := by
  intro a b hab
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hab (h.factor hN).le) _

lemma bounded_below (a) : ∃ M, ∀ v ≤ a, ∀ N ∈ News.sky, M ≤ B.send v N 0 := by
  obtain ⟨M, hM⟩ := compact_sky.bddBelow_image (h.continuousOn_send_time a)
  exact ⟨M, fun v hv N hN => le_trans (hM ⟨N,hN,rfl⟩) (h.anti hN hv)⟩

lemma bounded_above (a) : ∃ M, ∀ v, a ≤ v → ∀ N ∈ News.sky, B.send v N 0 ≤ M := by
  obtain ⟨M, hM⟩ := compact_sky.bddAbove_image (h.continuousOn_send_time a)
  exact ⟨M, fun v hv N hN => le_trans (h.anti hN hv) (hM ⟨N,hN,rfl⟩)⟩

/-! ### Marking the sweep -/

variable {q : Sky}

lemma cyl_cast (T) (hu : q.2 ≠ 0) : B.cast T q ∈ cyl :=
  h.cyl_send _ (n_sky hu)

lemma ray_cast (T) (hu : q.2 ≠ 0) : B.ray (B.cast T q) = n q.2 :=
  h.ray_send _ (n_sky hu)

lemma scri_mark (T) (hp : sp p ≠ 0) : x (B.mark T p) = 0 :=
  Kerr.x_polar _ zero_lt_two (h.sky_ray hp)

lemma ang_mark (T) (hp : sp p ≠ 0) : ang (B.mark T p) = B.ray p :=
  Kerr.ang_polar _ zero_lt_two (h.sky_ray hp)

lemma cyl_unmark {z} (T) (hz : x z < 2) : B.unmark T z ∈ cyl :=
  h.cyl_send _ (Kerr.rad_ang hz)

variable (hs : Sweep T L)
include hs

lemma cd_cast (hu : q.2 ≠ 0) : ContDiffAt ℝ ∞ (B.cast T) q :=
  (h.cd_send _ (n_sky hu)).comp (f := fun q => (tilt T q,n q.2)) q
    ((contDiffAt_tilt hs.cdT.contDiffAt hu).prodMk ((contDiffAt_n hu).comp q contDiffAt_snd))

lemma when_send (v) (hN : N ∈ News.sky) : B.whenCut T (B.send (aim (T v) N) N) = v := by
  rw [whenCut, h.ray_send _ hN, h.decode_send _ hN, hs.cut _ hN]

lemma when_cast (hu : q.2 ≠ 0) : B.whenCut T (B.cast T q) = q.1 :=
  h.when_send hs _ (n_sky hu)

omit h in
lemma when_eq (B : Bridge) (p) : aim (T (B.whenCut T p)) (B.ray p) = B.decode (p 0) (B.ray p) :=
  hs.target _ _

lemma cast_at (hp : p ∈ cyl) (he : n u = B.ray p) : B.cast T (B.whenCut T p,u) = p := by
  simp only [cast, tilt, he, when_eq hs]
  exact h.send_decode hp

lemma cast_surj (hp : p ∈ cyl) : ∃ q : Sky, q.2 ≠ 0 ∧ B.cast T q = p := by
  obtain ⟨u,hu,he⟩ := exists_n (h.sky_ray (sky_ne hp))
  exact ⟨(_,u), hu, h.cast_at hs hp he⟩

lemma mark_send (v) (hN : N ∈ News.sky) :
    B.mark T (B.send (aim (T v) N) N) = polar v 0 N := by
  rw [mark, h.ray_send _ hN, h.when_send hs _ hN]

lemma mark_cast (hu : q.2 ≠ 0) :
    B.mark T (B.cast T q) = polar q.1 0 (n q.2) := h.mark_send hs _ (n_sky hu)

lemma mark_unmark {z} (hz : x z = 0) : B.mark T (B.unmark T z) = z := by
  have hz' : x z < 2 := hz ▸ zero_lt_two
  rw [unmark, h.mark_send hs _ (Kerr.rad_ang hz'), ← hz, Kerr.polar_repr]

lemma unmark_mark (hp : p ∈ cyl) : B.unmark T (B.mark T p) = p := by
  rw [unmark, h.ang_mark _ (sky_ne hp), mark, Kerr.polar_zero, when_eq hs]
  exact h.send_decode hp

lemma cd_when (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ (B.whenCut T) p := by
  have hN := h.sky_ray hp
  have d : ContDiffAt ℝ ∞ (fun q => B.decode (q 0) (B.ray q)) p :=
    (h.cd_decode _ hN).comp (f := fun q : V 4 => (q 0,B.ray q)) p
      ((contDiffAt_apply ℝ ℝ 0 p).prodMk (h.cd_ray hp))
  exact (hs.cd_readout _ hN).comp (f := fun q : V 4 => (B.decode (q 0) (B.ray q),B.ray q)) p
    (d.prodMk (h.cd_ray hp))

lemma cd_mark (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ (B.mark T) p :=
  (h.cd_when hs hp).tx ((contDiffAt_const (c := (2:ℝ)-0)).smul (h.cd_ray hp))

lemma cd_unmark {z} (hz : x z < 2) : ContDiffAt ℝ ∞ (B.unmark T) z := by
  have ha := Kerr.contDiffAt_ang (k := ∞) hz
  have ht := hs.cdT.comp_contDiffAt z (contDiffAt_apply ℝ ℝ 0 z)
  have he := contDiff_aim.comp_contDiffAt z (ht.prodMk ha)
  exact (h.cd_send _ (Kerr.rad_ang hz)).comp z (he.prodMk ha)

/-- Changing the sweep away from an open interval of cuts doesn't affect
marking or ambient jets there. -/
lemma mark_agree {T' L'} (hp : sp p ≠ 0) (hs' : Sweep T' L')
    (he : T =ᶠ[𝓝 (B.mark T p 0)] T') : B.mark T =ᶠ[𝓝 p] B.mark T' := by
  change T =ᶠ[𝓝 (B.whenCut T p)] T' at he
  filter_upwards [(h.cd_when hs hp).continuousAt.eventually he,
    continuous_sp.continuousAt.eventually_ne hp] with q heq hq
  have eq : B.whenCut T q = B.whenCut T' q := by
    apply (hs'.mono (h.sky_ray hq)).injective
    dsimp only
    rw [← heq, when_eq hs, when_eq hs']
  rw [mark, mark, eq]

end Good
end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
