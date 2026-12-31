module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Watson

import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Quasianalytic calculus

This file proves `QALaws` (theorem `laws`) as well as the helpful
criterion `qa_of_sector`.

## Operations on Watson paths

Products, analytic functions of paths, reflection, and ramification with parameter.
Includes `qa_of_sector`, a criterion for `QA` from Lemma Wqa-type estimates: for currying
the sectorial family to a path we use a Banach space of bounded holomorphic functions
in the auxiliary variables.
-/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Watson

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

local notation "tip" => 𝓝[>] (0 : ℝ)

variable {B E F : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {m : ℕ} {p : ℂ → B} {α β b C c : ℝ}

private lemma path_id (hm : 2 ≤ m) : Path m (fun z => z) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨α, hl, hu⟩ := exists_between
    (div_lt_self Real.pi_pos (one_lt_mul_of_lt_of_le one_lt_two (one_le_two.trans hm')))
  refine path_of_est ⟨hm, hl, hu⟩ (Eventually.of_forall fun _ _ => analyticAt_id)
    zero_lt_one zero_lt_one (C := 1) ?_
  filter_upwards [tip_lim.eventually (ge_mem_nhds zero_lt_one)] with r hr
  rw [one_mul]
  exact ⟨fun z => z, fun _ _ => analyticAt_id, fun _ hz => hz.trans hr,
    fun _ _ _ => (dist_self _).trans_le decay.pos.le⟩

private lemma Path.prod {q : ℂ → E} (hp : Path m p) (hq : Path m q) :
    Path m (fun z => (p z, q z)) := by
  obtain ⟨α, b, _, C, f, h⟩ := hp.good
  obtain ⟨β, d, _, D, g, h'⟩ := hq.good
  have hw : Wide m (min α β) := ⟨h.wide.two, lt_min h.wide.lower h'.wide.lower,
    (min_le_left ..).trans_lt h.wide.upper⟩
  refine path_of_est hw ?_ zero_lt_one (lt_min h.br h'.br) (C := max C D) ?_
  · filter_upwards [h.sectorial, h'.sectorial] with z hz hz' ha
    obtain ⟨ha, ha'⟩ := lt_min_iff.mp ha
    exact (hz ha).prod (hz' ha')
  filter_upwards [h.ev, h'.ev] with r hr hr'
  rw [one_mul]
  let e := h.disk hr
  let e' := h'.disk hr'
  refine ⟨fun z => (f r z, g r z), fun z hz => (e.hol z hz).prod (e'.hol z hz),
    fun z hz => max_le_max (e.bound z hz) (e'.bound z hz), fun z hz ha => ?_⟩
  obtain ⟨ha, ha'⟩ := lt_min_iff.mp ha
  exact max_le ((e.close z hz ha).trans (decay.anti hr.1 (min_le_left ..)))
    ((e'.close z hz ha').trans (decay.anti hr.1 (min_le_right ..)))

private lemma disk_eventually {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ r in tip, ∀ z, ‖z‖ ≤ r → P z := by
  obtain ⟨δ, hd, h⟩ := nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [tip_lim.eventually (ge_mem_nhds hd)] with r hr z hz using
    h (mem_closedBall_zero_iff.mpr (hz.trans hr))

private lemma Path.post [CompleteSpace E] {g : B → E} (hp : Path m p)
    (hg : AnalyticAt ℂ g (p 0)) : Path m (fun z => g (p z)) := by
  obtain ⟨K, s, hs, hK⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  let D := ‖g (p 0)‖ + 1
  have hu : {x | x ∈ s ∧ AnalyticAt ℂ g x ∧ ‖g x‖ ≤ D} ∈ 𝓝 (p 0) :=
    inter_mem hs (hg.eventually_analyticAt.and <|
      hg.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _)))
  obtain ⟨α, b, _, _, f, h⟩ := hp.good
  obtain ⟨hp, hf⟩ := h.small hu
  refine path_of_est h.wide ?_ zero_lt_one (half_pos h.br) (C := D) ?_
  · filter_upwards [h.sectorial, hp.filter_mono nhdsWithin_le_nhds]
      with z hz hu ha using (hu ha).2.1.comp (hz ha)
  filter_upwards [h.ev, disk_eventually hp, hf,
    decay.absorb h.wide.mpos (half_lt_self h.br) K] with r hr hp hf hab
  rw [one_mul]
  let e := h.disk hr
  refine ⟨g ∘ f r, fun z hz => (hf z hz).2.1.comp (e.hol z hz),
    fun z hz => (hf z hz).2.2, fun z hz ha =>
      (hK.dist_le_mul _ (hp z hz ha).1 _ (hf z hz).1).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (e.close z hz ha) K.coe_nonneg).trans hab

/-! ### Reflection -/

section

open Cplx
open scoped ComplexConjugate

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private lemma punctured (z : ℂ) : Tendsto conj (𝓝[≠] z) (𝓝[≠] (conj z)) :=
  Complex.conjCLE.continuous.continuousWithinAt.tendsto_nhdsWithin
    (fun _ h => Complex.conjCLE.injective.ne h)

private lemma reflect_hol {p : ℂ → Cplx V} {z : ℂ} (h : AnalyticAt ℂ p (conj z)) :
    AnalyticAt ℂ (fun w => Cplx.conj (p (conj w))) z := by
  apply AnalyticAt.of_eventually_differentiableAt
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually h.eventually_analyticAt]
    with w hw
  have hd := hw.differentiableAt.hasDerivAt
  refine HasDerivAt.differentiableAt (f' := Cplx.conj (deriv p (conj w)))
    (hasDerivAt_iff_tendsto_slope.mpr ?_)
  refine ((Cplx.conj.continuous.tendsto _).comp
    ((hasDerivAt_iff_tendsto_slope.mp hd).comp (punctured w))).congr (fun x => ?_)
  simp [slope_def_module]

private lemma reflect {p : ℂ → Cplx V} (hp : Path m p) :
    Path m (fun w => Cplx.conj (p (conj w))) := by
  have arg (z : ℂ) : |(conj z).arg| = |z.arg| := by
    rw [Complex.arg_conj]; split <;> simp_all
  obtain ⟨α, b, _, C, f, h⟩ := hp.good
  refine path_of_est h.wide ?_ zero_lt_one h.br (C := C) ?_
  · have ht := punctured 0
    rw [map_zero] at ht
    filter_upwards [ht.eventually h.sectorial] with z hz ha using
      reflect_hol (hz ((arg z).trans_lt ha))
  filter_upwards [h.ev] with r hr
  rw [one_mul]
  let e := h.disk hr
  have hn (z : ℂ) (hz : ‖z‖ ≤ r) : ‖conj z‖ ≤ r := (Complex.norm_conj _).trans_le hz
  refine ⟨_, fun z hz => reflect_hol (e.hol _ (hn z hz)),
    fun z hz => (Cplx.conj.norm_map _).trans_le (e.bound _ (hn z hz)), fun z hz ha =>
      (Cplx.conj.dist_map _ _).trans_le (e.close _ (hn z hz) ((arg z).trans_lt ha))⟩

/-- Ramp into the complexification such that averaging with the conjugate is
the canonical real-linear inclusion. -/
private def plus : B →L[ℂ] Cplx B where
  toFun x := ⟨x, -(Complex.I • x)⟩
  map_add' _ _ := Cplx.ext rfl (by simp [smul_add, add_comm])
  map_smul' a x := by
    change (mk _ _ : Cplx B) = a • _
    ext
    · rw [re_smul, ← Complex.coe_smul, ← Complex.coe_smul]
      change a • x = _ • x - _ • -(Complex.I • x)
      rw [smul_neg, sub_neg_eq_add, ← mul_smul, ← add_smul, Complex.re_add_im]
    · rw [im_smul, ← Complex.coe_smul, ← Complex.coe_smul]
      change -(Complex.I • a • x) = _ • -_ + _
      rw [smul_neg, ← mul_smul, ← mul_smul, ← neg_smul, ← neg_smul, ← add_smul]
      congr 1
      apply Complex.ext <;> simp
  cont := equivProd.toHomeomorph.isInducing.continuous_iff.mpr
    (continuous_id.prodMk ((continuous_const.smul continuous_id).neg))

private lemma Path.realify [CompleteSpace B] (hp : Path m p) :
    ∃ q : ℂ → Cplx B, Path m q ∧ ∀ r : ℝ, q r = ofReal (p r) := by
  have hg := hp.post (plus.analyticAt _)
  have ha := (hg.prod (reflect hg)).post (g := fun x => (2 : ℂ)⁻¹ • (x.1 + x.2))
    (analyticAt_const.fun_smul (analyticAt_fst.fun_add analyticAt_snd))
  refine ⟨_, ha, fun r => ?_⟩
  have h : plus (p r) + Cplx.conj (plus (p r)) = ofReal (p r) + ofReal (p r) := by
    ext
    · rw [re_add, re_conj]
      rfl
    · simp
  dsimp only
  rw [Complex.conj_ofReal, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

end

/-! ### Bounded holomorphic functions -/

variable {U : Set E}

/-- `B` is the sup-norm space of bounded holomorphic functions on `U`. -/
private structure HolRep (U : Set E) (e : E → B →L[ℂ] F) : Prop where
  le (x : E) (y : B) : ‖e x y‖ ≤ ‖y‖
  norm (y : B) (C : ℝ) : 0 ≤ C → (∀ x ∈ U, ‖e x y‖ ≤ C) → ‖y‖ ≤ C
  hol (y : B) : AnalyticOnNhd ℂ (fun x => e x y) U
  rep (f : E → F) (C : ℝ) : AnalyticOnNhd ℂ f U → (∀ x ∈ U, ‖f x‖ ≤ C) →
    ∃ y : B, ∀ x ∈ U, e x y = f x

section

open BoundedContinuousFunction

omit [NormedSpace ℂ E] in
private lemma bcf (U : Set E) :
    ∃ e : E → (U →ᵇ F) →L[ℂ] F,
      (∀ x y, ‖e x y‖ ≤ ‖y‖) ∧ (∀ (x : U) y, e x y = y x) := by
  classical
  let L (x : U) : (U →ᵇ F) →L[ℂ] F :=
    (LinearMap.mkContinuous ⟨⟨fun y => y x, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1
      fun y => (y.norm_coe_le_norm _).trans (one_mul _).ge)
  refine ⟨fun x => if h : x ∈ U then L ⟨x, h⟩ else 0, ?_, ?_⟩
  · intro x y
    dsimp only
    split
    · exact y.norm_coe_le_norm _
    · simpa only [_root_.zero_apply, norm_zero] using norm_nonneg y
  · intro x y
    dsimp only
    rw [dite_eq_left x.2]
    rfl

variable [CompleteSpace F]

private lemma hol_sub (hU : IsOpen U) (e : E → B →L[ℂ] F)
    (he : ∀ x y, ‖e x y‖ ≤ ‖y‖) :
    ∃ S : Submodule ℂ B, IsClosed (S : Set B) ∧
      ∀ y, y ∈ S ↔ AnalyticOnNhd ℂ (fun x => e x y) U := by
  let S : Submodule ℂ B := {
    carrier := {y | AnalyticOnNhd ℂ (fun x => e x y) U}
    zero_mem' := by simp [analyticOnNhd_const]
    add_mem' := fun {a b} ha hb => by
      show AnalyticOnNhd ℂ _ U
      simp only [map_add]
      exact AnalyticOnNhd.add ha hb
    smul_mem' := fun c _ ha => by
      show AnalyticOnNhd ℂ _ U
      simp only [map_smul]
      exact AnalyticOnNhd.smul analyticOnNhd_const ha }
  refine ⟨S, isClosed_iff_clusterPt.mpr (fun y hy => ?_), fun _ => Iff.rfl⟩
  have : (𝓝[(S : Set B)] y).NeBot := hy
  have h : TendstoUniformlyOn (fun z x => e x z) (fun x => e x y) (𝓝[(S : Set B)] y) U := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun _ hε => ?_)
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds y hε)] with z hz x _
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (he _ _).trans_lt ((dist_eq_norm z y).symm.trans_lt hz)
  refine TendstoLocallyUniformlyOn.analyticOnNhd h.tendstoLocallyUniformlyOn ?_ hU
  exact mem_of_superset self_mem_nhdsWithin fun _ hz => AnalyticOnNhd.differentiableOn hz

private lemma holRep (hU : IsOpen U) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (_ : CompleteSpace B)
      (e : E → B →L[ℂ] F), HolRep U e := by
  obtain ⟨e, h, he⟩ := bcf (F := F) U
  obtain ⟨S, hc, hS⟩ := hol_sub hU e h
  refine ⟨S, inferInstance, inferInstance, hc.completeSpace_coe,
    fun x => (e x).comp S.subtypeL, fun x y => h x y, ?_, fun y => (hS y).mp y.2, ?_⟩
  · intro y C hC hy
    exact (y.val.norm_le hC).mpr fun x => by rw [← he]; exact hy x x.2
  · intro f C hf hb
    let y := ofNormedAddCommGroup (U.domRestrict f)
      (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn) C (fun x => hb x x.2)
    have hy (x) (hx : x ∈ U) : e x y = f x := he ⟨x, hx⟩ y
    exact ⟨⟨y, (hS y).mpr (hf.congr hU fun x hx => (hy x hx).symm)⟩, hy⟩

end

variable [CompleteSpace F] {e : E → B →L[ℂ] F}

private lemma HolRep.eval (h : HolRep U e) (hU : IsOpen U) {x : E}
    (hx : x ∈ U) (y : B) :
    AnalyticAt ℂ (fun t : B × E => e t.2 t.1) (y, x) := by
  refine AnalyticOnNhd.of_separate (hU.preimage continuous_snd) ?_
    (fun t _ => (e t.2).differentiableAt) (fun t ht => (h.hol t.1 t.2 ht).differentiableAt)
    (y, x) hx
  intro t _
  refine ⟨_, ((continuous_fst.norm.tendsto t).eventually
    (ge_mem_nhds (lt_add_one _))).mono (fun _ ht => (h.le _ _).trans ht)⟩

omit [CompleteSpace F] in
private lemma HolRep.encoder (h : HolRep U e) (hC : 0 ≤ C) :
    ∃ enc : (E → F) → B, ∀ f, (∀ x ∈ U, AnalyticAt ℂ f x ∧ ‖f x‖ ≤ C) →
      ‖enc f‖ ≤ C ∧ ∀ x ∈ U, e x (enc f) = f x := by
  choose! enc henc using fun f hf hb => h.rep f C hf hb
  refine ⟨enc, fun f hf => ?_⟩
  have eq := henc f (fun _ hx => (hf _ hx).1) (fun _ hx => (hf _ hx).2)
  refine ⟨h.norm _ _ hC ?_, eq⟩
  intro x hx
  rw [eq x hx]
  exact (hf x hx).2

private lemma HolRep.encode_hol [CompleteSpace B] (h : HolRep U e)
    {g : ℂ → B} {f : ℂ → E → F} {z : ℂ}
    (he : ∀ᶠ w in 𝓝 z, (‖g w‖ ≤ C ∧ ∀ x ∈ U, e x (g w) = f w x) ∧
      ∀ x ∈ U, AnalyticAt ℂ (fun v => f v x) w) :
    AnalyticAt ℂ g z := by
  obtain ⟨s, he, ho, hz⟩ := _root_.eventually_nhds_iff.mp he
  refine AnalyticOnNhd.of_norming ho
    (fun w hw => ⟨C, (ho.eventually_mem hw).mono fun _ hv => (he _ hv).1.1⟩)
    (fun x : U => e x) (fun x => h.le x)
    (fun y M hM hy => h.norm y M hM (fun x hx => hy ⟨x, hx⟩)) ?_ z hz
  rintro ⟨x, hx⟩
  have hh : AnalyticOnNhd ℂ (fun v => f v x) s := fun v hv => (he v hv).2 x hx
  exact (hh.congr ho (fun v hv => ((he v hv).1.2 x hx).symm)).differentiableOn

/-- Uniform sectorial criterion with parameters (the disk form in Lemma Wqa).
Separate analyticity suffices. `hs` describes the sectorial function (including the
parameter-slice at zero); `hd` supplies exponentially accurate disk approximants. -/
public lemma qa_of_sector {q : ℂ → E → F}
    (hw : Wide m α) (hU : IsOpen U) (hC : 0 ≤ C) (hb : 0 < b) (hc : 0 < c)
    (hs : ∀ᶠ z in 𝓝 (0 : ℂ), |z.arg| < α → ∀ x ∈ U,
      AnalyticAt ℂ (q z) x ∧ ‖q z x‖ ≤ C ∧
        (z ≠ 0 → AnalyticAt ℂ (fun w => q w x) z))
    (hd : ∀ᶠ r in tip, ∃ f : ℂ → E → F, ∀ z, ‖z‖ < c * r → ∀ x ∈ U,
      AnalyticAt ℂ (f z) x ∧ ‖f z x‖ ≤ C ∧ AnalyticAt ℂ (fun w => f w x) z ∧
        (|z.arg| < α → dist (q z x) (f z x) ≤ decay m b r))
    {x : E} (hx : x ∈ U) :
    QA m (fun t => q t.1 t.2) x := by
  obtain ⟨B, _, _, _, e, h⟩ := holRep (F := F) hU
  obtain ⟨enc, he⟩ := h.encoder hC
  have hq : ∀ᶠ z in 𝓝 (0 : ℂ), |z.arg| < α →
      ‖enc (q z)‖ ≤ C ∧ ∀ x ∈ U, e x (enc (q z)) = q z x :=
    hs.mono fun z hz ha => he _ fun x hx => ⟨(hz ha x hx).1, (hz ha x hx).2.1⟩
  have sec : Sectorial α (fun z => enc (q z)) := by
    filter_upwards [((hq.and hs).eventually_nhds).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hn ha
    change z ≠ 0 at hn
    have hca := Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr
      ⟨((abs_lt.mp ha).2.trans hw.upper).ne, hn⟩)
    apply h.encode_hol (f := q) (C := C)
    filter_upwards [hz, hca.abs.eventually (gt_mem_nhds ha), eventually_ne_nhds hn]
      with w hw ha hn using ⟨hw.1 ha, fun x hx => (hw.2 ha x hx).2.2 hn⟩

  refine ⟨B, _, _, inferInstance, _, _, path_of_est hw sec (half_pos hc) hb (C := C) ?_,
    (h.eval hU hx _).restrictScalars, ?_⟩
  · filter_upwards [tip_pos, hd, (tip_mul (half_pos hc)).eventually (disk_eventually hq)]
      with r hr hfd hq
    obtain ⟨f, hf⟩ := hfd
    have hf' (z : ℂ) (hz : ‖z‖ < c * r) :
        ‖enc (f z)‖ ≤ C ∧ ∀ x ∈ U, e x (enc (f z)) = f z x :=
      he _ fun x hx => ⟨(hf z hz x hx).1, (hf z hz x hx).2.1⟩
    have hl := mul_lt_mul_of_pos_right (half_lt_self hc) hr
    refine ⟨fun z => enc (f z), ?_, fun z hz => (hf' z (hz.trans_lt hl)).1,
      fun z hz ha => ?_⟩
    · intro z hz
      apply h.encode_hol (f := f) (C := C)
      filter_upwards [(continuous_norm.tendsto z).eventually (gt_mem_nhds (hz.trans_lt hl))]
        with w hw using ⟨hf' w hw, fun x hx => (hf w hw x hx).2.2.1⟩
    · rw [dist_eq_norm]
      refine h.norm _ _ decay.pos.le fun x hx => ?_
      have hzl := hz.trans_lt hl
      rw [map_sub, (hq z hz ha).2 x hx, (hf' z hzl).2 x hx, ← dist_eq_norm]
      exact (hf z hzl x hx).2.2.2 ha

  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(continuous_fst.tendsto _).eventually (real_lim.eventually hq),
      (continuous_snd.tendsto _).eventually (hU.eventually_mem hx)]
      with t ht hu h0 using ((ht (hw.arg_real h0)).2 _ hu).symm

/-! ### Ramification -/

variable {l : ℕ}

private lemma narrow (hw : Wide m α) (hl : 0 < l) :
    ∃ β, Wide (m * l) β ∧ (l : ℝ) * β < α := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 := zero_lt_one.trans_le hl'
  obtain ⟨a, ha, ha'⟩ := exists_between hw.lower
  refine ⟨a / l, ⟨hw.two.trans (Nat.le_mul_of_pos_right m hl), ?_, ?_⟩, ?_⟩
  · rw [Nat.cast_mul, ← mul_assoc, ← div_div]
    exact div_lt_div_of_pos_right ha hl0
  · exact (div_le_self ((by positivity : 0 ≤ Real.pi / (2 * m)).trans ha.le) hl').trans_lt
      (ha'.trans hw.upper)
  · rw [mul_div_cancel₀ _ hl0.ne']
    exact ha'

private lemma ram_arg (hw : Wide m α) (hl : 0 < l) {z y : ℂ}
    (hz : |z.arg| < β) (hy : |y.arg| < α - l * β) :
    |(z ^ l * y).arg| < α := by
  by_cases hn : z ^ l * y = 0
  · rw [hn]
    exact hw.arg_zero
  have bd : |(l : ℝ) * z.arg + y.arg| < α := by
    refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul, Nat.abs_cast]
    exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz (Nat.cast_pos.mpr hl)) hy.le).trans_eq
      (add_sub_cancel ..)
  obtain ⟨a, b⟩ := abs_lt.mp (bd.trans hw.upper)
  obtain ⟨hne, hne'⟩ := mul_ne_zero_iff.mp hn
  rw [← Complex.arg_coe_angle_toReal_eq_arg, Complex.arg_mul_coe_angle hne hne',
    Complex.arg_pow_coe_angle, ← Real.Angle.coe_nsmul, ← Real.Angle.coe_add,
    nsmul_eq_mul, Real.Angle.toReal_coe_eq_self_iff.mpr ⟨a, b.le⟩]
  exact bd

/-- A ramified path, with the positive multiplier promoted to an auxiliary parameter. -/
private lemma Path.ramify [CompleteSpace B] (hp : Path m p) (hl : 0 < l)
    {x : ℝ} (hx : 0 < x) :
    QA (m * l) (fun t => p ((t.1 : ℂ) ^ l * t.2)) (x : ℂ) := by
  obtain ⟨α, b, _, C, f, h⟩ := hp.good
  obtain ⟨β, hw, hβ⟩ := narrow h.wide hl
  let D := ‖(x : ℂ)‖ + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hy : ∀ᶠ y : ℂ in 𝓝 x, ‖y‖ ≤ D ∧ y ≠ 0 ∧ |y.arg| < α - l * β := by
    have ha := Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.mpr hx)
    refine ((continuous_norm.tendsto _).eventually (ge_mem_nhds (lt_add_one _))).and
      ((eventually_ne_nhds (Complex.ofReal_ne_zero.mpr hx.ne')).and
        (ha.abs.eventually (gt_mem_nhds ?_)))
    dsimp only
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    exact sub_pos.mpr hβ
  obtain ⟨U, hy, hU, hx⟩ := _root_.eventually_nhds_iff.mp hy
  have ha {z y : ℂ} (hz : |z.arg| < β) (hu : y ∈ U) :=
    ram_arg h.wide hl hz (hy y hu).2.2
  have hn (z : ℂ) {y} (hu : y ∈ U) : ‖z ^ l * y‖ ≤ D * ‖z‖ ^ l := by
    rw [norm_mul, norm_pow, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hy y hu).1 (pow_nonneg (norm_nonneg _) _)
  let M := max C (‖p 0‖ + 1)
  have hm : ‖p 0‖ < M := (lt_add_one _).trans_le (le_max_right ..)
  refine qa_of_sector (q := fun z y => p (z ^ l * y)) hw hU
    ((norm_nonneg _).trans hm.le) (div_pos h.br (pow_pos hD m)) zero_lt_one ?_ ?_ hx
  · have hv : ∀ᶠ z : ℂ in 𝓝 0, |z.arg| < α →
        ‖p z‖ ≤ M ∧ (z ≠ 0 → AnalyticAt ℂ p z) := by
      filter_upwards [(h.small (U := {v | ‖v‖ ≤ M})
          ((continuous_norm.tendsto _).eventually (ge_mem_nhds hm))).1,
        eventually_nhdsWithin_iff.mp h.sectorial]
        with z hb hz hu using ⟨hb hu, fun hne => hz hne hu⟩
    obtain ⟨ε, he, hv⟩ := nhds_basis_closedBall.mem_iff.mp hv
    have ht : Tendsto (fun z : ℂ => D * ‖z‖ ^ l) (𝓝 0) (𝓝 0) := by
      simpa [hl.ne'] using ((continuous_norm.tendsto (0 : ℂ)).pow l).const_mul D
    filter_upwards [ht.eventually (ge_mem_nhds he)] with z hz hu y hy'
    obtain ⟨hb, hv'⟩ := hv (mem_closedBall_zero_iff.mpr ((hn z hy').trans hz)) (ha hu hy')
    by_cases hn : z = 0
    · refine ⟨?_, hb, fun h => False.elim (h hn)⟩
      simpa [hn, hl.ne'] using (analyticAt_const (𝕜 := ℂ) (v := p 0) (x := y))
    · have hol := hv' (mul_ne_zero (pow_ne_zero _ hn) (hy _ hy').2.1)
      exact ⟨hol.fun_comp (analyticAt_const.mul analyticAt_id), hb, fun _ =>
        hol.fun_comp_of_eq ((analyticAt_id.pow _).mul analyticAt_const) rfl⟩
  · filter_upwards [((tip_mul hD).comp (tip_pow hl)).eventually h.ev] with r hr
    rw [one_mul]
    let e := h.disk hr
    refine ⟨fun z y => f (D * r ^ l) (z ^ l * y), fun z hz y hy => ?_⟩
    have le := (hn z hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz.le _) hD.le)
    have hol := e.hol _ le
    refine ⟨hol.fun_comp (analyticAt_const.mul analyticAt_id),
      (e.bound _ le).trans (le_max_left ..),
      hol.fun_comp_of_eq ((analyticAt_id.pow _).mul analyticAt_const) rfl, fun hu => ?_⟩
    refine (e.close _ le (ha hu hy)).trans ?_
    change decay m b (D * r ^ l) ≤ _
    rw [decay, decay, ← neg_div, div_div, mul_pow, pow_mul']

end OAI.MathematicalPhysics.NewtonianGravity.Two.Watson

end

/-!
## Sectorial quasianalyticity: proof of the laws

`QA` germs are built by ordinary real analytic composition with Watson paths.
All non-singular variables therefore follow ordinary analytic calculus. Division
reduces to division for paths (from the disk estimates). For uniqueness we
complexify the final analytic composition and apply Watson uniqueness for paths.
-/

noncomputable section

open Filter Set Metric
open scoped Topology Asymptotics

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Watson

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {B E F G : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : ℕ} {p : ℂ → B} {x : E} {f : ℝ × E → F}

private structure Rep (m : ℕ) (p : ℂ → B) (g : B × E → F) (f : ℝ × E → F) (x : E) :
    Prop where
  path : Path m p
  hol : AnalyticAt ℝ g (p 0, x)
  eq : f =ᶠ[qaNhds x] fun t => g (p t.1, t.2)

variable {g : B × E → F}

private lemma Rep.qa [CompleteSpace B] (h : Rep m p g f x) : QA m f x :=
  ⟨B, _, _, inferInstance, p, g, h.path, h.hol, h.eq⟩

private lemma get (h : QA m f x) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B) (_ : CompleteSpace B)
      (p : ℂ → B) (g : B × E → F), Rep m p g f x := by
  obtain ⟨B, _, _, _, p, g, h₁, h₂, h₃⟩ := h
  exact ⟨B, _, _, inferInstance, p, g, h₁, h₂, h₃⟩

private lemma Rep.value (h : Rep m p g f x) : f (0, x) = g (p 0, x) := by
  simpa only [Complex.ofReal_zero] using h.eq.eq_of_nhdsWithin (le_refl (0 : ℝ))

section
omit [NormedSpace ℝ E]

private lemma fst_t : Tendsto Prod.fst (qaNhds x) (𝓝[≥] 0) :=
  continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)

private lemma snd_t : Tendsto Prod.snd (qaNhds x) (𝓝 x) :=
  continuous_snd.continuousWithinAt

private lemma pair_t : Tendsto (fun t : ℝ => (t, x)) (𝓝[≥] 0) (qaNhds x) :=
  (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
    (fun _ h => h)

end

private lemma Rep.limit (h : Rep m p g f x) :
    Tendsto (fun t : ℝ × E => (p t.1, t.2)) (qaNhds x) (𝓝 (p 0, x)) :=
  (h.path.tendsto.comp fst_t).prodMk_nhds snd_t

private lemma continuous (hf : QA m f x) :
    ContinuousWithinAt f {t | 0 ≤ t.1} (0, x) := by
  obtain ⟨_, _, _, _, _, _, h⟩ := get hf
  show Tendsto f _ _
  rw [h.value]
  exact (h.hol.continuousAt.tendsto.comp h.limit).congr' h.eq.symm

private lemma product {g : ℝ × E → G} (hf : QA m f x) (hg : QA m g x) :
    QA m (fun t => (f t, g t)) x := by
  obtain ⟨B, _, _, _, p, f', h⟩ := get hf
  obtain ⟨B', _, _, _, q, g', k⟩ := get hg
  let v (t : (B × B') × E) := (f' (t.1.1, t.2), g' (t.1.2, t.2))
  refine ⟨B × B', _, _, inferInstance, _, v, h.path.prod k.path, ?_, h.eq.prodMk k.eq⟩
  exact AnalyticAt.prod
    (h.hol.fun_comp_of_eq ((analyticAt_fst.fun_comp analyticAt_fst).prod analyticAt_snd) rfl)
    (k.hol.fun_comp_of_eq ((analyticAt_snd.fun_comp analyticAt_fst).prod analyticAt_snd) rfl)

private lemma post {g : F → G} (hf : QA m f x) (hg : AnalyticAt ℝ g (f (0, x))) :
    QA m (fun t => g (f t)) x := by
  obtain ⟨B, _, _, _, p, f', h⟩ := get hf
  exact ⟨B, _, _, inferInstance, p, _, h.path, hg.comp_of_eq h.hol h.value.symm,
    h.eq.mono fun _ => congrArg g⟩

private lemma through [CompleteSpace B] (hp : Path m p) :
    QA m (fun t => p t.1) x :=
  ⟨B, _, _, inferInstance, p, _, hp, analyticAt_fst, EventuallyEq.rfl⟩

private lemma congrQA {g : ℝ × E → F} (hf : QA m f x) (h : f =ᶠ[qaNhds x] g) :
    QA m g x := by
  obtain ⟨_, _, _, _, _, _, k⟩ := get hf
  exact Rep.qa ⟨k.path, k.hol, h.symm.trans k.eq⟩

private lemma comp {g : ℝ × F → G} (hg : QA m g (f (0, x))) (hf : QA m f x) :
    QA m (fun t => g (t.1, f t)) x := by
  obtain ⟨_, _, _, _, p, g', h⟩ := get hg
  have ht : Tendsto (fun t => (t.1, f t)) (qaNhds x) (qaNhds (f (0, x))) :=
    (continuousWithinAt_fst.prodMk (continuous hf)).tendsto_nhdsWithin (fun _ h => h)
  refine congrQA (post (g := g') (product (through h.path) hf) ?_) (ht.eventually h.eq.symm)
  simpa only [Complex.ofReal_zero] using h.hol

private lemma regular (hm : 2 ≤ m) (hf : AnalyticAt ℝ f (0, x)) : QA m f x :=
  ⟨ℂ, _, _, inferInstance, _, fun t => f (t.1.re, t.2), path_id hm,
    hf.fun_comp_of_eq (((Complex.reCLM.analyticAt _).fun_comp analyticAt_fst).prod
      analyticAt_snd) rfl, EventuallyEq.rfl⟩

private lemma index (hf : QA m f x) : 2 ≤ m := by
  obtain ⟨_, _, _, _, _, _, ⟨_, hm, _⟩, _⟩ := hf
  exact hm

private lemma ramify {a : ℝ × E → ℝ} {l : ℕ}
    (hf : QA m f x) (hl : 0 < l) (ha : QA (m * l) a x) (hx : 0 < a (0, x)) :
    QA (m * l) (fun t => f (t.1 ^ l * a t, t.2)) x := by
  obtain ⟨B, _, _, _, p, g, h⟩ := get hf
  have ca := continuous ha
  have ht : Tendsto (fun t => (t.1 ^ l * a t, t.2)) (qaNhds x) (qaNhds x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [hl.ne'] using
        (((continuousWithinAt_fst.pow l).mul ca).prodMk continuousWithinAt_snd).tendsto
    · filter_upwards [self_mem_nhdsWithin, ca.eventually (le_mem_nhds hx)]
        with t ht ha using mul_nonneg (pow_nonneg ht _) ha
  have hr := comp (h.path.ramify hl hx) (post ha (Complex.ofRealCLM.analyticAt _))
  refine congrQA (post (g := g) (product hr (regular (index ha) analyticAt_snd)) ?_) ?_
  · simpa [hl.ne'] using h.hol
  · filter_upwards [ht.eventually h.eq] with t he
    simpa using he.symm

omit [NormedSpace ℝ E] in
private lemma axis_t : Tendsto (fun y => (0, y)) (𝓝 x) (qaNhds x) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
    Eventually.of_forall fun _ => le_refl (0 : ℝ)⟩

private lemma Rep.axis (h : Rep m p g f x) :
    (fun y => f (0, y)) =ᶠ[𝓝 x] fun y => g (p 0, y) := by
  simpa only [EventuallyEq, Complex.ofReal_zero] using axis_t.eventually h.eq

private lemma analyticAxis (hf : QA m f x) : AnalyticAt ℝ (fun y => f (0, y)) x := by
  obtain ⟨_, _, _, _, p, g, h⟩ := get hf
  refine AnalyticAt.congr ?_ h.axis.symm
  exact h.hol.fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

variable [CompleteSpace F]

private lemma nearby (hf : QA m f x) : ∀ᶠ y in 𝓝 x, QA m f y := by
  obtain ⟨_, _, _, _, p, g, h⟩ := get hf
  filter_upwards [axis_t.eventually (eventually_eventually_nhdsWithin.mpr h.eq),
    ((continuous_const.prodMk continuous_id).tendsto x).eventually h.hol.eventually_analyticAt]
    with y he ha using Rep.qa ⟨h.path, ha, he⟩

private lemma positive (hf : QA m f x) :
    ∀ᶠ t in 𝓝 ((0 : ℝ), x), 0 < t.1 → AnalyticAt ℝ f t := by
  obtain ⟨_, _, _, _, p, g, h⟩ := get hf
  filter_upwards [(eventually_nhdsWithin_iff.mp h.eq).eventually_nhds,
    eventually_nhdsWithin_iff.mp (h.limit.eventually h.hol.eventually_analyticAt),
    (continuous_fst.tendsto _).eventually (eventually_nhdsWithin_iff.mp h.path.analytic)]
    with t he hg hp ht
  have ha : AnalyticAt ℝ (fun s => g (p s.1, s.2)) t :=
    (hg ht.le).fun_comp_of_eq
      (((hp ht).restrictScalars.fun_comp_of_eq
        ((Complex.ofRealCLM.analyticAt _).fun_comp analyticAt_fst) rfl).prod analyticAt_snd) rfl
  apply ha.congr
  filter_upwards [he, (continuous_fst.tendsto t).eventually (le_mem_nhds ht)]
    with _ he ht using (he ht).symm

private lemma uniqueLine (hf : QA m f x)
    (hn : ∀ n : ℕ, (fun t => f (t, x)) =O[𝓝[>] (0 : ℝ)] fun t => t ^ n) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), f (t, x) = 0 := by
  obtain ⟨_, _, _, _, p, g, h⟩ := get hf
  obtain ⟨q, hq, he⟩ := h.path.realify
  let k := Cplx.extend (fun b => g (b, x))
  have hk : AnalyticAt ℂ k (q 0) := by
    have h0 := he 0
    rw [Complex.ofReal_zero] at h0
    rw [h0]
    exact AnalyticAt.extend (h.hol.fun_comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have he' : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), k (q t) = Cplx.ofReal (f (t, x)) := by
    filter_upwards [pair_t.eventually h.eq] with t h
    rw [h, he]
    exact Cplx.extend_ofReal _ _
  have hf' : Flat (fun z => k (q z)) := by
    intro n
    obtain ⟨C, hC⟩ := (hn n).bound
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC, he'.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with t hc he
    rwa [he, Cplx.norm_ofReal]
  filter_upwards [he', (hq.post hk).unique hf'] with t he h0 using
    congrArg Cplx.re (he.symm.trans h0)

private lemma unique (hf : QA m f x)
    (hn : ∀ᶠ y in 𝓝 x, ∀ n : ℕ, (fun t => f (t, y)) =O[𝓝[>] (0 : ℝ)] fun t => t ^ n) :
    f =ᶠ[qaNhds x] 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (positive hf)
  filter_upwards [snd_t.eventually (nearby hf), snd_t.eventually hn, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds _ hr)] with ⟨t, y⟩ hy hn ht hm
  have h0 := uniqueLine hy hn
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht
  · exact h0.self_of_nhdsWithin self_mem_Ici
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hm
  let s := Ioi 0 ∩ ball (0 : ℝ) r
  have ha : AnalyticOnNhd ℝ (fun t => f (t, y)) s := fun t hst =>
    (h (show dist (t, y) (0, x) < r from max_lt hst.2 hm.2) hst.1).fun_comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have ee : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ s ∧ (fun t => f (t, y)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hr),
      nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp h0).eventually_nhds] with z hz hr he
    exact ⟨⟨hz, hr⟩, (he.and (le_mem_nhds hz)).mono fun _ a => a.1 a.2⟩
  obtain ⟨z, hz, he⟩ := ee.exists
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((convex_Ioi 0).inter (convex_ball _ _)).isPreconnected hz he (show t ∈ s from ⟨ht, hm.1⟩)

private lemma derivative (hf : QA m f x) :
    QA m (fun t => fderiv ℝ (fun y => f (t.1, y)) t.2) x := by
  obtain ⟨B, _, _, _, p, g, h⟩ := get hf
  refine ⟨B, _, _, inferInstance, p, fun t => fderiv ℝ (fun y => g (t.1, y)) t.2, h.path, ?_, ?_⟩
  · apply ContDiffAt.analyticAt
    refine ContDiffAt.fderiv_succ ?_ contDiffAt_snd
    exact h.hol.contDiffAt.comp (f := fun v : (B × E) × E => (v.1.1, v.2)) ((p 0, x), x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  · filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp h.eq).eventually_nhds,
      self_mem_nhdsWithin] with t he ht
    apply EventuallyEq.fderiv_eq
    filter_upwards [((continuous_const (y := t.1)).prodMk continuous_id).continuousAt.eventually he]
      with y hy using hy ht

private lemma Path.divide [CompleteSpace B] (hp : Path m p) :
    ∃ q, Path m q ∧ ∀ t : ℝ, t • q t = p t - p 0 := by
  obtain ⟨a, ha, q, hq, he⟩ := hp.divide'
  refine ⟨fun z => (a : ℂ)⁻¹ • q z, hq.post (analyticAt_const.smul analyticAt_id), ?_⟩
  intro t
  rw [← Complex.coe_smul, smul_comm, he, inv_smul_smul₀]
  exact_mod_cast ha.ne'

private lemma divide (hf : QA m f x) :
    ∃ g : ℝ × E → F, QA m g x ∧ ∀ᶠ t in qaNhds x, f t - f (0, t.2) = t.1 • g t := by
  obtain ⟨B, _, _, _, p, g, h⟩ := get hf
  obtain ⟨q, hq, he⟩ := h.path.divide
  let k (s : (B × B) × E) := secantL g (p 0, s.2) (s.1.1, s.2) (s.1.2, 0)
  have hg := h.hol.contDiffAt (n := ⊤)
  refine ⟨_, ⟨B × B, _, _, inferInstance, _, k, h.path.prod hq, ?_, EventuallyEq.rfl⟩, ?_⟩
  · apply ContDiffAt.analyticAt
    refine ContDiffAt.clm_apply ?_ (contDiffAt_fst.snd.prodMk contDiffAt_const)
    exact (ContDiffAt.secantL hg le_top).comp
      (f := fun s : (B × B) × E => ((p 0, s.2), (s.1.1, s.2))) ((p 0, q 0), x)
      ((contDiffAt_const.prodMk contDiffAt_snd).prodMk (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  · filter_upwards [h.eq, snd_t.eventually h.axis,
      ((tendsto_const_nhds.prodMk_nhds snd_t).prodMk_nhds h.limit).eventually
        (ContDiffAt.eventually_secantL_apply hg (by simp))] with t hf hx hs
    change _ = _ • secantL g (p 0, t.2) (p t.1, t.2) (q t.1, 0)
    rw [hf, hx, ← hs, ← map_smul]
    simp only [Prod.smul_mk, Prod.mk_sub_mk, he, smul_zero, sub_self]

private lemma invert [CompleteSpace G] {l : F →L[ℝ] G} (h : Function.Bijective l) :
    l.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective l (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2), rfl⟩

private lemma implicitFn [CompleteSpace E] [CompleteSpace G]
    {f : ℝ × (E × F) → G} {g : ℝ × E → F}
    (hf : QA m f (x, g (0, x)))
    (hi : Function.Bijective (fderiv ℝ (fun y => f (0, x, y)) (g (0, x))))
    (hc : ContinuousWithinAt g {p | 0 ≤ p.1} (0, x))
    (he : ∀ᶠ t in qaNhds x, f (t.1, t.2, g t) = 0) : QA m g x := by
  let y := g (0, x)
  obtain ⟨B, _, _, _, p, f', h⟩ := get hf
  let k (s : (B × E) × F) := f' (s.1.1, s.1.2, s.2)
  have hk : ContDiffAt ℝ ⊤ k ((p 0, x), y) :=
    h.hol.contDiffAt.comp (f := fun s : (B × E) × F => (s.1.1, s.1.2, s.2)) ((p 0, x), y)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  have ek : k ((p 0, x), y) = 0 := h.value.symm.trans (he.self_of_nhdsWithin (le_refl (0 : ℝ)))
  have ik : (fderiv ℝ (fun z => k ((p 0, x), z)) y).IsInvertible := by
    have hax : (fun z => f (0, x, z)) =ᶠ[𝓝 y] fun z => k ((p 0, x), z) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.axis
    rw [← hax.fderiv_eq]
    exact invert hi
  obtain ⟨g', _, hg', _, hu⟩ := OAI.MathematicalPhysics.NewtonianGravity.exists_implicit hk (by simp)
    ek ik
  refine ⟨B, _, _, inferInstance, p, g', h.path, hg'.analyticAt, ?_⟩
  have ht : Tendsto (fun t => (t.1, t.2, g t)) (qaNhds x) (qaNhds (x, y)) :=
    (continuousWithinAt_fst.prodMk (continuousWithinAt_snd.prodMk hc)).tendsto_nhdsWithin
      (fun _ h => h)
  filter_upwards [he, ht.eventually h.eq,
    (((h.path.tendsto.comp fst_t).prodMk_nhds snd_t).prodMk_nhds hc).eventually hu]
    with t he hf hu using (hu.mp (hf.symm.trans he)).symm

/-- The sectorial quasianalytic calculus. -/
public theorem laws : QALaws where
  index := index
  congr := congrQA
  eventually := nearby
  continuousWithinAt := continuous
  analyticAt := analyticAxis
  analytic_pos := positive
  of_analyticAt := regular
  prodMk := product
  comp := comp
  analytic_comp := post
  fderiv := derivative
  divide := divide
  ramify := ramify
  implicit := implicitFn
  unique_line := uniqueLine
  unique := unique

end OAI.MathematicalPhysics.NewtonianGravity.Two.Watson
