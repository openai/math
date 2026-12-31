module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Capsule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.JP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell

open scoped Names

open_stabilization_methods

/-!
# Shell analysis: pulse estimates

Each active page of tape lives on a shell at the angular scale.
Work after zoom at that scale. For one page we need not even
assume page support; we are just looking where it would be active.

We recover uniform estimates *without* a large-time (or log)
loss by scaling variation of the rates alongside variation of
spatial coordinates. This lets us work with estimates jointly in
all variables — even the tape itself can depend on parameters.

`Fund.jet` is the main estimate (also error from leading JP);
`Fund.emit_jet` for the Eulerian field without zoom. Both are
off the ray, on regions of local finiteness (`box_germ`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

/-! ## Some estimation tools -/

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {B : Budget} {z : Hy Z}

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a : Hy ℝ} {f : Hy (Z → E)} {g : Hy (Z → F)}

/-- Jet bound (`1 ≤ n`) for possibly unbounded coordinates. -/
def Step (B : Budget) (f : Hy (Z → E)) (z : Hy Z) :=
  AllJetAt B 1 (fun y => f y - f z) z

namespace Step

lemma run (hf : Step B f z) {g : Hy (E → F)} (hg : AllJetAt B a g (f z)) :
    AllJetAt B a (fun y => g (f y)) z :=
  hg.comp_centered hf

lemma run_jet (hf : Step B f z) {g : Hy (E → F)} {k : ℕ} (hg : JetAt B k a g (f z)) :
    JetAt B k a (fun y => g (f y)) z :=
  hg.comp_centered (hf k) (.const _)

lemma id : Step B (fun y => y) z := by
  have h : AllJetAt B 1 (fun y => -z + y) z :=
    AllJetAt.comp_add_left (-z) (f := fun y => y) (.id (by simp; exact .zero))
  exact h.congr (.of_forall (.of_forall fun _ => by change _ - z = _; rw [sub_eq_add_neg, add_comm]))

lemma of_jet (hf : AllJetAt B 1 f z) : Step B f z := hf.sub (.const hf.val)

lemma jet (hf : Step B f z) (hv : ‖f z‖ ≲[B] 1) : AllJetAt B 1 f z :=
  hf.run (.id hv)

lemma prod (hf : Step B f z) (hg : Step B g z) : Step B (fun y => (f y, g y)) z :=
  AllJetAt.prodMk hf hg

lemma fst {f : Hy (Z → E × F)} (h : Step B f z) : Step B (fun y => (f y).1) z :=
  AllJetAt.fst h

lemma snd {f : Hy (Z → E × F)} (h : Step B f z) : Step B (fun y => (f y).2) z :=
  AllJetAt.snd h

lemma map (L : E →L[ℝ] F) (hf : Step B f z) : Step B (fun y => L (f y)) z := by
  unfold Step
  simp_rw [← map_sub]
  exact AllJetAt.map L hf

lemma const (c : Hy E) : Step B (fun _ => c) z := by
  simp only [Step, sub_self]
  exact .zero

lemma add {g : Hy (Z → E)} (hf : Step B f z) (hg : Step B g z) :
    Step B (fun y => f y + g y) z :=
  (AllJetAt.add hf hg).congr (.of_forall (.of_forall fun _ => add_sub_add_comm ..))

lemma apply {n : ℕ} {f : Hy (Z → V n)} (hf : Step B f z) (i : Fin n) :
    Step B (fun y => f y i) z :=
  AllJetAt.apply hf i

lemma neg (hf : Step B f z) : Step B (fun y => -f y) z :=
  (AllJetAt.neg hf).congr (.of_forall (.of_forall fun _ => by dsimp only; abel))

lemma smooth {g : E → F} (hf : Step B f z) (hg : ContDiff ℝ ∞ g) :
    AllJetAt B 1 (fun y => g (f y - f z)) z :=
  AllJetAt.comp_left hf (by
    simp only [sub_self]
    exact AllJetAt.of_near hg.contDiffAt (.const 0))

lemma rexp {f : Hy (Z → ℝ)} (hf : Step B f z) :
    AllJetAt B (Real.exp (f z)) (fun y => Real.exp (f y)) z := by
  apply (((hf.smooth Real.contDiff_exp).const_smul (.rfl (x := Real.exp (f z)))).mono
    (.mul_right .rfl .rfl)).congr
  exact .of_forall (.of_forall fun _ => by simp [← Real.exp_add])

lemma rotate {f : Hy (Z → ℝ)} (hf : Step B f z) :
    AllJetAt B 1 (fun y => Rotate.R (f y)) z := by
  have hg : ‖Rotate.R (f z)‖ ≲[B] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (Rotate.norm_R_le _))
  apply (((hf.smooth Rotate.contDiff_R).bilinear matrixMulB (.const hg)).mono
    (.mul_left .rfl .rfl)).congr
  exact .of_forall (.of_forall fun _ => by simp [matrixMulB_apply, ← Rotate.R_add])

end Step

lemma jet_right {f : Hy (E × F → G)} {x : Hy (E × F)}
    (hf : AllJetAt B a f x) :
    AllJetAt B a (fun p => fderiv ℝ (fun y => f (p.1, y)) p.2) x := by
  let L : F →L[ℝ] E × F := .inr ..
  let K : (E × F →L[ℝ] G) →L[ℝ] (F →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ _ _ _).flip L
  apply (hf.fderiv.map K).congr
  filter_upwards [(hf 1).cd] with _ h
  filter_upwards [h.eventually (by simp)] with p hp
  exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp p.2
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).fderiv

end

section
variable {a b x y : Hy ℝ}

lemma power (h : x ≲ y) (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (ha : a ≲ 1) (ha' : Ev (0 ≤ a)) :
    x ^ a ≲ y ^ a := by
  obtain ⟨C, -, h⟩ := h
  obtain ⟨D, d⟩ := bound_one_iff.mp ha
  refine ⟨max C 1 ^ D, Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _, ?_⟩
  filter_upwards [hx, hy, ha', h, d] with _ hx hy ha h d
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
  rw [abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg (Real.rpow_nonneg hy _)]
  apply (Real.rpow_le_rpow hx (h.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hy)) ha).trans
  rw [Real.mul_rpow (le_max_of_le_right zero_le_one) hy]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (le_max_right ..) ((le_abs_self _).trans d))
    (Real.rpow_nonneg hy _)

lemma power_one (h : x ≲ 1) (hx : Ev (0 ≤ x)) (ha : a ≲ 1) (ha' : Ev (0 ≤ a)) :
    x ^ a ≲ 1 := by
  simpa using power h hx (.of_forall zero_le_one) ha ha'

lemma power_mono (h : x ≲ 1) (hx : Ev (0 < x)) (ha : a ≲ 1) (hb : b ≲ 1)
    (hle : Ev (b ≤ a)) : x ^ a ≲ x ^ b := by
  have h' := (power_one h (hx.mono le_of_lt) (ha.sub hb) (hle.mono sub_nonneg.mpr)).mul
    (Bound.refl (x ^ b))
  simp only [one_mul] at h'
  refine .trans (.of_ev_eq ?_) h'
  filter_upwards [hx] with _ hx
  rw [← Real.rpow_add hx, sub_add_cancel]

lemma power_same (h : x ≐ y) (hx : Ev (0 < x)) (hy : Ev (0 < y)) (ha : a ≲ 1) :
    x ^ a ≐ y ^ a := by
  by_cases he : Ev (0 ≤ a)
  · exact ⟨power h.1 (hx.mono le_of_lt) (hy.mono le_of_lt) ha he,
      power h.2 (hy.mono le_of_lt) (hx.mono le_of_lt) ha he⟩
  have he : Ev (0 ≤ -a) := (ev_not.mpr he).mono (fun t => neg_nonneg.mpr (le_of_not_ge t))
  have h' : x ^ (-a) ≐ y ^ (-a) := ⟨power h.1 (hx.mono le_of_lt) (hy.mono le_of_lt) ha.neg he,
    power h.2 (hy.mono le_of_lt) (hx.mono le_of_lt) ha.neg he⟩
  refine .trans (.of_ev_eq ?_) (h'.inv.trans (.of_ev_eq ?_))
  · filter_upwards [hx] with _ hx
    rw [Real.rpow_neg hx.le, inv_inv]
  · filter_upwards [hy] with _ hy
    rw [Real.rpow_neg hy.le, inv_inv]

variable {E : Type} [NormedAddCommGroup E] {x : Hy E}

lemma limit [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ p, Near (𝓝 p) x := by
  obtain ⟨_, h⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (h.mono fun e => (le_abs_self _).trans e)

lemma limited {p : E} (h : Near (𝓝 p) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, -, t⟩ := h.bounded
  exact bound_one_iff.mpr ⟨C, by simpa using t.mono le_of_lt⟩

lemma unit_of_near {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) (ha : a ≠ 0) : 1 ≲ x := by
  have ha := half_pos (norm_pos_iff.mpr ha)
  refine ⟨_, inv_pos.mpr ha, ?_⟩
  filter_upwards [(Near.const _).ev_lt hx.norm (half_lt_self (by linarith))] with _ h
  simpa using (le_inv_mul_iff₀ ha).mpr (by simpa using h.le :
    (‖a‖ / 2) * |(1 : ℝ)| ≤ |x|)

lemma limited_real {p : ℝ} {x : Hy ℝ} (h : Near (𝓝 p) x) : x ≲ 1 :=
  Bound.trans (.of_abs_le (.of_forall (by simp))) (limited h)

end

lemma jet_page {p : Hy (Z → Page)} {y : Hy (V 3)} {a : Hy ℝ}
    (hp : AllJetAt B a (fun q => p q.1 q.2) (z, y)) (m : Multi) :
    AllJetAt B a (fun q => Dp m (p q.1) q.2) (z, y) := by
  induction m using Multi.induction with
  | zero => simpa using hp
  | step v i ih =>
    rw [add_comm v]
    simp_rw [Dp_add, Dp_unit, D1_apply]
    exact ((jet_right ih).clm_apply_const (.const _)).mono (.mul_left .rfl .rfl)

variable {θ : Turf}

section

/-! ## One page -/

abbrev shot (w : View θ) (x : V 4) : V 4 :=
  tx (x 0) (w.frame.X (sp x))

def shard (cut o : ℝ) (p : Page) (x : V 4) (w : View θ) :=
  flash θ cut o p (shot w x, w)

def gleam (o : ℝ) (p : Page) (x : V 4) (w : View θ) :=
  jp w.r o (fun _ => w.J) (Dv θ.L p) x

private def tailOp (w : View θ) (d : ℝ) :=
  w.r.moveIn d w.q.wave.amend

lemma sp_unroll (r : Rates) (p : ℝ) (x : V 4) :
    sp (r.unroll p x) = r.dil (p - x 0) * sp x := by
  funext i
  rw [sp_apply, Rates.unroll_apply, Rates.dil4_succ]
  rfl

private theorem shard_eq (cut o : ℝ) (p : Page) (x : V 4) {w : View θ}
    (hw : w.Fine) :
    shard cut o p x w = mask cut (sp x) •
      (gleam o p x w + Real.exp (w.r.drift * (x 0 - o)) •
       (tailOp w (o - x 0)).act (Dv θ.L p) (sp (w.r.unroll o x))) := by
  have ev : w.r.vol (o - x 0) = Real.exp (w.r.drift * (x 0 - o)) := by
    rw [Rates.vol, ← Real.exp_mul, ← hw.bright.valid.κ_mul_m']
    congr 1
    ring
  have er : w.r.moveIn (o - x 0) (WOp.C w.J) =
      WOp.C (w.J * w.r.rot (x 0 - o)) := by
    rw [Rates.moveIn_def, WOp.scale_C, WOp.C_mul, neg_sub]
  simp only [shard, gleam, jp, flash, shot, View.strike, View.spot, hit, View.center,
    sp_tx, hw.ok.inv_X, tx_zero, map_add, er, WOp.act_add, WOp.act_C,
    LinearMap.add_apply, Rates.msg, sp_unroll, ev]
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_smul]
  rw [add_apply, Weyl.mat_apply, ← smul_add]
  rfl

end

/-- Inputs for a page-scale jet estimate. Delay times change of rates
bounded (in jets); spatial argument controlled in scaled coordinates. -/
structure Lit (B : Budget) (o : Hy ℝ) (x : Hy (Z → V 4))
    (w : Hy (Z → View θ)) (z : Hy Z) : Prop where
  valid : θ.Valid
  fine : ∃ v : View θ, v.Fine ∧ Near (𝓝 v) (w z)
  d : (w z).r.d o (x z 0) ≲ 1
  spatial : ‖sp (x z)‖ ≲ 1
  unroll : ‖(w z).r.dil (o - x z 0) * sp (x z)‖ ≲ 1
  space : Step B x z
  scaled : AllJetAt B 1 (fun y => (w z).r.dil (o - x z 0) * sp (x y)) z
  view : AllJetAt B 1 w z
  delay : Step B (fun y => (o - x z 0) • (w y).r) z

namespace Lit
open scoped SmoothBranching.Ultra.UPar

variable {o : Hy ℝ} {x : Hy (Z → V 4)} {w : Hy (Z → View θ)}
    (h : Lit B o x w z)

include h

lemma fine_ev : Ev (w z).Fine := by
  obtain ⟨_, hv, hw⟩ := h.fine
  exact hw.ev hv.eventually

private lemma clock : Step B (fun y => (o - x y 0) • (w y).r) z :=
  (((AllJetAt.neg (h.space.apply 0)).smul h.view.fst).mono (.mul_left .rfl .rfl) |>.add
    h.delay).congr (.of_forall (.of_forall fun _ => by dsimp only; module))

private lemma speed : Step B (fun y => (o - x y 0) • (w y).r.speed) z := by
  apply AllJetAt.pi
  intro i
  cases i using Fin.cases with
  | zero => exact h.clock.fst
  | succ i => exact h.clock.snd.fst.apply i

private lemma argument :
    AllJetAt B 1 (fun y => sp ((w y).r.unroll o (x y))) z := by
  simp_rw [sp_unroll]
  apply AllJetAt.pi
  intro i
  apply ((((h.speed.apply i).smooth Real.contDiff_exp).mul (h.scaled.apply i)).mono
    (.mul_left .rfl .rfl)).congr
  exact .of_forall (.of_forall fun _ => by
    simp [Rates.dil, ← mul_assoc, ← Real.exp_add])

private lemma rot :
    AllJetAt B 1 (fun y => (w y).r.rot (x y 0 - o)) z := by
  unfold Rates.rot
  apply Step.rotate
  have e (a b c : ℝ) : 2 * a * (b - c) = -((c - b) * a) + -((c - b) * a) := by ring
  simp_rw [e]
  exact h.clock.snd.snd.neg.add h.clock.snd.snd.neg

local notation "d₀" => Rates.d (View.r (w z)) o (x z 0)
local notation "weight" => (d₀ ^ Rates.m (View.r (w z)))
local notation "extra" => (d₀ ^ (0.47 * θ.α))

private lemma level :
    AllJetAt B weight (fun y => Real.exp ((w y).r.drift * (x y 0 - o))) z := by
  have s : Step B (fun y => (w y).r.drift * (x y 0 - o)) z := by
    have e (a b c d : ℝ) : (1 - (a + b) / 2) * (c - d) =
        (c + -d) + (1 / 2 : ℝ) * ((d - c) * a + (d - c) * b) := by ring
    simp_rw [Rates.drift, e]
    refine ((h.space.apply 0).add (.const _)).add ?_
    exact ((h.clock.snd.fst.apply 0).add (h.clock.snd.fst.apply 1)).map
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ..)
  refine s.rexp.mono (.of_ev_eq ?_)
  filter_upwards [h.fine_ev] with _ hf
  rw [Rates.d_eq, ← Real.exp_mul, mul_assoc, hf.bright.valid.κ_mul_m', mul_comm]

private lemma factor {m : Mono} (hm : Gain θ m) :
    AllJetAt B extra (fun y => (w y).r.moveFactor (o - x y 0) m) z := by
  let L : V 3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun a := m.gain a
    map_add' := Mono.add_gain m
    map_smul' := Mono.smul_gain m }
  have g : m.gain (w z).r.weight ≲ 1 := by
    obtain ⟨_, hv, hw⟩ := h.fine
    exact limited_real ((hw.fst.map_nhds (Rates.contDiffAt_weight (k := ∞)
      hv.bright.valid.κ_pos.ne').continuousAt).map_nhds L.continuous.continuousAt)
  apply (h.speed.map L).neg.rexp.mono
  change ((w z).r.moveFactor (o - x z 0) m) ≲[B] extra
  apply B.of_bound
  refine .trans (.of_ev_eq ?_) (power_mono h.d (.of_forall (Rates.d_pos ..)) g (.const _)
    (h.fine_ev.mono fun e => (hm _ e.bright.valid).1))
  filter_upwards [h.fine_ev] with _ hf
  rw [hf.bright.valid.moveFactor_eq, Rates.d_eq, ← Real.exp_mul, ← neg_mul, neg_sub]

private lemma coeff (m : Mono) :
    AllJetAt B extra (fun y => (tailOp (w y) (o - x y 0)).coeff m) z := by
  simp_rw [tailOp, Rates.coeff_moveIn, neg_sub]
  by_cases hm : Gain θ m
  · simp_rw [← View.amendL_apply]
    have ha := (h.view.map View.amendL).map (WOp.coeffL m)
    exact ((h.factor hm).smul ((ha.bilinear matrixMulB h.rot).mono
      (.mul_right .rfl .rfl))).mono (.mul_right .rfl .rfl)
  · simp_rw [fun p : WaveSlots θ => p.gain_amend.eq_zero hm, Matrix.zero_mul, smul_zero]
    exact .zero

variable {p : Hy (Z → Page)} {a : Hy ℝ}

private lemma tail
    (hp : AllJetAt B a (fun q => p q.1 q.2) (z, sp ((w z).r.unroll o (x z)))) :
    AllJetAt B (extra * a) (fun y =>
      (tailOp (w y) (o - x y 0)).act (Dv θ.L (p y)) (sp ((w y).r.unroll o (x y)))) z := by
  have hl : width θ ≤ θ.L := by
    unfold width N
    upar at h.valid.tower
  have depth (v : View θ) (d) : (tailOp v d).depth ≤ θ.L := by
    rw [tailOp, Rates.depth_moveIn]
    exact v.q.wave.depth_amend.trans hl
  simp_rw [WOp.act_eq_sum_box _ _ (depth _ _), sum_apply, Weyl.mat_apply]
  apply AllJetAt.sum
  intro m hm
  have hn := m.need_depth.trans (Mono.mem_box.mp hm)
  simp_rw [Mono.act_Dv hn, Xp_apply]
  have hs : ‖sp ((w z).r.unroll o (x z))‖ ≲ 1 := by simpa only [sp_unroll] using h.unroll
  obtain ⟨_, hy⟩ := limit hs
  have cd : ContDiff ℝ ∞ (Multi.eval m.p) := by unfold Multi.eval; fun_prop
  have he := h.argument.comp_left (.of_near cd.contDiffAt hy)
  have hv := (Step.id.prod (.of_jet h.argument)).run (jet_page hp (m.shift θ.L))
  exact (h.coeff m).bilinear mulVecB ((he.smul hv).mono (.mul_left .rfl .rfl))

private lemma mask_jet (cut : ℝ) :
    AllJetAt B 1 (fun y => mask cut (sp (x y))) z := by
  obtain ⟨_, hv⟩ := limit h.spatial
  exact (h.space.map (spCLM 3)).run (.of_near (mask_cd cut).contDiffAt hv)

private lemma sp_tiny (hd : Near (𝓝 0) d₀) : Near (𝓝 0) (sp (x z)) := by
  obtain ⟨v, hv, hw⟩ := h.fine
  have hr := hv.bright.valid
  have ht := hw.fst.map_nhds (Rates.contDiffAt_weight (k := ∞) hr.κ_pos.ne').continuousAt
  have hs : Near (𝓝 0) ((w z).r.scale d₀) := by
    refine near_pi.mpr fun i => ?_
    have hq : Near (𝓝 (0 ^ v.r.weight i)) (d₀ ^ (w z).r.weight i) :=
      (hd.prodMk (ht.apply i)).map_nhds
        (continuousAt_fst.rpow continuousAt_snd (.inr (hr.weight_pos i)))
    rw [Real.zero_rpow (hr.weight_pos i).ne'] at hq
    exact hq
  obtain ⟨u, hy⟩ := limit h.unroll
  have hg := hs.mul hy
  rw [zero_mul] at hg
  apply hg.congr
  filter_upwards [h.fine_ev] with _ hf
  rw [Rates.d_eq, hf.bright.valid.weights.scale_exp, ← mul_assoc,
    ← Rates.dil_add, sub_add_sub_cancel, sub_self, Rates.dil_zero, one_mul]

private lemma mask_extra {cut : ℝ} (hc : 0 < cut) :
    AllJetAt B extra (fun y => mask cut (sp (x y)) - 1) z := by
  obtain ⟨r, hr⟩ := limit (x := d₀) h.d.abs
  by_cases h0 : r = 0
  · subst r
    apply AllJetAt.zero.congr
    have hx := h.sp_tiny hr
    have gj := (h.space.map (spCLM 3)).jet (B.of_bound h.spatial)
    filter_upwards [hx.norm.ev_lt (.const (cut / 2)) (by simpa), (gj 1).cd] with _ hs cd
    have hct : ContinuousAt (fun y => sp (x y)) z := cd.continuousAt
    filter_upwards [hct.norm.eventually (gt_mem_nhds hs)] with _ hs
    exact sub_eq_zero.mpr (mask_one hc hs.le)
  have p0 := power_same ⟨h.d, unit_of_near hr h0⟩ (.of_forall (Rates.d_pos ..))
    (.of_forall one_pos) (.const (0.47 * θ.α))
  exact ((h.mask_jet cut).sub (.const (.const _))).mono
    (B.of_bound (by simpa using p0.2))

variable [TransportAPI]
    (hp : AllJetAt B a (fun q => p q.1 q.2) (z, sp ((w z).r.unroll o (x z))))

include hp

private lemma lead :
    AllJetAt B (weight * a) (fun y => gleam o (p y) (x y) (w y)) z := by
  obtain ⟨_, hv, hw⟩ := h.fine
  have hj := h.view.comp_left (.of_near (TransportAPI.smooth h.valid hv).cd_J hw)
  have hm := (h.level.smul h.rot).mono (.mul_right .rfl .rfl)
  have hv := (Step.id.prod (.of_jet h.argument)).run (jet_page hp (Pi.single 0 θ.L))
  exact (hj.bilinear mulVecB (hm.bilinear mulVecB hv)).mono (.mul_left .rfl .rfl)

variable {cut : ℝ}

lemma error (hc : 0 < cut) :
    AllJetAt B (extra * (weight * a)) (fun y =>
      shard cut o (p y) (x y) (w y) - gleam o (p y) (x y) (w y)) z := by
  have ma := (h.mask_extra hc).smul (h.lead hp)
  have mb := ((h.mask_jet cut).smul (h.level.smul (h.tail hp))).mono
    (.mul_left .rfl (.of_ev_eq (.of_forall (mul_left_comm ..))))
  apply (ma.add mb).congr
  filter_upwards [h.fine_ev, (h.view 1).cd] with _ hw cd
  filter_upwards [cd.continuousAt.eventually hw.eventually] with y hy
  rw [shard_eq _ _ _ _ hy, smul_add, sub_smul, one_smul]
  abel

lemma jet (hc : 0 < cut) :
    AllJetAt B (weight * a) (fun y => shard cut o (p y) (x y) (w y)) z := by
  have he : extra ≲ 1 := power_one h.d (.of_forall (Rates.d_pos ..).le)
    (.const _) (.of_forall (show (0 : ℝ) ≤ 0.47 * θ.α by unfold Turf.α; positivity))
  exact (((h.error hp hc).mono (.mul_left (B.of_bound he) .rfl)).add (h.lead hp)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

end Lit

/-! ## Reassembling shells

First localize to a **finite** sum on a neighborhood of all the
variables, even if the rates vary. -/

private lemma box_germ {x : V 4} (hx : sp x ≠ 0) {r : Rates}
    (hr : ∀ i, 0 < r.speed i) {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (q : ℤ → Prop)
    (hq : ∀ k : ℤ, sp (r.unroll (k * P) x) ∈ Page.box R → q k) :
    ∀ᶠ y : V 4 × Rates in 𝓝 (x, r), ∀ k : ℤ,
      sp (y.2.unroll (k * P) y.1) ∈ Page.box R → q k := by
  let l := 𝓝 (x, r)
  have s (i) : Continuous (fun y : V 4 × Rates => y.2.speed i) :=
    (continuous_apply i).comp
      ((Rates.contDiff_speed (k := ∞)).continuous.comp continuous_snd)
  have t (j) : Continuous (fun y : V 4 × Rates => y.1 j) :=
    (continuous_apply j).comp continuous_fst
  have early : ∀ᶠ z in l ×ˢ atBot, z.1.2.dil z.2 * sp z.1.1 ∉ Page.box R := by
    have hz : (0 : V 3) ∉ Page.box R :=
      fun e => (by simpa using e.1.1 : R⁻¹ ≤ 0).not_gt (inv_pos.mpr hR)
    apply Tendsto.eventually _ ((Page.isClosed_box R).isOpen_compl.mem_nhds hz)
    apply tendsto_pi_nhds.mpr
    intro i
    have g := Real.tendsto_exp_atBot.comp
      (tendsto_snd.atBot_mul_pos (hr i) (((s i).tendsto (x, r)).comp tendsto_fst))
    simpa using! g.mul (((t i.succ).tendsto _).comp tendsto_fst)
  have late : ∀ᶠ z in l ×ˢ atTop, z.1.2.dil z.2 * sp z.1.1 ∉ Page.box R := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i.succ ≠ 0 := not_forall.mp (fun e => hx (funext e))
    have hz : Tendsto (fun z => ‖(z.1.2.dil z.2 * sp z.1.1) i‖) (l ×ˢ atTop) atTop := by
      simp_rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (Rates.dil_pos ..).le]
      exact (Real.tendsto_exp_atTop.comp
        (tendsto_snd.atTop_mul_pos (hr i) (((s i).tendsto _).comp tendsto_fst))).atTop_mul_pos
        (norm_pos_iff.mpr hi) (((t i.succ).tendsto _).comp tendsto_fst).norm
    filter_upwards [hz.eventually (eventually_gt_atTop R)] with z e h
    exact e.not_ge ((norm_le_pi_norm _ _).trans (Page.norm_le_of_mem_box h))
  obtain ⟨_, a, _, ea, ea'⟩ := eventually_prod_iff.mp early
  obtain ⟨_, b, _, eb, eb'⟩ := eventually_prod_iff.mp late
  obtain ⟨A, hA⟩ := eventually_atBot.mp ea
  obtain ⟨D, hD⟩ := eventually_atTop.mp eb
  obtain ⟨j, hj⟩ := exists_int_lt ((A + x 0 - 1) / P)
  obtain ⟨m, hm⟩ := exists_int_gt ((D + x 0 + 1) / P)
  have mid : ∀ᶠ y in l, ∀ k ∈ Icc j m, sp (y.2.unroll (k * P) y.1) ∈ Page.box R → q k := by
    apply (eventually_all_finite (finite_Icc ..)).mpr
    intro k _
    by_cases hk : q k
    · exact .of_forall fun _ _ => hk
    have hc : Continuous (fun y : V 4 × Rates => sp (y.2.unroll (k * P) y.1)) := by
      simp_rw [sp_unroll]
      refine continuous_pi fun i => ?_
      exact ((((continuous_const.sub (t 0)).mul (s i)).rexp).mul (t i.succ))
    filter_upwards [hc.continuousAt.eventually ((Page.isClosed_box R).isOpen_compl.mem_nhds
      (show sp (r.unroll (k * P) x) ∉ _ from mt (hq k) hk))] with _ h h'
    exact (h h').elim
  filter_upwards [mid, a, b, (t 0).continuousAt.eventually (Ioo_mem_nhds
    (sub_one_lt (x 0)) (lt_add_one (x 0)))] with y g a b c k e
  refine g k ⟨?_, ?_⟩ e <;> rw [sp_unroll] at e
  · have hd : A < k * P - y.1 0 := lt_of_not_ge fun h => ea' a (hA _ h) e
    exact_mod_cast (hj.le.trans ((div_le_iff₀ hP).mpr (by linarith only [c.1, hd])) : (j : ℝ) ≤ k)
  · have hd : k * P - y.1 0 < D := lt_of_not_ge fun h => eb' b (hD _ h) e
    exact_mod_cast (le_trans ((le_div_iff₀ hP).mpr (by linarith only [c.2, hd])) hm.le : (k : ℝ) ≤ m)

abbrev Tape := ℤ → Page

section

variable (c : Capsule)

abbrev pulse [Engine] (p : Tape) (x : V 4) (w : View θ) :=
  emit θ c.cut c.P p (shot w x, w)

def lead (p : Tape) (x : V 4) (w : View θ) :=
  JP w.r c.P (fun _ => w.J) (fun k => Dv θ.L (p k)) x

def haze [Engine] (p : Tape) (x : V 4) (w : View θ) :=
  pulse c p x w - lead c p x w

structure Loaded (θ : Turf) (R : ℝ) (p : Tape) : Prop where
  fed : Fed θ c.P p
  box (k) : tsupport (p k) ⊆ Page.box R

structure On (x : V 4) (w : View θ) : Prop where
  valid : θ.Valid
  time : 0 < c.P
  well : w.Well c.cut
  central : ‖sp (shot w x)‖ < 0.6

structure Scan (R : ℝ) (n : ℤ) (I : Finset ℤ) (x : V 4) (w : View θ)
    : Prop extends On c x w where
  hits (k : ℤ) : sp (w.r.unroll (k * c.P) x) ∈ Page.box R → k - n ∈ I

variable {c} {R : ℝ} {n : ℤ} {I : Finset ℤ} {x : V 4} {w : View θ}

namespace On

lemma stay (h : On c x w) :
    ∀ᶠ y : V 4 × View θ in 𝓝 (x, w), On c y.1 y.2 := by
  have ha : ContDiffAt ℝ ∞ (fun y : V 4 × View θ => sp (shot y.2 y.1)) (x, w) := by
    simp only [shot, sp_tx]
    exact Slot.cd_X contDiffAt_snd.snd.fst.fst
      ((spCLM 3).contDiff.comp_contDiffAt _ contDiffAt_fst)
  filter_upwards [continuousAt_snd.eventually h.well.eventually,
    ha.continuousAt.norm.eventually (gt_mem_nhds h.central)] with _ hw hx
  exact ⟨h.valid, h.time, hw, hx⟩

lemma scan (h : On c x w) (hr : w.r = c.S.r)
    (hb : c.S.BoxRecords c.P R x n I) : Scan c R n I x w :=
  ⟨h, by rw [hr]; exact hb.germ.self_of_nhds⟩

lemma flash_zero [FlashAPI] (h : On c x w) {o : ℝ} {p : Page}
    (hs : sp (w.r.unroll o x) ∉ tsupport p) :
    flash θ c.cut o p =ᶠ[𝓝 (shot w x, w)] 0 :=
  FlashAPI.vanish h.valid _ _ h.well.toFine (by simpa only
    [shot, sp_tx, tx_zero, h.well.ok.inv_X, sp_unroll] using hs)

lemma gleam_zero {o : ℝ} {p : Page} (hs : sp (w.r.unroll o x) ∉ tsupport p) :
    gleam o p x w = 0 := by
  rw [gleam, jp, image_eq_zero_of_notMem_tsupport (fun e => hs (tsupport_Dv_subset _ _ e))]
  simp

end On

lemma Scan.stay (h : Scan c R n I x w) (hR : 0 < R) (hx : sp x ≠ 0) :
    ∀ᶠ y : V 4 × View θ in 𝓝 (x, w), Scan c R n I y.1 y.2 := by
  have g : ContinuousAt (fun y : V 4 × View θ => (y.1, y.2.r)) (x, w) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  filter_upwards [h.toOn.stay, g.eventually (box_germ hx h.well.bright.valid.speed_pos
    h.time hR _ h.hits)] with _ hw he
  exact ⟨hw, he⟩

variable {p : Tape} (h : Scan c R n I x w) (hp : Loaded c θ R p)
include h hp

lemma Scan.miss {k : ℤ} (hk : k - n ∉ I) :
    sp (w.r.unroll (k * c.P) x) ∉ tsupport (p k) :=
  fun e => hk (h.hits k (hp.box k e))

lemma Scan.lead_eq :
    lead c p x w = ∑ j ∈ I, gleam (↑(n + j) * c.P) (p (n + j)) x w :=
  sum_offsets (f := fun k => gleam (k * c.P) (p k) x w)
    (fun _ hk => On.gleam_zero (h.miss hp hk))

variable [Engine] [EmitAPI] [FlashAPI]

lemma Scan.pulse_eq :
    pulse c p x w = ∑ j ∈ I, shard c.cut (↑(n + j) * c.P) (p (n + j)) x w := by
  rw [pulse, ← (EmitAPI.sum h.valid h.time hp.fed h.central.le h.well).1.tsum_eq]
  exact sum_offsets (fun _ hk => (h.toOn.flash_zero (h.miss hp hk)).self_of_nhds)

end

/-! ## Pulse estimates -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Hall (θ : Turf) (U : Hy (Set X)) (c : Hy Capsule) : Prop where
  valid : θ.Valid
  openU : Ev (IsOpen U)
  sector : WValid c.S
  period : ∃ P : ℝ, 0 < P ∧ Ev (c.P = P)
  cut : ∃ R : ℝ, 0 < R ∧ Ev (c.cut = R)

/-- Tape loaded near an observer. A loss exponent `l` allows
growth from the observation time to a later page. -/
structure Fund (θ : Turf) (B : Budget) (U : Hy (Set X)) (c : Hy Capsule)
    (A : Hy (ℝ → ℝ)) (l : Hy ℝ) (f : Hy (X → Tape)) : Prop where
  loss : l ≲ 1
  load : ∃ R : ℝ, 0 < R ∧ Ev (∀ p ∈ U, Loaded c θ R (f p))
  clears : Ev (∀ p ∈ U, ∀ k, Clears c.S.r c.S.lo (f p k))
  page (p : Hy X) : Ev (p ∈ U) → ∀ (k : Hy ℤ) (t : Hy ℝ),
    c.S.r.d (k * c.P) t ≲ 1 → ∀ y : Hy (V 3),
    AllJetAt B (A t * c.S.r.d (k * c.P) t ^ (-l))
      (fun q => f q.1 k q.2) (p, y)

/-- Where the pulse is sampled. -/
structure Spot (c : Hy Capsule) (x : Hy (V 4)) (w : Hy (View θ)) : Prop where
  active : Ev (On c x w)
  fine : ∃ v : View θ, v.Fine ∧ Near (𝓝 v) w
  rates : Ev (w.r = c.S.r)

/-- Allowed positive scales off the ray. We only need
comparability with radius in the region supporting pages. -/
structure Scale (S : Hy Sector) (x : Hy (V 4)) (s : Hy ℝ) : Prop where
  ne : Ev (sp x ≠ 0)
  pos : Ev (0 < s)
  limited : s ≲ 1
  fits : sp x 0 ≲ S.ρ (sp x) → s ≐ S.ρ (sp x)

def pan (c : Capsule) (x : V 4) (s : ℝ) (y : V 4) :=
  x + c.S.r.scale4 s * y

def hear (w : View θ) (s : ℝ) (v : View θ) :=
  w + ((s • v.r, v.2) : View θ)

@[simp] lemma pan_zero (c x s) : pan c x s 0 = x := by simp [pan]
@[simp] lemma hear_zero (w : View θ) (s) : hear w s 0 = w := by simp [hear, View.r]

/-- Active-page data at a spot. -/
structure Cued (c : Hy Capsule) (x : Hy (V 4)) (s o : Hy ℝ) : Prop where
  d : c.S.r.d o (x 0) ≐ s
  unroll : ‖sp (c.S.r.unroll o x)‖ ≲ 1

variable {U : Hy (Set X)} {c : Hy Capsule} {x : Hy (V 4)} {w : Hy (View θ)}
  {s : Hy ℝ}

lemma Spot.spatial (h : Spot c x w) : ‖sp x‖ ≲ 1 := by
  obtain ⟨v, hv, hw⟩ := h.fine
  obtain ⟨u, hu⟩ := exists_near_of_norm_le (h.active.mono fun e => e.central.le)
  have g : ContDiffAt ℝ ∞ (fun y : View θ × V 3 => y.1.frame.inv y.2) (v, u) :=
    Slot.cd_inv contDiffAt_fst.snd.fst.fst contDiffAt_snd hv.ok
  apply limited
  apply ((hw.prodMk hu).map_nhds g.continuousAt).congr
  filter_upwards [h.active] with _ e
  simp only [shot, sp_tx, e.well.ok.inv_X]

lemma Spot.m (h : Spot c x w) : c.lead ≲ 1 := by
  obtain ⟨v, hv, hw⟩ := h.fine
  exact limited_real ((hw.fst.congr h.rates).map_nhds
    (Rates.contDiffAt_m (k := ∞) hv.bright.valid.κ_pos.ne').continuousAt)

omit [NormedSpace ℝ X] in
lemma Hall.box (h : Hall θ U c) (hx : Ev (sp x ≠ 0))
    {R : ℝ} (hR : 0 < R) :
    ∃ I : Finset ℤ, Ev (c.S.BoxRecords c.P R x (c.S.pageBase c.P x) I) := by
  obtain ⟨_, hP, he⟩ := h.period
  obtain ⟨I, hI⟩ := h.sector.box_at hP hR hx
  exact ⟨I, (he.and hI).mono (fun h => by rw [h.1]; exact h.2)⟩

omit [NormedSpace ℝ X] in
lemma Hall.cued (h : Hall θ U c) (hs : Scale c.S x s)
    {R : ℝ} {I : Finset ℤ} (hb : Ev (c.S.BoxRecords c.P R x (c.S.pageBase c.P x) I))
    {j : ℤ} (hj : j ∈ I) :
    Cued c x s (↑(c.S.pageBase c.P x + j) * c.P) := by
  obtain ⟨_, hP, he⟩ := h.period
  let o : Hy ℝ := ↑(c.S.pageBase c.P x + j) * c.P
  have d : c.S.r.d o (x 0) ≐ c.S.ρ (sp x) :=
    .trans (.of_ev_eq (he.mono fun e => by unfold o; rw [e]))
      (h.sector.page_d hP (hb.mono fun e => e.pos _ hj) j)
  have u : ‖sp (c.S.r.unroll o x)‖ ≲ 1 :=
    bound_one_iff.mpr ⟨R, by
      simp only [abs_norm]
      exact hb.mono fun e => Page.norm_le_of_mem_box (e.box _ hj)⟩
  refine ⟨d.trans (hs.fits ?_).symm, u⟩
  have u0 : sp (c.S.r.unroll o x) 0 ≲ 1 :=
    .trans (.of_abs_le (.of_forall (by
      intro i
      rw [abs_norm]
      exact norm_le_pi_norm (sp (c.S.r.unroll o x)) 0))) u
  have ux := d.1.mul u0
  simp only [mul_one] at ux
  refine .trans (.of_ev_eq (.of_forall ?_)) ux
  intro i
  rw [sp_unroll, Rates.d, Pi.mul_apply, ← mul_assoc, Rates.dil, Rates.dil,
    ← Real.exp_add, ← add_mul, sub_add_sub_cancel, sub_self, zero_mul, Real.exp_zero, one_mul]

private lemma exp_cost (t : ℝ) : |(-t) * Real.exp t| ≤ 1 + Real.exp t * Real.exp t := by
  rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have h : |t| ≤ Real.exp (-t) + Real.exp t :=
    abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-t), Real.exp_pos t],
      by linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]⟩
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
  rw [add_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma delay_cost {S : Hy Sector} (h : WValid S) {o t : Hy ℝ}
    (hd : S.r.d o t ≲ 1) : (o - t) * S.r.d o t ≲ 1 := by
  have a : 1 + S.r.d o t * S.r.d o t ≲ 1 := .add .rfl (by simpa using hd.mul hd)
  have b := h.κ.2.mul (Bound.refl ((o - t) * S.r.d o t))
  simp only [one_mul] at b
  refine b.trans (.trans (.of_abs_le (.of_forall ?_)) a)
  intro i
  rw [← mul_assoc, mul_comm S.r.κ, ← neg_sub t o, neg_mul, Rates.d_eq]
  exact (exp_cost _).trans (le_abs_self _)

section
variable {S : Hy Sector} {r : Hy ℝ}

lemma power_small (hs : s ≲ 1) (hs' : Ev (0 ≤ s)) (hr : Ev (r ∈ Icc 0 1)) :
    s ^ r ≲ 1 :=
  power_one hs hs' (.of_le (hr.mono fun h => h.1) (hr.mono fun h => h.2))
    (hr.mono fun h => h.1)

lemma div_bound {a b : Hy ℝ} (h : a ≲ b) : a / b ≲ 1 := by
  obtain ⟨C, hc, h⟩ := h
  refine bound_one_iff.mpr ⟨C, ?_⟩
  filter_upwards [h] with _ h
  rcases eq_or_ne b 0 with hb | hb
  · simpa [hb] using hc.le
  rw [abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hb)).mpr h

private lemma lit_factor (h : WValid S) {o t : Hy ℝ} (hs : Ev (0 < s)) (hd : s ≲ S.r.d o t)
    (i : Fin 3) :
    S.r.dil (o - t) i * S.r.scale4 s i.succ ≲ 1 := by
  refine .trans (.of_ev_eq ?_) (power_small (div_bound hd)
    (hs.mono fun h => (div_pos h (Rates.d_pos ..)).le)
    (h.valid.mono fun h => h.weights.weight4 i.succ))
  filter_upwards [hs, h.valid] with _ hs h
  rw [← h.weights.scale_exp, ← neg_sub t o, neg_mul, Real.exp_neg, ← Rates.d_eq,
    Rates.scale_apply, Rates.scale4_apply, Rates.weight4_succ,
    Real.inv_rpow (Rates.d_pos ..).le, Real.div_rpow hs.le (Rates.d_pos ..).le,
    div_eq_mul_inv, mul_comm]

end

abbrev Drum (θ : Turf) (X : Type) := (X × V 4) × View θ

lemma Hall.lit (h : Hall θ U c) (hs : Scale c.S x s)
    (hw : Spot c x w) {o : Hy ℝ} (ho : Cued c x s o) (p : Hy X) :
    Lit B o (fun z : Drum θ X => pan c x s z.1.2)
      (fun z => hear w s z.2) ((p, 0), 0) := by
  have hy : AllJetAt B 1 (fun z : Drum θ X => z.1.2) ((p, 0), 0) :=
    Step.id.fst.snd.jet (by simp; exact .zero)
  have hv : AllJetAt B 1 (fun z : Drum θ X => z.2) ((p, 0), 0) :=
    Step.id.snd.jet (by simp; exact .zero)
  have hd := ho.d.1.trans hs.limited
  have hu : ‖w.r.dil (o - x 0) * sp x‖ ≲ 1 :=
    .trans (.of_ev_eq (by
      filter_upwards [hw.rates] with _ hr
      rw [hr, sp_unroll])) ho.unroll
  refine ⟨h.valid, by simpa using hw.fine, ?_, by simpa using hw.spatial,
    by simpa using hu, ?_, ?_, ?_, ?_⟩
  · simp only [hear_zero, pan_zero]
    refine .trans (.of_ev_eq ?_) hd
    filter_upwards [hw.rates] with _ hr
    rw [hr]
  · apply (Step.const x).add
    apply Step.of_jet
    apply AllJetAt.pi
    intro i
    have hi : c.S.r.scale4 s i ≲ 1 := by
      simp_rw [Rates.scale4_apply]
      exact power_small hs.limited (hs.pos.mono le_of_lt)
        (h.sector.valid.mono fun h => h.weights.weight4 i)
    exact ((hy.apply i).const_smul (B.of_bound hi)).mono (.mul_left .rfl .rfl)
  · simp only [hear_zero, pan_zero]
    have a : AllJetAt B 1 (fun z : Drum θ X =>
        w.r.dil (o - x 0) * sp (c.S.r.scale4 s * z.1.2)) ((p, 0), 0) := by
      apply AllJetAt.pi
      intro i
      simp_rw [Pi.mul_apply, sp_apply, Pi.mul_apply, ← mul_assoc]
      have g : w.r.dil (o - x 0) i * c.S.r.scale4 s i.succ ≲ 1 := by
        refine .trans (.of_ev_eq ?_) (lit_factor h.sector hs.pos ho.d.2 i)
        filter_upwards [hw.rates] with _ hr
        rw [hr]
      exact ((hy.apply i.succ).const_smul (B.of_bound g)).mono (.mul_left .rfl .rfl)
    exact ((AllJetAt.const (B.of_bound hu)).add a).congr
      (.of_forall (.of_forall fun _ => by dsimp only; rw [← mul_add]; rfl))
  · obtain ⟨_, -, hf⟩ := hw.fine
    exact (AllJetAt.const (B.of_bound (limited hf))).add
      (((hv.fst.const_smul (B.of_bound hs.limited)).mono (.mul_left .rfl .rfl)).prodMk hv.snd)
  · simp only [pan_zero, Step, hear_zero]
    have he := ((Bound.refl (o - x 0)).mul ho.d.2).trans (delay_cost h.sector hd)
    apply ((hv.fst.const_smul (B.of_bound he)).mono (.mul_left .rfl .rfl)).congr
    exact .of_forall (.of_forall fun _ => by simp [hear, View.r, smul_add, smul_smul])

/-- Two estimates: the pulse, and its error from leading order. -/
inductive Channel
  | full
  | error

def Channel.bonus (ch : Channel) (θ : Turf) : ℝ :=
  match ch with
  | .full => 0
  | .error => 0.47 * θ.α

private def single (ch : Channel) (cut o : ℝ) (p : Page) (x : V 4) (w : View θ) :=
  match ch with
  | .full => shard cut o p x w
  | .error => shard cut o p x w - gleam o p x w

variable (ch : Channel)

private lemma Lit.single_jet [TransportAPI]
    {o : Hy ℝ} {x : Hy (Z → V 4)} {w : Hy (Z → View θ)}
    {p : Hy (Z → Page)} {a : Hy ℝ}
    (h : Lit B o x w z)
    (hp : AllJetAt B a (fun q => p q.1 q.2) (z, sp ((w z).r.unroll o (x z))))
    {cut : ℝ} (hc : 0 < cut) :
    AllJetAt B
      (((w z).r.d o (x z 0)) ^ ((w z).r.m + ch.bonus θ) * a)
      (fun y => single ch cut o (p y) (x y) (w y)) z := by
  cases ch with
  | full => simpa only [Channel.bonus, add_zero] using! h.jet hp hc
  | error =>
    apply (h.error hp hc).mono
    exact .of_ev_eq (.of_forall (by
      intro i
      rw [Real.rpow_add (Rates.d_pos ..), mul_left_comm, ← mul_assoc]; rfl))

variable {A : Hy (ℝ → ℝ)} {l : Hy ℝ} {f : Hy (X → Tape)} {p : Hy X}

private lemma Fund.page_jet [TransportAPI]
    (g : Fund θ B U c A l f) (h : Hall θ U c)
    (hs : Scale c.S x s) (hw : Spot c x w) (hp : Ev (p ∈ U))
    {k : Hy ℤ} (ho : Cued c x s (k * c.P)) :
    AllJetAt B (A (x 0) * s ^ (c.lead + ch.bonus θ - l))
      (fun z : Drum θ X => single ch c.cut (k * c.P) (f z.1.1 k)
        (pan c x s z.1.2) (hear w s z.2)) ((p, 0), 0) := by
  obtain ⟨_, hc, he⟩ := h.cut
  have hj := g.page p hp k (x 0) (ho.d.1.trans hs.limited)
  have hs' := h.lit (B := B) hs hw ho p
  have r := hs'.single_jet ch (p := fun z => f z.1.1 k)
    ((Step.id.fst.fst.fst.prod Step.id.snd).run
      (g := fun q => f q.1 k q.2) (hj _)) hc
  simp only [hear_zero, pan_zero] at r
  apply (r.congr (he.mono fun e => by rw [e])).mono
  have pow := power_same ho.d (.of_forall (Rates.d_pos ..)) hs.pos
    ((hw.m.add (.const (ch.bonus θ))).sub g.loss)
  refine .trans (.of_ev_eq ?_) (.mul .rfl (B.of_bound pow.1))
  filter_upwards [hw.rates] with _ hr
  rw [hr, sub_eq_add_neg, Real.rpow_add (Rates.d_pos ..) _ (-l), mul_left_comm]

variable [Engine]

def total (c : Capsule) (p : Tape) (x : V 4) (w : View θ) :=
  match ch with
  | .full => pulse c p x w
  | .error => haze c p x w

variable [FlashAPI] [EmitAPI] [TransportAPI]

/-- All joint pulse jets off the ray. Vary even the rates
in the emitter itself; as with physical space, those variations
are scaled. -/
lemma Fund.jet
    (g : Fund θ B U c A l f) (h : Hall θ U c)
    (hs : Scale c.S x s) (hw : Spot c x w) (hp : Ev (p ∈ U)) :
    AllJetAt B (A (x 0) * s ^ (c.lead + ch.bonus θ - l))
      (fun z : Drum θ X => total ch c (f z.1.1) (pan c x s z.1.2) (hear w s z.2))
      ((p, 0), 0) := by
  obtain ⟨_, hR, hload⟩ := g.load
  obtain ⟨_, hb⟩ := h.box hs.ne hR
  apply (AllJetAt.sum (fun j hj => g.page_jet ch h hs hw hp (h.cued hs hb hj))).congr
  filter_upwards [hw.active, hw.rates, hb, hs.ne, hp, hload, h.openU]
    with _ hh hr hb hx hp hl hu
  have hz : Tendsto (fun z : Drum θ X => (pan c x s z.1.2, hear w s z.2))
      (𝓝 ((p, 0), 0)) (𝓝 (x, w)) := by
    have g : Continuous (fun z : Drum θ X => (pan c x s z.1.2, hear w s z.2)) := by
      unfold pan hear View.r
      fun_prop
    simpa using g.tendsto ((p, 0), 0)
  filter_upwards [hz.eventually ((hh.scan hr hb).stay hR hx),
    continuousAt_fst.fst.eventually (hu.mem_nhds hp)] with z hv hz
  cases ch with
  | full => exact hv.pulse_eq (hl _ hz)
  | error =>
    rw [total, haze, hv.pulse_eq (hl _ hz), hv.lead_eq (hl _ hz),
      ← Finset.sum_sub_distrib]
    rfl

section
omit [Engine] [FlashAPI] [EmitAPI] [TransportAPI]

lemma push_jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a d : Hy ℝ} {f : Hy (Z → E)} {g : Hy (E → F)} {k : ℕ}
    (hd : 1 ≲[B] d)
    (hf : JetAt B k d f z) (hg : JetAt B k a g (f z)) :
    JetAt B k (a * d ^ k) (fun y => g (f y)) z := by
  apply JetAt.of_bound (((Budget.Bound.const (k.factorial : ℝ)).mul_left hg.bound).mul
    ((hd.max hf.bound).pow k))
  filter_upwards [hf.cd, hg.cd] with _ hf hg
  exact ⟨hg.comp z hf, jnorm_comp hg hf⟩

def fast (s : ℝ) (v : View θ) : View θ := (s⁻¹ • v.r, v.2)

lemma hear_fast (w : View θ) {s : ℝ} (hs : 0 < s) (v : View θ) :
    hear w s (fast s v) = w + v := by
  simp [hear, fast, View.r, hs.ne']

lemma fast_jet (hs : 1 ≲[B] s⁻¹) {f : Hy (Z → View θ)} {a : Hy ℝ}
    (hf : AllJetAt B a f z) :
    AllJetAt B (s⁻¹ * a) (fun y => fast s (f y)) z :=
  (hf.fst.const_smul .rfl).prodMk (hf.snd.mono (by simpa using hs.mul (Budget.Bound.refl a)))

lemma Scale.one_inv {S : Hy Sector} (hs : Scale S x s) : 1 ≲ s⁻¹ := by
  simpa using hs.limited.inv_rev (hs.pos.mono ne_of_gt)

end

lemma Fund.unzoom (g : Fund θ B U c A l f) (h : Hall θ U c)
    (hs : Scale c.S x s) (hw : Spot c x w) (hp : Ev (p ∈ U)) (k : ℕ) :
    JetAt B k (A (x 0) * s ^ (c.lead + ch.bonus θ - l - k))
      (fun z : Drum θ X => total ch c (f z.1.1) z.1.2 z.2)
      ((p, x), w) := by
  let φ : Hy (Drum θ X → Drum θ X) := fun z =>
    ((z.1.1 - p, c.S.r.scale4 s⁻¹ * (z.1.2 - x)), fast s (z.2 - w))
  let a : Hy (Drum θ X) := ((p, 0), 0)
  let u : Hy (Drum θ X) := ((p, x), w)
  have j : Step B (fun z => z) u := Step.id
  have si := B.of_bound hs.one_inv
  have jf : AllJetAt B s⁻¹ φ u := by
    refine ((AllJetAt.mono j.fst.fst si).prodMk (.pi fun i => ?_)).prodMk
      ((fast_jet si j.snd).mono (.mul_right .rfl .rfl))
    refine (((AllJetAt.apply j.fst.snd i).const_smul ?_)).mono (.mul_right .rfl .rfl)
    apply B.of_bound
    have small := power_small hs.limited (hs.pos.mono le_of_lt)
      (r := 1 - c.S.r.weight4 i) (h.sector.valid.mono fun h =>
        ⟨sub_nonneg.mpr (h.weights.weight4 i).2, sub_le_self _ (h.weights.weight4 i).1⟩)
    have b := small.mul (Bound.refl s⁻¹)
    simp only [one_mul] at b
    refine .trans (.of_ev_eq ?_) b
    filter_upwards [hs.pos] with _ hs
    rw [Rates.scale4_apply, Real.inv_rpow hs.le, Real.rpow_sub hs, Real.rpow_one,
      div_eq_mul_inv, mul_comm s, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  have e : Ev (a = a + φ u) := .of_forall (by simp [φ, u, fast, View.r])
  have hh := push_jet si (jf k) (JetAt.comp_add_left a ((g.jet ch h hs hw hp k).congr_point e))
  refine (hh.congr ?_).mono (.of_ev_eq ?_)
  · filter_upwards [hs.pos] with _ hs
    refine .of_forall (fun z => ?_)
    simp only [φ, a, Prod.fst_add, Prod.snd_add, zero_add, hear_fast _ hs, add_sub_cancel]
    rw [pan, ← mul_assoc, ← Rates.scale4_mul _ hs.le (inv_nonneg.mpr hs.le),
      mul_inv_cancel₀ hs.ne', Rates.scale4_one, one_mul, add_sub_cancel]
  · filter_upwards [hs.pos] with _ hs
    rw [Real.rpow_sub hs _ (k : ℝ), Real.rpow_natCast, div_eq_mul_inv, mul_assoc, inv_pow]

def ear (w : View θ) (y : V 4) :=
  tx (y 0) (w.frame.inv (sp y))

omit [Engine] [FlashAPI] [EmitAPI] [TransportAPI] in
lemma Spot.ear_step (hw : Spot c x w) (p : Hy X) :
    Step B (fun z : Drum θ X => ear z.2 z.1.2) ((p, shot w x), w) := by
  obtain ⟨v, hv, h⟩ := hw.fine
  obtain ⟨u, hu⟩ := exists_near_of_norm_le (hw.active.mono fun e => e.central.le)
  have j : Step B (fun z : Drum θ X => z) ((p, shot w x), w) := Step.id
  have g : ContDiffAt ℝ ∞ (fun y : View θ × V 3 => y.1.frame.inv y.2) (v, u) :=
    Slot.cd_inv contDiffAt_fst.snd.fst.fst contDiffAt_snd hv.ok
  have a := (j.snd.prod (j.fst.snd.map (spCLM 3))).run (.of_near g (h.prodMk hu))
  apply AllJetAt.pi
  intro i
  cases i using Fin.cases with
  | zero => exact j.fst.snd.apply 0
  | succ i => exact (Step.of_jet a).apply i

lemma Fund.emit_jet (g : Fund θ B U c A l f) (h : Hall θ U c)
    (hs : Scale c.S x s) (hw : Spot c x w) (hp : Ev (p ∈ U)) (k : ℕ) :
    JetAt B k (A (x 0) * s ^ (c.lead - l - k))
      (fun z : Drum θ X => emit θ c.cut c.P (f z.1.1) (z.1.2, z.2))
      ((p, shot w x), w) := by
  have j := g.unzoom .full h hs hw hp k
  simp only [Channel.bonus, add_zero, total] at j
  have v := (Step.id.fst.fst.prod (hw.ear_step (B := B) p)).prod Step.id.snd
  apply (v.run_jet (j.congr_point ?_)).congr
  · filter_upwards [hw.active] with _ h
    filter_upwards [continuousAt_snd.eventually h.well.eventually] with z hz
    simp only [pulse, ear, shot, tx_zero, sp_tx, hz.ok.X_inv]
    rw [tx_sp]
  · filter_upwards [hw.active] with _ h
    simp only [ear, shot, tx_zero, sp_tx, h.well.ok.inv_X]
    rw [tx_sp]

/-! ## Shell scales

The polar scale with longitudinal coordinate included
is positive off the ray; it also controls ordinary distances. -/

section
omit [Engine] [FlashAPI] [EmitAPI] [TransportAPI]

def span (S : Sector) (x : V 4) := max |sp x 0| (S.ρ (sp x))

lemma span_nonneg (S x) : 0 ≤ span S x := le_max_of_le_left (abs_nonneg _)

lemma span_pos {S : Sector} (h : S.r.Weights) {x : V 4} (hx : sp x ≠ 0) :
    0 < span S x := by
  by_cases e : sp (sp x) = 0
  · apply lt_max_of_lt_left
    refine abs_pos.mpr (fun he => hx ?_)
    simpa [he, e] using (tx_sp (sp x)).symm
  · exact lt_max_of_lt_right (h.rho_pos e)

lemma span_small {S : Sector} (h : S.r.Weights) {x : V 4} (hx : sp x ≠ 0)
    (hx' : 2 * ‖sp x‖ ≤ 1) :
    span S x ≤ 2 * ‖sp x‖ := by
  apply max_le
  · exact (norm_le_pi_norm (sp x) 0).trans (by linarith [norm_nonneg (sp x)])
  let d := 2 * ‖sp x‖
  have hd : 0 < d := mul_pos (by norm_num) (norm_pos_iff.mpr hx)
  apply (h.rho_le_iff hd).mpr
  calc
    _ ≤ ∑ _ : Fin 2, (1 / 2 : ℝ) ^ 2 := ?_
    _ ≤ 1 := by norm_num
  apply Finset.sum_le_sum
  intro i _
  have p := Real.rpow_pos_of_pos hd (S.r.α i)
  have q := Real.self_le_rpow_of_le_one hd.le hx' (h.α i).2.le
  apply sq_le_sq.mpr
  rw [abs_div, abs_of_pos p, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), div_le_iff₀ p]
  exact (norm_le_pi_norm (sp x) i.succ).trans (by linarith)

lemma span_power {a : ℕ} {S : Sector} (h : S.r.Valid a) {x : V 4}
    (hx : sp x ≠ 0) (hle : span S x ≤ 1) :
    ‖sp x‖ ^ (a + 1) ≤ span S x := by
  let d := span S x
  have hd : 0 < d := span_pos h.weights hx
  have a1 : (1 : ℝ) ≤ ↑a + 1 := by simp
  let e := d ^ (↑a + 1 : ℝ)⁻¹
  have he : 0 < e := Real.rpow_pos_of_pos hd _
  have : ‖sp x‖ ≤ e := by
    apply (pi_norm_le_iff_of_nonneg he.le).mpr
    intro i
    cases i using Fin.cases with
    | zero =>
      exact le_trans (le_max_left |sp x 0| _) (Real.self_le_rpow_of_le_one hd.le hle
        (inv_le_one_of_one_le₀ a1))
    | succ i =>
      apply (h.weights.abs_le (sp (sp x)) i).trans
      apply (Real.rpow_le_rpow (h.weights.rho_nonneg _) (le_max_right ..)
        (h.α_pos i).le).trans
      apply Real.rpow_le_rpow_of_exponent_ge hd hle
      rw [← one_div, div_le_iff₀ (by positivity)]
      linarith [h.α_mul_a_add_one i, common_pos a]
  apply (pow_le_pow_left₀ (norm_nonneg _) this _).trans
  unfold e
  rw [← Real.rpow_mul_natCast hd.le, Nat.cast_add, Nat.cast_one,
    inv_mul_cancel₀ (by positivity), Real.rpow_one]

variable {S : Hy Sector}

lemma scale_span (hs : WValid S) (hx : Ev (sp x ≠ 0)) (hp : ‖sp x‖ ≲ 1) :
    Scale S x (span S x) where
  ne := hx
  pos := by
    filter_upwards [hs.valid, hx] with _ hs hx
    exact span_pos hs.weights hx
  limited := by
    obtain ⟨_, h⟩ := hs.exists_ref
    obtain ⟨_, hu⟩ := limit hp
    exact limited_real (((hu.apply 0).norm).max
      ((h.r.prodMk (hu.map_nhds (spCLM 2).continuous.continuousAt)).map_nhds
        (h.valid.weights.continuousAt_rho _)))
  fits hv := by
    have p := hs.valid.mono fun h => h.ρ_nonneg (sp x)
    refine ⟨.trans ?_ (hv.abs.add .rfl), .of_le p (.of_forall (le_max_right ..))⟩
    refine .of_le (.of_forall (span_nonneg ..)) ?_
    filter_upwards [p] with _ p
    exact max_le (le_add_of_nonneg_right p) (le_add_of_nonneg_left (abs_nonneg _))

lemma scale_band (hs : WValid S) (hx : Ev (x ∈ S.band)) : Scale S x (S.ρ (sp x)) where
  ne := by
    filter_upwards [hs.valid, hx] with _ h hx
    exact fun he => (h.weights.rho_pos_iff.mp (h.ρ_pos hx)) (by rw [he]; rfl)
  pos := (hs.valid.and hx).mono fun h => h.1.ρ_pos h.2
  limited := .of_le (hs.valid.mono fun h => h.ρ_nonneg _)
    ((hs.valid.and hx).mono fun h => (h.1.ρ_lt_one_band h.2).le)
  fits _ := .rfl

lemma span_control {a : ℕ} (hv : Ev (S.r.Valid a))
    (hx : Ev (sp x ≠ 0)) (hp : ‖sp x‖ ≲ 1) :
    ‖sp x‖ ^ (a + 1) ≲ span S x := by
  by_cases hl : Ev (span S x ≤ 1)
  · refine .of_le (.of_forall (pow_nonneg (norm_nonneg _) _)) ?_
    filter_upwards [hv, hx, hl] with _ hv hx hl
    exact span_power hv hx hl
  · exact (by simpa using hp.pow (a + 1) : ‖sp x‖ ^ (a + 1) ≲ 1).trans
      (.of_le (.of_forall zero_le_one) ((ev_not.mpr hl).mono le_of_not_ge))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Shell
