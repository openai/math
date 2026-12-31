module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGatePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneInterfaceSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitAccuracyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial.Serial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneCalm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

-- internal

/-!
# Phase comparison at the gates

Proof of the estimates.
In gate coordinates the phase has high accuracy
even in radians: Minkowski plane plus prescribed quadratic plus
a constant multiple of 2π (which can be huge). Key steps:

* Transport bound with no need to construct auxiliary transport flows (`carry`).
* `Session`: common assumptions, either end of duct.
* `slice`: label comparison on the gate time slice.
* `residual`: eikonal accuracy of nominal phase by chirp cancellation.
* `lag_bound`: transport the phase comparison off the slice.
* `label_error`: now velocities are close too, transport the label comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

-- begin internal

open scoped Accelerate
open Sill Filter

namespace GateCoherence
open StableAttractors.Extensions
open scoped Dominance EvRW VDom
/-! ### Local transport estimate -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma step {f : X 4 → E} {y v : X 4} {r s : ℝ}
    (df : DifferentiableAt ℝ f y) (small : ‖fderiv ℝ f y v‖ < r)
    (before : s < 1) :
    ∃ h : ℝ, 0 < h ∧ s + h ≤ 1 ∧ ‖f y‖ - ‖f (y + h • v)‖ < h * r := by
  have dh := df.along_line v
  obtain ⟨h, ⟨pos, hlt⟩, err⟩ := ((nhdsGT_basis 0).eventually_iff.mpr
    ⟨1 - s, by linarith only [before], fun _ h => (h : _ ∈ Set.Ioo 0 (1 - s))⟩ |>.and
    (dh.tendsto_slope_zero_right.norm.eventually (gt_mem_nhds small))).exists
  simp only [zero_add, zero_smul, add_zero,
    norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos pos] at err
  rw [inv_mul_lt_iff₀ pos, norm_sub_rev] at err
  have hs1 : s + h ≤ 1 := by linarith only [hlt]
  exact ⟨h, pos, hs1, (norm_sub_norm_le _ _).trans_lt err⟩

/-- A finite-speed cone bound. The transport direction may vary. -/
lemma cone {x : X 4} {t R b : ℝ} (hr : 0 ≤ R) {f : X 4 → E}
    (hyp : ∀ y, ‖y - x‖ ≤ R →
      (y 0 = t → ‖f y‖ ≤ b / 2) ∧ DifferentiableAt ℝ f y ∧
      ∃ v : X 4, ‖v‖ ≤ R ∧ v 0 = t - x 0 ∧ ‖fderiv ℝ f y v‖ < b / 2) :
    ‖f x‖ ≤ b := by
  let D := (Set.Icc 0 1 ×ˢ Metric.closedBall x R) ∩
    ({p : ℝ × X 4 | ‖p.2 - x‖ ≤ p.1 * R} ∩ {p | p.2 0 = x 0 + p.1 * (t - x 0)})
  let g (p : ℝ × X 4) := ‖f p.2‖ + p.1 * (b / 2)
  have hd : IsCompact D :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have hy {p} (hp : p ∈ D) : ‖p.2 - x‖ ≤ R := by rw [← dist_eq_norm]; exact hp.1.2
  have hg : ContinuousOn g D := fun p hp =>
    (((hyp _ (hy hp)).2.1.continuousAt.comp continuousAt_snd).norm.add
      (continuousAt_fst.mul continuousAt_const)).continuousWithinAt
  have hx : (0, x) ∈ D := by simp [D, hr]
  obtain ⟨⟨s, y⟩, hp, hm⟩ := hd.exists_isMaxOn ⟨_, hx⟩ hg
  obtain ⟨boundary, df, v, nr, vt, small⟩ := hyp y (hy (p := (s, y)) hp)
  have ⟨⟨⟨hs, hs'⟩, _⟩, n, e⟩ := hp
  simp only [Set.mem_ofPred_eq] at n e
  change s ≤ 1 at hs'
  rcases hs'.eq_or_lt with rfl | before
  · have w := boundary (by rw [e]; ring)
    have u := hm hx
    simp only [g, Set.mem_ofPred_eq] at u; linarith only [u, w]
  -- But at any earlier s, a short step along v contradicts maximality.
  obtain ⟨h, pos, hs1, err⟩ := step df small before
  have nm : ‖y + h • v - x‖ ≤ (s + h) * R := by
    rw [add_sub_right_comm, add_mul]
    refine (norm_add_le _ _).trans (add_le_add n ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos pos]
    exact mul_le_mul_of_nonneg_left nr pos.le
  have member : (s + h, y + h • v) ∈ D := by
    refine ⟨⟨⟨add_nonneg hs pos.le, hs1⟩, ?_⟩, nm, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact nm.trans (mul_le_of_le_one_left hr hs1)
    · change y 0 + h * v 0 = x 0 + (s + h) * _
      rw [e, vt]; ring
  have u := hm member
  simp only [g, Set.mem_ofPred_eq] at u
  linarith only [u, err]

variable [Epoch]

local notation "outer" => (-0.995 : ℝ)
local notation "cap₄" => (fun _ : Fin 4 => H.val)

/-- Open at the power scale. There's always room inside to run a local cone. -/
def Zone (s : ℋ Sill) (x : ℋ (X 4)) := ∃ q, q < outer ∧ H.Bd q (x - s.x)

variable {s : ℋ Sill} {x : ℋ (X 4)}

lemma Zone.bd (hx : Zone s x) : H.Bd outer (x - s.x) := by
  obtain ⟨_, q, hx⟩ := hx
  exact hx.mono q.le

lemma inner (hx : H.Bd (-0.996) (x - s.x)) : Zone s x := ⟨_, by norm_num, hx⟩

lemma restore {f : ℋ (X 4 → E)} {b : ℝ} (bp : b ≤ 0)
    (drift : ∀ ⦃x : ℋ (X 4)⦄, Zone s x → K.g.Drift ⊤ f x cap₄ 1)
    (value : ∀ ⦃x : ℋ (X 4)⦄, Zone s x → K.Bd b (f x))
    (hx : Zone s x) :
    K.g.Sym ⊤ f x cap₄ (K.val ^ b) := by
  have n : Ev (H.val ≠ 0) := by evt []; exact H.pos.ne'
  have enter (y : ℋ (X 4)) (h : K.g.Box cap₄ (y - x) 1) : Zone s y := by
    obtain ⟨q, qp, hx⟩ := hx
    have : K.g.Dom (y - x) (H.val⁻¹ * 1) := .pi (fun i => h.coord i n)
    exact ⟨max q (-1), max_lt qp (by norm_num),
      by vdom [hx, this, le_max_left q (-1), le_max_right q (-1)]⟩
  refine Gauge.renew_box (fun _ => n) ⟨-b, fun y h => ?_⟩
    (fun y h => (value (enter y h)).dom)
  have hy := enter y h
  exact ((drift hy).sym (by dominance only [value hy, bp])).mono (by dominance only)

/-- Propagate a bound from the horizontal slice and restore derivatives. -/
lemma carry {f : ℋ (X 4 → E)} {b : ℝ} (bp : b ≤ 0)
    (drift : ∀ ⦃x : ℋ (X 4)⦄, Zone s x → K.g.Drift ⊤ f x cap₄ 1)
    (slice : ∀ ⦃x : ℋ (X 4)⦄, Zone s x → Ev (x 0 = s.time) → K.Bd b (f x))
    (adv : ∀ ⦃x : ℋ (X 4)⦄, Zone s x → ∃ v : ℋ (X 4),
      K.Bd 0 v ∧ K.Lo 0 (v 0) ∧ K.Bd b (fderiv ℝ f x v))
    (hx : Zone s x) :
    K.g.Sym ⊤ f x cap₄ (K.val ^ b) := by
  refine restore bp drift ?_ hx
  rintro x ⟨q, qn, hx⟩
  obtain ⟨p, qp, pn⟩ := exists_between qn
  have dt : H.Bd q (s.time - x 0) := by
    change H.Bd q ((s.x - x) 0)
    have : H.Bd q (s.x - x) := by vdom [hx]
    exact fun c hc => (this c hc).mono fun h => (norm_le_pi_norm _ _).trans h
  intro c hc
  refine Ev.mono ?_ fun h => cone (x := x) (t := s.time)
    (show 0 ≤ H.val ^ p from Real.rpow_nonneg H.pos.le _) h
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun yx => ?_
  have hy : Zone s y := ⟨p, pn, by vdom [hx, yx, qp]⟩
  have df := (drift hy).uc.diff le_top
  obtain ⟨v, n, t, dv⟩ := adv hy
  refine Ev.and (Ev.imp_iff.mpr fun ht => ?_) (Ev.and df ?_)
  · dominance only [slice hy ht, hc]
  let r : ℋ ℝ := (s.time - x 0) / v 0
  have nr : Ev (‖r • v‖ ≤ H.val ^ p) := by unfold r; dominance only [dt, n, t, qp]
  have err : Ev (‖r • fderiv ℝ f y v‖ < K.val ^ c / 2) := by
    unfold r
    dominance only [dt, t, dv, qp, pn, hc]
  evt [nr, t.ne_zero, err] with n ne e
  refine ⟨_, n, div_mul_cancel₀ _ ne, ?_⟩
  rw [map_smul]; exact e

/-! ### Common gate assumptions -/

local notation "G" => (ER.tensor g0)

/-- The nominal chirp in physical units. -/
def addend [Cur] (c : Chirp) (y : X 3) : ℝ :=
  K.val⁻¹ * c.eval (H.val • y)

/-- Duct meeting gate, with accurate pose transfer for the affine label map `y ↦ Ay + o`. -/
structure Session (s : ℋ Sill) (L : ℋ Label) (c : ℋ Chirp)
    (d : ℋ Duct) (A : ℋ (Mat 3)) (o : ℋ (X 3)) : Prop where
  patch : Patch s G
  ready : Ready s G L c
  chirp {y : ℋ (X 3)} : ordinary.Dom y 1 →
    ordinary.Sym ⊤ (addend c) y 1 (K.val ^ (-1 + 2 * χ))
  clear : Duct.Clear d G z z
  radius : H.Lo outer d.radius
  gate : Gated d s
  matrix : K.Bd 0 A
  row : Ev (A 2 = Mat.one 3 2)
  offset : H.Bd outer o
  quant : Ev (∃ n : ℤ, K.val * o 2 = n * (2 * Real.pi))
  hit {y : ℋ (X 3)} : H.Bd outer y →
    K.Bd (-10) (Ray.flow G 0 d.birth s.time (d.launch y) -
      s.pose L c (A.mv y + o))

variable {L : ℋ Label} {c : ℋ Chirp}
  {d : ℋ Duct} {A : ℋ (Mat 3)} {o : ℋ (X 3)}
variable (h : Session s L c d A o)

lemma Zone.near (hx : Zone s x) : Near x s.x := by
  exact cv_zero_iff.mpr (by dominance only [hx.bd])

lemma Zone.wide (hx : Zone s x) : H.Bd (-0.7) (x - s.x) :=
  hx.bd.mono (by norm_num)

namespace Session
open scoped Price
include h
lemma halo (hx : Zone s x) :
    Duct.Inside d x ∧ H.Bd outer (d.back x - X.cons s.time 0) := by
  have diff : H.Bd outer (x - d.emb (X.cons s.time 0)) := by
    vdom [hx.bd, h.gate.center]
  obtain ⟨i, b⟩ := h.clear.halo (x := x) h.gate.visits (by dominance only [diff, h.radius])
  exact ⟨i, by dominance only [b, diff]⟩

lemma label_bound (hx : Zone s x) : H.Bd outer (d.labels x) := by
  have m := (halo h hx).2
  refine fun c hc => (m c hc).mono fun a => ?_
  simpa [Duct.labels, X.tail_sub] using! (X.norm_tail_le _).trans a

lemma sound (hx : Zone s x) : Duct.Sound d G (d.back x) (0.99 * a) (0.99 * a) := by
  obtain ⟨i, m⟩ := h.halo hx
  apply (h.gate.near i.here _).2
  refine Scale.Bd.mono (a := outer) ?_ (by norm_num)
  exact fun c hc => (m c hc).mono fun a => (norm_le_pi_norm _ 0).trans a

lemma chart (hx : Zone s x) : UCAt ⊤ d.back x := by
  evrw [← (h.halo hx).1.eq]
  exact (h.sound hx).back

lemma jac_back (hx : Zone s x) :
    K.g.Sym ⊤ (jac d.back) x cap₄ 1 := by
  evrw [← (h.halo hx).1.eq]
  exact (h.sound hx).jac_back.cost (fun _ => by dominance only)

lemma labels (hx : Zone s x) : K.g.Sym ⊤ d.labels x cap₄ 1 := by
  have back : K.g.Drift ⊤ d.back x cap₄ 1 :=
    .of_pd_top (h.chart hx) (fun i =>
      ((h.jac_back hx).tp.apply i).mono (by dominance only))
  refine Gauge.Drift.sym (Gauge.Drift.pi (fun i => back.apply i.succ)) ?_
  dominance only [h.label_bound hx]

/-! ### On the cylinder-time slice -/

lemma slice (hx : Zone s x) (ht : Ev (x 0 = s.time)) :
    K.Bd (-10) (A.mv (d.labels x) + o - s.nominal L c x) := by
  let y : ℋ (X 3) := A.mv (d.labels x) + o
  change K.Bd _ (y - _)
  have ym : H.Bd outer y := by
    have m : H.g.Dom A 1 := by dominance only [h.matrix]
    unfold y
    vdom [m.mv (h.label_bound hx).dom, h.offset]
  have yr : Cv y 0 := cv_zero_iff.mpr (by dominance only [ym])
  have pose : K.Bd (-10) (d.pose x - s.pose L c y) := by
    apply (h.hit (h.label_bound hx)).congr
    evt [(h.sound hx).works, (h.halo hx).1.eq, ht] with w e t
    have v := w.pose
    rw [Duct.cyl, e, t] at v
    exact congrArg (· - _) v.symm
  let pt : ℋ (X 4) := s.slice (s.position L c y)
  have near : K.Bd (-10) (x - pt) := by
    intro b hb
    evt [ht, pose b hb] with t e
    have e' : ‖X.tail x - s.position L c y‖ ≤ K.val ^ b := (le_max_left _ _).trans e
    unfold pt Sill.slice
    rw [← X.cons_tail x, ← X.cons_sub, X.norm_cons, t, sub_self, norm_zero]
    exact max_le (Real.rpow_nonneg K.pos.le _) e'
  have calm : Calm (s.nominal L c) x :=
    fun _ u => (h.ready.nominal (Near.trans u hx.near)).drift
  have np : Near pt x := cv_zero_iff.mpr (by vdom [near])
  have est := calm.lip np (r := ‖x - pt‖) (by vdom)
  have atPt : Ev (s.nominal L c pt = y) := h.ready.right yr
  evrw [atPt] at est
  dominance only [est, near]

/-! ### Nullity in the flat model -/

omit h [Epoch] in
lemma byNear {F : Type} [NormedAddCommGroup F] {u v : ℋ F} {z}
    (hn : Near u v) (hv : Cv v z) : Cv u z := by
  have h₁ : Cv (u - v + v) (0 + z) := Tendsto.add hn hv
  simpa using h₁

local notation "Pₓ" => (s.planeCov L x)

lemma error (hx : Zone s x) :
    K.Bd (-10) (G x - s.model x) :=
  Scale.bd_iff_dom.mpr (h.patch.error hx.wide).val

/-- In the conformally flat model, a vector V which is the lift of the plane
covector, has future component uniformly positive and annihilates projected plane labels. -/
structure ModelLift (s : ℋ Sill) (L : ℋ Label) (x V : ℋ (X 4)) : Prop where
  lift : Ev ((s.model x).mv V = s.planeCov L x)
  proj : Ev ((jac (s.plane L) x).mv V = 0)
  future : ∃ v, Cv V v ∧ 0 < v 0
  inverse : ordinary.Dom (G x).inv 1

/-- Construct V by inverse Jacobian, scaled by conformal
factor to power -2; for ordinary uniform estimates pass to limits. -/
lemma lifting (hx : Zone s x) :
    ∃ V : ℋ (X 4), ModelLift s L x V := by
  obtain ⟨g, C, fr, _, ha⟩ := h.ready.limit_frame
  have ht := fr.temporal
  have cp : Calm s.coords s.x := fun _ n => (h.ready.coords n).drift
  let J : ℋ (Mat 4) := jac s.coords x
  have j : Cv J C := byNear (cp.jac.near hx.near) ha
  have det : Ev (J.det ≠ 0) := (cv_det j).eventually_ne fr.det_ne
  let k : ℋ ℝ := s.omega x ^ 2
  have ck : Cv k 1 := h.ready.factor_cv hx.near
  have pull : Cv ((mink 3).pull J) g := by rw [← fr.pull]; exact cv_const.pull_vc j
  have model : Cv (s.model x) g := by
    simpa using (show Cv (s.model x) ((1 : ℝ) • g) from Tendsto.smul ck pull)
  have cg : Cv (G x) g := byNear (cv_zero_iff.mpr (by dominance only [h.error hx])) model
  refine ⟨k⁻¹ • J.inv.mv L.ray, ?_, ?_, ?_, Cv.dom (cg.mat_inv ht.isMetric.det)⟩
  · evt [det, ck.eventually_ne one_ne_zero] with d ne
    change (k • (mink 3).pull J).mv _ = J.tp.mv L.cov
    rw [Mat.smul_mv, Mat.mv_smul, smul_smul, mul_inv_cancel₀ ne, one_smul,
      Mat.pull, Mat.mm_mv, Mat.mm_mv, Mat.mv_inv_mv d, L.mv_ray]
  · evt [det, h.ready.ok, (h.ready.coords hx.near).uc.ev_one le_top] with d o u
    rw [s.jac_plane L (u.diff le_rfl), Mat.mv_smul, Mat.mm_mv, Mat.mv_inv_mv d,
      o.proj_ray, smul_zero]
  · obtain ⟨v, c, p⟩ := h.ready.ray_limit fr j
    exact ⟨(1 : ℝ)⁻¹ • v, Tendsto.smul (Tendsto.inv₀ ck one_ne_zero) c,
      by rw [inv_one, one_smul]; exact p⟩

local notation "Nₓ" => (jac (s.nominal L c) x 2)
local notation "tax" => (-1 + 2 * χ)

lemma plane_row (hx : Zone s x) : Ev (jac (s.plane L) x 2 = Pₓ) := by
  evt [(h.ready.coords hx.near).uc.ev_one le_top] with df
  rw [s.jac_plane L (df.diff le_rfl)]
  ext i; exact dotProduct_comm _ _

lemma correction_at (hx : Zone s x) :
    ordinary.Sym ⊤ (correction c) (s.plane L x) 1 (K.val ^ tax) :=
  (h.chirp (h.ready.plane hx.near).val).clm (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 2)

lemma correction_sym (hx : Zone s x) :
    ordinary.Sym ⊤ (s.nominal L c - s.plane L) x 1 (K.val ^ tax) := by
  refine ((h.correction_at hx).comp (h.ready.plane hx.near).drift.fits_one).congr ?_
  evt []
  exact Eventually.of_forall fun _ => add_sub_cancel_left _ _

lemma correction_row (hx : Zone s x) : K.Bd tax (Nₓ - Pₓ) := by
  have u := ((sym_jac_sub (h.ready.nominal hx.near).drift
    (h.ready.plane hx.near).drift (h.correction_sym hx)).apply 2).val
  change ordinary.Dom (Nₓ - jac (s.plane L) x 2) _ at u
  evrw [h.plane_row hx] at u
  dominance only [u]

variable {V : ℋ (X 4)}

lemma horizontal (hx : Zone s x) (m : ModelLift s L x V) :
    Ev (Pₓ ⬝ᵥ V = 0 ∧ Nₓ ⬝ᵥ V = 0) := by
  evt [m.proj, h.plane_row hx, (h.correction_at hx).uc.ev_one le_top,
    (h.ready.plane hx.near).uc.ev_one le_top] with z e dc dp
  rw [← e]
  refine ⟨congrFun z 2, ?_⟩
  rw [show s.nominal L c = (id + correction c) ∘ s.plane L from rfl]
  change ((jac ((id + correction c) ∘ s.plane L) x).mv V) 2 = 0
  rw [jac_comp (differentiableAt_id.add (dc.diff le_rfl)) (dp.diff le_rfl),
    Mat.mm_mv, z, Mat.mv_zero]
  rfl

lemma drop (hx : Zone s x) (m : ModelLift s L x V) :
    K.Bd (-10) (Pₓ - (G x).mv V) := by
  obtain ⟨_, v, _⟩ := m.future
  have b := (h.error hx).dom.mv v.dom.of_ordinary
  simp only [Mat.sub_mv] at b
  evrw [m.lift] at b
  vdom [b]

lemma lift_error (hx : Zone s x) (m : ModelLift s L x V)
    {n : ℋ (X 4)} (hn : K.Bd tax (n - (G x).mv V)) :
    K.Bd tax ((G x).inv.mv n - V) := by
  apply Scale.bd_iff_dom.mpr
  have b := m.inverse.of_ordinary.mv hn.dom
  simp only [one_mul] at b
  apply b.congr
  evt [h.patch.temporal hx.wide] with t
  rw [Mat.mv_sub, ← Mat.mm_mv, Mat.inv_mm_self t.temporal.isMetric.det, Mat.one_mv]

variable [Ladder]

local notation "Wₓ" => (Mat.mv (Mat.inv (G x)) Nₓ)

lemma lower_error (hx : Zone s x) (m : ModelLift s L x V) :
    K.Bd tax (Nₓ - (G x).mv V) := by vdom [h.drop hx m, h.correction_row hx]

lemma nominal_velocity (hx : Zone s x) :
    ∃ v, Cv Wₓ v ∧ 0 < v 0 := by
  obtain ⟨V, m⟩ := h.lifting hx
  obtain ⟨v, cv, p⟩ := m.future
  have b := h.lift_error hx m (h.lower_error hx m)
  exact ⟨v, byNear (cv_zero_iff.mpr (by dominance only [b])) cv, p⟩

omit h [Epoch] [Ladder] in
lemma dot_cost {r t : ℝ} {u v : ℋ (X 4)} (a : K.Bd r u) (b : K.Bd t v) :
    K.Bd (r + t) (u ⬝ᵥ v) := by
  have w := (show K.g.Dom (Mat.one 4) 1 by dominance only).bil a.dom b.dom
  simp only [Mat.bil_eq_dot, Mat.one_mv] at w
  dominance only [w]

/-- Residual gains the *square* because the chirp differentiates
to zero along the plane velocity. -/
lemma residual (hx : Zone s x) : K.Bd (tax + tax) (Nₓ ⬝ᵥ Wₓ) := by
  obtain ⟨V, m⟩ := h.lifting hx
  obtain ⟨_, cv, _⟩ := m.future
  have n := h.lower_error hx m
  have a := dot_cost n (h.lift_error hx m n)
  have b := dot_cost (h.drop hx m) (show K.Bd 0 V by dominance only [cv.dom])
  apply (a.add (b.mono (by price))).congr
  evt [h.horizontal hx m, h.patch.temporal hx.wide] with z t
  have g := t.temporal.isMetric
  have w := g.symm.inv.bil ((G x).mv V) Nₓ
  simp only [Mat.bil_eq_dot, ← Mat.mm_mv, Mat.inv_mm_self g.det, Mat.one_mv] at w
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, sub_dotProduct, w, z.1, z.2]
  ring

/-! ### The phase

Transport the difference along the sum of the actual and nominal
velocities. Neither constructing this auxiliary flow nor comparing
flows in two charts is necessary here.
-/

omit [Ladder] in
lemma nominal (hx : Zone s x) :
    K.g.Sym ⊤ (s.nominal L c) x cap₄ 1 :=
  (Gauge.Sym.of_ordinary (h.ready.nominal hx.near)).cost
    (fun _ => by simp only [Pi.one_apply]; dominance only)

local notation "pₓ" => d.cov x
local notation "kₓ" => d.k G x

omit [Ladder] in
lemma true_velocity (hx : Zone s x) :
    K.Bd 0 kₓ ∧ K.Lo 0 (kₓ 0) ∧ Ev (0 < kₓ 0 ∧ pₓ ⬝ᵥ kₓ = 0) := by
  obtain ⟨_, m⟩ := h.lifting hx
  have b : K.g.Dom pₓ 1 := ((h.jac_back hx).apply 3).val
  have k := m.inverse.of_ordinary.mv b
  change K.g.Dom kₓ _ at k
  refine ⟨by dominance only [k], ?_, ?_⟩
  · evrw [← (h.halo hx).1.eq]; exact (h.sound hx).k.2
  · evt [(h.sound hx).works, (h.halo hx).1.eq] with w e
    rw [← e]
    exact ⟨w.future, by simpa [Mat.bil_eq_dot, Duct.k] using w.eik⟩

def lag [Cur] (s : Sill) (L : Label) (c : Chirp) (d : Duct) (o : X 3)
    (x : X 4) : ℝ :=
  d.phase x + o 2 - s.nominal L c x 2

local notation "θ" => (lag s L c d o)

omit [Ladder] in
lemma drifting (hx : Zone s x) : K.g.Drift ⊤ θ x cap₄ 1 :=
  (((h.labels hx).drift.apply 2).add (.const (o 2))).sub ((h.nominal hx).drift.apply 2)

omit [Ladder] in
lemma lag_derivative (hx : Zone s x) :
    Ev (∀ v, fderiv ℝ θ x v = (pₓ - Nₓ) ⬝ᵥ v) := by
  evt [(h.chart hx).ev_one le_top, (h.nominal hx).uc.ev_one le_top] with u b
  have da := u.diff le_rfl
  have db := b.diff le_rfl
  intro v
  change fderiv ℝ (fun x => d.back x 3 + o 2 - s.nominal L c x 2) x v = _
  rw [fderiv_fun_sub ((differentiableAt_pi.mp da 3).add_const _) (differentiableAt_pi.mp db 2),
    fderiv_add_const, fderiv_apply da, fderiv_apply db, sub_dotProduct]
  change (fderiv ℝ d.back x v) 3 - (fderiv ℝ (s.nominal L c) x v) 2 = _
  rw [← jac_mv, ← jac_mv]; rfl

omit [Ladder] in
lemma lag_slice (hx : Zone s x) (ht : Ev (x 0 = s.time)) : K.Bd (-10) (θ x) := by
  intro r hr
  evt [h.slice hx ht r hr, h.row] with b e
  have u : A.mv (d.labels x) 2 = d.phase x := by
    change A 2 ⬝ᵥ _ = _
    rw [e]
    change (Mat.one 3).mv _ 2 = _
    rw [Mat.one_mv]; rfl
  unfold lag; rw [← u]
  exact (norm_le_pi_norm _ 2).trans b

lemma polar (hx : Zone s x) :
    ∃ v : ℋ (X 4), K.Bd 0 v ∧ K.Lo 0 (v 0) ∧ K.Bd (tax + tax) (fderiv ℝ θ x v) := by
  obtain ⟨w, cv, pos⟩ := h.nominal_velocity hx
  obtain ⟨n, t, u⟩ := h.true_velocity hx
  refine ⟨kₓ + Wₓ, by dominance only [n, cv.dom], ?_, ?_⟩
  · intro r hr
    evt [t r hr, u, (cv_at cv 0).ev (lt_mem_nhds pos)] with k z v
    change K.val ^ r ≤ ‖kₓ 0 + Wₓ 0‖
    rw [Real.norm_of_nonneg z.1.le] at k
    exact (k.trans (le_add_of_nonneg_right v.le)).trans (le_abs_self _)
  · apply (h.residual hx).neg.congr
    evt [h.lag_derivative hx, u, h.patch.temporal hx.wide] with e z g
    have a : pₓ ⬝ᵥ Wₓ = Nₓ ⬝ᵥ kₓ := by
      simpa only [Mat.bil_eq_dot] using! g.temporal.isMetric.symm.inv.bil pₓ Nₓ
    rw [e, sub_dotProduct, dotProduct_add, dotProduct_add, a, z.2]; ring

lemma lag_bound (hx : Zone s x) :
    K.g.Sym ⊤ θ x cap₄ (K.val ^ (tax + tax)) := by
  exact carry (by price) (fun _ => h.drifting)
    (fun _ z t => (h.lag_slice z t).mono (by price)) (fun _ => h.polar) hx

lemma phase_space (hx : Zone s x) : K.Bd tax (pₓ - Pₓ) := by
  have b : K.g.Dom (pₓ - Nₓ) (K.val ^ (tax + tax) * H.val) := by
    refine .pi (fun i => ?_)
    have w : K.g.Dom (pd i θ x) (K.val ^ (tax + tax) * H.val) := by
      simpa using! (h.lag_bound hx).bound [i] le_top
    apply w.congr
    evt [h.lag_derivative hx] with v
    change fderiv ℝ θ x (Pi.single i 1) = _
    rw [v]; simp
  vdom [b, h.correction_row hx]

lemma cov_bound (hx : Zone s x) :
    K.g.Sym ⊤ (d.cov - s.planeCov L) x cap₄ (K.val ^ tax) := by
  refine restore (by price) ?_ (fun _ z => h.phase_space z) hx
  intro y hy
  refine ((h.jac_back hy).drift.apply 3).sub ?_
  have u := (sym_jac (h.ready.coords hy.near).drift).tp.mv (.const h.ready.label_cov)
  simp only [mul_one] at u
  exact ((Gauge.Sym.of_ordinary u).cost
    (fun _ => by simp only [Pi.one_apply]; dominance only)).drift

/-! ### Labels: transport along the true velocity -/

omit [Ladder] in
lemma transported (hx : Zone s x) : Ev (fderiv ℝ d.labels x kₓ = 0) := by
  have b := h.sound hx
  evt [b.works, b.emb.diff le_top, b.back.diff le_top, (h.halo hx).1.eq] with w l r e
  rw [← e, ← jac_mv]
  exact w.k_labels l r

local notation "err" => (fun y => Mat.mv A (d.labels y) + o - s.plane L y)

omit [Ladder] in
lemma err_reg (hx : Zone s x) : K.g.Drift ⊤ err x cap₄ 1 := by
  have m : K.g.Dom A 1 := by dominance only [h.matrix]
  have y := (Gauge.Sym.const m).mv (h.labels hx)
  simp only [one_mul] at y
  exact (y.drift.add (.const o)).sub (((Gauge.Sym.of_ordinary
    (h.ready.plane hx.near)).cost (fun _ => by simp only [Pi.one_apply]; dominance only)).drift)

lemma err_slice (hx : Zone s x) (ht : Ev (x 0 = s.time)) : K.Bd tax (err x) := by
  have b := (h.correction_sym hx).val
  simp only [Pi.sub_apply] at b
  beta_reduce
  vdom [b, h.slice hx ht]

lemma err_deriv (hx : Zone s x) : K.Bd tax (fderiv ℝ err x kₓ) := by
  obtain ⟨V, m⟩ := h.lifting hx
  have diff : K.Bd tax (kₓ - V) := h.lift_error hx m (by vdom [h.phase_space hx, h.drop hx m])
  have sp := h.ready.plane hx.near
  have b := (sym_jac sp.drift).val.of_ordinary.mv diff.dom
  simp only [one_mul] at b
  apply Scale.bd_iff_dom.mpr
  apply b.neg.congr
  evt [m.proj, h.transported hx, sp.uc.ev_one le_top, (h.labels hx).uc.ev_one le_top] with q k p l
  have dl := l.diff le_rfl
  change _ = fderiv ℝ (fun y => (A.clm ∘ d.labels) y + o - s.plane L y) x kₓ
  rw [fderiv_fun_sub (((A.clm.differentiableAt.comp x dl)).add_const _) (p.diff le_rfl),
    fderiv_add_const, fderiv_comp x A.clm.differentiableAt dl,
    sub_apply, ContinuousLinearMap.comp_apply, k, map_zero, zero_sub,
    Mat.mv_sub, q, sub_zero, jac_mv]

lemma label_error (hx : Zone s x) : K.g.Sym ⊤ err x cap₄ (K.val ^ tax) := by
  refine carry (by price) (fun _ => h.err_reg) (fun _ => h.err_slice) ?_ hx
  intro _ z
  obtain ⟨n, t, _⟩ := h.true_velocity z
  exact ⟨_, n, t, h.err_deriv z⟩

lemma finish {T : ℋ (X 3 → X 3)} (b : ℋ (X 3))
    (eqn : Ev (∀ y, T y = A.mv y + b)) (round : K.Bd (-0.99) (b - H.val • o)) :
    Interface s L c d T where
  labels {_} hx := by
    have a := (Gauge.Sym.const (Gauge.Dom.refl (a := H.val))).smul (h.label_error (inner hx))
    refine (((a.mono ?_).add (.const round.dom))).congr ?_
    · dominance only
    · evt [eqn] with e
      apply Eventually.of_forall
      intro x
      beta_reduce
      rw [e, Mat.mv_smul, smul_sub, smul_add]
      abel
  phase := by
    obtain ⟨n, r⟩ := Ev.exists_iff.mp h.quant
    refine ⟨-n, fun hx => ?_⟩
    have w := h.lag_bound (inner hx)
    have a := (Gauge.Sym.const (Gauge.Dom.refl (a := K.val))).mul w
    refine (a.mono ?_).congr ?_
    · dominance only
    · evt [r] with e
      apply Eventually.of_forall
      intro x
      simp only [lag, Sill.nominal, Pi.add_apply, Pi.single_eq_same, Int.cast_neg, neg_mul, ← e]
      have nz := K.pos.ne'
      field_simp
      ring
  cov {_} hx :=
    (h.cov_bound (inner hx)).mono (by dominance only)
  inside {_} hx := (h.halo (inner hx)).1

end Session
/-! ### Both ends -/

variable {w : ℋ Port} {i : ℋ ℤ}

variable [Ladder] [Designed] [GatePatches] [GoodDucts]
open Tune

lemma start (ho : Ev (board.HasOut w)) :
    Interface (sillAt w.gate i) (optic.label w) (optic.chirp w) (duct w i) id := by
  have hp : Ev (board.HasPort w) := ho.mono Or.inr
  have good := GoodDucts.good i ho
  refine Session.finish (A := Mat.one 3) (o := 0) ?_ 0 (by evt []; simp)
    (by simp only [smul_zero, sub_self]; vdom)
  exact {
    patch := GatePatches.patch i (Serial.gate hp)
    ready := GatePatches.ready i hp
    chirp := Serial.chirp hp
    clear := good.clear
    radius := good.radius_lo.mono (by norm_num)
    gate := good.at_birth
    matrix := by dominance only
    row := by evt []; rfl
    offset := by dominance only
    quant := by evt []; exact ⟨0, by simp⟩
    hit := fun _ => by
      evrw [good.birth, good.launch]
      simp only [Ray.flow_self, Mat.one_mv, add_zero, sub_self]
      dominance only
  }

lemma stop [TxAccurateAll] (hw : Ev (board.IsWire w)) :
    Interface (sillAt (board.dst w).gate (i + board.shift w))
      (optic.label (board.dst w)) (optic.chirp (board.dst w))
      (duct w i) (optic.tx w).go := by
  have hp : Ev (board.HasPort (board.dst w)) := by
    evt [hw, board_wf] with h f; exact .inl (f.target _ h)
  have good := GoodDucts.good i (hw.mono fun u => u.1)
  have val := wire_tx w hw
  have e := Ev.all (txOffset_error w)
  have round : K.Bd (-0.99) ((optic.tx w).d - H.val • txOffset w) := by
    have m : K.Bd (-0.99) (H.val • (txOffset w - H.val⁻¹ • (optic.tx w).d)) := by
      dominance only [e]
    apply m.neg.congr
    evt []
    rw [smul_sub, smul_smul, mul_inv_cancel₀ H.pos.ne', one_smul, neg_sub]
  refine Session.finish (A := (optic.tx w).A) ?_ _ (by evt []; intro; rfl) round
  exact {
    patch := GatePatches.patch _ (Serial.gate hp)
    ready := GatePatches.ready _ hp
    chirp := Serial.chirp hp
    clear := good.clear
    radius := good.radius_lo.mono (by norm_num)
    gate := good.at_dst hw
    matrix := val.linear
    row := val.ok.mono fun u => u.1
    offset := by vdom [e, val.offset]
    quant := Ev.all (txOffset_phase w)
    hit := fun hy => by
      evrw [good.birth, good.launch]
      exact (TxAccurateAll.tx i hw).flow hy
  }

end GateCoherence

open GateCoherence

-- end internal

public theorem gateInterfaces : Usually GateInterfaces := /-impl-/ by
  apply Usually.mono (ladder.and (designed.and (gatePatches.and (goodDucts.and txAccurateAll))))
  rintro e ⟨_, _, _, _, _⟩
  exact ⟨fun _ => start, fun _ => stop⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
