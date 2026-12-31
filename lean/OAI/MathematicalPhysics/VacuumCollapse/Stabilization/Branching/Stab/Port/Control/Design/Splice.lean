module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.LoopProof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design.Relay
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design

/-!
# Splicing: a single physical port

Part of the IV.Hk macro reconstruction. Connect the singular kernels
via a device; solve a local through-node problem (`localPlay`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Cal Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Rig Metric SmoothBranching.Ultra MeasureTheory SmoothBranching.Stab.Port.Control.Loop

/-! ## From germs to a board -/

variable {b : Budget} {δ r : Hy ℝ}

lemma bconst (x : ℝ) : x ≲[b] 1 := b.bound_one.mpr (b.const x)

lemma narrow_near (p : Narrow b δ) : Near (𝓝 0) δ := near_zero_iff.mpr p.tiny

lemma narrow_le (p : Narrow b δ) {ε : ℝ} (he : 0 < ε) : Ev (δ ≤ ε) :=
  (narrow_near p).ev (ge_mem_nhds he)

lemma duty_compact (δ r : ℝ) : IsCompact (duty δ r) := by
  simpa only [closedBall, dist_zero_right, Real.norm_eq_abs] using!
    (isCompact_closedBall (0:ℝ) δ).prod (isCompact_closedBall (0 : V 2) r)

lemma duty_near (p : Narrow b δ) (w : Narrow b r) {l : Hy Desk}
    (hl : Ev (l ∈ duty δ r)) : Near (𝓝 0) l :=
  Near.prodMk (squeeze_zero_norm' (hl.mono fun h => h.1) (narrow_near p))
    (squeeze_zero_norm' (hl.mono fun h => h.2) (narrow_near w))

lemma duty_event (p : Narrow b δ) (w : Narrow b r)
    {Q : Desk → Prop} (h : ∀ᶠ l in 𝓝 0, Q l) : Ev (∀ l ∈ duty δ r, Q l) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hl => (duty_near p w hl).ev h

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma mask (p : Narrow b δ) {f : Hy (X → ℂ)}
    (hf : ∀ x : Hy X, Near (𝓝 0) x → SmoothJetAt b 1 f x) :
    ∃ g : Hy (X → ℂ), Ev (SmoothB g) ∧ Tame b g ∧ Ev (EqOn g f (closedBall 0 δ)) := by
  let c : ContDiffBump (0 : X) := ⟨1, 2, one_pos, one_lt_two⟩
  let v : Hy (X → X) := fun x => δ⁻¹ • x
  let g : Hy (X → ℂ) := fun x => c (v x) • f x
  have norm : Ev (∀ (x : X) (a : ℝ), v x ∈ closedBall 0 a ↔ ‖x‖ ≤ δ * a) :=
    p.pos.mono fun h x a => by
      rw [mem_closedBall_zero_iff, show v x = _ • x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h]
  have sup : Ev (Function.support g ⊆ closedBall 0 (δ * 2)) := by
    refine norm.mono fun h x hx => mem_closedBall_zero_iff.mpr ((h x 2).mp ?_)
    apply ball_subset_closedBall
    change v x ∈ ball 0 c.rOut
    rw [← c.support_eq]
    exact fun he => hx (by unfold g; rw [he, zero_smul])
  have j (x : Hy X) : SmoothJetAt b 1 g x := by
    by_cases hx : Ev (x ∈ closedBall 0 (δ * 2))
    · have nx : Near (𝓝 0) x := by
        have t := (narrow_near p).mul (Near.const 2)
        rw [zero_mul] at t
        exact squeeze_zero_norm' (hx.mono fun h => mem_closedBall_zero_iff.mp h) t
      have vx : Ev (v x ∈ closedBall 0 2) :=
        (hx.and norm).mono fun h => (h.2 _ _).mpr (mem_closedBall_zero_iff.mp h.1)
      have jv : SmoothJetAt b 1 v x :=
        ((JAt.const p.inv.abs).smul
          (JAt.of_near (Eventually.of_forall fun _ => contDiffAt_id) nx)).mono (bconst _)
      exact ((jv.comp_left (JAt.of_compact (isCompact_closedBall ..)
        (fun _ _ => c.contDiff.contDiffAt) vx)).smul (hf x nx)).mono (bconst _)
    · refine JAt.zero.congr ?_
      filter_upwards [ev_not.mpr hx, sup] with _ h s
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
      exact not_not.mp fun e => hy (s e)
  have cd : Ev (ContDiff ℝ ∞ g) := by
    simp only [contDiff_iff_contDiffAt, ev_forall]
    exact fun x => (j x).sm
  refine ⟨g, (cd.and sup).mono fun h => .of_compact h.1
    (.of_support_subset_isCompact (isCompact_closedBall ..) h.2),
    ⟨cd, fun x => (j x).jet⟩, norm.mono fun h x hx => ?_⟩
  change c (v x) • f x = _
  rw [c.one_of_mem_closedBall ((h x 1).mpr (by simpa using hx)), one_smul]

lemma cutoff {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : X} {f : X → Y} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨R, hR, sub⟩ := nhds_basis_closedBall.mem_iff.mp hf
  let c : ContDiffBump x := ⟨R/2, R, half_pos hR, half_lt_self hR⟩
  let g := fun y => c y • f y
  have s : Function.support g ⊆ closedBall x R := by
    intro y hy
    have hc : y ∈ Function.support ⇑c := fun h => hy (by unfold g; rw [h, zero_smul])
    rw [c.support_eq] at hc
    exact ball_subset_closedBall hc
  refine ⟨g, contDiff_iff_contDiffAt.mpr fun y => ?_,
    (.of_support_subset_isCompact (isCompact_closedBall ..) s), ?_⟩
  · by_cases hy : y ∈ closedBall x R
    · exact c.contDiff.contDiffAt.smul (sub hy)
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      exact not_not.mp fun h => hz (s h)
  · filter_upwards [closedBall_mem_nhds x (half_pos hR)] with y hy
    exact (congrArg (· • f y) (c.one_of_mem_closedBall hy)).trans (one_smul ..)

end

def Setup (b : Budget) (f : Hy Strip) :=
  ∀ x : Hy Desk, Near (𝓝 0) x → SmoothJetAt b 1 f x

lemma patch_input (p : Narrow b δ) (w : Narrow b r) {f : Hy Strip} (hf : Setup b f) :
    ∃ g : Hy Strip, Ev (SmoothB g) ∧ Tame b g ∧ Ev (EqOn g f (duty δ r)) := by
  obtain ⟨c, hc, le⟩ : ∃ c : Hy ℝ, Narrow b c ∧ Ev (δ ≤ c ∧ r ≤ c) := by
    rcases ev_or.mp (.of_forall (le_total δ r)) with h|h
    · exact ⟨r, w, h.mono fun e => ⟨e, le_rfl⟩⟩
    · exact ⟨δ, p, h.mono fun e => ⟨le_rfl, e⟩⟩
  obtain ⟨g, d, t, e⟩ := mask hc hf
  exact ⟨g, d, t, (le.and e).mono fun h _ hx => h.2
    (mem_closedBall_zero_iff.mpr (max_le (hx.1.trans h.1.1) (hx.2.trans h.1.2)))⟩

lemma test {L : Hy Device} {g : ℝ} {c : ℝ → ℝ} (h : Device.Collapses L g c)
    {η : ℝ} (he : 0 < η) : Ev (Device.Test L g c η) := by
  simp only [Device.Test, ev_forall, ev_imp]
  intro s y f dy df by_ bf
  have t := near_zero_iff.mpr (h s y f dy df (ev_forall.mpr by_) (ev_forall.mpr bf))
  exact (t.mem (closedBall_mem_nhds _ he)).mono fun e => mem_closedBall_zero_iff.mp e

variable [Rig]

def sky (a : Node) (l : Desk) : Sky := a.spot shell.i l

/-- Physical jack wired correctly to the direct kernel. -/
structure Plug (a : Node) (L : Device) (g h δ r ε : ℝ) (u : Jack) : Prop where
  dev : u.L = L
  strength : u.h = h
  width : u.δ = δ
  angle : u.r = r
  gain : u.g = h^4 * g
  bias : 2 * ‖u.bias‖ ≤ ε
  direct : ∀ l ∈ duty δ r, ∀ l' ∈ duty δ r,
    (K (sky a l') (sky a l) : ℂ) = if l'.1 < l.1 then u.S (l, l') else 0

lemma form_self [OK] {a : Node} {S : Loop.Cross} (hs : SelfKernel a S)
    (ha : Admitted shell O a) (p : Narrow b δ) (w : Narrow b r) :
    Ev (∀ l ∈ duty δ r, ∀ l' ∈ duty δ r,
      (K (sky a l') (sky a l) : ℂ) = if l'.1 < l.1 then S (l, l') else 0) := by
  simp only [ev_forall, ev_imp]
  intro l hl l' hl'
  have n := (duty_near p w hl).prodMk (duty_near p w hl')
  filter_upwards [n.ev hs, ((Near.const a).prodMk n).ev (OK.dance.short ha)] with _ e d
  split
  · exact (e.2 ‹_›).symm
  · rename_i h
    rw [OK.sound.zero, Complex.ofReal_zero]
    rcases (not_lt.mp h).eq_or_lt with he|lt
    · change a.stamp shell.i l.1 ≤ a.stamp shell.i l'.1
      rw [he]
    · exact (d lt).earlier.lt.le

omit [Rig] in
lemma pow4 {x : ℝ} (h : |x| ≤ 8) : |x ^ 4| ≤ 4096 := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 4).trans (by norm_num)

omit [Rig] in
lemma small_bias {ε g : ℝ} (he : 0 < ε) (he' : ε ≤ 1) {z : ℂ}
    (hs : ‖z * g‖ ≤ ε / 16384) {h : ℝ} (hh : |h| ≤ 8) :
    ‖z * ((h^4*g : ℝ) : ℂ)‖ ≤ 1/4 ∧ 2 * ‖z * ((h^4*g : ℝ) : ℂ)‖ ≤ ε := by
  rw [Complex.ofReal_mul, mul_left_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have l := mul_le_mul (pow4 hh) hs (norm_nonneg _) (by norm_num)
  constructor <;> linarith

omit [Rig] in
lemma babs {x : Hy ℝ} {c : ℝ} (hx : Ev (|x| ≤ c)) : x ≲[b] 1 :=
  (Budget.Bound.of_abs_le (hx.mono fun e => e.trans (le_abs_self c))).trans (bconst _)

variable {ε : ℝ} {h : Hy ℝ}

lemma patch_jack [OK] (he : 0 < ε) (he' : ε ≤ 1)
    {a : Node} {g : ℝ} (ha : Admitted shell O a) (mild : Mild ε a g)
    (p : Narrow b δ) (w : Narrow b r)
    {L : Hy Device} (d : Device.Design b L g r) (hh : Ev (|h| ≤ 8)) :
    ∃ u : Hy Jack, Jack.Tamed b u ∧ Ev (Plug a L g h δ r ε u) ∧
      ∀ᶠ M in atTop, ∀ t : ℝ, 0 < t → Ev (u.Ready M t) := by
  obtain ⟨s, hs, small⟩ := mild
  obtain ⟨S, ds, cs, eq⟩ := cutoff (hs.mono fun _ e => e.1)
  have dS := SmoothB.of_compact ds cs
  rw [← both_congr eq] at small
  have hS : SelfKernel a S := (hs.and eq).mono fun _ e =>
    ⟨dS.cd.contDiffAt, fun h => e.2.trans (e.1.2 h)⟩
  obtain ⟨c, hc, cl⟩ := d.collapse
  let u : Hy Jack := ⟨L, h, δ, r, h^4*g, c, S⟩
  have gain : Ev (|u.g| ≤ 4096 * |g|) :=
    hh.mono fun e => (abs_mul ..).trans_le
      (mul_le_mul_of_nonneg_right (pow4 e) (abs_nonneg _))
  have big : ∀ᶠ M in atTop, ∀ t : ℝ, 0 < t → Ev (u.Ready M t) := by
    obtain ⟨A, gap⟩ := dS.flat 6
    filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (4096 * |g|)] with M hM gM t ht
    filter_upwards [d.nice, p.pos, narrow_le p ht, narrow_le w one_pos, gain,
      test cl (div_pos ht (by norm_num : (0:ℝ) < 4096)), hh] with _ hd hp hn hr hg tc h8
    refine ⟨hd, hp, hn, hr, hg.trans gM, hc, (tc.smul (h^4)).mono ?_,
      ⟨dS, (gap.mono hM).bound⟩, (small_bias he he' small h8).1⟩
    exact (mul_le_mul_of_nonneg_right (pow4 h8) (by positivity : 0 ≤ t / 4096)).trans
      (by linarith)
  obtain ⟨M, hm⟩ := big.exists
  refine ⟨u, ⟨(hm _ one_pos).mono fun e => ⟨_, e⟩, babs gain, babs hh, p.inv,
    Tame.std dS, d.tame⟩, ?_, big⟩
  exact (hh.and (form_self hS ha p w)).mono fun e =>
    ⟨rfl, rfl, rfl, rfl, rfl, (small_bias he he' small e.1).2, e.2⟩

/-! ## Physical density integrals -/

section

section
omit [Rig]

def pack (x : Bool → ℝ) : ℂ := ⟨x false, x true⟩

def side (i : Bool) : ℂ →L[ℝ] ℝ := if i then Complex.imCLM else Complex.reCLM

@[simp]
lemma side_pack (i : Bool) (x : Bool → ℝ) : side i (pack x) = x i := by
  cases i <;> rfl

lemma side_ext {x y : ℂ} (e : ∀ i, side i x = side i y) : x = y :=
  Complex.ext (e false) (e true)

lemma side_mul (i : Bool) (x : ℝ) (z : ℂ) : side i (↑x * z) = x * side i z :=
  map_smul (side i) x z

structure Packet (δ r : ℝ) (Z : Strip) : Prop where
  cd : ContDiff ℝ ∞ Z
  support : Function.support Z ⊆ duty δ r

/-- Valid emission: one complex channel packaging two real ones. -/
structure Sends (L : Device) (h δ r : ℝ) (Z y : Strip) : Prop
    extends Packet δ r Z where
  demand (i : Bool) :
    L.Demands h δ r (fun l => side i (Z l)) (fun l => side i (y l))

end

variable {L : Device} {h δ r : ℝ} {Z y : Strip}
lemma Plug.send {a : Node} {g : ℝ} {u : Jack} (p : Plug a L g h δ r ε u)
    {M t} (hu : u.Ready M t) (dy : ContDiff ℝ ∞ y) : Sends L h δ r (u.emit y) y := by
  rw [← p.dev, ← p.strength, ← p.width, ← p.angle]
  refine ⟨⟨(hu.source dy).cd, hu.support dy⟩, fun i => ?_⟩
  cases i
  · exact Jack.demand_re hu.pos dy
  · exact Jack.demand_im hu.pos dy

omit [Rig]

/-- Single kernel pairing integrand. -/
def pairF (Z f : Strip) : Strip := fun l => f l * Z l

lemma pair_side {f : Desk → ℝ} (i : Bool)
    (hf : Integrable (pairF Z (fun l => f l))) :
    side i (∫ l, pairF Z (fun l => f l) l) = ∫ l, side i (Z l) * f l := by
  rw [← (side i).integral_comp_comm hf]
  exact integral_congr_ae (Eventually.of_forall fun l => (side_mul i _ _).trans (mul_comm ..))

namespace Packet

variable (s : Packet δ r Z)
include s

lemma zero {l} (hl : l ∉ duty δ r) : Z l = 0 := not_not.mp fun h => hl (s.support h)

lemma integrable {f : Strip} (hf : ContinuousOn f (duty δ r)) : Integrable (pairF Z f) := by
  have h : IntegrableOn (pairF Z f) (duty δ r) :=
    (hf.mul s.cd.continuous.continuousOn).integrableOn_compact (duty_compact ..)
  simpa only [indicator_eq_self.mpr (show Function.support (pairF Z f) ⊆ duty δ r from
    fun l hl => s.support (right_ne_zero_of_mul hl))] using
    h.integrable_indicator (duty_compact ..).measurableSet

end Packet

lemma push_int {f : Strip} (hf : Integrable (pairF Z f)) :
    push f Z = ∫ l, pairF Z f l := by
  rw [push, pushOn, setIntegral_univ]
  exact (integral_prod _ hf).symm

lemma push_early (t : ℝ) {f : Strip} (hf : Integrable (pairF Z f)) :
    pushOn (Iio t) f Z = ∫ l, (Prod.fst ⁻¹' Iio t).indicator (pairF Z f) l := by
  rw [pushOn, ← integral_indicator measurableSet_Iio]
  refine Eq.trans ?_ (integral_prod _ (hf.indicator
    (measurable_fst measurableSet_Iio))).symm
  congr 1
  funext s
  by_cases hs : s ∈ Iio t <;> simp only [indicator, mem_preimage, hs, ↓reduceIte, integral_zero]
  rfl

end

/-- The contribution of a pulse to a direct reading. Writing as
real integrals packaged in ℂ facilitates later real reconstruction. -/
def knock (a : Node) (Z : Strip) (z : Sky) : ℂ :=
  pack fun i => ∫ l, side i (Z l) * K (sky a l) z

def knocks (a : Node) (z : Sky) : Strip := fun l => K (sky a l) z

lemma integral_knock {a : Node} {z : Sky} {Z : Strip}
    (hf : Integrable (pairF Z (knocks a z))) :
    (∫ l, pairF Z (knocks a z) l) = knock a Z z := by
  refine side_ext fun i => ?_
  rw [knock, side_pack]
  exact pair_side i hf

lemma Plug.early {a : Node} {L g h δ r u} (p : Plug a L g h δ r ε u)
    (ds : ContDiff ℝ ∞ u.S) {Z : Strip} (s : Packet δ r Z)
    {l} (hl : l ∈ duty δ r) :
    early u.S Z l = knock a Z (sky a l) := by
  let f : Strip := fun l' => u.S (l, l')
  have int : Integrable (pairF Z f) :=
    s.integrable (ds.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  let U : Set Desk := Prod.fst ⁻¹' Iio l.1
  have e : pairF Z (knocks a (sky a l)) = U.indicator (pairF Z f) := by
    funext x
    by_cases hx : x ∈ duty δ r
    · simp [pairF, knocks, p.direct _ hl _ hx, U, indicator, f]
    · simp [indicator, pairF, s.zero hx]
  rw [Loop.early, push_early l.1 int, ← e, integral_knock]
  exact e.symm ▸ int.indicator (measurable_fst measurableSet_Iio)

omit [Rig] in
lemma packet_emits {Z : Hy Strip} (t : Tame b Z) (s : Ev (Packet δ r Z)) (i : Bool) :
    Emits b δ r (fun l => side i (Z l)) :=
  ⟨t.map (side i), s.mono fun h _ hx => h.support fun e => hx (by simp only [e, map_zero])⟩

/-! ## Local through-node equation -/

/-- Real feedback with one pulse at a node, and past causality. -/
theorem localPlay [OK] [Loop.API]
    (he : 0 < ε) (he' : ε ≤ 1)
    {a : Node} {g : ℝ} (ha : Admitted shell O a) (mild : Mild ε a g)
    (p : Narrow b δ) (w : Narrow b r)
    {dev : Hy Device} (devOK : Device.Design b dev g r)
    (hh : Ev (|h| ≤ 8))
    {f : Hy (Desk → ℝ)} (hf : Offset b f) :
    ∃ Z : Hy (Desk → ℝ), Emits b δ r Z ∧
      Ev (Device.Demands dev h δ r Z (fun l =>
        f l + ∫ l', Z l' * K (sky a l') (sky a l))) ∧
      Ev (∀ l ∈ duty δ r, (∀ x ∈ duty δ r, x.1 ≤ l.1 → f x = 0) → Z l = 0) := by
  obtain ⟨v, dv, tv, eq⟩ := patch_input p w (f := fun l => ↑(f l))
    (fun l hl => (hf l hl).map Complex.ofRealCLM)
  obtain ⟨u, tu, pu, big⟩ := patch_jack he he' ha mild p w devOK hh
  obtain ⟨M, hM, ru⟩ := ((eventually_ge_atTop 1).and big).exists
  obtain ⟨t, B, ht, -, -, works⟩ := Loop.API.threshold_self hM
  have ready := ru _ ht
  obtain ⟨y, plays, -, tZ⟩ := Loop.API.solve_self tu
    (ready.mono fun e => works u e) (bconst B) dv tv
  have sent : Ev (Sends dev h δ r (u.emit y) y) :=
    ((pu.and ready).and plays).mono fun e => e.1.1.send e.1.2 e.2.cd
  refine ⟨_, packet_emits tZ (sent.mono fun e => e.toPacket) false, ?_, ?_⟩
  · filter_upwards [pu, ready, sent, plays, eq] with _ hp hr hs loop e
    refine (hs.demand false).congr fun l hl => ?_
    dsimp only
    nth_rw 1 [loop.eqn]
    rw [Pi.add_apply, hp.early hr.regular.cd hs.toPacket hl, e hl, map_add, knock, side_pack]
    rfl
  · filter_upwards [pu, plays, eq] with _ hp loop e l hl past
    have h := loop.past l.1
    rw [hp.width, hp.angle] at h
    have z := h (fun x hx hx' => (e hx).trans (by simp only [past x hx hx', Complex.ofReal_zero]))
      l hl le_rfl
    rw [z, map_zero]

/-! ## Twisted feedback equations -/

omit [Rig] in
def probe (i : Bool) : ℂ := if i then -Complex.I else 1

omit [Rig] in
lemma part_probe (i) (z : ℂ) : part (probe i) z = side i z := by
  cases i
  · exact part_one z
  · exact part_I z

lemma probe_ext {x y : State} (h : ∀ i, view (probe i) x = view (probe i) y) : x = y := by
  refine funext fun j => side_ext fun i => ?_
  simp only [← part_probe]
  exact congrFun (h i) j

def duo (v : Bool → V d) : State := fun j => pack fun i => v i j

lemma view_duo (v : Bool → V d) (i) : view (probe i) (duo v) = v i := by
  funext j
  rw [view_apply, part_probe, duo, side_pack]

variable {P : ℕ} {q : Hy ℂ}

lemma carry_bound {s : Hy State} (hs : ‖s‖ ≲[b] 1) (hq : Ev (Disk P q)) :
    ‖carry P q s‖ ≲[b] 1 := by
  let G := growth (2*γ) P
  have le : Ev (‖carry P q s‖ ≤ G * ‖act P‖ * ‖s‖) := by
    refine hq.mono fun h => ?_
    rw [carry_apply, norm_smul, mul_assoc]
    exact mul_le_mul h ((act P).le_opNorm _) (norm_nonneg _) (growth_pos ..).le
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) le).trans
    (((bconst _).mul hs).trans (bconst _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design
