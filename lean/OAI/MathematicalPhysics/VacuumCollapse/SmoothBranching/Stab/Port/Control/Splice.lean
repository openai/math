module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.LoopProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Design.Relay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Force
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamUpper

/-!
# Splicing

Two parts of the macro reconstruction.

* `Design`: run the singular kernels with feedback;
  `Built.localPlay` (near-node problem), `Built.air` (twisted).
* `Transport`: seam solution and readings for smooth forcings,
  including a repeated smooth forcing read by a series.

One can combine these via the pulse interface; done separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

/-!
# Running the controller at physical ports

Using the scalar robustness gap of our relay design together with
the loop criterion to solve the physical state and feedback equations.
These are the smooth density equations for the idealized laser limit,
not involving optical-frequency parameters directly.

* Local equation with just the self kernel.
* All ports in a period, with twist. We make explicit the terms for
  state and for repetitions of the same pulses.
-/

section
namespace Design
open Ultra.Extensions

open Cal Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Rig Metric Ultra MeasureTheory Loop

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

lemma cutoff {x : X} {f : X → ℂ} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g, SmoothB g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨R, hR, sub⟩ := nhds_basis_closedBall.mem_iff.mp hf
  let c : ContDiffBump x := ⟨R/2, R, half_pos hR, half_lt_self hR⟩
  let g := fun y => c y • f y
  have s : Function.support g ⊆ closedBall x R := by
    intro y hy
    have hc : y ∈ Function.support ⇑c := fun h => hy (by unfold g; rw [h, zero_smul])
    rw [c.support_eq] at hc
    exact ball_subset_closedBall hc
  refine ⟨g, .of_compact (contDiff_iff_contDiffAt.mpr fun y => ?_)
    (.of_support_subset_isCompact (isCompact_closedBall ..) s), ?_⟩
  · by_cases hy : y ∈ closedBall x R
    · exact c.contDiff.contDiffAt.smul (sub hy)
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      exact not_not.mp fun h => hz (s h)
  · filter_upwards [closedBall_mem_nhds x (half_pos hR)] with y hy
    exact (congrArg (· • f y) (c.one_of_mem_closedBall hy)).trans (one_smul ..)

lemma patch_coeff (β : Budget) {f : ℂ → X → ℂ} {q₀ : ℂ}
    (hf : ∀ᶠ z in 𝓝 (q₀, 0), ContDiffAt ℝ ∞ (Function.uncurry f) z)
    {q : Hy ℂ} (hq : Near (𝓝 q₀) q) {D : Hy (Set X)}
    (hD : ∀ x : Hy X, Ev (x ∈ D) → Near (𝓝 0) x) :
    ∃ g : Hy (X → ℂ), Tame β g ∧
      ∀ᶠ M in atTop, Ev (Loop.Regular g M ∧ EqOn g (f q) D) := by
  obtain ⟨G, hg, eq⟩ := cutoff hf
  let g : Hy (X → ℂ) := fun x => G (q, x)
  refine ⟨g, Tame.of_flat fun k => ?_, ?_⟩
  · obtain ⟨_, e⟩ := hg.flat k
    exact ⟨_, bconst _, .of_forall (e.slice q)⟩
  · have h : Ev (EqOn g (f q) D) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx => (hq.prodMk (hD x hx)).ev eq
    obtain ⟨A, a⟩ := hg.flat 6
    filter_upwards [eventually_ge_atTop A] with M hm
    exact h.mono fun e => ⟨⟨smoothB_iff.mpr (fun k =>
      (hg.flat k).imp fun _ v => v.slice q), ((a.slice q).mono hm).bound⟩, e⟩
end

lemma duty_nhds {δ r : ℝ} (p : 0 < δ) (w : 0 < r) : duty δ r ∈ 𝓝 (0 : Desk) :=
  prod_mem_nhds (by simpa [closedBall] using closedBall_mem_nhds (0 : ℝ) p)
    (by simpa [closedBall] using closedBall_mem_nhds (0 : V 2) w)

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
  obtain ⟨S, dS, eq⟩ := cutoff (hs.mono fun _ e => e.1)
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

variable {I : Type} [Fintype I]

omit [Rig] in
lemma static (v : Hy I) : ∃ i : I, Ev (v = i) := by
  by_contra! h
  have e : Ev (∀ i, ¬v = i) := eventually_all.mpr fun i => ev_not.mpr (h i)
  exact ev_const.mp (e.mono fun h => h _ rfl)

omit [Rig] in
lemma beq {x y z : Hy ℝ} (h : x ≲[b] z) (e : Ev (y = x)) : y ≲[b] z :=
  (Budget.Bound.of_abs_le (e.mono fun e => (congrArg abs e).le)).trans h

omit [Rig] in
lemma jack_eq {u v : Hy Jack} (t : Jack.Tamed b u) (e : Ev (v = u)) :
    Jack.Tamed b v where
  ready := (e.and t.ready).mono fun r => r.1.symm ▸ r.2
  gain := beq t.gain (e.mono fun h => congrArg _ h)
  strength := beq t.strength (e.mono fun h => congrArg _ h)
  inv := beq t.inv (e.mono fun h => by rw [h])
  S := t.S.of_eq (e.mono fun h => congrArg _ h)
  device t' := (t.device t').of_eq (e.mono fun h => by rw [h])

/-- The board has proper physical coefficients on the actual duty. -/
structure Layout (P : ℕ) (q : ℂ) (a : I → Node) (g : I → ℝ)
    (L : I → Device) (h δ r ε : ℝ) (m : Machine I) : Prop where
  active : m.active = Finset.univ
  jack (i : I) : Plug (a i) (L i) (g i) h δ r ε (m.jack i)
  cross (i k : I) : EqOn (m.K i k) (between P q a i k) (duty δ r ×ˢ duty δ r)
  take (i : I) (j : Fin d) : EqOn (m.C i j) (takeIn P q (a i) j) (duty δ r)
  give (i : I) (j : Fin d) : EqOn (m.E j i) (giveOut (a i) j) (duty δ r)
  mat : m.D = memMat P q
  nhds : duty δ r ∈ 𝓝 (0 : Desk)

variable {P : ℕ} {a : I → Node} {g : I → ℝ} {radius : ℝ}

lemma Layout.fitted {q L h δ r} {m : Machine I} (l : Layout P q a g L h δ r ε m) :
    Fitted P q a g ε (h^4) m where
  active := l.active
  gain i := (l.jack i).gain
  bias i := (l.jack i).bias
  cross i k := mem_of_superset (prod_mem_nhds l.nhds l.nhds) (l.cross i k)
  take i j := mem_of_superset l.nhds (l.take i j)
  give i j := mem_of_superset l.nhds (l.give i j)
  mat := l.mat

variable {L : Hy (I → Device)} {q : Hy ℂ}

lemma Built.patch [OK] [Node.Theory] (ok : Built P a g radius ε)
    (p : Narrow b δ) (w : Narrow b r)
    (d : ∀ i, Device.Design b (L i) (g i) r)
    (hh : Ev (|h| ≤ 8)) (hq : Ev (Disk P q)) :
    ∃ m : Hy (Machine I), Board.Tamed b m ∧
      ∀ᶠ M in atTop, ∀ t : ℝ, 0 < t →
        Ev (Layout P q a g L h δ r ε m ∧ m.Ready M t) := by
  have adm (i) := (ok.ready.ready i).toAdmitted
  obtain ⟨q₀, dq, nq⟩ := (compact_disk P).exists_near hq
  choose u tu pu ru using fun i =>
    patch_jack ok.margin ok.le (adm i) (ok.mild i) p w (d i) hh
  have n (x) := duty_near p w (l := x)
  have nn (x : Hy (Desk × Desk)) (hx : Ev (x ∈ duty δ r ×ˢ duty δ r)) : Near (𝓝 0) x :=
    Near.prodMk (n _ (hx.mono fun e => e.1)) (n _ (hx.mono fun e => e.2))
  have de (j i) : ∀ᶠ z in 𝓝 (q₀, 0),
      ContDiffAt ℝ ∞ (Function.uncurry fun _ : ℂ => giveOut (a i) j) z :=
    ((continuous_snd.tendsto _).eventually (cd_giveOut (adm i) j)).mono
      fun _ dz => cdComp dz contDiffAt_snd
  choose K' tk rk using fun i k =>
    patch_coeff b (f := fun z => between P z a i k) (ok.cd_between dq i k) nq nn
  choose C tc rc using fun i j =>
    patch_coeff b (f := fun z => takeIn P z (a i) j) (cd_takeIn (adm i) P q₀ j) nq n
  choose E _ re using fun j i => patch_coeff b (de j i) nq n
  let m : Hy (Machine I) :=
    ⟨Finset.univ, fun i => u i, fun i k => K' i k, fun i j => C i j, fun j i => E j i, memMat P q⟩
  refine ⟨m, ⟨bconst (Fintype.card I), fun i _ => ?_, fun i k _ _ => ?_, fun i _ j => ?_⟩, ?_⟩
  · obtain ⟨i₀, e⟩ := static i
    exact jack_eq (tu i₀) (e.mono fun h => by rw [h])
  · obtain ⟨i₀, e⟩ := static i
    obtain ⟨k₀, f⟩ := static k
    exact (tk i₀ k₀).of_eq ((e.and f).mono fun h => by rw [h.1, h.2])
  · obtain ⟨i₀, e⟩ := static i
    exact (tc i₀ j).of_eq (e.mono fun h => by rw [h])
  filter_upwards [eventually_all.mpr ru,
    eventually_all.mpr fun i => eventually_all.mpr (rk i),
    eventually_all.mpr fun i => eventually_all.mpr (rc i),
    eventually_all.mpr fun j => eventually_all.mpr (re j)] with M hu hk hc he t ht
  filter_upwards [p.pos, w.pos, eventually_all.mpr pu,
    eventually_all.mpr fun i => hu i t ht,
    eventually_all.mpr fun i => eventually_all.mpr (hk i),
    eventually_all.mpr fun i => eventually_all.mpr (hc i),
    eventually_all.mpr fun j => eventually_all.mpr (he j)] with _ hd hr pl U K₁ C₁ E₁
  exact ⟨⟨rfl, pl, fun i k => (K₁ i k).2, fun i j => (C₁ i j).2,
    fun i j => (E₁ j i).2, rfl, duty_nhds hd hr⟩,
    ⟨fun i _ => U i, fun i _ k _ => (K₁ i k).1,
      fun i _ j => (C₁ i j).1, fun j i _ => (E₁ j i).1⟩⟩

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

def packL : (Bool → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := pack
    map_add' x y := rfl
    map_smul' c x := by
      exact side_ext fun i => by rw [side_pack, RingHom.id_apply, map_smul, side_pack]; rfl
  }

structure Packet (δ r : ℝ) (Z : Strip) : Prop where
  cd : ContDiff ℝ ∞ Z
  support : Function.support Z ⊆ duty δ r

/-- Valid emission: one complex channel packaging two real ones. -/
structure Sends (L : Device) (h δ r : ℝ) (Z y : Strip) : Prop
    extends Packet δ r Z where
  demand (i : Bool) :
    L.Demands h δ r (fun l => side i (Z l)) (fun l => side i (y l))

variable {L : Device} {h δ r : ℝ} {Z y : Strip}

lemma Sends.congr (s : Sends L h δ r Z y) {z : Strip} (e : EqOn y z (duty δ r)) :
    Sends L h δ r Z z :=
  ⟨s.toPacket, fun i => (s.demand i).congr fun _ hx => congrArg _ (e hx)⟩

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

lemma same {f g : Strip} (e : EqOn f g (duty δ r)) : pairF Z f = pairF Z g :=
  funext fun l => by
    by_cases hl : l ∈ duty δ r
    · rw [pairF, pairF, e hl]
    · rw [pairF, pairF, s.zero hl, mul_zero, mul_zero]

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
theorem Built.localPlay [OK] [Loop.API]
    (ok : Built P a g radius ε) (i : I)
    (p : Narrow b δ) (w : Narrow b r)
    {dev : Hy Device} (devOK : Device.Design b dev (g i) r)
    (hh : Ev (|h| ≤ 8))
    {f : Hy (Desk → ℝ)} (hf : Offset b f) :
    ∃ Z : Hy (Desk → ℝ), Emits b δ r Z ∧
      Ev (Device.Demands dev h δ r Z (fun l =>
        f l + ∫ l', Z l' * K (sky (a i) l') (sky (a i) l))) ∧
      Ev (∀ l ∈ duty δ r, (∀ x ∈ duty δ r, x.1 ≤ l.1 → f x = 0) → Z l = 0) := by
  obtain ⟨v, dv, tv, eq⟩ := patch_input p w (f := fun l => ↑(f l))
    (fun l hl => (hf l hl).map Complex.ofRealCLM)
  obtain ⟨u, tu, pu, big⟩ := patch_jack ok.margin ok.le (ok.ready.ready i).toAdmitted
    (ok.mild i) p w devOK hh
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

/-- Contribution to the state from a pulse. -/
def credit (a : Node) (Z : Strip) : State :=
  duo fun i => ∫ l, side i (Z l) • R.S (sky a l)

/-- Contribution to later readings with unstable leakage removed. -/
def fee (a : Node) (Z : Strip) (z : Sky) : ℂ :=
  knock a Z z - look (R.C z) (credit a Z)

/-- Contribution to repeated readings. -/
def echoes (P : ℕ) (q : ℂ) (a : Node) (Z : Strip) (z : Sky) : ℂ :=
  limUnder atTop fun n => ∑ k ∈ Finset.range n,
    q^(k+1) * fee a Z (z.shift (period ((k+1)*P)))

def invoice (P : ℕ) (q : ℂ) (a : Node) (Z : Strip) (z : Sky) : ℂ :=
  knock a Z z + echoes P q a Z z

def forecast (P : ℕ) (q : ℂ) (a : I → Node) (f : I → Strip) (Z : I → Strip)
    (x : State) (i : I) : Strip :=
  fun l => let z := sky (a i) l
           f i l + look (R.C z) x + ∑ k, invoice P q (a k) (Z k) z

/-- Physical feedback with pulses at the actual nodes.

`x` is the state carried from the preceding period; `r₀` external
forcing's contribution; `q` reciprocal twist. The device equations
use forecasts comprising the offset, leakage from carried state,
the direct pulse readings and the positive-echo series with unstable
leakage removed.
-/
structure Air (P : ℕ) (q : ℂ) (a : I → Node)
    (L : I → Device) (h δ r : ℝ) (f : I → Strip) (r₀ : State)
    (Z : I → Strip) (x : State) : Prop where
  ledger : x = carry P q (x + r₀ + ∑ i, credit (a i) (Z i))
  sends (i : I) : Sends (L i) h δ r (Z i) (forecast P q a f Z x i)

/-! ## Computing echoed contributions -/

def line (a : Node) (Z : Strip) : Desk → State :=
  fun l => Z l • dye (R.S (sky a l))

structure Billable (a : Node) (Z : Strip) : Prop where
  int : Integrable (line a Z)

section
variable {a : Node} {Z : Strip}

lemma Billable.credit_eq (ok : Billable a Z) : (∫ l, line a Z l) = credit a Z := by
  apply probe_ext
  intro i
  rw [← (view _).integral_comp_comm ok.int, credit, view_duo]
  simp only [line, view_smul_dye, part_probe]

lemma Billable.give (ok : Billable a Z) (j : Fin d) :
    (∫ l, pairF Z (giveOut a j) l) = credit a Z j := by
  rw [← ok.credit_eq]
  refine Eq.trans ?_ ((ContinuousLinearMap.proj j (R := ℝ)).integral_comp_comm ok.int)
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm ..)

lemma Billable.fee_eq (ok : Billable a Z) {z : Sky}
    (hf : Integrable (pairF Z (knocks a z))) :
    (∫ l, (remainder K R (sky a l) z : ℂ) * Z l) = fee a Z z := by
  let L := look (R.C z)
  rw [fee, ← integral_knock hf, ← ok.credit_eq, ← L.integral_comp_comm ok.int,
    ← integral_sub hf (L.integrable_comp ok.int)]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only [pairF, knocks, line, remainder, Complex.ofReal_sub, sub_mul, L, map_smul, look_dye]
  rw [smul_eq_mul, mul_comm (Z l)]

end

omit [Rig] in
lemma Packet.lim {Z : Strip} {δ r : ℝ} (s : Packet δ r Z)
    {f : ℕ → Strip} {g : Strip}
    (hf : ∀ n, ContinuousOn (f n) (duty δ r))
    (hg : ContinuousOn g (duty δ r))
    (h : ∀ l ∈ duty δ r, Tendsto (Function.uncurry f) (atTop ×ˢ 𝓝 l) (𝓝 (g l))) :
    Tendsto (fun n => ∫ l, pairF Z (f n) l) atTop (𝓝 (∫ l, pairF Z g l)) := by
  obtain ⟨A, hA⟩ := (duty_compact ..).exists_bound_of_continuousOn hg
  have int : Integrable Z :=
    s.cd.continuous.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (duty_compact ..) s.support)
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (s.integrable (hf n)).aestronglyMeasurable)
    ?_ (int.norm.const_mul (A+1)) (.of_forall fun l => ?_)
  · have e : ∀ᶠ n in atTop, ∀ l ∈ duty δ r, ‖f n l‖ ≤ A+1 := by
      refine eventually_iff_near.mpr fun n hn => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      obtain ⟨l, hl, nl⟩ := (duty_compact ..).exists_near hx
      exact (hn.prod_filter nl).ev ((h l hl).norm.eventually
        (ge_mem_nhds ((hA l hl).trans_lt (lt_add_one _))))
    filter_upwards [e] with n en
    refine .of_forall fun l => ?_
    by_cases hl : l ∈ duty δ r
    · exact (norm_mul ..).trans_le (mul_le_mul_of_nonneg_right (en l hl) (norm_nonneg _))
    · simp [pairF, s.zero hl]
  · by_cases hl : l ∈ duty δ r
    · exact ((h l hl).comp (tendsto_id.prodMk tendsto_const_nhds)).mul_const _
    · simp [pairF, s.zero hl]

/-- Good physical patch for calculating pulse invoices. -/
structure ClearPatch (P : ℕ) (a : I → Node) (δ r : ℝ) : Prop where
  spot (i) : ∀ l ∈ duty δ r, ContinuousAt (sky (a i)) l ∧ sky (a i) l ∈ O
  later (k i) : ∀ l ∈ duty δ r, ∀ x ∈ duty δ r, Later shell O P (sky (a k) x) (sky (a i) l)
  quiet (k i) : k ≠ i → ∀ l ∈ duty δ r, ∀ x ∈ duty δ r, Quiet shell O (sky (a k) x) (sky (a i) l)

lemma Built.clear_patch [OK] [Node.Theory] (ok : Built P a g radius ε)
    (p : Narrow b δ) (w : Narrow b r) :
    Ev (ClearPatch P a δ r) := by
  have adm (i) := (ok.ready.ready i).toAdmitted
  have s (i) : ∀ᶠ l in 𝓝 0, ContinuousAt (sky (a i)) l ∧ sky (a i) l ∈ O :=
    (cd_spot (adm i)).mono fun _ e => ⟨e.1.continuousAt, e.2⟩
  have pair {f : Sky → Sky → Prop} (k i)
      (h : ∀ᶠ z in 𝓝 (sky (a k) 0, sky (a i) 0), f z.1 z.2) :
      Ev (∀ l ∈ duty δ r, ∀ x ∈ duty δ r, f (sky (a k) x) (sky (a i) l)) := by
    simp only [ev_forall, ev_imp]
    intro l hl x hx
    exact (((duty_near p w hx).map_nhds (s k).self_of_nhds.1).prodMk
      ((duty_near p w hl).map_nhds (s i).self_of_nhds.1)).ev h
  have la (k i) := pair k i (f := Later shell O P) (OK.dance.later_nhds
    (OK.dance.later_origin (adm k) (adm i) (ok.ready.later _ _)))
  have qu (k i) := ev_imp.mpr fun hn : Ev (k ≠ i) => pair k i (f := Quiet shell O)
    (OK.dance.quiet_nhds (OK.dance.quiet_origin (adm k) (adm i)
      (ok.ready.quiet (ev_const.mp hn))))
  filter_upwards [eventually_all.mpr fun i => duty_event p w (s i),
    eventually_all.mpr fun k => eventually_all.mpr (la k),
    eventually_all.mpr fun k => eventually_all.mpr (qu k)] with _ u v t
  exact ⟨u, v, t⟩

namespace ClearPatch

omit [Fintype I]
variable {δ r : ℝ} [OK] (p : ClearPatch P a δ r) {Z : Strip} {k : I}
include p

lemma bill (s : Packet δ r Z) : Billable (a k) Z := by
  have ct : Continuous (line (a k) Z) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ duty δ r
    · obtain ⟨c, m⟩ := p.spot k x hx
      exact (s.cd.continuous.continuousAt).smul
        (dye.continuous.continuousAt.comp ((OK.regS.smooth m).continuousAt.comp c))
    · apply continuousAt_const (y := 0) |>.congr
      filter_upwards [(duty_compact δ r).isClosed.isOpen_compl.mem_nhds hx] with l hl
      simp [line, s.zero hl]
  exact ⟨int_cpt ct (duty_compact ..) fun _ hx => by rw [line, s.zero hx, zero_smul]⟩

omit [OK] in
lemma ct_knocks {z : Sky}
    (d : ∀ x ∈ duty δ r, ContDiffAt ℝ ∞ (Function.uncurry K) (sky (a k) x, z)) :
    ContinuousOn (knocks (a k) z) (duty δ r) := fun x hx =>
  (Complex.continuous_ofReal.continuousAt.comp ((d x hx).continuousAt.comp_of_eq
    ((p.spot k x hx).1.prodMk continuousAt_const) rfl)).continuousWithinAt

variable {l : Desk} (hl : l ∈ duty δ r)
include hl
variable (k) (i : I)
local notation "rx" => sky (a i) l
local notation "tx" => sky (a k)

lemma term_int (s : Packet δ r Z) (q : ℂ) (n : ℕ) :
    (∫ x, pairF Z (fun y => term P n q (tx y, rx)) x)
      = q^(n+1) * fee (a k) Z ((rx).shift (period ((n+1)*P))) := by
  have d := p.ct_knocks (k := k) (z := (rx).shift _) fun x hx =>
    OK.sound.smooth (free_delayed (p := (tx x, rx))
      (p.later k i l hl x hx) (Nat.succ_pos n))
  rw [← (p.bill s).fee_eq (s.integrable d), ← integral_const_mul]
  simp only [pairF, term, delayed, mul_assoc]

variable (hp : 0 < P) {q : ℂ} (hq : Disk P q)
include hp hq

lemma ct_tail : ContinuousOn (fun x => tail P q (tx x, rx)) (duty δ r) :=
  fun x hx => ((cd_tail (p := (tx x, rx)) hp (p.later k i l hl x hx)
    (hq.wide hp)).continuousAt.comp_of_eq
      (continuousAt_const.prodMk ((p.spot k x hx).1.prodMk continuousAt_const)) rfl).continuousWithinAt

lemma echoes_int (s : Packet δ r Z) :
    (∫ x, pairF Z (fun y => tail P q (tx y, rx)) x) = echoes P q (a k) Z rx := by
  let f (n : ℕ) (x : Desk) := term P n q (tx x, rx)
  have t (x) (hx : x ∈ duty δ r) :
      ContinuousAt (fun y => (q, tx y, rx)) x :=
    continuousAt_const.prodMk ((p.spot k x hx).1.prodMk continuousAt_const)
  have ct (n) : ContinuousOn (f n) (duty δ r) := fun x hx =>
    ((cd_term (p := (tx x, rx)) (p.later k i l hl x hx) q n).continuousAt.comp_of_eq
      (t x hx) rfl).continuousWithinAt
  have lim := s.lim (f := fun N x => ∑ n ∈ Finset.range N, f n x)
    (fun N => continuousOn_finsetSum _ fun n _ => ct n) (p.ct_tail k hl i hp hq)
    (fun x hx => by
      have map : Tendsto (fun v : ℕ × Desk => (Finset.range v.1, q, tx v.2, rx))
          (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (q, tx x, rx)) :=
        (tendsto_finset_range.comp tendsto_fst).prodMk ((t x hx).tendsto.comp tendsto_snd)
      simpa only [Function.comp_def, Function.uncurry, f] using!
        (tailLimit (p := (tx x, rx)) hp (p.later k i l hl x hx) (hq.wide hp)).tendsto.comp map)
  symm
  apply Tendsto.limUnder_eq
  refine lim.congr (fun N => ?_)
  have eq (x) := Finset.sum_mul (Finset.range N) (fun n => f n x) (Z x)
  simp only [pairF, eq]
  change (∫ l, ∑ i ∈ Finset.range N, pairF Z (f i) l) = _
  rw [integral_finsetSum _ (fun n _ => s.integrable (ct n))]
  exact Finset.sum_congr rfl fun n _ => p.term_int k hl i s q n

open Classical in
lemma cross_int (s : Packet δ r Z) :
    (∫ x, pairF Z (fun y => between P q a i k (l, y)) x) +
      (if i = k then knock (a k) Z rx else 0)
    = invoice P q (a k) Z rx := by
  rw [invoice, ← p.echoes_int k hl i hp hq s]
  rcases eq_or_ne i k with eq|ne
  · simp only [eq, between, ↓reduceIte, zero_add]
    exact add_comm ..
  · have int : Integrable (pairF Z (knocks (a k) rx)) :=
      s.integrable (p.ct_knocks fun x hx => cd_kernel (p.quiet k i ne.symm l hl x hx))
    rw [ite_eq_right ne, add_zero, ← integral_knock int, ← integral_add int (s.integrable
      (p.ct_tail k hl i hp hq))]
    exact integral_congr_ae (.of_forall fun x => by
      rw [pairF, between]
      rw [ite_eq_right ne, add_mul]; rfl)
end ClearPatch

/-! ## Physical loop from board -/

namespace Layout
variable {q : ℂ} {h δ r : ℝ} {L : I → Device} {m : Machine I}
variable (l : Layout P q a g L h δ r ε m)
include l

lemma mem (i : I) : i ∈ m.active := by simp [l.active]

variable [OK]
variable (p : ClearPatch P a δ r) {M t : ℝ} (ready : m.Ready M t)
include p ready

lemma deposit (i : I) (j : Fin d) {Z} (s : Packet δ r Z) :
    push (m.E j i) Z = credit (a i) Z j := by
  rw [push_int (s.integrable (ready.E j i (l.mem i)).cd.continuous.continuousOn),
    s.same (l.give i j)]
  exact (p.bill s).give j

variable {f : I → Strip} {r₀ : State} {y : I → Strip} {s : State}
variable (plays : m.Plays f r₀ y s)
include plays

omit p [OK] in
lemma sends (i : I) : Sends (L i) h δ r (m.emits y i) (y i) :=
  (l.jack i).send (ready.jack i (l.mem i)) (plays.cd i (l.mem i))

lemma ledger : s = carry P q s + r₀ + ∑ i, credit (a i) (m.emits y i) := by
  funext j
  have e := plays.edge j
  rw [l.fitted.row, l.active] at e
  simp only [fun i => l.deposit p ready i j (l.sends ready plays i).toPacket,
    Pi.sub_apply, sub_eq_iff_eq_add] at e
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, e]
  abel

variable (hp : 0 < P) (hq : Disk P q)
include hp hq

lemma inbound (i : I) {x} (hx : x ∈ duty δ r) :
    (∑ k, sent (m.K i k) (m.emits y k) x) +
      early (m.jack i).S (m.emits y i) x =
      ∑ k, invoice P q (a k) (m.emits y k) (sky (a i) x) := by
  classical
  have sz (k) := (l.sends ready plays k).toPacket
  let z := sky (a i) x
  have self : early (m.jack i).S (m.emits y i) x =
      ∑ k, if i = k then knock (a k) (m.emits y k) z else 0 := by
    rw [(l.jack i).early (ready.jack i (l.mem i)).regular.cd (sz i) hx]
    simp [z]
  rw [self, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have cd := (cd_slice (ready.K i (l.mem i) k (l.mem k)).cd x)
  have eq : EqOn (fun t => m.K i k (x, t)) (fun t => between P q a i k (x, t)) (duty δ r) :=
    fun _ ht => l.cross i k ⟨hx, ht⟩
  rw [sent, push_int ((sz k).integrable cd.continuous.continuousOn), (sz k).same eq]
  exact p.cross_int k hx i hp hq (sz k)

lemma air {f' : I → Strip} (e : ∀ i, EqOn (f i) (f' i) (duty δ r)) :
    Air P q a L h δ r f' r₀ (m.emits y) (carry P q s) := by
  refine ⟨congrArg _ (l.ledger p ready plays), fun i =>
    (l.sends ready plays i).congr fun x hx => ?_⟩
  have law := congrFun (plays.loop i (l.mem i)) x
  simp only [Pi.add_apply, l.active, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at law
  rw [law, add_assoc, l.inbound p ready plays hp hq i hx, e i hx]
  unfold forecast
  dsimp only
  rw [sky, ← takeIn_sum P q (a i) x]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [l.take i j hx, mul_comm]

end Layout

lemma carry_bound {s : Hy State} (hs : ‖s‖ ≲[b] 1) (hq : Ev (Disk P q)) :
    ‖carry P q s‖ ≲[b] 1 := by
  let G := growth (2*γ) P
  have le : Ev (‖carry P q s‖ ≤ G * ‖act P‖ * ‖s‖) := by
    refine hq.mono fun h => ?_
    rw [carry_apply, norm_smul, mul_assoc]
    exact mul_le_mul h ((act P).le_opNorm _) (norm_nonneg _) (growth_pos ..).le
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) le).trans
    (((bconst _).mul hs).trans (bconst _))

/-- Physical loop. -/
theorem Built.air [OK] [Node.Theory] [Loop.API]
    (ok : Built P a g radius ε)
    (p : Narrow b δ) (w : Narrow b r)
    (dev : ∀ i, Device.Design b (L i) (g i) r)
    (hh : Ev (|h| ≤ 8)) (test : Ev ((q, h^4) ∈ tests P radius))
    {f : Hy (I → Strip)} (hf : ∀ i, Setup b (f i))
    {r₀ : Hy State} (tr : ‖r₀‖ ≲[b] 1) :
    ∃ (Z : Hy (I → Strip)) (x : Hy State),
      Ev (Air P q a L h δ r f r₀ Z x) ∧ ‖x‖ ≲[b] 1 ∧ ∀ i, Tame b (Z i) := by
  have disk := test.mono fun e => e.1.1
  obtain ⟨m, tm, big⟩ := ok.patch p w dev hh disk
  obtain ⟨M, hM, sm⟩ := ((eventually_ge_atTop 1).and big).exists
  obtain ⟨τ, ht, gap⟩ := ok.gap
  obtain ⟨e, B, he, -, -, works⟩ := Loop.API.threshold
    (max (Fintype.card I) (Fintype.card (Fin d))) hM ht one_pos
  have ready := sm e he
  have good : Ev (∃ η, m.Good B η) := by
    filter_upwards [test, ready] with _ t play
    exact ⟨_, works m ((m.active.card_le_univ).trans (le_max_left ..)) (le_max_right ..)
      play.2 (play.1.fitted.strong ok t ht.le gap)⟩
  choose F dF tF eq using fun i => patch_input p w (hf i)
  let f' : Hy (I → Strip) := fun i => F i
  have data : Ev (m.Data f') := by
    filter_upwards [eventually_all.mpr dF] with _ h i _ using h i
  have tame (i : Hy I) : Tame b (f' i) := by
    obtain ⟨i₀, ei⟩ := static i
    exact (tF i₀).of_eq (ei.mono fun v => by rw [v])
  obtain ⟨y, s, plays, ts, sent⟩ := Loop.API.solve tm good (bconst _) data (fun i _ => tame i) tr
  refine ⟨m.emits y, carry P q s, ?_, carry_bound ts disk,
    fun i => (sent i (ready.mono fun v => v.1.mem i)).2⟩
  filter_upwards [ok.clear_patch p w, ready, plays, disk, eventually_all.mpr eq]
    with _ cp v loop hd eq'
  exact v.1.air cp v.2 loop ok.pos hd eq'

end Design
end

/-!
# Weaving twisted forcings

Operations for macro reconstruction in Hk4–Hl.
Split a twisted smooth force in causal halves. Their jump across a
period is a brief force. Conversely every brief force can be repeated
twistedly, with such a splitting. Keep control of local jets,
with full signed-weight control for the half extending into the past.

The point is to use retarded play for one half, Green play for the
other. We derive the resulting defect in twistedness (a finite-mode
jump), and the play readings as a series.
-/

namespace Transport

open EAlg Ultra Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Local control -/

abbrev Force := Ground (Ten ℝ)
abbrev Wire := Cx Force

def move (s : ℝ) : Wire →ₗ[ℂ] Wire :=
  Cx.map (⟨⟨shiftForce s, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Force →ₗ[ℝ] Force)

lemma move_apply (s : ℝ) (F : Wire) (w : ℂ) :
    move s F w = shiftForce s (F w) := rfl

lemma move_neg (s : ℝ) (F : Wire) : move s (move (-s) F) = F := by
  refine Cx.ext fun w => funext fun t => ?_
  change F w (t + s + -s) = _
  rw [add_neg_cancel_right]

lemma move_inj (s : ℝ) : Function.Injective (move s) := by
  refine Function.LeftInverse.injective (g := move (-s)) fun F => ?_
  simpa only [neg_neg] using move_neg (-s) F

def Now (F : Wire) : Prop := ∀ w, Ha.Profile ⊤ (F w)

structure Local (β : Budget) (F : Hy Wire) : Prop where
  now : Ev (Now F)
  jets (w : Hy ℂ) (x : Hy (V 4)) :
    ‖w‖ ≲ 1 → x 0 ≲ 1 → AllJetAt β 1 (F w).uncurry x

section
variable {F G : Wire}

lemma Now.zero : Now 0 := fun _ => Brief.zero.1

lemma Now.add (f : Now F) (g : Now G) : Now (F + G) :=
  fun _ => profile_add (f _) (g _)

lemma Now.smul (f : Now F) (z : ℂ) : Now (z • F) := fun _ => f _

lemma Now.move (f : Now F) (s : ℝ) : Now (move s F) :=
  fun _ => profile_shift (f _) _

end

lemma finiteMul {w z : Hy ℂ} (hw : ‖w‖ ≲ 1) (hz : ‖z‖ ≲ 1) : ‖w*z‖ ≲ 1 := by
  simpa only [norm_mul, one_mul] using hw.mul hz

variable {β : Budget}

namespace Local

variable {F G : Hy Wire}

lemma zero : Local β 0 :=
  ⟨.of_forall Now.zero, fun _ _ _ _ => AllJetAt.zero⟩

lemma add (f : Local β F) (g : Local β G) : Local β (F + G) :=
  ⟨(f.now.and g.now).mono fun e => e.1.add e.2, fun w x hw hx =>
    (f.jets w x hw hx).add (g.jets w x hw hx)⟩

lemma smul (f : Local β F) {z : Hy ℂ} (hz : ‖z‖ ≲ 1) : Local β (z • F) :=
  ⟨f.now.mono fun h => h.smul _, fun w x hw hx => f.jets (w*z) x (finiteMul hw hz) hx⟩

lemma sub (f : Local β F) (g : Local β G) : Local β (F - G) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    f.add (g.smul (Bound.const ‖(-1 : ℂ)‖))

lemma move (f : Local β F) (s : ℝ) : Local β (move s F) := by
  refine ⟨f.now.mono fun h => h.move _, fun w x hw hx => ?_⟩
  simp only [move_apply, shiftForce_uncurry]
  apply AllJetAt.comp_add_left
  refine f.jets _ _ hw ?_
  simpa only [Pi.add_apply, tx_zero] using (Bound.const s).add hx

end Local

lemma jet_pair {F : Hy Wire} (x : Hy (V 4)) (w : Hy ℂ)
    (re : AllJetAt β 1 F.re.uncurry x) (im : AllJetAt β 1 F.im.uncurry x)
    {A : Hy ℝ} (hw : ‖w‖ ≲ A) : AllJetAt β A (F w).uncurry x := by
  have rw' : w.re ≲ A :=
    (Bound.of_abs_le (.of_forall ((Complex.abs_re_le_norm _).trans
      (le_abs_self (‖w‖))))).trans hw
  have iw : w.im ≲ A :=
    (Bound.of_abs_le (.of_forall ((Complex.abs_im_le_norm _).trans
      (le_abs_self (‖w‖))))).trans hw
  simp only [Cx.formula]
  simpa only [mul_one] using!
    (re.const_smul (β.of_bound rw')).sub (im.const_smul (β.of_bound iw))

lemma Local.std {F : Wire} (d : Now F) : Local β F :=
  ⟨.of_forall d, fun w x hw hx => jet_pair x w
    (profile_jets (d _) x hx) (profile_jets (d _) x hx) hw⟩

/-! ## Splitting -/

def Late (s : ℝ) (F : Wire) := ∀ w, Past s (F w)
def Early (s : ℝ) (F : Wire) := ∀ w, Future s (F w)

/-- A splitting across one period, with jump A. -/
structure Loom where
  H : Wire
  J : Wire
  A : Wire

namespace Loom

def total (u : Loom) : Wire := u.H + u.J

structure Laws (P : ℝ) (z : ℂ) (u : Loom) : Prop where
  pos : 0 < P
  nz : z ≠ 0
  late : ∃ s, Late s u.H
  early : ∃ t, Early t u.J
  nowH : Now u.H
  nowJ : Now u.J
  moveH : move P u.H = z • u.H + move P u.A
  twist : move P u.total = z • u.total

structure Card (β : Budget) (P : ℝ) (z : Hy ℂ) (u : Hy Loom) : Prop where
  laws : Ev (Laws P z u)
  late : ∃ s : ℝ, Ev (Late s u.H)
  early : ∃ t : ℝ, Ev (Early t u.J)
  H : Local β u.H
  J : Local β u.J
  A : Local β u.A

variable {P r : ℝ}

namespace Laws

variable {z : ℂ} {u : Loom} (g : Laws P z u)
include g

lemma moveJ : move P u.J = z • u.J - move P u.A := by
  have e := g.twist
  rw [total, map_add, g.moveH, smul_add, add_assoc, add_right_inj] at e
  exact eq_sub_of_add_eq' e

lemma knot : u.A = u.H - z • move (-P) u.H := by
  apply move_inj P
  rw [map_sub, map_smul, move_neg, g.moveH, add_sub_cancel_left]

lemma knot' : u.A = z • move (-P) u.J - u.J := by
  apply move_inj P
  rw [map_sub, map_smul, move_neg, g.moveJ, sub_sub_cancel]

lemma ret (w) : RetForce (u.H w) :=
  ⟨g.nowH w, g.late.choose, g.late.choose_spec w⟩

lemma retA (w) : RetForce (u.A w) := by
  rw [g.knot]
  exact (g.ret w).sub ((g.ret _).shift _)

lemma lateA {s} (hs : Late s u.H) : Late s u.A := by
  intro w t ht
  rw [g.knot, Cx.sub_apply, Pi.sub_apply, Cx.smul_apply, move_apply, shiftForce,
    hs _ _ ht, hs _ _ (by linarith [g.pos]), sub_zero]

lemma earlyA {s} (hs : Early s u.J) : Early (s+P) u.A := by
  intro w t ht
  rw [g.knot', Cx.sub_apply, Pi.sub_apply, Cx.smul_apply, move_apply, shiftForce,
    hs _ _ (by linarith), hs _ _ (by linarith [g.pos]), sub_zero]

lemma brief (w) : Brief (u.A w) :=
  ⟨(g.retA w).1, (g.retA w).2, _, g.earlyA g.early.choose_spec w⟩

lemma iter (n : ℕ) (w) :
    shiftForce (n*P) (u.total (w*(z⁻¹)^n)) = u.total w := by
  induction n with
  | zero =>
    funext t
    simp [shiftForce]
  | succ n ih =>
    have h := congrArg (fun F : Wire => F (w*(z⁻¹)^(n+1))) g.twist
    simp only [move_apply, Cx.smul_apply, pow_succ, ← mul_assoc, inv_mul_cancel_right₀ g.nz] at h
    funext t
    rw [shiftForce, pow_succ, ← mul_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (congrFun h _).trans (congrFun ih t)

lemma std : Card β P z u :=
  ⟨.of_forall g, ⟨_, .of_forall g.late.choose_spec⟩, ⟨_, .of_forall g.early.choose_spec⟩,
   Local.std g.nowH, Local.std g.nowJ, Local.std (fun w => (g.retA w).1)⟩

end Laws

namespace Card

variable {z : Hy ℂ} {u : Hy Loom} (h : Card β P z u)
include h

lemma pos : 0 < P := ev_const.mp (h.laws.mono fun g => g.pos)

lemma total : Local β u.total := h.H.add h.J

variable {w : Hy ℂ} (hw : ‖w‖ ≲ 1)
include hw

lemma ret : TameRet β (u.H w) :=
  ⟨h.H.now.mono (fun g => g w), ⟨_, h.late.choose_spec.mono fun e => e w⟩,
    fun x => h.H.jets w x hw⟩

lemma brief : TameBrief β (u.A w) := by
  obtain ⟨s, hs⟩ := h.late
  obtain ⟨t, ht⟩ := h.early
  exact ⟨⟨h.A.now.mono fun g => g w,
    ⟨s, (h.laws.and hs).mono fun e => e.1.lateA e.2 w⟩,
    fun x => h.A.jets w x hw⟩, t+P, (h.laws.and ht).mono fun e => e.1.earlyA e.2 w⟩

/-! ## The signed weight -/

variable (hr : r ≤ 0) (hz : Ev (‖z⁻¹‖ ≤ Real.exp (-r*P)))
include hr hz

lemma pastJet (x : Hy (V 4)) (hx : Ev (x 0 < 0)) :
    AllJetAt β (Real.exp (r * x 0)) (u.total w).uncurry x := by
  have ex : Ev (∃ n : ℕ, x 0 + n*P ∈ Icc (-P) 0) := by
    refine hx.mono fun hx' => ?_
    let y := -(x 0) / P
    refine ⟨⌊y⌋₊, ?_, ?_⟩
    · have e := (div_lt_iff₀ h.pos).mp (Nat.lt_floor_add_one y)
      linarith
    · have e := (le_div_iff₀ h.pos).mp (Nat.floor_le (div_nonneg (neg_nonneg.mpr hx'.le) h.pos.le))
      linarith
  obtain ⟨n, hn⟩ := ev_exists.mp ex
  let y : Hy (V 4) := tx (n*P) 0 + x
  have ny : y 0 ≲ 1 := by
    refine bound_one_iff.mpr ⟨P, hn.mono fun e => ?_⟩
    simpa only [y, Pi.add_apply, tx_zero, add_comm] using abs_le.mpr ⟨e.1, e.2.trans h.pos.le⟩
  have cost : ‖(z⁻¹)^n‖ ≲ Real.exp (r * x 0) := by
    refine Bound.of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hz, hn] with _ e b
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) e n).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, neg_mul, mul_neg, mul_left_comm, ← mul_neg]
    exact mul_le_mul_of_nonpos_left (by linarith [b.2]) hr
  have cost' : ‖w*(z⁻¹)^n‖ ≲ Real.exp (r * x 0) := by
    simpa only [norm_mul, one_mul] using hw.mul cost
  refine ((jet_pair y _ (h.total.jets 1 y (.const _) ny)
    (h.total.jets _ y (.const _) ny) cost').comp_add_left _).congr ?_
  exact h.laws.mono fun g => Eq.eventuallyEq
    (((congrArg Ground.uncurry (g.iter n w)).symm).trans (shiftForce_uncurry ..))

lemma weight (x : Hy (V 4)) :
    AllJetAt β (Real.exp (r * x 0)) (u.J w).uncurry x := by
  obtain ⟨s, hs⟩ := h.late
  obtain ⟨t, ht⟩ := h.early
  rcases ev_or.mp (.of_forall (lt_or_ge (x 0) (min s 0))) with past|later
  · refine (h.pastJet hw hr hz x (past.mono fun e => (lt_min_iff.mp e).2)).congr ?_
    filter_upwards [past, hs] with _ e lo
    filter_upwards [((continuous_apply 0).tendsto x) (gt_mem_nhds (lt_min_iff.mp e).1)]
      with y hy
    rw [Ground.uncurry_apply, Ground.uncurry_apply, Loom.total, Cx.add_apply,
      Pi.add_apply, lo _ _ hy.le, zero_add]
  rcases ev_or.mp (.of_forall (lt_or_ge t (x 0))) with late|mid
  · refine AllJetAt.zero.congr ?_
    filter_upwards [late, ht] with _ e hi
    filter_upwards [((continuous_apply 0).tendsto x) (lt_mem_nhds e)] with y hy
    exact congrFun (hi _ _ hy.le) _
  · have nx : x 0 ≲ 1 :=
      bound_one_iff.mpr ⟨max (-(min s 0)) t,
        (later.and mid).mono fun e => abs_le'.mpr
          ⟨le_max_of_le_right e.2, le_max_of_le_left (neg_le_neg e.1)⟩⟩
    refine (h.J.jets w x hw nx).mono (β.of_bound ?_)
    apply Bound.of_at (Real.exp (-(r*t)))
    filter_upwards [mid] with _ e
    rw [abs_one, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonpos_left e hr]

end Card

lemma Laws.full {z : ℂ} {u : Loom} (g : Laws P z u)
    (hr : r ≤ 0) (hz : ‖z⁻¹‖ ≤ Real.exp (-r*P)) (w : ℂ) : FullForce r (u.J w) :=
  ⟨g.nowJ w, g.std.weight (.const _) hr (.of_forall hz)⟩

lemma Card.full {z : Hy ℂ} {u : Hy Loom} (h : Card β P z u)
    (hr : r ≤ 0) (hz : Ev (‖z⁻¹‖ ≤ Real.exp (-r*P))) {w : Hy ℂ} (hw : ‖w‖ ≲ 1) :
    TameFull β r (u.J w) :=
  ⟨(h.laws.and hz).mono fun e => e.1.full hr e.2 w, h.weight hw hr hz⟩

end Loom

/-! ## External force splitting -/

def ahead : Wire →ₗ[ℂ] Wire :=
  Cx.map {
    toFun := fun F t => Real.smoothTransition t • F t
    map_add' := fun _ _ => funext fun _ => smul_add ..
    map_smul' := fun c _ => funext fun _ => smul_comm _ c _
  }

lemma ahead_field (F : Wire) (w : ℂ) :
    (ahead F w).uncurry = fun x => Real.smoothTransition (x 0) • (F w).uncurry x := rfl

lemma Local.ahead {F : Hy Wire} (f : Local β F) : Local β (ahead F) where
  now := f.now.mono fun g w =>
    ⟨(Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 4))).smul (g w).cd,
     fun t x k => congrArg (Real.smoothTransition t • ·) ((g w).per t x k)⟩
  jets w x hw hx := by
    let l := (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ)
    have j : AllJetAt β 1 (fun y => y 0) x :=
      AllJetAt.of_clm (x := x) (L := l)
        (β.of_bound (.const _)) (β.of_bound hx.abs)
    obtain ⟨M, hM⟩ := bound_one_iff.mp hx
    have t := j.comp_left (AllJetAt.of_compact (isCompact_Icc (a := -M) (b := M))
      (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
      (hM.mono fun e => abs_le.mp e))
    simpa only [ahead_field, mul_one] using t.smul (f.jets w x hw hx)

def external (P : ℝ) (z : ℂ) (F : Wire) : Loom where
  H := ahead F
  J := F - ahead F
  A := ahead F - z • move (-P) (ahead F)

lemma total_external (P : ℝ) (z : ℂ) (F : Wire) : (external P z F).total = F :=
  add_sub_cancel ..

variable {P : ℝ}

lemma externalCard {z : Hy ℂ} {F : Hy Wire} (f : Local β F) (hp : 0 < P)
    (hz : ‖z‖ ≲ 1) (nz : Ev (z ≠ 0)) (twist : Ev (move P F = z • F)) :
    Loom.Card β P z (external P z F) := by
  have hs : Ev (Late 0 (ahead F)) := .of_forall fun w t ht => by
    change Real.smoothTransition t • F w t = 0
    rw [Real.smoothTransition.zero_of_nonpos ht, zero_smul]
  have ht : Ev (Early 1 (F - ahead F)) := .of_forall fun w t ht => by
    change F w t - Real.smoothTransition t • F w t = 0
    rw [Real.smoothTransition.one_of_one_le ht, one_smul, sub_self]
  refine ⟨?_, ⟨_, hs⟩, ⟨_, ht⟩, f.ahead, f.sub f.ahead, f.ahead.sub ((f.ahead.move _).smul hz)⟩
  filter_upwards [hs, ht, f.ahead.now, (f.sub f.ahead).now, nz, twist] with _ s t h j n e
  refine ⟨hp, n, ⟨_, s⟩, ⟨_, t⟩, h, j, ?_, by rwa [total_external]⟩
  dsimp only [external]
  rw [map_sub, map_smul, move_neg, add_sub_cancel]

/-! ## Repetition of a brief pulse -/

def turns (P : ℝ) (z : ℂ) (F : Wire) (n : ℕ) :=
  ∑ k ∈ Finset.range n, z^k • move (k*P) F

def rest (f : ℕ → Wire) (t : ℝ) : ℕ :=
  Classical.epsilon fun n => ∀ m ≥ n, ∀ w, f m w t = f n w t

def restAt (f : ℕ → Wire) : Wire :=
  Cx.ofLinear {
    toFun := fun w t => f (rest f t) w t
    map_add' := fun x y => funext fun t => congrFun (map_add (f (rest f t)) x y) t
    map_smul' := fun c x => funext fun t => congrFun (map_smul (f (rest f t)) c x) t
  }

lemma restAt_eq {f : ℕ → Wire} {n : ℕ} {t : ℝ} (h : ∀ m ≥ n, ∀ w, f m w t = f n w t) (w) :
    restAt f w t = f n w t := by
  rcases le_total n (rest f t) with le|le
  · exact h _ le _
  · have e : ∀ m ≥ rest f t, ∀ w, f m w t = f (rest f t) w t :=
      Classical.epsilon_spec (show ∃ n, ∀ m ≥ n, ∀ w, f m w t = f n w t from ⟨n, h⟩)
    exact (e _ le w).symm

/-- Repeating into a half line: shifted pulses. -/
def roll (P : ℝ) (z : ℂ) (F : Wire) := restAt (turns P z F)

/-- Can repeat if the pulse vanishes in the right direction. -/
def Stop (P s : ℝ) (F : Wire) :=
  (0 < P ∧ Early s F) ∨ (P < 0 ∧ Late s F)

section

variable {F : Wire} {s : ℝ}

lemma turns_succ (F : Wire) (P : ℝ) (z : ℂ) (n : ℕ) :
    turns P z F (n+1) = F + z • move P (turns P z F n) := by
  rw [turns, Finset.sum_range_succ', turns, map_sum, Finset.smul_sum, add_comm]
  congr 1
  · rw [Nat.cast_zero, zero_mul, pow_zero, one_smul]
    exact Cx.ext fun w => funext fun t => by rw [move_apply, shiftForce, add_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_smul, pow_succ']
    refine congrArg ((z*z^k) • ·) (Cx.ext fun w => funext fun t => ?_)
    simp only [move_apply, shiftForce, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm (_*P), add_assoc]

lemma roll_rest (P : ℝ) {t : ℝ} {n : ℕ}
    (h : ∀ k : ℕ, n ≤ k → ∀ w, F w (t+k*P) = 0) (z w : ℂ) :
    roll P z F w t = turns P z F n w t := by
  apply restAt_eq
  intro m hm v
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [turns, Finset.sum_range_succ, Cx.add_apply, Pi.add_apply, Cx.smul_apply, move_apply,
      shiftForce, h k hk, add_zero]
    exact ih

lemma roll_window (P s T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Wire, Stop P s G → ∀ t, |t| ≤ T → ∀ z w,
      roll P z G w t = turns P z G n w t := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((|s|+T)/|P|)
  filter_upwards [eventually_ge_atTop N] with n hn G hg t ht
  refine roll_rest _ (fun k hk w => ?_)
  have lo := hN.trans (Nat.cast_le.mpr (hn.trans hk))
  rcases hg with ⟨hp, g⟩|⟨hp, g⟩
  · rw [abs_of_pos hp, div_le_iff₀ hp] at lo
    exact g w _ (by linarith [le_abs_self s, neg_le_abs t])
  · rw [abs_of_neg hp, div_le_iff₀ (neg_pos.mpr hp)] at lo
    exact g w _ (by linarith [neg_le_abs s, le_abs_self t])

lemma roll_patch (P s T : ℝ) :
    ∃ n, ∀ G : Wire, Stop P s G → ∀ x : V 4, |x 0| ≤ T → ∀ z w,
      (roll P z G w).uncurry =ᶠ[𝓝 x] (turns P z G n w).uncurry := by
  obtain ⟨n, h⟩ := (roll_window P s (T+1)).exists
  refine ⟨n, fun G g x hx z w => ?_⟩
  filter_upwards [((continuous_apply 0).abs.tendsto x)
    (ge_mem_nhds (hx.trans_lt (lt_add_one T)))] with y hy
  exact congrFun (h G g _ hy z w) _

lemma Stop.limit (g : Stop P s F) (t : ℝ) (z w : ℂ) :
    ∀ᶠ n in atTop, roll P z F w t = turns P z F n w t :=
  (roll_window P s |t|).mono fun _ h => h F g t le_rfl z w

lemma Stop.recur (g : Stop P s F) (z : ℂ) :
    roll P z F = F + z • move P (roll P z F) := by
  refine Cx.ext fun w => funext fun t => ?_
  obtain ⟨n, e, p⟩ := (((tendsto_add_atTop_nat 1).eventually (g.limit t z w)).and
    (g.limit (t+P) z (w*z))).exists
  rw [e, turns_succ]
  simp only [Cx.add_apply, Cx.smul_apply, Pi.add_apply, move_apply, shiftForce, p]

lemma roll_late (hp : P < 0) (g : Late s F) (z : ℂ) : Late s (roll P z F) := by
  intro w t ht
  rw [roll_rest P (n := 0) (fun k _ _ => g _ _ ((add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hp.le)).trans ht))]
  simp [turns]

lemma roll_early (hp : 0 < P) (g : Early s F) (z : ℂ) : Early s (roll P z F) := by
  intro w t ht
  rw [roll_rest P (n := 0) (fun k _ _ => g _ _ (ht.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg k) hp.le))))]
  simp [turns]

lemma roll_now (g : Stop P s F) (hf : Now F) (z : ℂ) : Now (roll P z F) := by
  have ht (n) : Now (turns P z F n) := by
    induction n with
    | zero => simpa only [turns, Finset.range_zero, Finset.sum_empty] using Now.zero
    | succ n ih =>
      rw [turns_succ]
      exact hf.add ((ih.move P).smul z)
  intro w
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨n, h⟩ := roll_patch P s |x 0|
    exact (ht n w).cd.contDiffAt.congr_of_eventuallyEq (h F g x le_rfl z w)
  · intro t
    obtain ⟨n, h⟩ := (g.limit t z w).exists
    rw [h]
    exact (ht n w).per t

end

lemma roll_local {F : Hy Wire} {z : Hy ℂ} {s : ℝ}
    (g : Ev (Stop P s F)) (f : Local β F) (hz : ‖z‖ ≲ 1) :
    Local β (roll P z F) where
  now := (g.and f.now).mono fun e => roll_now e.1 e.2 _
  jets w x hw hx := by
    have ht (n : ℕ) : Local β (turns P z F n) := by
      induction n with
      | zero =>
        simp only [turns, Finset.range_zero, Finset.sum_empty]
        exact Local.zero
      | succ n ih =>
        simp only [turns_succ]
        exact f.add ((ih.move P).smul hz)
    obtain ⟨T, hT⟩ := bound_one_iff.mp hx
    obtain ⟨n, h⟩ := roll_patch P s T
    exact ((ht n).jets w x hw hx).congr ((g.and hT).mono fun e => h F e.1 x e.2 z w)

def pulse (P : ℝ) (z : ℂ) (F : Wire) : Loom where
  H := roll (-P) z F
  J := roll P z⁻¹ F - F
  A := F

lemma pulse_late {s} {F : Wire} (hp : 0 < P) (hf : Late s F) (z : ℂ) :
    Late s (pulse P z F).H := roll_late (neg_lt_zero.mpr hp) hf _

lemma pulse_early {s} {F : Wire} (hp : 0 < P) (hf : Early s F) (z : ℂ) :
    Early s (pulse P z F).J := by
  intro w t ht
  change _ - F w t = 0
  exact sub_eq_zero.mpr ((roll_early hp hf z⁻¹ w t ht).trans (hf w t ht).symm)

lemma pulse_laws {s t} {F : Wire} (hp : 0 < P)
    (d : Now F) (late : Late s F) (early : Early t F)
    {z : ℂ} (nz : z ≠ 0) : Loom.Laws P z (pulse P z F) := by
  have nh : Stop (-P) s F := .inr ⟨neg_lt_zero.mpr hp, late⟩
  have nj : Stop P t F := .inl ⟨hp, early⟩
  have jr : (pulse P z F).J = z⁻¹ • move P (roll P z⁻¹ F) :=
    sub_eq_iff_eq_add'.mpr (nj.recur _)
  have mh : move P (roll (-P) z F) = z • roll (-P) z F + move P F := by
    nth_rw 1 [nh.recur z]
    rw [map_add, map_smul, move_neg, add_comm]
  refine ⟨hp, nz, ⟨_, pulse_late hp late z⟩, ⟨_, pulse_early hp early z⟩,
    roll_now nh d z, ?_, mh, ?_⟩
  · rw [jr]
    exact ((roll_now nj d _).move _).smul _
  · have e := congrArg (z • ·) jr
    rw [smul_smul, mul_inv_cancel₀ nz, one_smul] at e
    rw [Loom.total, map_add, smul_add, e]
    dsimp only [pulse]
    rw [mh, map_sub, add_assoc, add_sub_cancel]

lemma pulseCard {F : Hy Wire} {z : Hy ℂ} {s t : ℝ}
    (hp : 0 < P) (d : Local β F) (late : Ev (Late s F)) (early : Ev (Early t F))
    (hz : ‖z‖ ≲ 1) (q : ‖z⁻¹‖ ≲ 1) (nz : Ev (z ≠ 0)) :
    Loom.Card β P z (pulse P z F) where
  laws := by
    filter_upwards [d.now, late, early, nz] with _ a h j n using pulse_laws hp a h j n
  late := ⟨s, late.mono fun e => pulse_late hp e z⟩
  early := ⟨t, early.mono fun e => pulse_early hp e z⟩
  H := roll_local (late.mono fun e => .inr ⟨neg_lt_zero.mpr hp, e⟩) d hz
  J := (roll_local (early.mono fun e => .inl ⟨hp, e⟩) d q).sub d
  A := d

lemma Stop.unique {F : Wire} {s : ℝ} (g : Stop P s F) (x : V 4)
    (alone : ∀ k : ℕ, k ≠ 0 → ∀ w, (F w).uncurry (tx (k*P) 0 + x) = 0) (z w : ℂ) :
    (roll P z F w).uncurry x = (F w).uncurry x := by
  obtain ⟨n, hn, e⟩ := ((eventually_gt_atTop 0).and (g.limit (x 0) z w)).exists
  rw [Ground.uncurry_apply, e, turns, Cx.sum_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · rw [pow_zero, one_smul, Nat.cast_zero, zero_mul, move_apply, shiftForce, add_zero]; rfl
  · intro k _ hk
    rw [Cx.smul_apply, move_apply]
    change (shiftForce _ (F _)).uncurry x = _
    rw [shiftForce_uncurry]
    exact alone k hk _

lemma pulse_unique {F : Wire} {s t : ℝ} (hp : 0 < P)
    (late : Late s F) (early : Early t F) (x : V 4)
    (alone : ∀ k : ℤ, k ≠ 0 → ∀ w, (F w).uncurry (tx (k*P) 0 + x) = 0) (z w : ℂ) :
    ((pulse P z F).total w).uncurry x = (F w).uncurry x := by
  have nh : Stop (-P) s F := .inr ⟨neg_lt_zero.mpr hp, late⟩
  have nj : Stop P t F := .inl ⟨hp, early⟩
  change (roll (-P) z F w).uncurry x +
    ((roll P z⁻¹ F w).uncurry x - (F w).uncurry x) = _
  rw [nh.unique, nj.unique, sub_self, add_zero]
  · intro k hk
    simpa using alone k (by exact_mod_cast hk)
  · intro k hk
    simpa using alone (-k) (by simpa)

/-! ## Combining macro plays -/

open Distr
variable [Tracks] {e : Cal.Env} {d : ℕ}

structure Tone (b : Scope e d) (F : Force) (a : Song e.θ) : Prop where
  drive : a.drive = Drive.accel F
  plays : b.τ.Plays a
  reads {z} : z ∈ b.recv → b.Reads a z
  field {x} : x ∈ b.heart → Sm a.u.uncurry x
  sky {z} : z ∈ b.recv → Sm (b.read a) z
  resid {x} : x ∈ b.heart → sp x ∈ Ha.ki → x ∉ b.τ.setup.locus →
    lapp b.lc a.u.uncurry x = F.uncurry x

structure Music (b : Scope e d) (β : Budget) (F : Hy Wire) (a : Hy (Cx (Song e.θ))) : Prop where
  input : Local β F
  tone : Ev (∀ w, Tone b (F w) (a w))
  tame {w : Hy ℂ} : ‖w‖ ≲ 1 → b.Tame β 1 (a w)

variable {b : Scope e d}

lemma tone {F a} (h : b.Played F a) : Tone b F a :=
  ⟨h.drive, h.plays, h.reads, h.field, h.sky, fun _ => h.resid⟩

omit [Tracks] in
lemma wave_add (c : V 4 → WJ.LC SymIx ℝ) {x : V 4} {f g : V 4 → Ten ℝ}
    (df : ContDiffAt ℝ ∞ f x) (dg : ContDiffAt ℝ ∞ g x) :
    lapp c (f+g) x = lapp c f x + lapp c g x := by
  rw [lapp, lapp, lapp, j2_add (df.of_le (by decide)) (dg.of_le (by decide)),
    WJ.LC.resid_add]

omit [Tracks] in
lemma field_add {θ : Turf} (a b : Song θ) :
    (a+b).u.uncurry = a.u.uncurry + b.u.uncurry := by
  rfl

lemma Tone.add [StateAPI] [Sky.ReadAPI] {F G a u}
    (f : Tone b F a) (g : Tone b G u) : Tone b (F+G) (a+u) where
  drive := by rw [map_add, f.drive, g.drive, map_add]
  plays := f.plays.add g.plays
  reads hz := by
    rw [Scope.Reads, map_add, map_add]
    exact Sky.ReadAPI.add (f.reads hz) (g.reads hz)
  field hx := by rw [field_add]; exact (f.field hx).add (g.field hx)
  sky hz := by rw [map_add]; exact (f.sky hz).add (g.sky hz)
  resid hx hk hl := by
    rw [field_add, wave_add _ (f.field hx).cd (g.field hx).cd, f.resid hx hk hl, g.resid hx hk hl]
    rfl

lemma tame_add [StateAPI] {a u : Hy (Song e.θ)} (h : b.Tame β 1 a) (k : b.Tame β 1 u) : b.Tame β 1 (a+u) where
  slice := by
    simp only [map_add]
    exact EvValid.add (Ev.of_forall st_valid) h.slice k.slice
  field hx _ hy := (h.field hx hy).add (k.field hx hy)
  sky hx _ hy := by
    simp only [map_add]
    exact (h.sky hx hy).add (k.sky hx hy)

lemma Music.add [StateAPI] [Sky.ReadAPI] {F G : Hy Wire} {a u : Hy (Cx (Song e.θ))}
    (f : Music b β F a) (g : Music b β G u) : Music b β (F+G) (a+u) where
  input := f.input.add g.input
  tone := (f.tone.and g.tone).mono fun e w => (e.1 w).add (e.2 w)
  tame := fun {w} hw => by
    simp only [Cx.add_apply]
    exact tame_add (f.tame (w := w) hw) (g.tame (w := w) hw)

lemma Music.mode (m : b.Macros) {v : Hy (Cx (V d))}
    (hv : ∀ w : Hy ℂ, ‖w‖ ≲ 1 → ‖v w‖ ≲[β] 1) :
    Music b β 0 (Cx.map b.mode v) where
  input := Local.zero
  tone := .of_forall fun w => Transport.tone (m.mode (v w))
  tame hw := m.mode_bound (hv _ hw)

lemma Music.add_sum [StateAPI] [Sky.ReadAPI] {F : Hy Wire} {a : Hy (Cx (Song e.θ))}
    (f : Music b β F a) {I : Type} {G : Hy (I → Wire)} {v : Hy (I → Cx (Song e.θ))}
    (s : Finset I) (g : ∀ i, Music b β (G i) (v i)) :
    Music b β (F + ∑ i ∈ s, G i) (a + ∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero] using f
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, add_left_comm] using (g i).add ih

/-! ## Loom play -/

def weave (b : Scope e d) (u : Loom) : Cx (Song e.θ) :=
  Cx.map b.ret u.H + Cx.map b.green u.J

theorem Loom.Card.music [StateAPI] [Sky.ReadAPI] {z : Hy ℂ} {u : Hy Loom}
    (h : Loom.Card β P z u) (m : b.Macros)
    (hr : b.r ≤ 0) (hz : Ev (‖z⁻¹‖ ≤ Real.exp (-b.r*P))) :
    Music b β u.total (weave b u) where
  input := h.total
  tone := (h.laws.and hz).mono fun g w =>
    (tone (m.ret (g.1.ret w))).add (tone (m.green (g.1.full hr g.2 w)))
  tame := fun {w} hw =>
    tame_add (m.ret_bound (h.ret (w := w) hw)) (m.green_bound (h.full hr hz (w := w) hw))

lemma Loom.Laws.defect {z : ℂ} {u : Loom} (g : Loom.Laws P z u)
    (m : b.Macros) (hr : b.r ≤ 0) (hz : ‖z⁻¹‖ ≤ Real.exp (-b.r*P))
    {N : ℕ} (hP : P = N * b.P) (w : ℂ) :
    Song.shift b.P N (weave b u w) = weave b u (w*z)
      + b.mode ((b.A ^ N) (b.B (u.A w))) := by
  have eH : shiftForce P (u.H w) = u.H (w*z) + shiftForce P (u.A w) :=
    congrArg (fun F : Wire => F w) g.moveH
  have eJ : shiftForce P (u.J w) = u.J (w*z) - shiftForce P (u.A w) :=
    congrArg (fun F : Wire => F w) g.moveJ
  have eB := m.B_shift (g.brief w) N
  rw [Int.cast_natCast, zpow_natCast, ← hP] at eB
  simp only [weave, Cx.add_apply, Cx.map_apply]
  rw [map_add, m.ret_shift (g.ret w), m.green_shift (g.full hr hz w), Int.cast_natCast, ← hP,
    eH, eJ, map_add, map_sub, ← eB, ← m.ret_green ((g.brief w).shift P)]
  abel

/-- Complex port reading at one sky. -/
def mic (b : Scope e d) (c : Sky) : Cx (Song e.θ) →ₗ[ℂ] ℂ :=
  Cx.realEquiv.symm.toLinearMap.comp (Cx.map ((LinearMap.proj c).comp b.read))

omit [Tracks] in
lemma re_mic (b : Scope e d) (c : Sky) (a : Cx (Song e.θ)) :
    (mic b c a).re = b.read (a 1) c := rfl

omit [Tracks] in
lemma im_mic (b : Scope e d) (c : Sky) (a : Cx (Song e.θ)) :
    (mic b c a).im = b.read (a (-Complex.I)) c := rfl

namespace Loom.Laws

variable {z : ℂ} {u : Loom} (g : Laws P z u)
variable (m : b.Macros) {c : Sky} (hc : c ∈ b.recv)
variable {N : ℕ} (hP : P = N * b.P)

include m hc hP in
lemma green_mic {F : Wire} (f : ∀ w, FullForce b.r (F w)) :
    mic b (c.shift P) (Cx.map b.green F) = mic b c (Cx.map b.green (move P F)) := by
  have e (w) := (m.green (f w)).read_shift hc N
  simp only [fun w => m.green_shift (f w), Int.cast_natCast, ← hP] at e
  exact Complex.ext (e _) (e _)

include m hc hP in
lemma green_decay {q : ℂ} (hq : ‖q‖ < Real.exp (-b.r*P)) {F : Wire}
    (f : ∀ w, FullForce b.r (F w)) :
    Tendsto (fun n : ℕ => q^n * mic b (c.shift (n*P)) (Cx.map b.green F))
      atTop (𝓝 0) := by
  let E := Real.exp (b.r*P)
  have lt : ‖q‖ * E < 1 :=
    (mul_lt_mul_of_pos_right hq (Real.exp_pos _)).trans_eq (by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero])
  rw [tendsto_iff_near]
  intro n hn
  let y : Hy ℂ := mic b (c.shift (n*P)) (Cx.map b.green F)
  have a (w : ℂ) :
      |b.read (b.green (F w)) (c.shift (n*P))| ≲ E^n := by
    have r := Budget.bound_base.mp (m.green_sky (β := .base) (f w).tame
      ((n:ℤ)*N) hc (w := c) tendsto_const_nhds).val
    have eq (n : ℕ) : Real.exp (b.r*(n*P)) = E^n := by
      rw [mul_left_comm, Real.exp_nat_mul]
    simpa only [Real.norm_eq_abs, Int.cast_mul, Int.cast_natCast, mul_assoc, ← hP, eq] using r
  have mcost : ‖y‖ ≲ E^n := by
    refine (Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Complex.norm_le_abs_re_add_abs_im y))).trans ?_
    exact (a 1).add (a (-Complex.I))
  have cst : ‖q^n * y‖ ≲ (‖q‖ * E)^n := by
    simp only [norm_mul, norm_pow, mul_pow]
    exact Bound.rfl.mul mcost
  obtain ⟨C, _, h⟩ := cst
  have tn := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (norm_nonneg q) (Real.exp_pos _).le) lt).comp hn
  have v := tn.abs.const_mul C
  rw [abs_zero, mul_zero] at v
  exact squeeze_zero_norm' (h.mono fun e => (le_abs_self _).trans e) v

variable (hr : b.r ≤ 0) (hz : ‖z⁻¹‖ < Real.exp (-b.r*P))
include g m hr hz hc hP

lemma step :
    z⁻¹ * mic b (c.shift P) (Cx.map b.green u.A)
      = mic b c (Cx.map b.green u.J) - z⁻¹ * mic b (c.shift P) (Cx.map b.green u.J) := by
  rw [green_mic m hc hP (fun w => (g.brief w).full _),
    green_mic m hc hP (g.full hr hz.le),
    g.moveJ, map_sub, map_sub, map_smul, map_smul, smul_eq_mul,
    mul_sub, inv_mul_cancel_left₀ g.nz, sub_sub_cancel]

/-- Negative repeats, telescoped. -/
lemma repeats (env : b.Window b.recv) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (z⁻¹)^(k+1) *
      mic b (c.shift ((k+1)*P)) (Cx.map b.green u.A))
      atTop (𝓝 (mic b c (Cx.map b.green u.J))) := by
  let f (n : ℕ) := (z⁻¹)^n * mic b (c.shift (n*P)) (Cx.map b.green u.J)
  have t := (green_decay m hc hP hz (g.full hr hz.le)).const_sub (mic b c (Cx.map b.green u.J))
  rw [sub_zero] at t
  have start : f 0 = mic b c (Cx.map b.green u.J) := by simp [f, Sky.shift]
  refine t.congr fun n => ?_
  change _ - f n = _
  rw [← start, ← Finset.sum_range_sub' f]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc' : c.shift (k*P) ∈ b.recv := by
    simpa only [Int.cast_mul, Int.cast_natCast, mul_assoc, ← hP] using env.shift hc ((k:ℤ)*N)
  have e : c.shift ((k+1)*P) = (c.shift (k*P)).shift P := by
    simp [Sky.shift, add_mul, add_assoc, ← tx_add]
  dsimp only [f]
  rw [pow_succ, Nat.cast_add, Nat.cast_one, e, mul_assoc, mul_assoc,
    g.step m hc' hP hr hz, mul_sub]

omit hP hr hz in
lemma ret_current {s : ℝ} (hs : Late s u.H) (le : c.t ≤ s+P) :
    mic b c (Cx.map b.ret u.H) = mic b c (Cx.map b.ret u.A) := by
  have step (w) : b.read (b.ret (u.A w)) c = b.read (b.ret (u.H w)) c := by
    have zero := m.ret_read_zero ((g.ret (w*z)).shift (-P)) ((hs (w*z)).shift (-P)) hc
      (by rwa [sub_neg_eq_add])
    rw [g.knot, Cx.sub_apply, Cx.smul_apply, move_apply, map_sub, map_sub, Pi.sub_apply, zero, sub_zero]
  exact Complex.ext (step _).symm (step _).symm

end Loom.Laws

end Transport

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
