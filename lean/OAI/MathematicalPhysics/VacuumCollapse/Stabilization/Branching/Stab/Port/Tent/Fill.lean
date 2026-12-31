module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Conformal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wavefront
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent

/-!
# Tent filling: completion

Provider of `Tent.API`. The sections are:
* Waves for distributions
* Rigidity
* Filling
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter SmoothBranching.Distr SmoothBranching.WJ
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "M" => V 4
local notation "G" => EAlg.Ten ℝ

/-!
# Distributional retarded development in a small cylinder

Finite propagation for smooth solutions allows a test-function right inverse
to the adjoint equation, modulo early test functions. This gives local uniqueness
and permits solving the retarded problem representative by representative.
-/

section
open SmoothBranching.PDE

/-- Geometry with a blunt propagation speed `K`. -/
structure Drum where
  q : M
  K : ℝ
  r : ℝ
  g : M → Mat 4 4

namespace Drum

variable (p : Drum)

/-- Distance unit. -/
def d := p.K * p.r

/-- Full available ball for coefficients and forcing. -/
def full := Metric.ball p.q (900 * p.d)

/-- Bottom, early, top times. -/
def time (s : ℝ) := p.q 0 + s * p.r

def span := Ioo (p.time (-3)) (p.time 3)

def region (R : ℝ) : Set (V 4) :=
  {x | x 0 ∈ p.span ∧ dist x p.q < R * p.d}

def early : Set (V 4) := {x | x 0 < p.time (-2)}

lemma open_full : IsOpen p.full := Metric.isOpen_ball

lemma open_region (R) : IsOpen (p.region R) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

lemma open_early : IsOpen p.early :=
  isOpen_lt (continuous_apply 0) continuous_const

structure Fits : Prop where
  pos : 0 < p.r
  large : 1 ≤ p.K
  small : 900 * p.d < 1 / 2
  cd (x : M) : x ∈ p.full → ContDiffAt ℝ ∞ p.g x
  slice (x : M) : x ∈ p.full → Sliced (p.g x)
  speed (x : M) : x ∈ p.full → ∀ v : M, 0 < v 0 → bil (p.g x) v v < 0 → ‖v‖ ≤ p.K * v 0

namespace Fits

variable {p} (h : p.Fits)
include h

lemma rd : p.r ≤ p.d := le_mul_of_one_le_left h.pos.le h.large

lemma dpos : 0 < p.d := h.pos.trans_le h.rd
lemma Kpos : 0 < p.K := zero_lt_one.trans_le h.large

lemma time_mono : StrictMono p.time := fun _ _ hlt =>
  add_lt_add_right (mul_lt_mul_of_pos_right hlt h.pos) _

lemma region_mono {R R'} (hR : R ≤ R') : p.region R ⊆ p.region R' :=
  fun _ hx => ⟨hx.1, hx.2.trans_le (mul_le_mul_of_nonneg_right hR h.dpos.le)⟩

end Fits

/-- Small multiple forcing from zero. -/
lemma small_forcing [WaveSmoothAPI] {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E) (a : M → P) (f : M → E)
    (ha : ContDiff ℝ ∞ a) (hap : PerOn univ a) (hw : ∀ x, (a x, 0) ∈ W.dom)
    (hf : ContDiff ℝ ∞ f) (hfp : PerOn univ f) (hz : W.resid a 0 = 0)
    {b c τ : ℝ} (hτ : τ ∈ Ioo b c) :
    ∃ (u : M → E) (s : ℝ), 0 < s ∧ ContDiffOn ℝ ∞ u (slab (Ioo b c)) ∧
      slice u τ = 0 ∧ slice (pd 0 u) τ = 0 ∧ EqOn (W.resid a u) (s • f) (slab (Ioo b c)) := by
  let l := 𝓝[>] (0 : ℝ)
  have ht : Tendsto id l (𝓝 (0 : ℝ)) := nhdsWithin_le_nhds
  have hr : TendsCOn ∞ l (fun s => s • f) 0 (slab univ) := fun _ _ => by
    rw [← zero_smul ℝ f]
    exact (tendsCAt_const ht).smul hf.contDiffAt.tendsCAt
  have hd : TendsCOn ∞ l (fun _ => 0) (0 : V 3 → E) univ :=
    fun _ _ => contDiffAt_const.tendsCAt
  have hp : pd 0 (0 : M → E) = 0 := funext fun _ => pd_zero
  have hs : slice (0 : M → E) τ = 0 := rfl
  obtain ⟨u, -, hu⟩ := WaveSmoothAPI.solve W (n := ∞) (by decide) le_rfl (.inl rfl)
    isOpen_univ (subset_univ _) hτ (l := l) (v := fun _ => 0) (v₀ := 0)
    (r := fun s => s • f) (d := fun _ => 0) (e := fun _ => 0)
    (fun _ _ => ha.contDiffAt.tendsCAt) (fun _ _ => contDiffAt_const.tendsCAt)
    (fun _ _ => hw _) (t := fun _ => 1) (C := 1) (by simp)
    (by simp only [hs, sub_zero, smul_zero]; exact hd)
    (by simp only [hp, hs, sub_zero, smul_zero]; exact hd)
    (by simp only [hz, sub_zero, inv_one, one_smul]; exact hr)
    (Eventually.of_forall fun s => ⟨hap, fun _ _ => isPeriodic_const _,
      hfp.comp (s • ·), isPeriodic_const _, isPeriodic_const _, ha.contDiffOn,
      (contDiff_const.smul hf).contDiffOn, contDiff_const, contDiff_const⟩)
  obtain ⟨s, ⟨-, hc, -, he⟩, hs⟩ := (hu.and self_mem_nhdsWithin).exists
  exact ⟨u s, s, hs, hc, he⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma j2_smul (r : ℝ) (u : M → E) (x) : j2 (r • u) x = r • j2 u x := by
  refine Prod.ext (Prod.ext rfl (funext fun _ => pd_const_smul r)) (funext fun i =>
    funext fun j => ?_)
  have : pd j (r • u) = r • pd j u := funext fun _ => pd_const_smul r
  change pd i (pd j (r • u)) x = r • pd i (pd j u) x
  rw [this, pd_const_smul]

lemma j2_zero (x) : j2 (0 : M → E) x = 0 := by
  simpa only [zero_smul] using j2_smul 0 (0 : M → E) x

lemma slice_zero {u : M → E} {τ}
    (hz : slice u τ = 0) (hn : slice (pd 0 u) τ = 0) {x} (hx : x 0 = τ)
    (hu : DifferentiableAt ℝ u x) : j1 u x = 0 := by
  obtain ⟨z, rfl⟩ : ∃ z, tx τ z = x := ⟨sp x, hx ▸ tx_sp x⟩
  refine Prod.ext (congrFun hz z) (funext ?_)
  intro i
  induction i using Fin.cases with
  | zero => exact congrFun hn z
  | succ i =>
    have : pd i (slice u τ) z = pd i.succ u (tx τ z) := pd_tx_right hu i
    rw [hz, pd_zero] at this
    exact this.symm

end

variable {I : Type} [Fintype I]

structure Law (l : V 4 → LC I ℝ) : Prop where
  fits : p.Fits
  cd (x : M) : x ∈ p.full → ContDiffAt ℝ ∞ l x
  principal (x : M) : x ∈ p.full → (l x).a = (p.g x)⁻¹

namespace Law

variable {p} {l : V 4 → LC I ℝ} (h : p.Law l)
include h

def wave : Wave (V 4) (I → ℝ) where
  dom := p.full ×ˢ univ
  g z := p.g z.1
  F z := (l z.1.1).resid ((z.1.2, z.2), 0)
  open_dom := p.open_full.prod isOpen_univ
  smooth_g z hz := ((h.fits.cd _ hz.1).comp z contDiffAt_fst).contDiffWithinAt
  smooth_F z hz := (LC.resid_cd.comp_contDiffAt z
    (((h.cd _ hz.1.1).comp z contDiffAt_fst.fst).prodMk
      ((contDiffAt_fst.snd.prodMk contDiffAt_snd).prodMk contDiffAt_const))).contDiffWithinAt
  sliced _ hz := h.fits.slice _ hz.1

lemma resid {a : M → M} {u : M → (I → ℝ)} {x} (hx : a x ∈ p.full) :
    h.wave.resid a u x = -(l (a x)).resid (j2 u x) := by
  change wavePrincipal (p.g (a x))⁻¹ u x - (l _).resid (j1 u x, 0) = _
  have : boxJet (E := I → ℝ) (l (a x)).a 0 = 0 := by simp [boxJet]
  simp only [← h.principal _ hx, LC.resid, this, zero_add, neg_neg, sub_neg_eq_add]
  rfl

lemma wave_zero {a : M → M} {x} (hx : a x ∈ p.full) :
    h.wave.resid a 0 x = 0 := by
  rw [h.resid hx, j2_zero, ← LC.residL_apply, map_zero, neg_zero]

end Law

def inner := Metric.ball p.q (800 * p.d)

lemma Fits.inner_full {p : Drum} (h : p.Fits) : p.inner ⊆ p.full :=
  Metric.ball_subset_ball (by linarith [h.dpos])

lemma region_inner : p.region 800 ⊆ p.inner := fun _ hx => hx.2

/-- A zero-data solution. -/
structure Sol (l : V 4 → LC I ℝ) (f : V 4 → (I → ℝ)) (τ : ℝ)
    (u : V 4 → (I → ℝ)) : Prop where
  law : p.Law l
  cd (x : M) : x ∈ p.inner → ContDiffAt ℝ ∞ u x
  eq (x : M) : x ∈ p.inner → (l x).resid (j2 u x) = f x
  data (x : M) : x ∈ p.inner → x 0 = τ → j1 u x = 0

variable {p} {l : V 4 → LC I ℝ}

/-- For smooth coefficients and forcing: existence on the inner ball,
from zero data. Use periodic extension, solve for small multiples and rescale. -/
lemma Law.solve [WaveSmoothAPI] (h : p.Law l) {f : M → (I → ℝ)}
    (hf : ∀ x ∈ p.full, ContDiffAt ℝ ∞ f x) (τ : ℝ) :
    ∃ u, p.Sol l f τ u := by
  have hd := h.fits.dpos
  let R := 800 * p.d
  have hR : R < 900 * p.d := by unfold R; linarith
  obtain ⟨a, hap, ha, ham, hae⟩ := exists_contDiff_periodic_local_id_ball4 p.q
    (hR.trans h.fits.small) (by positivity) hR
  let b := min (p.q 0 - R) (τ - 1)
  let c := max (p.q 0 + R) (τ + 1)
  have hτ : τ ∈ Ioo b c :=
    ⟨(min_le_right ..).trans_lt (by linarith), lt_max_of_lt_right (by linarith)⟩
  have sub : p.inner ⊆ slab (Ioo b c) := by
    intro x hx
    have hd' : dist (x 0) (p.q 0) < R := (dist_le_pi_dist x p.q 0).trans_lt hx
    rw [Real.dist_eq, abs_lt] at hd'
    exact ⟨(min_le_left ..).trans_lt (by linarith), lt_max_of_lt_left (by linarith)⟩
  obtain ⟨u, s, hs, hc, hu, hn, he⟩ := small_forcing h.wave a (f ∘ a) ha hap
    (fun x => ⟨ham x, mem_univ _⟩)
    (contDiff_iff_contDiffAt.mpr fun x => (hf _ (ham x)).comp x ha.contDiffAt)
    (hap.comp f) (funext fun x => h.wave_zero (ham x)) hτ
  have cd {x} (hx : x ∈ p.inner) :=
    hc.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds (sub hx))
  refine ⟨(-s⁻¹) • u, h, fun _ hx => contDiffAt_const.smul (cd hx), ?_, ?_⟩
  · intro x hx
    have e := he (sub hx)
    rw [h.resid (ham x), Pi.smul_apply, Function.comp_apply,
      hae (Metric.ball_subset_closedBall hx), id_eq, neg_eq_iff_eq_neg] at e
    rw [j2_smul, LC.resid_smul, e, neg_smul, smul_neg, inv_smul_smul₀ hs.ne', neg_neg]
  · intro x hx hxτ
    have eq := slice_zero hu hn hxτ ((cd hx).differentiableAt (by simp))
    change (j2 _ x).1 = _
    rw [j2_smul, Prod.smul_fst, show (j2 u x).1 = 0 from eq, smul_zero]

/-- A nonzero value must see the forcing in a blunt future cone to data time. -/
lemma Sol.signal [FinitePropagation] {f : M → (I → ℝ)} {τ} {u} (s : p.Sol l f τ u)
    {x : M} (hx : x ∈ p.region 700) (ht : x 0 ≤ τ) (he : τ ≤ p.time 3) (hn : u x ≠ 0) :
    ∃ y ∈ p.inner, f y ≠ 0 ∧ y 0 ∈ Icc (x 0) τ ∧ dist y x ≤ 6 * p.d := by
  have hd := s.law.fits.dpos
  let C : Set M := {y | y 0 ∈ Icc (x 0) τ ∧ dist y x ≤ p.K * (y 0 - x 0)}
  have hxc : x ∈ C := ⟨⟨le_rfl, ht⟩, by simp⟩
  have dist_le {y} (hy : y ∈ C) : dist y x ≤ 6 * p.d := by
    have h : y 0 - x 0 ≤ p.time 3 - p.time (-3) :=
      sub_le_sub (hy.1.2.trans he) hx.1.1.le
    exact hy.2.trans ((mul_le_mul_of_nonneg_left h s.law.fits.Kpos.le).trans
      (le_of_eq (by unfold time d; ring)))
  have sub : C ⊆ p.inner := by
    intro y hy
    exact Metric.mem_ball.mpr ((dist_triangle y x _).trans_lt
      ((add_lt_add_of_le_of_lt (dist_le hy) hx.2).trans_le (by linarith)))
  have hm := sub.trans s.law.fits.inner_full
  have hc : IsClosed C := (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_le (continuous_id.dist continuous_const)
      (continuous_const.mul ((continuous_apply 0).sub continuous_const)))
  have hdep : Depends p.g C {y | y 0 = τ} := by
    refine Depends.backward ((isCompact_closedBall x (6 * p.d)).of_isClosed_subset hc
      (fun _ hy => Metric.mem_closedBall.mpr (dist_le hy))) ?_
    intro y hy
    rcases hy.1.2.eq_or_lt with h | h
    · exact .inr h
    refine .inl (fun v hv hv' => ?_)
    have ht' : ∀ᶠ a : ℝ in 𝓝[>] 0, y 0 + a * v 0 < τ :=
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).continuousWithinAt
        (gt_mem_nhds (by simpa using h)))
    filter_upwards [self_mem_nhdsWithin, ht'] with a (ha : 0 < a) ht'
    refine ⟨⟨hy.1.1.trans (le_add_of_nonneg_right (mul_pos ha hv).le), ht'.le⟩, ?_⟩
    refine (dist_triangle _ y _).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (s.law.fits.speed y (hm hy) _ hv hv') ha.le)
      hy.2).trans (le_of_eq (by ring))
  have ne : ¬ ∀ y ∈ C, f y = 0 := by
    intro hz
    refine hn (s.law.wave.unique (p := id) (u := u) (v := 0) hdep
      (fun _ _ => contDiffAt_id)
      (fun _ hy => (s.cd _ (sub hy)).of_le (by decide)) (fun _ _ => contDiffAt_const)
      (fun _ hy => ⟨hm hy, mem_univ _⟩) (fun _ hy => ⟨hm hy, mem_univ _⟩)
      ?_ ?_ x hxc).1
    · intro y hy
      have : id y ∈ p.full := hm hy
      rw [s.law.wave_zero this, s.law.resid this, id_eq, s.eq _ (sub hy), hz y hy, neg_zero]
    · intro y hy
      have e : j1 u y = j1 (0 : M → (I → ℝ)) y :=
        (s.data _ (sub hy.1) hy.2).trans (congrArg Prod.fst (j2_zero y)).symm
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  push Not at ne
  obtain ⟨y, hy, hy'⟩ := ne
  exact ⟨y, sub hy, hy', hy.1, dist_le hy⟩

/-- Trap the support of an advanced solution, except for an early part. -/
lemma Sol.trap [FinitePropagation] {a : M → (I → ℝ)} {u}
    (s : p.Sol l a (p.time 3) u)
    {R : ℝ} (hR : R ≤ 700) (hc : HasCompactSupport a)
    (ha : tsupport a ⊆ p.region (R - 6)) :
    ∃ K ⊆ p.region R, IsCompact K ∧
      ∀ x ∈ p.region R, p.time (-5/2) ≤ x 0 → u x ≠ 0 → x ∈ K := by
  let C := tsupport a ×ˢ Metric.closedBall (0 : M) (6 * p.d)
  let B := {z : M × M | (z.1 + z.2) 0 ∈ Icc (p.time (-5/2)) (z.1 0)}
  have hC : IsCompact C := IsCompact.prod hc (isCompact_closedBall _ _)
  have hd := (continuous_apply (0 : Fin 4) (A := fun _ => ℝ)).comp
    (continuous_fst.add continuous_snd)
  have hB : IsClosed B := (isClosed_le continuous_const hd).inter
    (isClosed_le hd ((continuous_apply _).comp continuous_fst))
  refine ⟨(fun z => z.1 + z.2) '' (C ∩ B), ?_,
    (hC.inter_right hB).image (continuous_fst.add continuous_snd), ?_⟩
  · rintro _ ⟨⟨y, v⟩, ⟨⟨hy, hv⟩, hl, hr⟩, rfl⟩
    have hd' : dist (y + v) y ≤ 6 * p.d := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    exact ⟨⟨(s.law.fits.time_mono (by norm_num)).trans_le hl,
          hr.trans_lt (ha hy).1.2⟩,
      (dist_triangle _ y _).trans_lt
        ((add_lt_add_of_le_of_lt hd' (ha hy).2).trans_le (by rw [sub_mul]; linarith))⟩
  · intro x hx ht hu
    obtain ⟨y, -, hn, hy, he⟩ := s.signal (s.law.fits.region_mono hR hx) hx.1.2.le le_rfl hu
    have hd' : x - y ∈ Metric.closedBall (0 : M) (6 * p.d) := by
      simpa [Metric.mem_closedBall, ← dist_eq_norm] using ((dist_comm _ _).trans_le he)
    refine ⟨(y, x-y), ⟨⟨subset_tsupport _ hn, hd'⟩, ?_⟩, add_sub_cancel _ _⟩
    change (y + (x - y)) 0 ∈ Icc _ _
    rw [add_sub_cancel]
    exact ⟨ht, hy.1⟩

open SmoothBranching.Distr MeasureTheory

lemma Law.sm (h : p.Law l) {x} (hx : x ∈ p.full) : Sm l x :=
  eventually_of_mem (p.open_full.mem_nhds hx) (fun _ hx => h.cd _ hx)

lemma Law.adj (h : p.Law l) : p.Law (ladj l) where
  fits := h.fits
  cd _ hx := (h.sm hx).ladj.cd
  principal := h.principal

lemma Fits.sub_inner {p : Drum} (h : p.Fits) {R} (hR : R ≤ 700) : p.region R ⊆ p.inner :=
  (h.region_mono (hR.trans (by norm_num : (700 : ℝ) ≤ 800))).trans p.region_inner

lemma Fits.sub_full {p : Drum} (h : p.Fits) {R} (hR : R ≤ 700) : p.region R ⊆ p.full :=
  (h.sub_inner hR).trans h.inner_full

variable [WaveSmoothAPI] [FinitePropagation]

/-- A test can be written as the wave of a test, modulo early tests. -/
lemma Law.lift (h : p.Law l) {R} (hR : R ≤ 700) {a : M → (I → ℝ)}
    (ha : Test a (p.region (R-6))) :
    ∃ b, Test b (p.region R) ∧ Test (a - lapp l b) (p.region R ∩ p.early) := by
  obtain ⟨u, s⟩ := h.solve (fun _ _ => ha.cd.contDiffAt) (p.time 3)
  obtain ⟨K, hK, hc, hu⟩ := s.trap hR ha.compact ha.support
  obtain ⟨χ, hχ, he⟩ := exists_cutoff hc fun _ hx => (p.open_region _).mem_nhds (hK hx)
  let b := fun x => χ x • u x
  have hb : Test b (p.region R) := hχ.smul_right fun _ hx =>
    eventually_of_mem ((p.open_region _).mem_nhds hx)
      (fun _ hy => s.cd _ (h.fits.sub_inner hR hy))
  let C := p.region R ∩ {x | p.time (-5/2) < x 0}
  have ho : IsOpen C := (p.open_region _).inter (isOpen_lt continuous_const (continuous_apply _))
  have eq : EqOn b u C := by
    intro x hx
    unfold b
    by_cases hz : u x = 0
    · rw [hz, smul_zero]
    have hm := hu _ hx.1 (le_of_lt hx.2) hz
    rw [(he _ hm).self_of_nhds, Pi.one_apply, one_smul]
  have ht : Test (a - lapp l b) (p.region R) :=
    (ha.mono (h.fits.region_mono (by linarith))).sub
      (hb.lapp (fun _ hx => h.sm (h.fits.sub_full hR hx)))
  refine ⟨b, hb, ht.cd, ht.compact, fun x hx => ⟨ht.support hx, ?_⟩⟩
  by_contra hn
  have hm : x ∈ C := ⟨ht.support hx,
    (h.fits.time_mono (by norm_num)).trans_le (le_of_not_gt hn)⟩
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (eventually_of_mem (ho.mem_nhds hm) fun y hy =>
      sub_eq_zero.mpr ((lapp_congr (eq.eventuallyEq_of_mem (ho.mem_nhds hy))).trans
        (s.eq _ (h.fits.sub_inner hR hy.1))).symm)) hx

variable {u : Sq (V 4 → I → ℝ)}

omit [WaveSmoothAPI] [FinitePropagation] in
lemma conv_zero {s : Set M} (hu : ∀ x ∈ s, u =ᵈ[x] 0)
    {a : M → (I → ℝ) →L[ℝ] ℝ} (ha : Test a s) : Conv (eval u a) 0 := by
  rw [← pair_eq_zero hu ha]
  exact conv_pair (fun _ hx => (hu _ hx).weak .zero) ha

/-- Transfer convergence for sequences of smooth functions by duality. -/
lemma Law.dual (h : p.Law l) {R} (hR : R ≤ 700)
    (hr : ∀ x ∈ p.region R, Reps u x)
    (hz : ∀ x ∈ p.region R ∩ p.early, u =ᵈ[x] 0)
    {a : M → (I → ℝ) →L[ℝ] ℝ} (ha : Test a (p.region (R-6))) :
    ∃ b : M → (I → ℝ) →L[ℝ] ℝ, Test b (p.region R) ∧
      ∀ t, Conv (eval (lapp l u) b) t → Conv (eval u a) t := by
  obtain ⟨b, hb, hc⟩ := h.adj.lift hR ha.undual
  let d := fun x => dotDual (lapp (ladj l) b x)
  have sm : ∀ x ∈ p.region R, Sm l x := fun _ hx => h.sm (h.fits.sub_full hR hx)
  have hd : Test d (p.region R) := (hb.lapp (fun _ hx => (sm _ hx).ladj)).dual
  have he : Test (a - d) (p.region R ∩ p.early) := by
    convert hc.dual using 1
    ext1 x
    simp only [d, Pi.sub_apply, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨_, hb.dual, fun t ht => ?_⟩
  have ht' : Conv (eval u d) t := ht.congr fun [_] =>
    integral_lapp sm hb fun _ hx => (hr _ hx).sm
  rw [← zero_add t]
  refine ((conv_zero hz he).add ht').congr fun [_] => ?_
  rw [← eval_add (fun _ hx => (hr _ hx).sm) (he.mono inter_subset_left) hd, sub_add_cancel]

lemma Law.weak (h : p.Law l) {R} (hR : R ≤ 700)
    (hr : ∀ x ∈ p.region R, Reps u x)
    (hz : ∀ x ∈ p.region R ∩ p.early, u =ᵈ[x] 0)
    (hw : ∀ x ∈ p.region R, Weak (lapp l u) x)
    {x} (hx : x ∈ p.region (R-6)) : Weak u x := by
  refine ⟨hr _ (h.fits.region_mono (by linarith) hx), _, (p.open_region _).mem_nhds hx,
    fun a ha => ?_⟩
  obtain ⟨b, hb, f⟩ := h.dual hR hr hz ha
  exact ⟨_, f _ (conv_pair hw hb)⟩

lemma Law.zero (h : p.Law l) {R} (hR : R ≤ 700)
    (hr : ∀ x ∈ p.region R, Reps u x)
    (hz : ∀ x ∈ p.region R ∩ p.early, u =ᵈ[x] 0)
    (hw : ∀ x ∈ p.region R, lapp l u =ᵈ[x] 0)
    {x} (hx : x ∈ p.region (R-6)) : u =ᵈ[x] 0 := by
  constructor <;> simp only [sub_zero]
  · exact hr _ (h.fits.region_mono (by linarith) hx)
  refine ⟨_, (p.open_region _).mem_nhds hx, fun a ha => ?_⟩
  obtain ⟨b, hb, f⟩ := h.dual hR hr hz ha
  exact f _ (conv_zero hw hb)

omit [WaveSmoothAPI] [FinitePropagation] in
lemma transition {a b : ℝ} (hab : a < b) :
    ∃ χ : M → ℝ, (∀ x, Sm χ x) ∧ (∀ x, x 0 ≤ a → χ x = 0) ∧ (∀ x, b ≤ x 0 → χ x = 1) := by
  have hp := sub_pos.mpr hab
  refine ⟨fun x => Real.smoothTransition ((x 0 - a) / (b-a)), fun _ =>
    .of_forall fun _ => Real.smoothTransition.contDiffAt.comp _
      (((contDiff_apply ℝ ℝ 0).contDiffAt.sub contDiffAt_const).div_const _), ?_, ?_⟩
  · exact fun _ hx => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hp.le)
  · exact fun _ hx => Real.smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr (by linarith))

/-- For a forcing that vanishes early as distribution, retarded existence
on a smaller region. First cut off the representatives at early times. -/
lemma Law.retarded (h : p.Law l) (f : Sq (M → I → ℝ))
    (hf : ∀ x ∈ p.full, Weak f x)
    (hz : ∀ x ∈ p.full, x 0 < p.time (-3/2) → f =ᵈ[x] 0) :
    ∃ u : Sq (M → I → ℝ), ∀ x ∈ p.region 694,
      Weak u x ∧ lapp l u =ᵈ[x] f ∧ (x ∈ p.early → u =ᵈ[x] 0) := by
  obtain ⟨χ, hc, hl, hr⟩ := transition
    (h.fits.time_mono (show (-2:ℝ) < -7/4 by norm_num))
  let g : Sq (M → I → ℝ) := fun x => χ x • f x
  have he : ∀ x ∈ p.full, g =ᵈ[x] f := by
    intro x hx
    rcases lt_or_ge (x 0) (p.time (-3/2)) with ht|ht
    · have h0 := hz _ hx ht
      have h1 : g =ᵈ[x] (fun y => χ y • (0 : I → ℝ)) :=
        h0.clm_apply ((hc x).smul (.const (.id ℝ _)))
      simp only [smul_zero] at h1
      exact h1.trans h0.symm
    · have hn : ∀ᶠ y in 𝓝 x, p.time (-7/4) < y 0 :=
        (continuous_apply _).continuousAt (lt_mem_nhds
          ((h.fits.time_mono (by norm_num)).trans_le ht))
      refine .of_eq (hn.mono fun y hy _ => ?_)
      rw [show g y = χ y • f y from rfl, hr _ hy.le, one_smul]
  have hs [RIdx] := h.solve
    (fun _ hx => ((he _ hx).weak (hf _ hx)).reps.cd) (p.time (-2))
  let u : Sq (M → I → ℝ) := hs.choose
  have sol [RIdx] : p.Sol l g (p.time (-2)) u := hs.choose_spec
  have hr' : ∀ x ∈ p.region 700, Reps u x :=
    fun _ hx => eventually_of_mem ((p.open_region _).mem_nhds hx)
      fun _ hy _ => sol.cd _ (h.fits.sub_inner le_rfl hy)
  have hw : ∀ x ∈ p.region 700, lapp l u =ᵈ[x] f :=
    fun _ hx => Same.trans (.of_eq (eventually_of_mem ((p.open_region _).mem_nhds hx)
      (fun _ hy _ => sol.eq _ (h.fits.sub_inner le_rfl hy))))
      (he _ (h.fits.sub_full le_rfl hx))
  have hu : ∀ x ∈ p.region 700 ∩ p.early, u =ᵈ[x] 0 := by
    intro x hx
    refine .of_eq (eventually_of_mem (((p.open_region _).inter p.open_early).mem_nhds hx)
      fun y hy _ => ?_)
    by_contra hn
    obtain ⟨z, -, hne, ht, -⟩ := sol.signal hy.1 (le_of_lt hy.2)
      (h.fits.time_mono (by norm_num)).le hn
    apply hne
    rw [show g z = χ z • f z from rfl, hl _ ht.2, zero_smul]
  refine ⟨u, fun x hx => ?_⟩
  have hm : x ∈ p.region 700 := h.fits.region_mono (by norm_num) hx
  refine ⟨h.weak le_rfl hr' hu (fun _ hy =>
    (hw _ hy).weak (hf _ (h.fits.sub_full le_rfl hy))) ?_, hw _ hm, fun ht => hu _ ⟨hm, ht⟩⟩
  norm_num; exact hx

end Drum
end

open Branching.EAlg SmoothBranching.EAlg

/-!
# Distributional rigidity of conformal gauges

Here we work with physical tensors and covectors. The symmetrized
derivative has elliptic normal system. Thus distributional homothety
solutions are smooth, and can be killed on connected sets by anchoring.
Applied to the gradient of a conformal factor (via the linearized
vacuum equation), this reduces it to a constant.
-/

section

open _root_.Matrix

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : Sq (V 4 → E)} {x : V 4}

lemma weak_j (h : Weak u x) : Weak (j1 u) x :=
  h.prodMk (.pi h.pd)

lemma same_j (h : u =ᵈ[x] v) (g : Reps v x) : j1 u =ᵈ[x] j1 v :=
  h.prodMk (.pi (h.pd g))

lemma smooth_j (h : Smooth u x) : Smooth (j1 u) x := by
  obtain ⟨f, hf, he⟩ := h
  exact (same_j he hf.reps).smooth (hf.prodMk (.pi hf.pd)).smooth

lemma null_apply (h : u =ᵈ[x] 0) {L : M → E →L[ℝ] F} (hL : Sm L x) :
    (fun y => L y (u y)) =ᵈ[x] 0 :=
  (h.clm_apply hL).trans (.of_forall fun _ => map_zero _)

/-- Rearrange a distributional equality using pointwise algebra. -/
lemma balance {w z : Sq (M → E)} (h : u =ᵈ[x] v)
    (eq : ∀ [RIdx], w - z = u - v) : w =ᵈ[x] z :=
  h.congr_sub (.of_forall fun y _ => congrFun eq y)

lemma j2_sub {a b : M → E} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    j2 (a-b) x = j2 a x - j2 b x := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using
    j2_line (ha.of_le (by decide)) (hb.of_le (by decide)) (-1)

lemma j1_sub {a b : M → E} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    j1 (a-b) x = j1 a x - j1 b x :=
  congrArg Prod.fst (j2_sub ha hb)

lemma j_zero (x : M) : j1 (0 : M → E) x = 0 :=
  Prod.ext rfl (funext fun _ => pd_zero)

lemma null_j (h : u =ᵈ[x] 0) : j1 u =ᵈ[x] 0 :=
  (same_j h (Sm.const 0).reps).trans (.of_forall j_zero)

lemma sm_mv {I : Type} [Fintype I] {f : M → Matrix I I ℝ} (h : Sm f x) :
    Sm (fun y => (f y).mulVecLin.toContinuousLinearMap) x :=
  h.mono fun _ hy => clm_cd fun _ => hy.matrix_mulVec contDiffAt_const

lemma sm_right {f : M → E} (h : Sm f x) :
    Sm (fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight (f y)) x :=
  h.mono fun _ hy => clm_cd fun _ => contDiffAt_const.smul hy

end

variable {g h : V 4 → Ten ℝ} {x : V 4}
  {X Y Z : Sq (V 4 → V 4)} {S T : Sq (V 4 → Ten ℝ)}

def Good (g : M → G) (x : M) := ∀ᶠ y in 𝓝 x, Regular g y

namespace Good

variable (hg : Good g x)
include hg

lemma here : Regular g x := hg.self_of_nhds

lemma eventually : ∀ᶠ y in 𝓝 x, Good g y := eventually_eventually_nhds.mpr hg

lemma sm : Sm g x := hg.mono fun _ hy => hy.cd

lemma k : Sm (kJet g) x := hg.mono fun _ hy => hy.k_cd

lemma c : Sm (cJet g) x := hg.mono fun _ hy => hy.c_cd

lemma e : Sm (eJet g) x := hg.mono fun _ hy => hy.e_cd

lemma weak_k (hy : Weak Y x) : Weak (kill g Y) x := (weak_j hy).clm_apply hg.k

lemma same_k (he : Y =ᵈ[x] Z) (hz : Weak Z x) : kill g Y =ᵈ[x] kill g Z :=
  (same_j he hz.reps).clm_apply hg.k

lemma null_k (hy : Y =ᵈ[x] 0) : kill g Y =ᵈ[x] 0 :=
  null_apply (null_j hy) hg.k

lemma weak_c (hs : Weak S x) : Weak (condition g S) x :=
  (weak_j hs).clm_apply hg.c

lemma same_c (he : S =ᵈ[x] T) (ht : Weak T x) : condition g S =ᵈ[x] condition g T :=
  (same_j he ht.reps).clm_apply hg.c

lemma null_c (hs : S =ᵈ[x] 0) : condition g S =ᵈ[x] 0 :=
  null_apply (null_j hs) hg.c

lemma same_e (he : S =ᵈ[x] T) (ht : Weak T x) : linear g S =ᵈ[x] linear g T :=
  (he.j2 ht.reps).clm_apply hg.e

lemma cov (hh : Good h x) (hy : Weak Y x) :
    lapp (covWave g h) Y =ᵈ[x] -condition h (kill g Y) :=
  .of_eq (hg.and (hh.and hy.reps) |>.mono fun _ H _ =>
    covWave_eq H.1 H.2.1 (H.2.2.of_le (by decide)))

lemma ten (hs : Weak S x) (he : linear g S =ᵈ[x] 0) (hc : condition g S =ᵈ[x] 0) :
    lapp (tenWave g) S =ᵈ[x] 0 := by
  have hd := sm_mv (show Sm (fun y => (dewitt (g y))⁻¹) x from
    hg.mono fun _ hy => hy.dw_cd)
  have hm := (null_apply he hd).sub (hg.null_k hc)
  simp only [sub_zero] at hm
  refine Same.trans (.of_eq ?_) hm
  exact (hg.and hs.reps).mono fun _ H _ => tenWave_eq H.1 (H.2.of_le (by decide))

end Good

lemma kill_sub (g : M → G) (hy : Weak Y x) (hz : Weak Z x) :
    kill g (Y-Z) =ᵈ[x] kill g Y - kill g Z := by
  refine .of_eq ((hy.reps.and hz.reps).mono fun _ H _ => ?_)
  rw [Pi.sub_apply, kill, j1_sub H.1 H.2, map_sub]
  rfl

lemma cond_sub (g : M → G) (hs : Weak S x) (ht : Weak T x) :
    condition g (S-T) =ᵈ[x] condition g S - condition g T := by
  refine .of_eq ((hs.reps.and ht.reps).mono fun _ H _ => ?_)
  rw [Pi.sub_apply, condition, j1_sub H.1 H.2, map_sub]
  rfl

lemma linear_sub (g : M → G) (hs : Weak S x) (ht : Weak T x) :
    linear g (S-T) =ᵈ[x] linear g S - linear g T := by
  refine .of_eq ((hs.reps.and ht.reps).mono fun _ H _ => ?_)
  rw [Pi.sub_apply, linear, j2_sub H.1 H.2, map_sub]
  rfl

/-! ## Elliptic regularity -/

lemma good_eu : Good eu x := .of_forall regular_eu

/-- Elliptic regularity. Use the flat Euclidean metric in the second half
(the gauge condition) of the composite operator; the result is still
principally scalar, now with positive-definite symbol. -/
lemma Good.regular [Propagation] [Calculus] (hg : Good g x)
    (hy : Weak Y x) (hs : Smooth (kill g Y) x) : Smooth Y x := by
  have hs' : Smooth (condition eu (kill g Y)) x :=
    (smooth_j hs).clm_apply good_eu.c
  have hf : Smooth (lapp (covWave g eu) Y) x :=
    (hg.cov good_eu hy).smooth (hs'.clm_apply (.const (-.id ℝ _)))
  let A : HJ.Principal := fun _ => 1
  have hm (z) : HJ.Matches (fun y => (covWave g eu y).a) A z := by
    simp only [covWave_eu]
    exact .of_forall fun _ => ⟨contDiffAt_const.tendsCAt, .of_forall fun _ => by simp⟩
  have hl : Sm (covWave g eu) x := hg.mono fun _ h => covWave_cd h (regular_eu _)
  refine hy.smooth_of_clean fun ξ hξ => HClean.of_pclean ?_
  filter_upwards [continuousAt_fst.eventually
    (hy.eventually.and (hl.eventually.and hf.eventually)),
    continuousAt_snd.eventually (eventually_ne_nhds hξ)]
  rintro ⟨z, η⟩ ⟨hw, hl, hf⟩ hn
  obtain ⟨p, rfl⟩ := dotDual.surjective η
  have wa : WaveAt A (covWave g eu) Y z p :=
    ⟨hl.cb, hm z, hw.db, (hf.clean hn).hclean.pclean⟩
  exact wa.elliptic (spacelike p (fun h => hn (by change dotDual p = _; rw [h, map_zero])))

/-! ## Anchored uniqueness -/

variable {K : Set (V 4)} {c d : ℝ}

lemma Good.sm_const (hg : Good g x) (c : ℝ) : Sm (c • g) x :=
  (Sm.const c).smul hg.sm

lemma Good.const_zero (hg : Good g x) (h : c • g =ᵈ[x] 0) : c = 0 := by
  have hn : g x ≠ 0 := fun hz => hg.here.det (by simp [hz])
  exact (smul_eq_zero.mp (show c • g x = 0 from h.eq)).resolve_right hn

lemma Good.sym (hg : Good g x) (Y : M → M) :
    mat (kill g Y x) = Coord.symgrad (mat ∘ g) Y x := by
  change mat ((-2 : ℝ) • killing _ _) = _
  rw [map_smul, killing_j1 hg.sm.diff, smul_smul]
  norm_num
  rfl

lemma thicken (hc : IsPreconnected K) (hne : K.Nonempty)
    {P : M → Prop} (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y) :
    ∃ U, K ⊆ U ∧ IsOpen U ∧ IsPreconnected U ∧ ∀ x ∈ U, P x := by
  let D := interior {x | P x}
  obtain ⟨x, hx⟩ := hne
  have hs : K ⊆ D := fun _ hx => mem_interior_iff_mem_nhds.mpr (h _ hx)
  exact ⟨_, hc.subset_connectedComponentIn hx hs, isOpen_interior.connectedComponentIn,
    isPreconnected_connectedComponentIn, fun _ hy =>
      interior_subset (connectedComponentIn_subset D x hy)⟩

lemma Anchor.nonempty (h : Anchor g K) : K.Nonempty := by
  obtain ⟨_, hs, hn, -⟩ := h
  exact hn.mono hs

/-- Kill homothety solutions by an anchor (or given zero germ) and connectedness. -/
lemma rigidity [Coord.KillingAPI] [Propagation] [Calculus] (hc : IsPreconnected K)
    (hg : ∀ x ∈ K, Good g x) (hy : ∀ x ∈ K, Weak Y x)
    (he : ∀ x ∈ K, kill g Y =ᵈ[x] c • g)
    (ha : Anchor g K ∨ ∃ x ∈ K, Y =ᵈ[x] 0) :
    (∀ x ∈ K, Y =ᵈ[x] 0) ∧ c = 0 := by
  have ne : K.Nonempty := ha.elim Anchor.nonempty (fun ⟨x, hx, _⟩ => ⟨x, hx⟩)
  obtain ⟨U, hs, ho, hpc, hu⟩ := thicken hc ne fun _ hx =>
    (hg _ hx).eventually.and ((hy _ hx).eventually.and (he _ hx).eventually)
  have sm {x} (hx : x ∈ U) : Smooth Y x := by
    obtain ⟨g', w, e⟩ := hu _ hx
    exact g'.regular w (e.smooth (g'.sm_const c).smooth)
  let v := value Y
  have hv : ∀ x ∈ U, ContDiffAt ℝ 2 v x :=
    fun _ hx => (sm hx).sm_value.cd.of_le (by decide)
  have eq : EqOn (Coord.symgrad (mat ∘ g) v) (c • (mat ∘ g)) U := by
    intro x hx
    obtain ⟨g', w, e⟩ := hu _ hx
    have e' : kill g v =ᵈ[x] c • g := (g'.same_k (sm hx).same.symm w).trans e
    rw [← g'.sym v, e'.eq, Pi.smul_apply, map_smul]
    rfl
  have hz : ∃ x ∈ K, v =ᶠ[𝓝 x] 0 := by
    rcases ha with ⟨A, hA, ⟨x, hx⟩, oa, h⟩ | ⟨x, hx, h⟩
    · have hsub := hA.trans hs
      exact ⟨x, hA hx, (h v c (by simp) (fun _ hy => hv _ (hsub hy))
        (eq.mono hsub)).eventuallyEq_of_mem (oa.mem_nhds hx)⟩
    · exact ⟨x, hx, h.eventually.mono fun _ h => h.value_eq (.const 0)⟩
  obtain ⟨x, hx, hz⟩ := hz
  have hp : EqOn v 0 U := by
    refine Coord.KillingAPI.propagate ho hpc ?_ hv eq (hs hx)
      hz.self_of_nhds (by rw [hz.fderiv_eq]; simp)
    intro y hy
    have r := (hu _ hy).1.here
    exact mat_isMetricAt (r.cd.of_le (by decide)) r.det
  have h0 : ∀ x ∈ K, Y =ᵈ[x] 0 := fun _ hy =>
    (sm (hs hy)).same.trans (.of_eq (eventually_of_mem (ho.mem_nhds (hs hy))
      fun _ hz _ => hp hz))
  exact ⟨h0, (hg _ hx).const_zero ((he _ hx).symm.trans ((hg _ hx).null_k (h0 _ hx)))⟩

/-- Decomposition of a physical variation at one point. -/
structure Gauge (g : M → G) (S : Sq (M → G)) (Y : Sq (M → M)) (c : ℝ) (x : M) : Prop where
  weak : Weak Y x
  eq : S =ᵈ[x] kill g Y + c • g

namespace Gauge

lemma reduced (h : Gauge g S Y c x) : S - c • g =ᵈ[x] kill g Y :=
  balance h.eq (by intro; abel)

lemma smooth [Propagation] [Calculus] (h : Gauge g S Y c x) (hg : Good g x)
    (hs : Smooth S x) : Smooth Y x :=
  hg.regular h.weak (h.reduced.symm.smooth (hs.sub (hg.sm_const c).smooth))

lemma congr (h : Gauge g S Y c x) (hg : Good g x) (he : Z =ᵈ[x] Y) : Gauge g S Z c x :=
  ⟨he.weak h.weak, h.eq.trans ((hg.same_k he h.weak).symm.add (.refl _))⟩

lemma unique [Coord.KillingAPI] [Propagation] [Calculus] (hc : IsPreconnected K)
    (hg : ∀ x ∈ K, Good g x) (ha : Anchor g K)
    (hy : ∀ x ∈ K, Gauge g S Y c x)
    (hz : ∀ x ∈ K, Gauge g T Z d x)
    (he : ∀ x ∈ K, S =ᵈ[x] T) :
    (∀ x ∈ K, Y =ᵈ[x] Z) ∧ c = d := by
  have eq (x) (hx : x ∈ K) : kill g (Y-Z) =ᵈ[x] (d-c) • g :=
    (kill_sub g (hy x hx).weak (hz x hx).weak).trans
      (balance ((hy x hx).eq.symm.trans ((he x hx).trans (hz x hx).eq))
        (by intro; rw [sub_smul]; abel))
  obtain ⟨hn, h0⟩ := rigidity hc hg
    (fun x hx => (hy x hx).weak.sub (hz x hx).weak) eq (.inl ha)
  exact ⟨fun x hx => balance (hn x hx) (by intro; abel), (sub_eq_zero.mp h0).symm⟩

end Gauge

variable {f : Sq (V 4 → ℝ)}

lemma smooth_scalar [Propagation] [Calculus] (hf : Weak f x) (he : grad f =ᵈ[x] 0) :
    Smooth f x := by
  let v : M := 1
  let F : Sq (M → M) := fun y => f y • v
  have w : Weak F x := hf.clm_apply (sm_right (.const v))
  have e : kill eu F =ᵈ[x] 0 := by
    refine Same.trans (.of_eq ?_) (null_apply he (.const (gradCell v)))
    exact hf.reps.mono fun _ hy _ => kill_eu v (hy.differentiableAt (by decide))
  have s := good_eu.regular w (e.smooth (Sm.const 0).smooth)
  have s' : Smooth (fun y => F y 0) x := s.clm_apply (.const (.proj 0))
  simpa only [F, v, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using s'

lemma same_grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Sq (M → E)} (h : u =ᵈ[x] v) (r : Reps v x) :
    grad u =ᵈ[x] grad v :=
  .pi (h.pd r)

lemma constant [Propagation] [Calculus] (hc : IsPreconnected K) (ne : K.Nonempty)
    (hf : ∀ x ∈ K, Weak f x) (he : ∀ x ∈ K, grad f =ᵈ[x] 0) :
    ∃ c, ∀ x ∈ K, f =ᵈ[x] (fun _ => c) := by
  obtain ⟨U, hs, ho, hpc, hu⟩ := thicken hc ne fun x hx =>
    (hf x hx).eventually.and (he x hx).eventually
  have sm x hx := smooth_scalar (hu x hx).1 (hu x hx).2
  have hz : EqOn (fderiv ℝ (value f)) 0 U := by
    intro x hx
    have e := same_grad (sm x hx).same.symm (hu x hx).1.reps
    have pd (i) : pd i (value f) x = 0 := congrFun (e.trans (hu x hx).2).eq i
    ext1
    simp [fderiv_apply_eq_sum_pd, pd]
  obtain ⟨c, hc⟩ := ho.exists_is_const_of_fderiv_eq_zero hpc
    (fun x hx => (sm x hx).sm_value.diff.differentiableWithinAt) hz
  exact ⟨c, fun _ hx => (sm _ (hs hx)).same.trans
    (.of_eq (eventually_of_mem (ho.mem_nhds (hs hx)) fun y hy _ => hc y hy))⟩

/-! ## Covector conversion -/

def lower (g : M → G) (X : M → M) (x : M) : M := mat (g x) *ᵥ X x
def upper (g : M → G) (Y : M → M) (x : M) : M := (mat (g x))⁻¹ *ᵥ Y x

namespace Good

variable (hg : Good g x)
include hg

lemma weak_lower (h : Weak X x) : Weak (lower g X) x :=
  h.clm_apply (sm_mv (hg.sm.clm mat))

lemma same_lower (h : X =ᵈ[x] Y) : lower g X =ᵈ[x] lower g Y :=
  h.clm_apply (sm_mv (hg.sm.clm mat))

lemma null_lower (h : X =ᵈ[x] 0) : lower g X =ᵈ[x] 0 :=
  null_apply h (sm_mv (hg.sm.clm mat))

lemma sm_inv : Sm (fun y => (mat (g y))⁻¹) x := hg.mono fun _ hy => hy.inv_cd

lemma weak_upper (h : Weak Y x) : Weak (upper g Y) x :=
  h.clm_apply (sm_mv hg.sm_inv)

lemma same_upper (h : Y =ᵈ[x] Z) : upper g Y =ᵈ[x] upper g Z :=
  h.clm_apply (sm_mv hg.sm_inv)

lemma smooth_upper (h : Smooth Y x) : Smooth (upper g Y) x :=
  h.clm_apply (sm_mv hg.sm_inv)

lemma up_down : upper g (lower g X) =ᵈ[x] X :=
  .of_eq (hg.mono fun _ hy _ => by rw [upper, lower, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy.det), one_mulVec])

lemma down_up : lower g (upper g Y) =ᵈ[x] Y :=
  .of_eq (hg.mono fun _ hy _ => by rw [lower, upper, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy.det), one_mulVec])

lemma lower_inj (h : lower g X =ᵈ[x] lower g Y) : X =ᵈ[x] Y :=
  hg.up_down.symm.trans ((hg.same_upper h).trans hg.up_down)

lemma lie (h : Weak X x) : lieAt g X =ᵈ[x] kill g (lower g X) :=
  .of_eq ((hg.and h.reps).mono fun _ H _ =>
    lie_killing_j1 (H.1.cd.differentiableAt (by decide)) H.1.det
      (H.2.differentiableAt (by decide)))

end Good

/-! ## Linearized equation -/

structure Vac (g : M → G) (x : M) : Prop where
  good : Good g x
  eq : ∀ᶠ y in 𝓝 x, ein 0 (j2 g y) = 0

structure Free (g : M → G) (S : Sq (M → G)) (x : M) : Prop where
  weak : Weak S x
  eq : linear g S =ᵈ[x] 0

lemma Free.congr (h : Free g S x) (hg : Good g x) (e : T =ᵈ[x] S) : Free g T x :=
  ⟨e.weak h.weak, (hg.same_e e h.weak).trans h.eq⟩

lemma Free.sub (h : Free g S x) (h' : Free g T x) : Free g (S-T) x := by
  refine ⟨h.weak.sub h'.weak, (linear_sub _ h.weak h'.weak).trans ?_⟩
  simpa only [sub_zero] using h.eq.sub h'.eq

lemma Good.constant (hg : Good g x) (c : ℝ) : Free g (c • g) x :=
  ⟨(hg.sm_const c).weak, .of_eq (hg.mono fun _ h _ => fderiv_ein_const h.det c)⟩

variable [GeometryAPI]

lemma Vac.lie (v : Vac g x) (h : Weak X x) : Free g (lieAt g X) x := by
  refine ⟨(v.good.lie h).weak (v.good.weak_k (v.good.weak_lower h)), .of_eq ?_⟩
  filter_upwards [v.good, eventually_eventually_nhds.mpr v.eq, h.reps] with y hy he hr i
  exact fderiv_ein_lie (hy.cd.of_le (by decide)) (hr.of_le (by decide)) hy.det he

lemma Vac.free_k (v : Vac g x) (h : Weak Y x) : Free g (kill g Y) x := by
  have w := v.good.weak_upper h
  exact (v.lie w).congr v.good ((v.good.lie w).trans (v.good.same_k v.good.down_up h)).symm

variable [CurvatureAPI] [Coord.CK_API]

lemma Vac.hessian (v : Vac g x) (h : Weak f x)
    (hf : Free g (fun y => f y • g y) x) : kill g (grad f) =ᵈ[x] 0 := by
  have hs : Sm (fun y => schE (g y)) x := v.good.mono fun _ hy => schE_cd hy.cd hy.det
  refine Same.trans (.of_eq ?_) (null_apply hf.eq ((Sm.const (-2)).smul (sm_mv hs)))
  filter_upwards [v.good, v.eq, h.reps] with y hy he hr i
  exact congrArg ((-2 : ℝ) • ·) (killing_df (hy.cd.of_le (by decide)) hy.det he
    (hr.of_le (by decide)))

/-- Reduce trace freedom to constant rescaling. -/
lemma reduce_trace [Coord.KillingAPI] [Propagation] [Calculus] (hc : IsPreconnected K)
    (hv : ∀ x ∈ K, Vac g x) (ha : Anchor g K)
    (hs : ∀ x ∈ K, Free g S x)
    (hy : ∀ x ∈ K, Weak Y x)
    (hf : ∀ x ∈ K, Weak f x)
    (he : ∀ x ∈ K, S =ᵈ[x] kill g Y + (fun z => f z • g z)) :
    ∃ c, ∀ x ∈ K, Gauge g S Y c x := by
  have hg x hx := (hv x hx).good
  have hz : ∀ x ∈ K, grad f =ᵈ[x] 0 := by
    refine (rigidity (c := 0) hc hg (fun x hx => .pi (hf x hx).pd) ?_ (.inl ha)).1
    intro x hx
    rw [zero_smul]
    refine (hv _ hx).hessian (hf x hx)
      (((hs x hx).sub ((hv x hx).free_k (hy x hx))).congr (hg x hx) ?_)
    exact balance (he x hx).symm (by intro; abel)
  obtain ⟨c, hc⟩ := constant hc ha.nonempty hf hz
  exact ⟨c, fun x hx => ⟨hy x hx, (he x hx).trans ((Same.refl _).add
    ((hc x hx).clm_apply (sm_right (hg x hx).sm)))⟩⟩

end

/-!
# Filling across tents

We do local retarded wave development in each tent. In a preconnected
annular overlap the resulting covector agrees with the old one by rigidity,
giving the filled result by gluing.
-/

open Metric SmoothBranching.Stab.Port.Beat

variable {g : V 4 → Ten ℝ} {S : Sq (V 4 → Ten ℝ)} {Y : Sq (V 4 → V 4)}

/-! ## Local filling -/

namespace Drum

variable (p : Drum)

structure Setup (g : M → G) : Prop extends p.Fits where
  metric : p.g = mat ∘ g
  vac (x : M) : x ∈ p.full → Vac g x

def hole := closedBall p.q p.r
def patch := ball p.q (3 * p.r)

namespace Fits

variable {p} (h : p.Fits)
include h

lemma hole_sub : p.hole ⊆ p.patch := closedBall_subset_ball (by linarith [h.pos])

lemma sub : p.patch ⊆ p.region (694-6) := by
  intro x hx
  have ht := (dist_le_pi_dist x p.q 0).trans_lt (mem_ball.mp hx)
  rw [Real.dist_eq, abs_lt] at ht
  exact ⟨⟨by unfold time; linarith, by unfold time; linarith⟩,
    (mem_ball.mp hx).trans_le (by linarith [h.rd, h.dpos])⟩

lemma patch_sub : p.patch ⊆ p.full := h.sub.trans (h.sub_full (by norm_num))

lemma early_lt {x} (hx : x ∈ p.early) : x 0 < p.time (-3/2) :=
  lt_trans hx (h.time_mono (by norm_num))

omit h in
lemma miss {x} (hx : x 0 < p.time (-1)) : x ∉ p.hole := by
  intro h
  have t := (dist_le_pi_dist x p.q 0).trans (mem_closedBall.mp h)
  rw [Real.dist_eq, abs_le] at t
  unfold time at hx
  linarith

lemma witness : ∃ x ∈ p.patch \ p.hole, x ∈ p.early := by
  let x := p.q + Pi.single 0 (-5/2 * p.r)
  have ht : x 0 = p.time (-5/2) := by simp [x, time]
  refine ⟨x, ⟨?_, miss (ht.trans_lt (h.time_mono (by norm_num)))⟩,
    ht.trans_lt (h.time_mono (by norm_num))⟩
  rw [patch, mem_ball, dist_eq_norm]
  unfold x
  rw [add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [h.pos]

end Fits

namespace Setup

variable {p} (h : p.Setup g)
include h

lemma cov : p.Law (covWave g g) where
  fits := h.toFits
  cd x hx := covWave_cd (h.vac x hx).good.here (h.vac x hx).good.here
  principal _ _ := by rw [h.metric]; rfl

lemma ten : p.Law (tenWave g) where
  fits := h.toFits
  cd x hx := tenWave_cd (h.vac x hx).good.here
  principal _ _ := by rw [h.metric]; rfl

variable [PDE.WaveSmoothAPI] [PDE.FinitePropagation] [GeometryAPI]

/-- Develop a retarded primitive for the symmetrized derivative. -/
lemma develop (hs : ∀ x ∈ p.full, Free g S x)
    (hz : ∀ x ∈ p.full, x 0 < p.time (-3/2) → S =ᵈ[x] 0) :
    ∃ Z : Sq (M → M), ∀ x ∈ p.patch, Weak Z x ∧ S =ᵈ[x] kill g Z ∧
      (x ∈ p.early → Z =ᵈ[x] 0) := by
  -- Solve the equation after applying "condition".
  obtain ⟨Z, sol⟩ := h.cov.retarded (-condition g S)
    (fun x hx => ((h.vac x hx).good.weak_c (hs x hx).weak).neg)
    (fun x hx ht => by simpa only [neg_zero] using
      ((h.vac x hx).good.null_c (hz x hx ht)).neg)
  have n : (694:ℝ) ≤ 700 := by norm_num
  have sub := h.sub_full n
  -- The residual is free, and vanishes early.
  have free x (hx : x ∈ p.region 694) : Free g (S - kill g Z) x :=
    (hs x (sub hx)).sub ((h.vac x (sub hx)).free_k (sol x hx).1)
  have ze x (hx : x ∈ p.region 694 ∩ p.early) : S - kill g Z =ᵈ[x] 0 := by
    simpa only [sub_zero] using (hz x (sub hx.1) (h.early_lt hx.2)).sub
      ((h.vac x (sub hx.1)).good.null_k ((sol x hx.1).2.2 hx.2))
  -- And thus vanishes by tensor wave uniqueness.
  have eq x (hx : x ∈ p.region 694) : lapp (tenWave g) (S - kill g Z) =ᵈ[x] 0 := by
    obtain ⟨w, e, -⟩ := sol x hx
    have hg := (h.vac x (sub hx)).good
    exact hg.ten (free x hx).weak (free x hx).eq
      ((cond_sub _ (hs x (sub hx)).weak (hg.weak_k w)).trans
        (balance ((hg.cov hg w).symm.trans e) (by intro; abel)))
  refine ⟨Z, fun x hx => ?_⟩
  have u := sol x (h.region_mono (by norm_num) (h.sub hx))
  exact ⟨u.1, balance
    (h.ten.zero n (fun x hx => (free x hx).weak.reps) ze eq (h.sub hx))
    (by intro; abel), u.2.2⟩

variable [Calculus] [Propagation] [Coord.KillingAPI]

lemma fill (hs : ∀ x ∈ p.full, Free g S x)
    (hy : ∀ x ∈ p.full \ p.hole, Weak Y x ∧ S =ᵈ[x] kill g Y) :
    ∃ N : Sq (M → M), ∀ x ∈ p.patch, Weak N x ∧ S =ᵈ[x] kill g N ∧
      (x ∉ p.hole → N =ᵈ[x] Y) := by
  -- Cut off Y near the hole.
  obtain ⟨χ, hc, hl, hr⟩ := transition
    (h.time_mono (show (-3/2 : ℝ) < -5/4 by norm_num))
  let W : Sq (M → M) := fun x => (1 - χ x) • Y x
  have hw x (hx : x ∈ p.full) : Weak W x := by
    rcases lt_or_ge (x 0) (p.time (-1)) with ht|ht
    · exact (hy x ⟨hx, Fits.miss ht⟩).1.clm_apply
        (((Sm.const 1).sub (hc x)).smul (.const (.id ℝ _)))
    have hm := (h.time_mono (show (-5/4 : ℝ) < -1 by norm_num)).trans_le ht
    have hz : W =ᵈ[x] 0 := by
      refine .of_eq (eventually_of_mem ((continuous_apply 0).continuousAt
        (lt_mem_nhds hm)) fun y hy _ => ?_)
      simp only [W, hr _ (le_of_lt hy), sub_self, zero_smul, Pi.zero_apply]
    exact hz.weak .zero
  have same x (ht : x 0 < p.time (-3/2)) : W =ᵈ[x] Y := by
    refine .of_eq (eventually_of_mem ((continuous_apply 0).continuousAt
      (gt_mem_nhds ht)) fun y hy _ => ?_)
    simp only [W, hl _ (le_of_lt hy), sub_zero, one_smul]
  -- Repair.
  have ze x (hx : x ∈ p.full) (ht : x 0 < p.time (-3/2)) : kill g W - S =ᵈ[x] 0 := by
    obtain ⟨w, e⟩ := hy x ⟨hx, Fits.miss (ht.trans (h.time_mono (by norm_num)))⟩
    exact balance (((h.vac x hx).good.same_k (same x ht) w).trans e.symm) (by intro; abel)
  obtain ⟨Z, hz⟩ := h.develop (fun x hx =>
    ((h.vac x hx).free_k (hw x hx)).sub (hs x hx)) ze
  let N : Sq (M → M) := W - Z
  have weak x (hx : x ∈ p.patch) : Weak N x := (hw x (h.patch_sub hx)).sub (hz x hx).1
  have eq x (hx : x ∈ p.patch) : kill g N =ᵈ[x] S :=
    (kill_sub g (hw x (h.patch_sub hx)) (hz x hx).1).trans
      (balance (hz x hx).2.1 (by intro; abel))
  -- Rigidity on the annular overlap.
  have pc : IsPreconnected (p.patch \ p.hole) :=
    (ring_conn _ h.pos.le (by linarith [h.pos])).isPreconnected
  have yy x (hx : x ∈ p.patch \ p.hole) := hy x ⟨h.patch_sub hx.1, hx.2⟩
  have null : ∀ x ∈ p.patch \ p.hole, N - Y =ᵈ[x] 0 := by
    refine (rigidity (c := 0) pc (fun x hx => (h.vac x (h.patch_sub hx.1)).good)
      (fun x hx => (weak x hx.1).sub (yy x hx).1) ?_ (.inr ?_)).1
    · intro x hx
      exact (kill_sub _ (weak x hx.1) (yy x hx).1).trans
        (balance ((eq x hx.1).trans (yy x hx).2) (by intro; rw [zero_smul]; abel))
    · obtain ⟨x, hx, ht⟩ := h.witness
      exact ⟨x, hx, balance ((same x (h.early_lt ht)).sub ((hz x hx.1).2.2 ht))
        (by intro; unfold N; abel)⟩
  exact ⟨N, fun x hx => ⟨weak x hx, (eq x hx).symm,
    fun hy => balance (null x ⟨hx, hy⟩) (by intro; abel)⟩⟩

end Setup
end Drum

/-! ## From patches to global -/

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

namespace Layout

variable (l : Layout b) (q : l.C)

def drum : Drum := ⟨q, l.K, l.r, mat ∘ phys b.g⟩

lemma size : 900 * (l.drum q).d ≤ l.radius := by
  have hk : 0 ≤ l.K := by linarith [l.shape.large]
  calc
    _ ≤ l.K * (l.K * l.r) := mul_le_mul_of_nonneg_right (by linarith [l.shape.large])
      (mul_nonneg hk l.shape.pos.le)
    _ = _ := by unfold radius; ring

lemma full : (l.drum q).full ⊆ l.room q := ball_subset_ball (l.size q)

variable [Cal.SiteCore] [Cal.HeaderFace] (r : Roof b)
include r

omit [Cal.HeaderFace] in
lemma small : 900 * (l.drum q).d < 1 / 2 := by
  refine (l.size q).trans_lt ?_
  have hp := l.shape.pos.trans l.lt_radius
  let y : M := q.val + Pi.single (Fin.succ 0) l.radius
  have hy : y ∈ closedBall q.val (l.r * l.K^2) := by
    rw [mem_closedBall, dist_eq_norm]
    simp only [y, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hp]
    exact le_rfl
  have ht (x : M) (hx : x ∈ closedBall q.val (l.r * l.K^2)) :
      |x (Fin.succ 0)| < 1e-3 :=
    ((norm_le_pi_norm (sp x) 0).trans (norm_le_rad _)).trans_lt
      ((l.shape.tube _ q.2 x hx).trans r.header.farm.rho_lt)
  have h := ht _ hy
  simp only [y, Pi.add_apply, Pi.single_eq_same] at h
  linarith [(abs_lt.mp h).2, (abs_lt.mp (ht _ (mem_closedBall_self hp.le))).1]

lemma setup (hv : ∀ x ∈ b.inside, Vac (phys b.g) x) :
    (l.drum q).Setup (phys b.g) := by
  have sub := (l.full q).trans (l.sub r _)
  have hk : 1 ≤ l.K := by linarith [l.shape.large]
  refine {
    pos := l.shape.pos
    large := hk
    small := l.small q r
    cd := fun x hx => ((hv x (sub hx)).good.sm.clm mat).cd
    slice := fun x hx => phys_slice (r.sliced x (sub_closed (sub hx))).self_of_nhds
    speed := ?_
    metric := rfl
    vac := fun x hx => hv x (sub hx) }
  intro x hx v hv ht
  calc
    ‖v‖ = max ‖v 0‖ ‖sp v‖ := by rw [← norm_tx, tx_sp]
    _ ≤ _ := max_le (by rw [Real.norm_eq_abs, abs_of_pos hv]
                        exact le_mul_of_one_le_left hv.le hk)
      (l.speed r (l.full q hx) v hv ht)

end Layout

section
variable [Calculus]

lemma glue_all {ι : Type} (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (N : ι → Sq (M → M)) (hw : ∀ i, ∀ x ∈ U i, Weak (N i) x)
    (he : ∀ i j, ∀ x ∈ U i ∩ U j, N i =ᵈ[x] N j) :
    ∃ Z : Sq (M → M), ∀ i, ∀ x ∈ U i, Z =ᵈ[x] N i := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨fun _ => 0, isEmptyElim⟩
  choose! f hf using (fun x (hx : x ∈ ⋃ i, U i) => mem_iUnion.mp hx)
  have local_eq : ∀ x ∈ ⋃ i, U i, ∀ᶠ y in 𝓝 x, N (f x) =ᵈ[y] N (f y) :=
    fun x hx => eventually_of_mem ((ho _).mem_nhds (hf x hx)) fun y hy =>
      he _ _ y ⟨hy, hf y (mem_iUnion_of_mem (f x) hy)⟩
  obtain ⟨Z, hz⟩ := glue (isOpen_iUnion ho) (fun x => N (f x))
    (fun x hx => hw _ x (hf x hx)) local_eq
  refine ⟨Z, fun i x hx => ?_⟩
  have hm := mem_iUnion_of_mem i hx
  exact (hz x hm).trans (he _ i x ⟨hf x hm, hx⟩)

lemma glue_patches {D : Set M} (hd : IsOpen D) (hy : ∀ x ∈ D, Weak Y x)
    {ι : Type} (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (hsep : ∀ i j, ∀ x ∈ U i ∩ U j, i = j)
    (N : ι → Sq (M → M)) (hw : ∀ i, ∀ x ∈ U i, Weak (N i) x)
    (he : ∀ i, ∀ x ∈ U i ∩ D, N i =ᵈ[x] Y) :
    ∃ Z : Sq (M → M), (∀ x ∈ D, Z =ᵈ[x] Y) ∧ ∀ i, ∀ x ∈ U i, Z =ᵈ[x] N i := by
  let V (i : Option ι) := i.elim D U
  let F (i : Option ι) : Sq (M → M) := i.elim Y (fun i => N i)
  have pair : ∀ i j, ∀ x ∈ V i ∩ V j, F i =ᵈ[x] F j := by
    rintro (_|i) (_|j) x hx
    · exact .refl _
    · exact (he j x ⟨hx.2, hx.1⟩).symm
    · exact he i x hx
    · obtain rfl := hsep i j x hx
      exact .refl _
  obtain ⟨Z, hz⟩ := glue_all V (fun | none => hd | some i => ho i) F
    (fun | none => hy | some i => hw i) pair
  exact ⟨Z, hz none, fun i => hz (some i)⟩

section
variable [Cal.SiteCore] [Cal.HeaderFace] [PDE.WaveSmoothAPI] [PDE.FinitePropagation]
  [GeometryAPI] [Propagation] [Coord.KillingAPI]

/-- Simultaneous filling across the tents for a physical gauge. -/
lemma Roof.fill (r : Roof b) {K : Set M} (hk : b.inside ⊆ K) {c : ℝ}
    (hv : ∀ x ∈ K, Vac (phys b.g) x)
    (hs : ∀ x ∈ K, Free (phys b.g) S x)
    (hy : ∀ x ∈ K \ e.safety.tent, Gauge (phys b.g) S Y c x) :
    ∃ Z : Sq (M → M), (∀ x ∈ K, Gauge (phys b.g) S Z c x) ∧
      ∀ x ∈ K \ e.safety.tent, Z =ᵈ[x] Y := by
  obtain ⟨l⟩ := r.layout
  have setup q := l.setup q r (fun x hx => hv x (hk hx))
  let U q := (l.drum q).patch
  have sub q := (l.full q).trans ((l.sub r q).trans hk)
  have room q : U q ⊆ l.room q := (setup q).patch_sub.trans (l.full q)
  let T : Sq (M → G) := S - c • phys b.g
  have local_fill q : ∃ N : Sq (M → M), ∀ x ∈ U q,
      Weak N x ∧ T =ᵈ[x] kill (phys b.g) N ∧ (x ∉ (l.drum q).hole → N =ᵈ[x] Y) := by
    refine (setup q).fill (fun x hx =>
      (hs x (sub q hx)).sub (((setup q).vac x hx).good.constant c)) ?_
    intro x hx
    have h := hy x ⟨sub q hx.1, fun hm => hx.2 ((l.single (l.full q hx.1)).mp hm)⟩
    exact ⟨h.weak, h.reduced⟩
  choose N hN using local_fill
  let D := {x | Weak Y x} \ e.safety.tent
  have hd : IsOpen D :=
    (isOpen_iff_mem_nhds.mpr (fun _ hx => Weak.eventually hx)).sdiff r.safety.closed_tent
  obtain ⟨Z, old, new⟩ := glue_patches hd (fun _ hx => hx.1) U (fun _ => isOpen_ball)
    (fun i j x hx => l.sep _ _ x (room i hx.1) (room j hx.2))
    N (fun i x hx => (hN i x hx).1)
    (fun i x hx => (hN i x hx.1).2.2 (fun hm => hx.2.2 ((l.tents x).mpr ⟨i, hm⟩)))
  have he x (hx : x ∈ K \ e.safety.tent) := old x ⟨(hy x hx).weak, hx.2⟩
  refine ⟨Z, ?_, he⟩
  intro x hx
  by_cases ht : x ∈ e.safety.tent
  · obtain ⟨q, hq⟩ := (l.tents x).mp ht
    have hm := (setup q).hole_sub hq
    obtain ⟨w, e, -⟩ := hN q x hm
    exact Gauge.congr ⟨w, balance e (by intro; unfold T; abel)⟩
      (hv x hx).good (new q x hm)
  · exact (hy x ⟨hx, ht⟩).congr (hv x hx).good (he x ⟨hx, ht⟩)

end

end

/-! ## Chamber and physical gauges -/

section

variable {x : V 4} {g : Bichar.Met}
  {w v : Sq (V 4 → Ten ℝ)} {X : Sq (V 4 → V 4)} {f : Sq (V 4 → ℝ)}
  {c : ℝ}

lemma scale_sm : Sm scale x := .of_forall fun _ => scale_cd.contDiffAt

lemma scaled_same (h : w =ᵈ[x] v) : scaled w =ᵈ[x] scaled v :=
  h.clm_apply (scale_sm.smul (.const (.id ℝ _)))

lemma scaled_null (h : w =ᵈ[x] 0) : scaled w =ᵈ[x] 0 :=
  null_apply h (scale_sm.smul (.const (.id ℝ _)))

lemma scaled_weak (h : Weak w x) : Weak (scaled w) x :=
  h.clm_apply (scale_sm.smul (.const (.id ℝ _)))

lemma scaled_inj (h : scaled w =ᵈ[x] scaled v) : w =ᵈ[x] v := by
  have hi : Sm (fun y => (scale y)⁻¹) x := scale_sm.mono fun y hy => hy.inv (scale_pos y).ne'
  have k := h.clm_apply (hi.smul (.const (.id ℝ _)))
  change (fun y => (scale y)⁻¹ • scale y • w y) =ᵈ[x]
    (fun y => (scale y)⁻¹ • scale y • v y) at k
  simpa only [inv_smul_smul₀ (scale_pos _).ne'] using k

lemma switch (hg : Good (phys g) x) (hx : Weak X x) :
    scaled (fun y => Beat.gauge g X y + f y • ten (g y)) =ᵈ[x]
      kill (phys g) (lower (phys g) X) + (fun y => f y • phys g y) := by
  refine Same.trans (.of_forall ?_) ((hg.lie hx).add (.refl _))
  intro _ y
  rw [← scaled_gauge, scaled, smul_add, smul_comm (scale y) (f y)]
  rfl

lemma criterion (hg : Good (phys g) x) (hx : Weak X x) :
    Gauge (phys g) (scaled w) (lower (phys g) X) c x ↔
      w =ᵈ[x] (fun y => Beat.gauge g X y + c • ten (g y)) :=
  have k := switch (f := fun _ => c) hg hx
  ⟨fun h => scaled_inj (h.eq.trans k.symm),
    fun e => ⟨hg.weak_lower hx, (scaled_same e).trans k⟩⟩

lemma criterion_zero (hg : Good (phys g) x) (hx : Weak X x) :
    Gauge (phys g) (scaled w) (lower (phys g) X) 0 x ↔ w =ᵈ[x] Beat.gauge g X := by
  rw [criterion hg hx]
  simp only [zero_smul, add_zero]

end

variable [Cal.SiteCore]

lemma Roof.good (r : Roof b) {x} (hx : x ∈ b.heart) : Good (phys b.g) x :=
  ((r.sm x hx).and (r.sliced x hx.1)).mono fun _ h =>
    ⟨phys_cd h.1, (phys_slice h.2).det_ne⟩

namespace Roof

variable [Cal.HeaderFace] [PDE.WaveSmoothAPI] [PDE.FinitePropagation]
  [Calculus] [Propagation] [GeometryAPI] [CurvatureAPI] [Coord.KillingAPI] [Coord.CK_API]
  (r : Roof b)
  {X₀ : Sq (V 4 → V 4)} {f : Sq (V 4 → ℝ)} {y : Sq (Sky → ℝ)}
include r

lemma extend_trace {K : Set M} (hk : b.inside ⊆ K) (hk' : K ⊆ b.heart)
    {w : Sq (M → G)} (hv : ∀ x ∈ K, (Shade.mk b.g w y).Vacuum x)
    (ht : ∀ x ∈ K, x ∉ e.safety.tent → Trace b.g w X₀ f x) :
    ∃ (Y : Sq (M → M)) (c : ℝ),
      (∀ x ∈ K, Gauge (phys b.g) (scaled w) Y c x) ∧
      ∀ x ∈ K, x ∉ e.safety.tent → upper (phys b.g) Y =ᵈ[x] X₀ := by
  let J := K \ e.safety.tent
  have pc : IsPreconnected J := r.pc_free hk (fun _ hx => (hk' hx).1)
  have ha := r.anchor.mono (sdiff_subset_sdiff_left hk)
  have hg x hx := r.good (hk' (a := x) hx)
  have vac : ∀ x ∈ K, Vac (phys b.g) x := fun x hx => ⟨hg x hx, (hv x hx).zero⟩
  have free : ∀ x ∈ K, Free (phys b.g) (scaled w) x :=
    fun x hx => ⟨scaled_weak (hv x hx).weak_w, (hv x hx).linear⟩
  have t x (hx : x ∈ J) := ht x hx.1 hx.2
  obtain ⟨c, h⟩ := reduce_trace pc (fun x hx => vac x hx.1) ha
    (fun x hx => free x hx.1)
    (fun x hx => (hg x hx.1).weak_lower (t x hx).weak_X)
    (fun x hx => (t x hx).weak_f)
    (fun x hx => (scaled_same (t x hx).eq).trans (switch (hg x hx.1) (t x hx).weak_X))
  obtain ⟨Y, hY, he⟩ := r.fill hk vac free h
  exact ⟨Y, c, hY, fun x hx hn =>
    ((hg x hx).same_upper (he x ⟨hx, hn⟩)).trans (hg x hx).up_down⟩

lemma fill_front {w : M → G}
    (hv : ∀ x ∈ b.inside, (Shade.mk b.g w y).Vacuum x)
    (ht : ∀ x ∈ b.inside, x ∉ e.safety.tent → Trace b.g w X₀ f x) :
    ∃ (X : M → M) (c : ℝ), Front b w X c ∧
      ∀ x ∈ b.inside, x ∉ e.safety.tent → X =ᵈ[x] X₀ := by
  obtain ⟨Y, c, h, he⟩ := r.extend_trace Subset.rfl r.sub_heart hv ht
  have hg x (hx : x ∈ b.inside) := r.good (r.sub_heart hx)
  have sm x (hx : x ∈ b.inside) : Smooth (upper (phys b.g) Y) x := by
    have hw : Weak (scaled w) x := scaled_weak (hv x hx).weak_w
    have sw : Sm (scaled w) x := by
      let : RIdx := ⟨0⟩
      exact hw.reps.sm
    exact (hg x hx).smooth_upper ((h x hx).smooth (hg x hx) sw.smooth)
  refine ⟨_, c, ⟨fun x hx => (sm x hx).sm_value, ?_⟩,
    fun x hx hn => (sm x hx).same.symm.trans (he x hx hn)⟩
  intro x hx
  have g := hg x hx
  exact ((criterion g (sm x hx).sm_value.weak).mp
    ((h x hx).congr g ((g.same_lower (sm x hx).same.symm).trans g.down_up))).eq

lemma fill_rear {w : Sq (M → G)}
    (hv : ∀ x ∈ b.heart, (Shade.mk b.g w y).Vacuum x)
    (ht : ∀ x ∈ b.heart, x ∉ e.safety.tent → Trace b.g w X₀ f x)
    (hwe : ∀ x ∈ b.heart, ∀ᶠ z in 𝓝 x, z ∉ b.closedInside → w =ᵈ[z] 0)
    (hxe : ∀ x ∈ b.heart, x ∉ e.safety.tent →
      ∀ᶠ z in 𝓝 x, z ∉ b.closedInside → X₀ =ᵈ[z] 0) :
    ∃ X : Sq (M → M), Rear b w X := by
  obtain ⟨Y, c, h, he⟩ := r.extend_trace r.sub_heart Subset.rfl hv ht
  let X : Sq (M → M) := upper (phys b.g) Y
  have hx x (hm : x ∈ b.heart) : Weak X x := (r.good hm).weak_upper (h x hm).weak
  let D := b.closedInsideᶜ
  have hz x (hm : x ∈ b.heart) : ∀ᶠ z in 𝓝 x, z ∈ D → X =ᵈ[z] 0 := by
    by_cases hn : x ∈ e.safety.tent
    · exact eventually_of_mem (r.open_inside.mem_nhds (r.tent_sub hn))
        (fun _ hi hd => (hd (sub_closed hi)).elim)
    filter_upwards [hxe x hm hn, (he x hm hn).eventually] with z hz he hd
    exact he.trans (hz hd)
  have hc : c = 0 := by
    obtain ⟨x, hm, hcl⟩ := r.boundary
    apply of_not_not
    intro hn
    refine (mem_closure_iff_frequently.mp hcl) ?_
    filter_upwards [(r.good hm).eventually, hwe x hm, hz x hm, (h x hm).eq.eventually]
      with z g zw zx eq hd
    apply hn
    have n : Y =ᵈ[z] 0 := g.down_up.symm.trans (g.null_lower (zx hd))
    exact g.const_zero (balance ((eq.symm.trans (scaled_null (zw hd))).sub (g.null_k n))
      (by intro; abel))
  subst c
  -- Glue with zero on D.
  let U := interior {z | Weak X z ∧ (z ∈ D → X =ᵈ[z] 0)}
  have hu : b.heart ⊆ U := fun x hm =>
    mem_interior_iff_mem_nhds.mpr ((hx x hm).eventually.and (hz x hm))
  have hu' x (hm : x ∈ U) : Weak X x ∧ (x ∈ D → X =ᵈ[x] 0) := by
    have h' := interior_subset hm
    exact h'
  obtain ⟨Z, outside, inside⟩ := glue_patches
    (show IsOpen D from r.closed.isOpen_compl) (fun _ _ => Weak.zero)
    (fun _ : Unit => U) (fun _ => isOpen_interior)
    (fun _ _ _ _ => Subsingleton.elim ..) (fun _ => X)
    (fun _ x hm => (hu' x hm).1) (fun _ x hm => (hu' x hm.1).2 hm.2)
  have weak x (hp : x ∈ b.punctured) : Weak Z x := by
    by_cases hm : x ∈ b.closedInside
    · exact (inside () x (hu ⟨hm, hp⟩)).weak (hx x ⟨hm, hp⟩)
    · exact (outside x hm).weak .zero
  refine ⟨Z, weak, ?_, fun x _ hn => outside x hn⟩
  intro x hm
  have g := r.good hm
  exact (criterion_zero g (weak x hm.2)).mp ((h x hm).congr g
    ((g.same_lower (inside () x (hu hm))).trans g.down_up))

end Roof

/-! ## Uniqueness -/

section
variable [Calculus] [Propagation] [Coord.KillingAPI] [Cal.HeaderFace]

lemma Front.unique {w X c v Y d} (r : Roof b) (h : Front b w X c) (h' : Front b v Y d)
    (he : EqOn w v b.inside) : EqOn X Y b.inside ∧ c = d := by
  have hg x (hx : x ∈ b.inside) := r.good (r.sub_heart hx)
  have key {w X c} (h : Front b w X c) x (hx : x ∈ b.inside) :
      Gauge (phys b.g) (scaled w) (lower (phys b.g) X) c x :=
    (criterion (hg x hx) (h.sm x hx).weak).mpr
      (.of_eq (eventually_of_mem (r.open_inside.mem_nhds hx) fun y hy _ => h.eq y hy))
  obtain ⟨u, e⟩ := Gauge.unique (r.pc Subset.rfl sub_closed) hg
    (r.anchor.mono sdiff_subset) (key h) (key h')
    (fun _ hx => scaled_same (.of_eq (eventually_of_mem
      (r.open_inside.mem_nhds hx) (fun _ hy _ => he hy))))
  exact ⟨fun x hx => ((hg x hx).lower_inj (u x hx)).eq, e⟩

lemma Rear.unique {w v : Sq (M → G)} {X Y : Sq (M → M)}
    (r : Roof b) (h : Rear b w X) (h' : Rear b v Y)
    (he : ∀ x ∈ b.heart, w =ᵈ[x] v) :
    ∀ x ∈ b.punctured, X =ᵈ[x] Y := by
  have key {w : Sq (M → G)} {X : Sq (M → M)} (h : Rear b w X) x (hx : x ∈ b.heart) :=
    (criterion_zero (r.good hx) (h.weak x hx.2)).mpr (h.eq x hx)
  obtain ⟨u, -⟩ := Gauge.unique (r.pc r.sub_heart (fun _ h => h.1)) (fun _ hx => r.good hx)
    (r.anchor.mono (sdiff_subset.trans r.sub_heart)) (key h) (key h')
    (fun x hx => scaled_same (he x hx))
  intro x hx
  by_cases hc : x ∈ b.closedInside
  · exact (r.good ⟨hc, hx⟩).lower_inj (u x ⟨hc, hx⟩)
  · exact (h.zero x hx hc).trans (h'.zero x hx hc).symm

end

/-! ## Adjoint operations -/

namespace Rear

section
omit [Cal.SiteCore]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : Sq (V 4 → E)} {x a : V 4}

lemma tr (h : Weak u (x+a)) : Transverse u (fun z => z + a) x := by
  refine ⟨.of_forall fun _ => contDiffAt_id.add contDiffAt_const, h, ?_⟩
  intro η hn he
  rw [fderiv_add_const, fderiv_fun_id] at he
  exact (hn he).elim

lemma tr_same [Calculus] [FiniteDimensional ℝ E] (h : u =ᵈ[x+a] v) :
    (fun z => u (z+a)) =ᵈ[x] (fun z => v (z+a)) := by
  have hz : u - v =ᵈ[x+a] 0 := balance h (by intro; abel)
  have he := (tr (hz.weak .zero)).pull_same (tr .zero) hz
  change ((fun z => u (z+a)) - (fun z => v (z+a))) =ᵈ[x] 0 at he
  exact balance he (by intro; abel)

end

variable {w v : Sq (V 4 → Ten ℝ)} {X Y : Sq (V 4 → V 4)} (h : Rear b w X)
include h

omit [Cal.SiteCore] in
lemma add (h' : Rear b v Y) : Rear b (w+v) (X+Y) where
  weak x hx := (h.weak x hx).add (h'.weak x hx)
  eq x hx := ((h.eq x hx).add (h'.eq x hx)).trans (.of_eq
    (((h.weak x hx.2).reps.and (h'.weak x hx.2).reps).mono fun _ p _ =>
      (gauge_add _ (p.1.differentiableAt (by decide))
        (p.2.differentiableAt (by decide))).symm))
  zero x hx hn := by simpa only [add_zero] using (h.zero x hx hn).add (h'.zero x hx hn)

omit [Cal.SiteCore] in
lemma smul (d : ℝ) : Rear b (d • w) (d • X) where
  weak x hx := (h.weak x hx).clm (d • .id ℝ _)
  eq x hx := ((h.eq x hx).clm (d • .id ℝ _)).trans
    (.of_forall fun _ => (gauge_smul _ _ _ _).symm)
  zero x hx hn := null_apply (h.zero x hx hn) (.const (d • .id ℝ _))

lemma shift [Calculus] [Cal.HeaderFace] (r : Roof b) :
    Rear b (fun z => w (z + tx b.P 0)) (fun z => X (z + tx b.P 0)) where
  weak x hx := (tr (h.weak _ ((r.punctured_period x).mpr hx))).pull_weak
  eq x hx := (tr_same (h.eq _ ((r.heart_period x).mpr hx))).trans
    (.of_forall fun _ => gauge_shift r.g_period _ _)
  zero x hx hn := tr_same (h.zero _ ((r.punctured_period x).mpr hx)
    (fun hc => hn ((r.closed_period x).mp hc)))

lemma step (r : Roof b) {x} (hx : x ∈ b.heart) (i : Fin 4) :
    pd i (j1 X) =ᵈ[x] (fun z => prolong (j2 (phys b.g) z) i
      (j1 X z, grad (scaled w) z)) := by
  have hg := r.good hx
  have hw := h.weak x hx.2
  have he : scaled w =ᵈ[x] lieAt (phys b.g) X :=
    (scaled_same (h.eq x hx)).trans (.of_forall fun _ => congrFun (scaled_gauge _ _) _)
  have hl := (hg.lie hw).weak (hg.weak_k (hg.weak_lower hw))
  have sm : Sm (fun z => prolong (j2 (phys b.g) z) i) x :=
    hg.mono fun z g => contDiffAt_pi.mp
      ((prolong_ok.cd (q := j2 (phys b.g) z) g.det).comp z (j2_cd g.cd (by decide))) i
  refine Same.trans (.of_eq ?_)
    (((Same.refl (j1 X)).prodMk (same_grad he hl.reps)).clm_apply sm).symm
  exact (hg.and hw.reps).mono fun _ p _ =>
    prolong_ok.eq (p.1.cd.of_le (by decide)) p.1.det (p.2.of_le (by decide)) _

end Rear

theorem makeAPI [Cal.HeaderFace] [PDE.WaveSmoothAPI] [PDE.FinitePropagation]
    [Calculus] [Propagation] [GeometryAPI] [CurvatureAPI] [Coord.KillingAPI] [Coord.CK_API] :
    API where
  prolongs := prolong_ok
  fill_front r := Roof.fill_front r
  fill_rear r := Roof.fill_rear r
  front_add _ := Front.add
  front_smul _ _ _ _ d h := h.smul d
  front_shift r _ _ _ h := h.shift r
  front_uniq r := Front.unique r
  front_extend r := Roof.extend r
  rear_add _ := Rear.add
  rear_smul _ _ _ d h := h.smul d
  rear_shift r _ _ h := h.shift r
  rear_uniq r := Rear.unique r
  rear_prolong r _ _ h := h.step r

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Tent.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent
