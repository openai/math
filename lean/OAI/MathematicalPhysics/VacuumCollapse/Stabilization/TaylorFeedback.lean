module

public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SweepFaint
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualBrick
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Finite-rank feedback on oscillatory fields

Split channels into period cells; each reading is then a
spacetime pairing with a regular profile. By the choice of scales
the profiles are mild, and there are only subpower-many of them.
So feedback fields are slack, and we can transpose feedback on
smooth tests.

Proves `Taylor.feedback` using this argument also for the two-stage
environment derivative.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped ENat ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

@[expose] public section

local notation "X" => Vec ℝ
open Stabilization.Branching.EAlg.Reduced (Param)

open SmoothBranching.Rig SmoothBranching.Rig.Zoom MeasureTheory

/-- Required estimates on sensing and sending. -/
structure Feedback [Zoom] (P : Hy ℝ) (D : Hy Doctrine) (s : Hy Scene) (u : Hy U) : Prop where
  denv {v : Hy U} : Fast P v → Slack P (D.denv s u v)
  tiny {v : Hy U} : Faint P v → Tiny P (D.denv s u v)
  csend {v : Hy (Ground X)} : Fast P v → Slack P (s.csend v)
  ctiny {v : Hy (Ground X)} : Faint P v → Tiny P (s.csend v)
  transpose {z : Hy (Ground (Param →L[ℝ] ℝ))} :
    Mild P z → ∃ w : Hy (Ground X), Mild P w ∧
      ∀ v : Hy (Ground X), Fast P v →
      Ev ((∫ x in brick 0 P, z.uncurry x ((s.csend v).uncurry x)) = brickPair 0 P w v)

end

namespace Taylor
open scoped SmoothBranching.Ultra.Grow

section Cells

/-!
## Cutting out individual channel cells

For periodic inputs, each sample is a pairing with a periodic,
regular profile, and the feedback splits as a finite sum of such
samples times regular profiles. The profiles are obtained by
cutting the channels down to individual cells; timing ensures no
jump at the slab ends.
-/

open MeasureTheory Filter Topology
open scoped Matrix

namespace Cells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Smooth (P : ℝ) (k : ℕ) (v : Ground E) : Prop where
  profile : Profile k v
  per : Function.Periodic v P

def cell (S : Setup) (P t : ℝ) : ℤ := slabNo S.span t % S.reps P

def range (S : Setup) (P : ℝ) := Finset.Ico 0 (S.reps P : ℤ)

def cut (S : Setup) (P : ℝ) (n : ℤ) (v : Ground E) : Ground E :=
  fun t => if cell S P t = n then v t else 0

variable {k : ℕ} {S : Setup} {P : ℝ} {n : ℤ} (hp : S.Periodic P)
include hp

theorem cell_mem (t) : cell S P t ∈ range S P :=
  have h : 0 < (S.reps P : ℤ) := by exact_mod_cast hp.reps_pos
  Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h⟩

theorem cell_periodic : Function.Periodic (cell S P) P := by
  intro t
  have h := hp.slabNo_shift t 1
  simp only [Int.cast_one, one_mul] at h
  simp [cell, h]

theorem cut_smooth {v : Ground E} (h : Smooth P k v)
    (ht : ∀ z ∈ tsupport v.uncurry, slabNo S.span (z 0) * S.span < z 0) :
    Smooth P k (cut S P n v) := by
  refine ⟨⟨contDiff_iff_contDiffAt.mpr fun z => ?_, ?_⟩, ?_⟩
  · by_cases hz : z ∈ tsupport v.uncurry
    · have he : ∀ᶠ y in 𝓝 z, cell S P (y 0) = cell S P (z 0) :=
        ((continuous_apply 0).continuousAt.eventually
          (eventually_slabNo hp.span_pos (ht z hz))).mono fun y h => by simp [cell, h]
      by_cases h' : cell S P (z 0) = n
      · exact h.profile.cd.contDiffAt.congr_of_eventuallyEq
          (he.mono fun _ e => by simp [Ground.uncurry, cut, e, h'])
      · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
          (he.mono fun _ e => by simp [Ground.uncurry, cut, e, h'])
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
      unfold Ground.uncurry cut
      split
      · exact not_not.mp
          (fun hn => hy (subset_closure (show y ∈ Function.support v.uncurry from hn)))
      · rfl
  · intro t
    unfold cut
    split
    · exact h.profile.per t
    · exact fun _ _ => rfl
  · intro t
    simp [cut, cell_periodic hp t, h.per t]

variable {pad : ℝ} {v : Ground E}

theorem cut_early (hpad : 0 < pad) (he : Early S.span pad v) (h : Smooth P k v) :
    Smooth P k (cut S P n v) :=
  cut_smooth hp h fun _ hz => sub_pos.mp (hpad.trans_le (he.tsupport hp.span_pos hpad hz).1)

theorem cut_late (hpad : 0 < pad) (he : Late S.span pad v) (h : Smooth P k v) :
    Smooth P k (cut S P n v) :=
  cut_smooth hp h fun _ hz => sub_pos.mp ((add_pos (half_pos hp.span_pos) hpad).trans_le
    (he.tsupport hp.span_pos hpad hz).1)

theorem first_sub (hn : n ∈ range S P) : first S.span n ⊆ Icc 0 P := by
  obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hn
  intro t ht
  refine ⟨(mul_nonneg (show 0 ≤ (n : ℝ) by exact_mod_cast h₀) hp.span_pos.le).trans ht.1,
    ht.2.trans ?_⟩
  have h : (n : ℝ) + 1 ≤ S.reps P := by exact_mod_cast (Int.add_one_le_iff.mpr h₁)
  linarith [mul_le_mul_of_nonneg_right h hp.span_pos.le, hp.reps, hp.span_pos]

omit [NormedSpace ℝ E] in
theorem cut_eq (hn : n ∈ range S P) {t} (ht : t ∈ first S.span n) :
    cut S P n v t = v t :=
  let ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hn
  ite_eq_left (by rw [cell, slabNo_first hp.span_pos ht, Int.emod_eq_of_lt h₀ h₁])

omit [NormedSpace ℝ E] in
theorem cut_support (hpad : 0 < pad) (he : Early S.span pad v)
    {t} (ht : t ∈ Icc 0 P) {x} (hv : cut S P n v t x ≠ 0) : t ∈ first S.span n := by
  unfold cut at hv
  split at hv
  · subst n
    obtain ⟨ha, hb⟩ := he _ _ hv
    have h₀ : 0 ≤ slabNo S.span t := Int.floor_nonneg.mpr (div_nonneg ht.1 hp.span_pos.le)
    have h₁ : (slabNo S.span t : ℝ) < S.reps P := by
      apply lt_of_mul_lt_mul_right _ hp.span_pos.le
      linarith [hp.reps, ht.2]
    rw [cell, Int.emod_eq_of_lt h₀ (by exact_mod_cast h₁)]
    constructor <;> linarith
  · exact (hv rfl).elim

variable {I : Type} [Fintype I] {f u : Ground (I → ℝ)}

theorem pair (hpad : 0 < pad) (he : Early S.span pad f) (hf : Smooth P k f)
    (hu : u.Class 0 univ) (hn : n ∈ range S P) :
    brickPair 0 P (cut S P n f) u = sample S.span n (fun t x => f t x ⬝ᵥ u t x) := by
  have hc : (cut S P n f).Class k (Icc 0 P) :=
    fun _ _ _ => (cut_early hp hpad he hf).profile.cd.contDiffAt
  rw [brickPair_eq hc (fun _ _ _ => hu _ trivial _), sample,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (first_sub hp hn)]
  · exact setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [cut_eq hp hn ht]
  · intro t ht
    have hz : ∀ x, cut S P n f t x = 0 := fun _ => not_not.mp fun h =>
      ht.2 (cut_support hp hpad he ht.1 h)
    simp [hz]

end Cells

end Cells

section Channel

/-!
## Finite rank decomposition of a channel
-/

open Stabilization.Branching.EAlg.Reduced (Param)

structure Channel (I : Type) where
  count : ℕ
  recv : ℕ → Ground (I → ℝ)
  send : ℕ → Ground Param

namespace Channel

open Cells

variable {I : Type} [Fintype I] (c : Channel I) (S : Setup) (P : ℝ)

def feedback (u : Ground (I → ℝ)) :=
  push S.span c.count c.send (senses S.span c.recv u)

structure Regular (k : ℕ) : Prop where
  periodic : S.Periodic P
  recv : ∀ i, Smooth P k (c.recv i)
  send : ∀ i, Smooth P k (c.send i)
  timing : ∃ pad > 0, ∀ i,
    Early S.span pad (c.recv i) ∧ Late S.span pad (c.send i)

def cells : Finset (ℕ × ℤ) :=
  (Finset.range c.count) ×ˢ (Cells.range S P)

def receiver (a : ℕ × ℤ) := cut S P a.2 (c.recv a.1)

def sender (a : ℕ × ℤ) := cut S P a.2 (c.send a.1)

namespace Regular

variable {k : ℕ} {c S P} (hc : c.Regular S P k)
include hc

theorem receiver (a) : Smooth P k (c.receiver S P a) :=
  let ⟨_, hp, h⟩ := hc.timing
  cut_early hc.periodic hp (h _).1 (hc.recv _)

theorem sender (a) : Smooth P k (c.sender S P a) :=
  let ⟨_, hp, h⟩ := hc.timing
  cut_late hc.periodic hp (h _).2 (hc.send _)

theorem sense {u : Ground (I → ℝ)} (hu : Function.Periodic u P) (n : ℤ) :
    senses S.span c.recv u n = senses S.span c.recv u (n % S.reps P) := by
  have h := hc.periodic.senses_shift u (fun i => (hc.recv i).per) (n / S.reps P) (n % S.reps P)
  rw [mul_comm, Int.emod_add_mul_ediv] at h
  simpa only [period_add P hu] using h

theorem expand {u : Ground (I → ℝ)} (hu : Function.Periodic u P) (hcd : u.Class 0 univ) :
    c.feedback S u = ∑ a ∈ c.cells S P,
      brickPair 0 P (c.receiver S P a) u • c.sender S P a := by
  obtain ⟨_, hp, h⟩ := hc.timing
  funext t x
  rw [cells, Finset.sum_product]
  simp only [feedback, push, Finset.sum_apply, Pi.smul_apply, Channel.receiver, Channel.sender]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm := cell_mem hc.periodic t
  rw [Finset.sum_eq_single_of_mem _ hm]
  · rw [pair hc.periodic hp (h i).1 (hc.recv i) hcd hm, hc.sense hu]
    simp only [cut, ite_eq_left]
    rfl
  · intro _ _ hn
    simp only [cut, ite_eq_right (Ne.symm hn), Pi.zero_apply, smul_zero]

end Regular

variable (s : Scene)

def X : Channel SymIx := ⟨s.setup.nx, s.setup.recvX, s.XWire⟩
def A : Channel SymIx := ⟨s.setup.na, s.setup.recvA, s.AWire⟩
def C : Channel Ix := ⟨s.setup.nc, s.setup.recvC, s.CWire⟩
def scale : Channel SymIx := ⟨1, fun _ => s.paint.recv, fun _ => s.scaleWire⟩

variable {s P} {k : ℕ}

theorem regular (hs : Shape (k+1 : ℕ∞) s) (hp : s.Periodic P) :
    (X s).Regular s.setup P k ∧ (A s).Regular s.setup P k ∧
    (C s).Regular s.setup P k ∧ (scale s).Regular s.setup P k := by
  have h := (hs.of_le (show k ≤ (k + 1 : ℕ∞) from le_self_add)).smooth
  obtain ⟨pad, pos, t⟩ := hs.timed
  exact ⟨
    ⟨hp.setup,
      fun i => ⟨h.setup.recvX i, hp.setup.recvX i⟩,
      fun i => ⟨hs.smooth.XWire i, hp.XWire i⟩,
      pad, pos, fun i => ⟨t.setup.recvX i, t.XWire hs.span_pos pos i⟩⟩,
    ⟨hp.setup,
      fun i => ⟨h.setup.recvA i, hp.setup.recvA i⟩,
      fun i => ⟨h.AWire i, hp.AWire i⟩,
      pad, pos, fun i => ⟨t.setup.recvA i, t.AWire i⟩⟩,
    ⟨hp.setup,
      fun i => ⟨h.setup.recvC i, hp.setup.recvC i⟩,
      fun i => ⟨h.CWire i, hp.CWire i⟩,
      pad, pos, fun i => ⟨t.setup.recvC i, t.CWire i⟩⟩,
    ⟨hp.setup,
      fun _ => ⟨h.paint.recv, hp.recv⟩,
      fun _ => ⟨hs.smooth.scaleWire, hp.scaleWire⟩,
      pad, pos, fun _ => ⟨t.recv, t.scaleWire hs.span_pos pos⟩⟩⟩

theorem usend (u : U) :
    s.usend u = (X s).feedback s.setup u + (A s).feedback s.setup u +
      (scale s).feedback s.setup u := by
  funext t x
  simp [Scene.usend, Scene.act, Signals.x, Signals.c, Signals.a, Signals.scale,
    feedback, scale, push]
  rfl

theorem csend (u : Ground (Vec ℝ)) :
    s.csend u = (C s).feedback s.setup u := by
  funext t x
  simp [Scene.csend, Scene.act, Signals.x, Signals.c, Signals.a, Signals.scale,
    feedback, push]
  rfl

end Channel

end Channel

section Cycles

/-!
## Subpower bounds on sums of profiles

For hyperfinite sums of subpower-many terms we may check cycle
bounds column by column. If the coefficients are only polynomial,
keep the subpower cycle bound relative to one polynomial scale
(independent of derivative order); similarly for tiny coefficients.
-/

open SmoothBranching.Rig SmoothBranching.Rig.Zoom

variable {ι E : Type} [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {P A : Hy ℝ}

theorem cycle_sum {B : Budget} {s : Hy (Finset ι)} {u : Hy (ι → Ground E)}
    (hs : ↑s.card ≲[B] 1) (hu : ∀ i : Hy ι, Ev (i ∈ s) → Cycle B A P (u i)) :
    Cycle B A P (∑ i ∈ s, u i) := by
  have hall : Ev (∀ i ∈ s, Function.Periodic (u i) P ∧ (u i).Per univ) :=
    ev_forall'.mpr fun i => ev_imp.mpr fun hi => (hu i hi).time.and (hu i hi).space
  refine Cycle.of_iso (hall.mono fun h t => ?_) (hall.mono fun h t ht x n => ?_) (fun k => ?_)
  · simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).1 t
  · simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2 t ht x n
  · have val : EvValid (Iso (E := E) k univ) := Ev.of_forall Iso_valid
    obtain ⟨C, hC, -, hg⟩ := val.uniform_const (fun i => i ∈ s) u A
      (fun i hi => (hu i hi).iso k)
    refine ⟨(s.card : ℝ) * C, hg.mono (fun h => ?_), by ugrow [hs, hC]⟩
    simpa using Iso_valid.sum h

variable [Zoom]

theorem mild_smooth (hstd : ∀ x : Hy ℝ, Std 2 x → x ≲[subp] 1) (hp : Ev (0 < P))
    {u : Hy (Ground E)} (hu : Std 2 u) (hc : ∀ k, Ev (Cells.Smooth P k u)) :
    Mild P u := by
  refine Cycle.of_iso ((hc 0).mono fun h => h.per)
    ((hc 0).mono fun h t _ => h.profile.per t) fun k => ?_
  exact ⟨_, ((hc k).and hp).mono (fun h => Iso_valid.self (h.1.profile.iso h.1.per h.2)),
    hstd _ (hu.map _)⟩

variable {s : Hy (Finset ι)} {u : Hy (ι → Ground E)} {c : Hy (ι → ℝ)}
  (hs : ↑s.card ≲[subp] 1) (hu : ∀ i : Hy ι, Ev (i ∈ s) → Mild P (u i))
include hs hu

theorem synth (hc : ∀ i : Hy ι, Ev (i ∈ s) → c i ≲[subp] A) :
    Cycle subp A P (∑ i ∈ s, c i • u i) :=
  cycle_sum hs fun i hi => by simpa using (hu i hi).const_smul (hc i hi)

theorem synth_le (hc : Ev (∀ i ∈ s, |c i| ≤ A * |1|)) :
    Cycle subp A P (∑ i ∈ s, c i • u i) :=
  synth hs hu fun i hi => .of_abs_le ((hc.and hi).mono fun h =>
    le_trans (by simpa using h.1 i h.2) (le_abs_self A))

theorem synth_slack (hc : ∀ i : Hy ι, Ev (i ∈ s) → c i ≲[poly] 1) :
    Slack P (∑ i ∈ s, c i • u i) :=
  let ⟨_, hC, _, h⟩ := poly.uniform (fun i => i ∈ s) c (fun _ => 1) hc
  ⟨_, by ugrow [hC], synth_le hs hu h⟩

theorem synth_tiny (hc : ∀ i : Hy ι, Ev (i ∈ s) → c i ≺₀[poly] 1) :
    Tiny P (∑ i ∈ s, c i • u i) :=
  let ⟨_, hC, _, h⟩ := poly.uniform_little (fun i => i ∈ s) c (fun _ => 1) hc
  ⟨_, hC, (synth_le hs hu h).mono_budget subp_poly⟩

end Cycles

section Finite

/-!
## Feedback from finite-rank expansion
-/

open SmoothBranching.Rig SmoothBranching.Rig.Zoom MeasureTheory
open scoped Matrix

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def cost (P : ℝ) (z : Ground (E →L[ℝ] ℝ)) : Ground E →ₗ[ℝ] ℝ where
  toFun v := integralL (volume.restrict (brick 0 P)) (fun x => z.uncurry x (v.uncurry x))
  map_add' _ _ := by rw [← map_add]; congr 1; ext; exact map_add ..
  map_smul' _ _ := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext; exact map_smul ..

theorem cost_apply (P : ℝ) {z : Ground (E →L[ℝ] ℝ)} {u : Ground E}
    (hz : Continuous z.uncurry) (hu : Continuous u.uncurry) :
    cost P z u = ∫ x in brick 0 P, z.uncurry x (u.uncurry x) :=
  integralL_eq _ ((hz.clm_apply hu).continuousOn.integrableOn_compact (brick_compact ..))

def dot : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

theorem brickForm_cost (P : ℝ) (f u : Ground (I → ℝ)) :
    brickForm 0 P f u = cost P (fun t x => dot (f t x)) u := by
  rw [brickForm_apply]; rfl

variable {B : Budget} {P : Hy ℝ}
  {z : Hy (Ground (E →L[ℝ] ℝ))} {v : Hy (Ground E)}

theorem cost_bound (hP : volume.real (brick 0 P) ≲[B] 1)
    (hz : Cycle B 1 P z) (hv : Cycle B 1 P v) :
    cost P z v ≲[B] 1 := by
  obtain ⟨C, hC, -, hc⟩ := B.uniform (fun _ => True)
    (fun x => ‖z.uncurry x (v.uncurry x)‖) (fun _ => 1)
    (fun x _ => (hz.bilinear_one hv (.id ℝ _)).bound x)
  refine Budget.Bound.trans (y := C * volume.real (brick 0 P))
    (.of_abs_le ?_) (by ugrow [hC, hP])
  filter_upwards [hz.contDiff 0, hv.contDiff 0, hc] with i hz hv hc
  rw [cost_apply P hz.continuous hv.continuous, ← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const (brick_compact ..).measure_lt_top
    (fun x _ => by simpa using hc x trivial)).trans (le_abs_self _)

variable [Zoom]

theorem cost_tiny (hz : Mild P z) (hv : Faint P v) :
    cost P z v ≺₀[poly] 1 := by
  have h : Ev (cost P z v = ∫ x in brick 0 P, z.uncurry x (v.uncurry x)) :=
    ((hz.contDiff 0).and (hv.fast.contDiff 0)).mono fun h =>
      cost_apply P h.1.continuous h.2.continuous
  ugrow [h, hv.test hz.slack]

theorem slack_congr {u : Hy (Ground E)} (hu : Slack P u) (he : Ev (u = v)) : Slack P v :=
  let ⟨_, h, g⟩ := hu
  ⟨_, h, g.congr he⟩

theorem slack_add {u : Hy (Ground E)} (hu : Slack P u) (hv : Slack P v) :
    Slack P (u+v) :=
  let ⟨_, h, g⟩ := hu
  let ⟨_, h', g'⟩ := hv
  ⟨_, by ugrow [h, h'], g.add_bound g'⟩

variable {ι : Type}

/-- An operator admitting a subpower-sized expansion with mild
columns. Only require the expansion on fast inputs. -/
structure Expansion (P : Hy ℝ)
    (L : Hy (Ground (I → ℝ) → Ground E)) (s : Hy (Finset ι))
    (r : Hy (ι → Ground (I → ℝ))) (g : Hy (ι → Ground E)) : Prop where
  vol : volume.real (brick 0 P) ≲[subp] 1
  card : ↑s.card ≲[subp] 1
  recv (i : Hy ι) : Ev (i ∈ s) → Mild P (r i)
  send (i : Hy ι) : Ev (i ∈ s) → Mild P (g i)
  apply {u : Hy (Ground (I → ℝ))} : Fast P u → Ev (L u = ∑ i ∈ s, brickForm 0 P (r i) u • g i)

namespace Expansion

variable [Nonempty ι] [CompleteSpace E] {L : Hy (Ground (I → ℝ) → Ground E)}
  {s : Hy (Finset ι)} {r : Hy (ι → Ground (I → ℝ))} {g : Hy (ι → Ground E)}
  (h : Expansion P L s r g) {u : Hy (Ground (I → ℝ))}

include h

theorem slack (hu : Fast P u) : Slack P (L u) := by
  refine slack_congr ?_ ((h.apply hu).mono fun e => e.symm)
  refine synth_slack h.card h.send fun i hi => ?_
  simp only [brickForm_cost]
  exact cost_bound (by ugrow [h.vol, subp_poly]) ((h.recv i hi).fast.map dot) hu

theorem tiny (hu : Faint P u) : Tiny P (L u) := by
  refine Tiny.congr ?_ ((h.apply hu.fast).mono fun e => e.symm)
  refine synth_tiny h.card h.send fun i hi => ?_
  simp only [brickForm_cost]
  exact cost_tiny ((h.recv i hi).map dot) hu

theorem transpose (hz : Mild P z) :
    ∃ w : Hy (Ground (I → ℝ)), Mild P w ∧
      ∀ u : Hy (Ground (I → ℝ)), Fast P u →
        Ev ((∫ x in brick 0 P, z.uncurry x ((L u).uncurry x)) = brickPair 0 P w u) := by
  let w : Hy (Ground (I → ℝ)) := ∑ i ∈ s, cost P z (g i) • r i
  have hw : Mild P w := synth h.card h.recv fun i hi => cost_bound h.vol hz (h.send i hi)
  refine ⟨w, hw, fun u hu => ?_⟩
  filter_upwards [hz.contDiff 0, (h.slack hu).fast.contDiff 0, hw.class_ 0, hu.class_ 0, h.apply hu]
    with i hz hL hw hu he
  rw [← cost_apply P hz.continuous hL.continuous,
    ← brickForm_eq (hw.mono (subset_univ _)) (hu.mono (subset_univ _)), he]
  change _ = (brickForm 0 P).flip u w
  simp only [w, map_sum, map_smul, LinearMap.flip_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end Expansion

end Finite

section Tame

/-!
## Tameness of feedback channels
-/

open SmoothBranching.Rig SmoothBranching.Rig.Zoom MeasureTheory
open Stabilization.Branching.EAlg.Reduced (Param)

variable [Zoom] {P : Hy ℝ} {I : Type} [Fintype I]

/-- A channel at the early level, with regularity through
every standard order. -/
structure TameChannel (P : Hy ℝ) (S : Hy Setup) (c : Hy (Channel I)) : Prop where
  hstd : ∀ x : Hy ℝ, Std 2 x → x ≲[subp] 1
  period : Std 2 P
  setup : Std 2 S
  channel : Std 2 c
  regular (k : ℕ) : Ev (c.Regular S P k)

namespace TameChannel

variable {S : Hy Setup} {c : Hy (Channel I)} (h : TameChannel P S c)
include h

theorem pos : Ev (0 < P) :=
  (h.regular 0).mono fun h => h.periodic.pos

theorem data : Std 2 (c, S, P) :=
  h.channel.map₂ (h.setup.map₂ h.period Prod.mk) Prod.mk

theorem cells : Std 2 (c.cells S P) :=
  h.data.map fun x => x.1.cells x.2.1 x.2.2

theorem cell {i : Hy (ℕ × ℤ)} (hi : Ev (i ∈ c.cells S P)) : Std 2 i :=
  (h.cells.map fun s => (s : Set _)).of_mem_finite (.of_forall (Finset.finite_toSet _)) hi

theorem expansion : Expansion P (c.feedback S) (c.cells S P)
    (c.receiver S P) (c.sender S P) where
  vol := h.hstd _ (h.period.map fun p => volume.real (brick 0 p))
  card := h.hstd _ (h.cells.map fun s => (s.card : ℝ))
  recv i hi := mild_smooth h.hstd h.pos
    (h.data.map₂ (h.cell hi) fun x => x.1.receiver x.2.1 x.2.2)
    fun k => (h.regular k).mono fun h => h.receiver _
  send i hi := mild_smooth h.hstd h.pos
    (h.data.map₂ (h.cell hi) fun x => x.1.sender x.2.1 x.2.2)
    fun k => (h.regular k).mono fun h => h.sender _
  apply {u} hu := by
    filter_upwards [h.regular 0, hu.time, hu.class_ 0] with j h hp hu
    rw [h.expand hp hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : (c.receiver S P i).Class 0 (Icc 0 P) :=
      fun _ _ _ => (h.receiver i).profile.cd.contDiffAt
    rw [brickForm_eq hr (hu.mono (subset_univ _))]

end TameChannel

open Channel (X A C scale)

/-- All channels at a scene are tame in these hypotheses. -/
structure TameScene (P : Hy ℝ) (s : Hy Scene) : Prop where
  hstd : ∀ x : Hy ℝ, Std 2 x → x ≲[subp] 1
  period : Std 2 P
  scene : Std 2 s
  per : Ev (s.Periodic P)
  shape : ∀ k : ℕ, Ev (Shape k s)

namespace TameScene

variable {s : Hy Scene} (h : TameScene P s)
include h

theorem channels :
    TameChannel P s.setup (X s) ∧ TameChannel P s.setup (A s) ∧
    TameChannel P s.setup (C s) ∧ TameChannel P s.setup (scale s) := by
  have hs := h.scene.map Scene.setup
  have hr := fun k => ((h.shape (k+1)).and h.per).mono fun h =>
    Channel.regular (k := k) (by simpa using h.1) h.2
  exact ⟨
    ⟨h.hstd, h.period, hs, h.scene.map X, fun k => (hr k).mono fun h => h.1⟩,
    ⟨h.hstd, h.period, hs, h.scene.map A, fun k => (hr k).mono fun h => h.2.1⟩,
    ⟨h.hstd, h.period, hs, h.scene.map C, fun k => (hr k).mono fun h => h.2.2.1⟩,
    ⟨h.hstd, h.period, hs, h.scene.map scale, fun k => (hr k).mono fun h => h.2.2.2⟩⟩

theorem feedback {D : Hy Doctrine} {u : Hy U}
    (hf : ∀ v : Hy U, Fast P v → Fast P (D.dlocalC s u v))
    (ht : ∀ v : Hy U, Faint P v → Faint P (D.dlocalC s u v)) :
    Feedback P D s u := by
  obtain ⟨hX, hA, hC, hS⟩ := h.channels
  have x := hX.expansion
  have a := hA.expansion
  have c := hC.expansion
  have r := hS.expansion
  constructor
  · intro v hv
    simp only [Doctrine.denv_send, Channel.usend, Channel.csend]
    exact slack_add (slack_add (slack_add (x.slack hv) (a.slack hv)) (r.slack hv))
      (c.slack (hf v hv))
  · intro v hv
    simp only [Doctrine.denv_send, Channel.usend, Channel.csend]
    exact (((x.tiny hv).add (a.tiny hv)).add (r.tiny hv)).add (c.tiny (ht v hv))
  · intro v hv; simp only [Channel.csend]; exact c.slack hv
  · intro v hv; simp only [Channel.csend]; exact c.tiny hv
  · intro z hz; simp only [Channel.csend]; exact c.transpose hz

end TameScene

end Tame

/-! ## Main feedback estimates -/

open SmoothBranching.Rig SmoothBranching.Rig.Zoom

public theorem feedback [Zoom] [Early] {P : Hy ℝ} {D : Hy Doctrine}
    {s : Hy Scene} {u : Hy U}
    (hstd : ∀ x : Hy ℝ, Std 2 x → x ≲[subp] 1) (hp : Std 2 P) (hs : Std 2 s)
    (per : Ev (s.Periodic P)) (shape : ∀ k : ℕ, Ev (Shape k s))
    (hm : Mild P (fun t x => fderiv ℝ D.C (s.envBase t x, u.j1 t x))) :
    Feedback P D s u :=
  TameScene.feedback ⟨hstd, hp, hs, per, shape⟩
    (fun _ hv => hm.fast.bilinear_one (hv.j1.map (.inr ℝ Reduced.Param _)) (.id ℝ _))
    (fun _ hv => (hv.j1.map (.inr ℝ Reduced.Param _)).apply hm.slack)

end Taylor

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
