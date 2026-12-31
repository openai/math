module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Zoom.Squeeze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris

open Stabilization

/-! # Ray feed estimates, layer by layer -/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab

open Ultra _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Normalized evaluation along a past ray

Rewrite both the comoving Hamiltonian and the phase source with
normalized momentum. All factors remain smooth at the endpoint
label, apart from the explicit exponential growth.
-/

@[expose] public section Optic

open Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Frame Ultra.Frame

local notation "Q" => Ten ℝ

variable {a : ℕ}

/-- Negative variation of the chamber Hamiltonian as a functional
of the variation of the metric-chart variable. -/
def tap (p : Q × V 3) : Q →L[ℝ] ℝ :=
  -((dotProductB (Sky.src (fun _ => Reduced.decode p.1) (0, p.2))).comp
    (ten.comp (fderiv ℝ Reduced.decode p.1)))

lemma rhs_tap {g : Met} {q : V 4 → Q} (v : V 4 → Q) {z : Sky}
    (h : g z.1 = Reduced.decode (q z.1)) :
    Sky.rhs g (Sky.variation q v) z = tap (q z.1, z.2) (v z.1) := by
  have e : z.src g = Sky.src (fun _ => Reduced.decode (q z.1)) (0, z.2) := by
    unfold Sky.src Sky.nullVec Sky.cov; rw [h]
  rw [Sky.rhs, e]; rfl

attribute [local irreducible] Reduced.decode wav Sky.src dualTen ten dotProductB

lemma tap_smul (q : Q) (p : V 3) {c : ℝ} (hc : 0 < c) :
    tap (q, c • p) = c • tap (q, p) := by
  let g := fun _ : V 4 => Reduced.decode q
  have e : Sky.src g (0, c • p) = c • Sky.src g (0, p) :=
    Sky.src_dilate (g := g) (z := (0, p)) hc
  unfold tap
  dsimp only
  rw [e, map_smul]
  ext; simp [g]

variable {n : ℕ∞ω}

lemma tap_cd {p : Q × V 3} (hs : Sliced (Reduced.decode p.1)) (hp : p.2 ≠ 0) :
    ContDiffAt ℝ n tap p := by
  let G (p : Q × V 3) := Reduced.decode p.1
  let v (p : Q × V 3) := -((G p)⁻¹ *ᵥ Bichar.wav (G p) p.2)
  have hg : ContDiffAt ℝ n G p := Reduced.decode_cd contDiffAt_fst
  have hv : ContDiffAt ℝ n v p :=
    ((hg.matrix_inv hs.det_ne).matrix_mulVec
      ((cd_wav hs hp).comp (f := fun p => (G p, p.2)) p (hg.prodMk contDiffAt_snd))).neg
  have hne : 2 * v p 0 ≠ 0 := mul_ne_zero two_ne_zero
    (Sky.nullVec_pos (g := fun _ => G p) (z := (0, p.2)) hs hp).ne'
  have vi := contDiffAt_pi.mp hv
  have hsrc : ContDiffAt ℝ n (fun p => Sky.src (fun _ => G p) (0, p.2)) p := by
    unfold Sky.src Sky.nullVec Sky.cov
    exact ((contDiffAt_const.mul (vi 0)).inv hne).smul
      (dualTen.contDiff.comp_contDiffAt p
        (contDiffAt_matrix.mpr fun i j => (vi i).mul (vi j)))
  have hd : ContDiffAt ℝ n (fun p => fderiv ℝ Reduced.decode p.1) p :=
    ((Reduced.decode_cd contDiffAt_id).fderiv_right le_rfl).comp p contDiffAt_fst
  have hdot : ContDiffAt ℝ n (fun p => dotProductB (Sky.src (fun _ => G p) (0, p.2))) p :=
    (dotProductB (n := EAlg.SymIx)).contDiff.comp_contDiffAt p hsrc
  unfold tap
  exact (hdot.clm_comp
    ((contDiffAt_const (c := ten)).clm_comp hd)).neg

attribute [local irreducible] tap ham Slot.DX Slot.Xjet

/-- Sample arguments for optical evaluation: slot, velocity,
dilated position, normalized comoving momentum, and metric value. -/
abbrev Sample (a : ℕ) := (Slot a × Slot a) × Phase × Q

namespace Sample

def metric (u : Sample a) :=
  pull (Reduced.decode u.2.2) (u.1.1.Xjet u.1.2 u.2.1.1)

def momentum (u : Sample a) :=
  (u.1.1.DX u.2.1.1)⁻¹ᵀ *ᵥ u.2.1.2

def energy (u : Sample a) : ℝ := ham u.metric u.2.1.2

def source (u : Sample a) := tap (u.2.2, u.momentum)

structure Safe (u : Sample a) : Prop where
  ok : u.1.1.OK
  sliced : Sliced (Reduced.decode u.2.2)
  ne : u.2.1.2 ≠ 0

private lemma metric_cd (u : Sample a) : ContDiffAt ℝ n metric u :=
  (Reduced.decode_cd contDiffAt_snd.snd).pull
    (Slot.cd_Xjet contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd.fst.fst)

variable {u : Sample a}

private lemma momentum_cd (h : u.1.1.OK) : ContDiffAt ℝ n momentum u :=
  (((Slot.cd_DX contDiffAt_fst.fst contDiffAt_snd.fst.fst).matrix_inv
    (h.det_DX_pos _).ne').matrix_transpose).matrix_mulVec contDiffAt_snd.fst.snd

private lemma metric_sliced (h : u.1.1.OK) (hs : Sliced (Reduced.decode u.2.2)) :
    Sliced u.metric := by
  refine hs.pull_of_zero (h.det_Xjet_pos _ _).ne' ?_
  intro v hv; rw [Slot.Xjet_mulVec]; exact hv

lemma Safe.momentum_ne (h : u.Safe) : u.momentum ≠ 0 := by
  intro he
  have := congrArg (fun p => (u.1.1.DX u.2.1.1)ᵀ *ᵥ p) he
  simp only [momentum, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (h.ok.unit_DX _), Matrix.transpose_one,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact h.ne this

private lemma Safe.energy_cd (h : u.Safe) : ContDiffAt ℝ n energy u :=
  (cd_ham (metric_sliced h.ok h.sliced) h.ne).comp
    (f := fun u : Sample a => (u.metric, u.2.1.2)) u
    ((metric_cd u).prodMk contDiffAt_snd.fst.snd)

private lemma Safe.source_cd (h : u.Safe) : ContDiffAt ℝ n source u :=
  (tap_cd h.sliced h.momentum_ne).comp
    (f := fun u : Sample a => (u.2.2, u.momentum)) u
    (contDiffAt_snd.snd.prodMk (momentum_cd h.ok))

end Sample

/-- A slotted metric and chart variable. Used near a ray, so we
do not assume the metric-chart identity globally. -/
structure Lens (a : ℕ) where
  g : Met
  q : V 4 → Q
  s : ℝ → Slot a

/-- Momentum normalized at negative infinity. -/
def lift (r : Rates) (p : ℝ × Phase) : Phase :=
  ((r.dilPhase p.1 p.2).1,
   Real.exp (p.1 * r.κ) • (r.dilPhase p.1 p.2).2)

namespace Lens

variable (o : Lens a) (r : Rates)

def ray (p : ℝ × Phase) : Sky := Sky.ofPhase p.1 (ofComoving r o.s p.1 p.2)

def eval (v : V 4 → Q) (p : ℝ × Phase) := v (o.ray r p).1

def sample (p : ℝ × Phase) : Sample a :=
  ((o.s p.1, deriv o.s p.1), lift r p, o.eval r o.q p)

def slope (p : ℝ × Phase) := p.2.2 ⬝ᵥ (r.speed * p.2.1)

def ham (p : ℝ × Phase) :=
  scaledH o.g r p.1 (o.s p.1) (deriv o.s p.1) p.1 p.2

def flux (v : V 4 → Q) (p : ℝ × Phase) :=
  Sky.rhs o.g (Sky.variation o.q v) (o.ray r p)

def feeds (v : V 4 → Q) (p : ℝ × Phase) := (o.ham r p, o.flux r v p)

def Matches (p : ℝ × Phase) : Prop :=
  o.g (o.ray r p).1 = Reduced.decode (o.eval r o.q p)

lemma momentum (p : ℝ × Phase) :
    (o.ray r p).2 =
      Real.exp (p.1 * -r.κ) • (o.sample r p).momentum := by
  unfold Sample.momentum sample lift
  dsimp only
  rw [Matrix.mulVec_smul, smul_smul, ← Real.exp_add, mul_neg, neg_add_cancel,
    Real.exp_zero, one_smul]
  rfl

variable {o r} {p : ℝ × Phase}

private lemma Matches.flux (h : o.Matches r p) (v : V 4 → Q) :
    o.flux r v p =
      Real.exp (p.1 * -r.κ) * (o.sample r p).source (o.eval r v p) := by
  rw [Lens.flux, rhs_tap _ h, momentum, tap_smul _ _ (Real.exp_pos _)]
  rfl

private lemma Matches.metric (h : o.Matches r p) :
    (o.sample r p).metric =
      (o.s p.1).metric (deriv o.s p.1) o.g p.1 (r.dilPhase p.1 p.2).1 := by
  unfold sample Sample.metric
  dsimp only
  rw [← h]
  rfl

private lemma Matches.ham (h : o.Matches r p) :
    o.ham r p =
      Real.exp (p.1 * -r.κ) * (o.sample r p).energy - slope r p := by
  rw [Sample.energy, h.metric]
  unfold sample lift
  dsimp only
  rw [ham_smul _ _ (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, mul_neg,
    neg_add_cancel, Real.exp_zero, one_mul]
  rfl

end Lens
end Optic

/-!
## Centered and near-standard jets

`Step`: derivatives are under budget; value could be very large
(e.g. time along an infinite ray). `Quiet`: also has a standard
part, at which one can compose with ordinary smooth functions.
Orders here are standard.
-/

@[expose] public section Jet

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Step (b : Budget) (k : ℕ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  JetAt b k 1 (fun y => f y - f x) x

structure Quiet (b : Budget) (k : ℕ) (f : Hy (E → F)) (x : Hy E) (v : F) : Prop where
  jet : JetAt b k 1 f x
  near : Near (𝓝 v) (f x)

variable {b : Budget} {k : ℕ} {f : Hy (E → F)} {g : Hy (E → G)}
  {x : Hy E} {v : F} {w : G}

namespace Step

lemma jet (hf : Step b k f x) : JetAt b k 1 (fun y => f y - f x) x := hf

lemma ofJet (hf : JetAt b k 1 f x) : Step b k f x :=
  hf.sub (.const hf.val)

lemma prodMk (hf : Step b k f x) (hg : Step b k g x) :
    Step b k (fun y => (f y, g y)) x := hf.jet.prodMk hg.jet

lemma fst {p : Hy (E → F × G)} (hp : Step b k p x) :
    Step b k (fun y => (p y).1) x := hp.jet.fst

lemma snd {p : Hy (E → F × G)} (hp : Step b k p x) :
    Step b k (fun y => (p y).2) x := hp.jet.snd

@[elab_without_expected_type]
lemma thenJet {h : Hy (F → G)} {M : Hy ℝ} (hf : Step b k f x)
    (hh : JetAt b k M h (f x)) : JetAt b k M (fun y => h (f y)) x :=
  hh.comp_centered hf.jet (.const k)

@[elab_without_expected_type]
lemma thenQuiet {h : Hy (F → G)} (hf : Step b k f x) (hh : Quiet b k h (f x) w) :
    Quiet b k (fun y => h (f y)) x w := ⟨hf.thenJet hh.jet, hh.near⟩

lemma full (hf : Step b k f x) (h : ‖f x‖ ≲[b] 1) : JetAt b k 1 f x := by
  simpa only [sub_add_cancel] using hf.jet.add (.const h)

lemma quiet (hf : Step b k f x) (h : Near (𝓝 v) (f x)) : Quiet b k f x v :=
  ⟨hf.full ((JetAt.of_near (b := b) (k := k) contDiffAt_id h).val), h⟩

end Step

lemma stepId (b : Budget) (k : ℕ) (x : Hy E) : Step b k (fun y => y) x := by
  have h : JetAt b k 1 (fun y => y) (-x + x) :=
    JetAt.of_near contDiffAt_id (by simpa only [neg_add_cancel] using (Near.const (0:E)))
  have hj := JetAt.comp_add_left (-x) (x := x) h
  refine hj.congr (.of_forall ?_)
  exact Filter.Eventually.of_forall fun y => by simp [sub_eq_add_neg, add_comm]

namespace Quiet

lemma step (hf : Quiet b k f x v) : Step b k f x := .ofJet hf.jet

lemma of_le {j : ℕ} (hf : Quiet b k f x v) (h : j ≤ k) : Quiet b j f x v :=
  ⟨hf.jet.of_le (.of_forall h), hf.near⟩

lemma prodMk (hf : Quiet b k f x v) (hg : Quiet b k g x w) :
    Quiet b k (fun y => (f y, g y)) x (v, w) :=
  ⟨hf.jet.prodMk hg.jet, hf.near.prodMk hg.near⟩

lemma fst {p : Hy (E → F × G)} {z : F × G} (hp : Quiet b k p x z) :
    Quiet b k (fun y => (p y).1) x z.1 :=
  ⟨hp.jet.fst, hp.near.fst⟩

lemma snd {p : Hy (E → F × G)} {z : F × G} (hp : Quiet b k p x z) :
    Quiet b k (fun y => (p y).2) x z.2 :=
  ⟨hp.jet.snd, hp.near.snd⟩

/-- Access ordinary smooth operations using only their local smoothness at the limit. -/
@[elab_without_expected_type]
lemma post {h : F → G} (hf : Quiet b k f x v) (hh : ContDiffAt ℝ k h v) :
    Quiet b k (fun y => h (f y)) x (h v) :=
  ⟨hf.step.thenJet (JetAt.of_near hh hf.near), hf.near.map_nhds hh.continuousAt⟩

protected lemma id {v : E} (h : Near (𝓝 v) x) : Quiet b k (fun y => y) x v :=
  (stepId ..).quiet h

lemma const {c : Hy F} (hc : Near (𝓝 v) c) : Quiet b k (fun _ => c) x v :=
  ⟨.const ((Quiet.id (b := b) (k := k) hc).jet.val), hc⟩

lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    {f g : Hy (E → R)} {u v : R} (hf : Quiet b k f x u) (hg : Quiet b k g x v) :
    Quiet b k (fun y => f y * g y) x (u * v) :=
  (hf.prodMk hg).post (contDiffAt_fst.mul contDiffAt_snd)

lemma sub {g : Hy (E → F)} {w : F}
    (hf : Quiet b k f x v) (hg : Quiet b k g x w) :
    Quiet b k (fun y => f y - g y) x (v - w) :=
  ⟨hf.jet.sub hg.jet, hf.near.sub hg.near⟩

end Quiet

lemma Quiet.pi {ι : Type} [Fintype ι] {p : Hy (E → ι → F)} {u : ι → F}
    (hp : ∀ i, Quiet b k (fun y => p y i) x (u i)) :
    Quiet b k p x u :=
  ⟨.pi (fun i => (hp i).jet), near_pi.mpr (fun i => (hp i).near)⟩

lemma Step.exponential {f : Hy (E → ℝ)} (hf : Step b k f x) (c : ℝ) :
    JetAt b k (Real.exp (f x * c)) (fun y => Real.exp (f y * c)) x := by
  have h : Quiet b k (fun y => f y - f x) x 0 := ⟨hf.jet, by simp; exact .const _⟩
  have hj := h.post ((contDiffAt_id.mul (contDiffAt_const (c := c))).exp)
  have h' := hj.jet.const_smul (c := Real.exp (f x * c)) .rfl
  simp only [mul_one] at h'
  refine h'.congr (.of_forall ?_)
  exact Filter.Eventually.of_forall fun y => by
    simp only [smul_eq_mul, ← Real.exp_add, id_eq, sub_mul, add_sub_cancel]

lemma Step.quiet_exp {f : Hy (E → ℝ)} (hf : Step b k f x) {c z : ℝ}
    (h : Near (𝓝 z) (Real.exp (f x * c))) :
    Quiet b k (fun y => Real.exp (f y * c)) x z := by
  refine ⟨(hf.exponential c).mono ?_, h⟩
  -- value bound
  have := (Quiet.id (b := b) (k := k) h).jet.val
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using this

lemma vanish_exp {t : Hy ℝ} (ht : Near atBot t) {c : ℝ} (hc : 0 < c) :
    Near (𝓝 0) (Real.exp (t * c)) := Real.tendsto_exp_atBot.comp (ht.tendsto.atBot_mul_const hc)

end Jet

/-!
## Quantitative instantaneous zoom

Budget version of Frame.Zoom's `estimate`. For a coherent slot,
the comoving Hamiltonian squeezed exponentially as t→−∞ retains
unit jets under any budget that pays for ordinary jets of the metric
(costs some extra derivatives). We only need them at positions
infinitely near the red ray, and only at the same hyper-time.
Uses the cancellation formula with Taylor division.
-/

section Squeeze

section Division
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma slope_eq {f : E × ℝ → F} {x : E} {t : ℝ}
    (h : ∀ z ∈ segment ℝ (x, t) (x, 0), ContDiffAt ℝ 1 f z) :
    (fun p => dslope (fun y => f (p.1, y)) 0 p.2) =ᶠ[𝓝 (x, t)]
    (fun p => chord f (p, (p.1, 0)) (0, 1)) := by
  have hc : ContinuousAt (fun p => (p, (p.1, (0:ℝ)))) (x, t) :=
    continuousAt_id.prodMk (continuousAt_fst.prodMk continuousAt_const)
  filter_upwards [hc.eventually (eventually_chord_apply_sub h),
    (h _ (left_mem_segment ..)).eventually (by simp)] with ⟨x, t⟩ e hd
  change dslope (fun y => f (x, y)) 0 t = chord f ((x, t), (x, 0)) (0, 1)
  by_cases ht : t = 0
  · subst t
    rw [dslope_same, chord_diag]
    exact ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ x).prodMk (hasDerivAt_id _))).deriv
  apply smul_right_injective F ht
  dsimp only
  rw [← map_smul (chord f _), show t • ((0, 1) : E × ℝ) = (x, t) - (x, 0) by ext <;> simp]
  exact (by simpa only [sub_zero] using sub_smul_dslope (fun y => f (x, y)) 0 t :
    _ = f (x, t) - f (x, 0)).trans e.symm

variable {f : Hy (E × ℝ → F)} {b : Budget} {k : ℕ} {x : Hy E} {t : Hy ℝ}

lemma jet_dslope (ht : Near (𝓝 0) t)
    (hf : ∀ s : Hy ℝ, Near (𝓝 0) s → JetAt b (k+1) 1 f (x, s)) :
    JetAt b k 1 (fun p => dslope (fun y => f (p.1, y)) 0 p.2) (x, t) := by
  have h (z : Hy (E × ℝ)) (hz : Ev (z ∈ segment ℝ (x, t) (x, 0))) :
      JetAt b (k+1) 1 f z := by
    have he : Ev ((x, z.2) = z ∧ z.2 ∈ segment ℝ t 0) := by
      filter_upwards [hz] with i hz
      obtain ⟨c, d, hc, hd, e, hz⟩ := hz
      rw [← hz]
      exact ⟨Prod.ext (show x = c • x + d • x by rw [← add_smul, e, one_smul]) rfl,
        ⟨_, _, hc, hd, e, rfl⟩⟩
    exact (hf _ (ht.of_segment (.const _) he.right)).congr_point he.left
  have hj := (JetAt.chord (k := k) h).clm_apply_const (c := (0, 1)) (.const _)
  simp only [one_mul] at hj
  have hi := stepId b k (x, t)
  refine ((hi.prodMk (hi.fst.prodMk (.ofJet .zero))).thenJet hj).congr ?_
  have he : Ev (∀ z ∈ segment ℝ (x, t) (x, 0), ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).cd.mono fun h => h.of_le (by simp)
  exact he.mono fun h => slope_eq h

lemma jet_rem (n : ℕ) (ht : Near (𝓝 0) t)
    (hf : ∀ s : Hy ℝ, Near (𝓝 0) s → JetAt b (k+n) 1 f (x, s)) :
    JetAt b k 1 (fun p => Frame.Zoom.rem n (fun y => f (p.1, y)) p.2) (x, t) := by
  induction n generalizing f with
  | zero => exact hf t ht
  | succ n ih => exact ih fun _ hs => jet_dslope hs hf

end Division

open SmoothBranching.Frame Ultra.Frame Frame.Zoom Bichar

variable {a : ℕ} {r : Rates} {b : Budget} {k : ℕ} {t : Hy ℝ}

lemma factors (hr : r.Valid a) (ht : Near atBot t) (b : Budget) (k : ℕ) :
    Quiet b k (floorH r) t 0 ∧ Quiet b k (wage a r) t 0 ∧
    Quiet b k (stretch a r) t stretch₀ ∧ Quiet b k (liftP a r) t 0 := by
  have hd : Tendsto (fun i => @t i / @t i) uf (𝓝 1) :=
    tendsto_const_nhds.congr' ((ht.ev (eventually_lt_atBot 0)).mono
      fun hi => (div_self hi.ne).symm)
  obtain ⟨f, w, s, p⟩ := tends_factors (k := 0) (x := (0:ℝ)) (q := fun _ => 1)
    (T := fun i _ => @t i) (r := fun _ => r) ht.tendsto one_pos (tendsCAt_const hd)
    (tendsCAt_const tendsto_const_nhds) hr
  have h := stepId b k t
  refine ⟨h.quiet_exp (f.near (.const _)), h.quiet_exp (w.near (.const _)),
    Quiet.pi ?_, Quiet.pi (fun i => h.quiet_exp ((p.near (.const _)).apply i))⟩
  intro i; cases i using Fin.cases with
  | zero => exact h.quiet_exp ((s.near (.const _)).apply 0)
  | succ i => exact h.quiet_exp ((s.near (.const _)).apply i.succ)

def inSlot (g : Met) (s : ℝ → Slot a) (p : ℝ × V 3) :=
  (s p.1).metric (deriv s p.1) g p.1 p.2

/-- Regularity near the red event and coherence of the slot velocity.
No periodicity required. -/
structure Coherent (b : Budget) (k : ℕ) (r : Rates)
    (g : Hy Met) (s : Hy (ℝ → Slot a)) (t : Hy ℝ) (G : Mat 4 4) : Prop where
  valid : r.Valid a
  sliced : Sliced G
  slot : ∀ y : Hy (V 3), Near (𝓝 0) y →
    Quiet b (k + (a + 1)) (inSlot g s) (t, y) G
  follows : Ev (∀ᶠ t' in 𝓝 t,
    Good g t' (s t') ∧ (deriv s t').X = (Frame.field g r t' (s t')).X)

variable {g : Hy Met} {s : Hy (ℝ → Slot a)} {G : Mat 4 4}

def moving (g : Met) (r : Rates) (s : ℝ → Slot a)
    (p : ℝ × Phase) :=
  scaledH g r p.1 (s p.1) (deriv s p.1) p.1 p.2

public def rate (a : ℕ) (r : Rates) := Frame.Zoom.bill a r

namespace Coherent

local notation "D" => (ℝ × V 3) × ℝ

def baseLeaf (a : ℕ) (p : D) := path a p.1.2 p.2
def leafMetric (g : Met) (s : ℝ → Slot a) (p : D) :=
  inSlot g s (p.1.1, baseLeaf a p)
def bundle (g : Met) (s : ℝ → Slot a) (r : Rates) (p : D) :=
  leaf g r p.1.1 (s p.1.1) (deriv s p.1.1) p.1.2 p.2

variable {x : Hy (V 3)} {x₀ : V 3} {d : Hy ℝ}

lemma metric (h : Coherent b k r g s t G)
    (hx : Near (𝓝 x₀) x) (hd : Near (𝓝 0) d) :
    Quiet b (k + (a + 1)) (baseLeaf a) ((t, x), d) 0 ∧
    Quiet b (k + (a + 1)) (leafMetric g s) ((t, x), d) G := by
  have i := stepId b (k + (a + 1)) ((t, x), d)
  have hb := ((i.fst.snd.quiet hx).prodMk (i.snd.quiet hd)).post
    (cd_path (a := a)).contDiffAt
  have hb' : Quiet b (k + (a + 1)) (baseLeaf a) ((t, x), d) 0 := by
    rwa [← path_zero (show 2 ≤ a by have := h.valid.large; omega) x₀]
  exact ⟨hb', (i.fst.fst.prodMk hb'.step).thenQuiet (h.slot _ hb'.near)⟩

attribute [local irreducible] Frame.Zoom.rem ham Slot.metric

lemma jet_bundle (h : Coherent b k r g s t G)
    (hx : Near (𝓝 x₀) x) (hd : Near (𝓝 0) d) :
    JetAt b k 1 (bundle g s r) ((t, x), d) := by
  let p₀ := tx 1 (0 : V 2)
  have hA (z : Hy ℝ) (hz : Near (𝓝 0) z) : JetAt b (k + (a + 1)) 1
      (fun p => ham (leafMetric g s p) p₀ - r.κ * baseLeaf a p 0) ((t, x), z) := by
    obtain ⟨hy, hg⟩ := h.metric hx hz
    have hH := (hg.prodMk (.const (.const p₀))).post (cd_ham h.sliced (one_ne _))
    have hL := hy.post (contDiffAt_const (c := r.κ) |>.mul (contDiffAt_pi.mp contDiffAt_id 0))
    exact (hH.sub hL).jet
  have hB (z : Hy ℝ) (hz : Near (𝓝 0) z) : JetAt b (k + 2) 1
      (fun p => sp (Bichar.vel (leafMetric g s p) p₀)) ((t, x), z) := by
    have he := ((h.metric hx hz).2.prodMk (.const (.const p₀))).post
      (cd_vel h.sliced (one_ne _)).sp
    exact (he.of_le (by have := h.valid.large; omega)).jet
  unfold bundle leaf Slot.H Slot.Hp
  exact ((h.metric hx hd).2.of_le (Nat.le_add_right ..)).jet.prodMk
    ((jet_rem (a+1) hd hA).prodMk (jet_rem 2 hd hB))

lemma unit_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Hy E}
    {f g : Hy (E → ℝ)} (hf : JetAt b k 1 f z) (hg : JetAt b k 1 g z) :
    JetAt b k 1 (fun y => f y * g y) z := by
  simpa only [one_mul] using hf.mul hg (.const k)

lemma jet_outer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Hy E}
    {d : Hy (E → ℝ)} {l : Hy (E → Leaf)}
    {v : Hy (E → V 2)} {p : Hy (E → V 3)} {p₀ : V 3}
    (ha : 2 ≤ a) (hG : Sliced G) (hp₀ : 0 < p₀ 0)
    (hd : Quiet b k d z 0) (hl : JetAt b k 1 l z) (hg : Near (𝓝 G) (l z).1)
    (hv : Quiet b k v z 0) (hp : Quiet b k p z p₀) :
    JetAt b k 1 (fun y => outer a ((d y, l y, v y), p y)) z := by
  have c : ContDiffAt ℝ k (fun y : V 2 × V 3 => y.2 0) (0, p₀) :=
    contDiffAt_pi.mp contDiffAt_snd 0
  have hk : Quiet b k (fun y => kick (v y) (p y)) z (kick 0 p₀) :=
    (hv.prodMk hp).post ((c.inv hp₀.ne').smul
      (contDiffAt_fst.mul contDiffAt_snd.sp))
  have hc := hd.post (contDiffAt_id.pow (a-1))
  simp only [id_eq, zero_pow (by omega : a-1 ≠ 0)] at hc
  have hm : Quiet b k (fun y => (l y).1) z G := ⟨hl.fst, hg⟩
  have hq := ((hm.prodMk hk).prodMk hc).post (cd_quad hG _)
  unfold outer Zoom.fiber
  dsimp only
  apply unit_mul (hp.jet.apply 0)
  refine (hl.snd.fst.add ?_).add
    (unit_mul (hd.post (contDiffAt_id.pow (a-3))).jet hq.jet)
  exact JetAt.sum (f := fun i y => kick (v y) (p y) i * (l y).2.2 i)
    (fun i _ => unit_mul (hk.jet.apply i) (hl.snd.snd.apply i))

def input (a : ℕ) (r : Rates) (p : ℝ × Phase) : D :=
  ((p.1, stretch a r p.1 * p.2.1), floorH r p.1)

def remainder (g : Met) (s : ℝ → Slot a) (r : Rates) (p : ℝ × Phase) :=
  wage a r p.1 * outer a
    ((floorH r p.1, bundle g s r (input a r p), liftP a r p.1), p.2.2)

attribute [local irreducible] leaf outer scaledH

lemma identity [InstantAPI] {g : Met} {s : ℝ → Slot a} {p : ℝ × Phase}
    (ha : 3 ≤ a) (hg : Good g p.1 (s p.1))
    (hc : (deriv s p.1).X = (Frame.field g r p.1 (s p.1)).X)
    (hs : Sliced (inSlot g s (p.1, r.dil p.1 * p.2.1))) (hp : 0 < p.2.2 0) :
    moving g r s p = Real.exp (p.1 * rate a r) * remainder g s r p := by
  have e : Real.exp (-p.1 * rate a r) * moving g r s p = remainder g s r p :=
    formula ha hg hc rfl p.1 p.2.1 hs p.2.2 hp
  rw [← e, ← mul_assoc, ← Real.exp_add]
  simp

variable {l : Hy Phase} {l₀ : Phase}

lemma jet_remainder (h : Coherent b k r g s t G) (ht : Near atBot t)
    (hl : Near (𝓝 l₀) l) (hp : 0 < l₀.2 0) :
    JetAt b k 1 (remainder g s r) (t, l) := by
  obtain ⟨f, w, r₁, r₂⟩ := factors h.valid ht b k
  have i := stepId b k (t, l)
  have hf := i.fst.thenQuiet f
  have hc := i.snd.quiet hl
  have hx := (i.fst.thenQuiet r₁).mul hc.fst
  have hi : Step b k (input a r) (t, l) := (i.fst.prodMk hx.step).prodMk hf.step
  have hb := hi.thenJet (h.jet_bundle hx.near hf.near)
  have hg := (h.metric hx.near hf.near).2.near
  exact unit_mul (i.fst.thenQuiet w).jet
    (jet_outer (le_trans (by decide) h.valid.large) h.sliced hp hf hb
      (by unfold bundle leaf; exact hg)
      (i.fst.thenQuiet r₂) hc.snd)

theorem squeeze [InstantAPI] (h : Coherent b k r g s t G)
    (ht : Near atBot t) (hl : Near (𝓝 l₀) l) (hp : 0 < l₀.2 0)
    (hs : Ev (∀ᶠ p : ℝ × Phase in 𝓝 (t, l),
      Sliced (inSlot g s (p.1, r.dil p.1 * p.2.1)))) :
    JetAt b k (Real.exp (t * rate a r)) (moving g r s) (t, l) := by
  have hj := ((stepId b k (t, l)).fst.exponential (rate a r)).mul
    (h.jet_remainder ht hl hp) (.const k)
  simp only [mul_one] at hj
  apply hj.congr
  filter_upwards [h.follows, hs, (hl.snd.apply 0).ev_pos hp] with i hc hs hp
  filter_upwards [continuousAt_fst.eventually hc, hs,
    (continuousAt_pi.mp continuousAt_snd.snd 0).eventually (lt_mem_nhds hp)]
    with p h₁ h₂ h₃
  exact identity (le_trans (by decide) h.valid.large) h₁.1 h₁.2 h₂ h₃

end Coherent

end Squeeze

/-!
## Budget for ray feeds

Conditions for one-layer exponential decay of both terms (`Clear.jet`)
and a two-layer C⁰ comparison that can lose a factor exp(-κt)
(`Clear.compare`). Combining these will give exponential decay of
the difference, at some cost in the error rate.

The deep hypothesis `Clear.under` says that the slot evolves for
a surrogate metric with good **ambient** regularity, though the
actual metric need only have **comoving** regularity on this tube.
-/

@[expose] public section Clear

open Bichar SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Frame Ultra.Frame

local notation "Q" => Ten ℝ

variable {a : ℕ}

structure Snapshot (a : ℕ) where
  s : Slot a
  velocity : Slot a
  q : Q
  ok : s.OK
  sliced : Sliced (Reduced.decode q)

def Early (t : Hy ℝ) := (∃ x, Near (𝓝 x) t) ∨ Near atBot t

/-- Early time, bounded comoving phase; with positive central momentum
when the time is deep. -/
def Aimed (p : Hy (ℝ × Phase)) :=
  (∃ p₀, Near (𝓝 p₀) p ∧ p₀.2.2 ≠ 0) ∨
    (Near atBot p.1 ∧ ∃ l, Near (𝓝 l) p.2 ∧ 0 < l.2 0)

structure Slow (r : Rates) (a : ℕ) : Prop extends r.Valid a where
  slow : r.κ ≤ 1/4

/-- Conditions at one sample event, with standard part data common to
the layers. -/
structure Clear (b : Budget) (k : ℕ) (r : Rates)
    (o : Hy (Lens a)) (p : Hy (ℝ × Phase)) (C : Snapshot a) : Prop where
  agreement : Ev (∀ᶠ z in 𝓝 p, o.Matches r z)
  slot : Quiet b (k+a+2) o.s p.1 C.s
  velocity : Quiet b (k+a+2) (deriv o.s) p.1 C.velocity
  fieldQ : Quiet b k (o.eval r o.q) p C.q
  under : Near atBot p.1 → ∃ u : Hy (V 4 → Q),
    (∀ x : Hy (V 3), Near (𝓝 (C.s.X 0)) x →
      Quiet b (k+a+2) u (tx p.1 x) C.q) ∧
    Ev (∀ t, deriv o.s t = Frame.field (Reduced.decode ∘ u) r t (o.s t)) ∧
    JetAt b k (Real.exp (p.1 * (2*r.κ))) (o.eval r o.q - o.eval r u) p

/-- Metric-chart term, frame, and velocity. -/
def Lens.scan (o : Lens a) (r : Rates) (p : ℝ × Phase) :=
  ((o.s p.1, deriv o.s p.1), o.eval r o.q p)

variable {b : Budget} {k : ℕ} {r : Rates} {o : Hy (Lens a)}
  {p : Hy (ℝ × Phase)} {C : Snapshot a} {t : Hy ℝ}

/-! ## Limits of the normalized data -/

lemma Aimed.early (h : Aimed p) : Early p.1 := by
  rcases h with ⟨_, h, _⟩|⟨h, _⟩
  · exact .inl ⟨_, h.fst⟩
  · exact .inr h

lemma cd_dilation (s : Rates) {n : ℕ∞ω} : ContDiff ℝ n s.dil :=
  contDiff_pi.mpr (fun _ => (contDiff_id.mul contDiff_const).exp)

lemma Early.upper (ht : Early t) : ∃ T : ℝ, Ev (t ≤ T) := by
  rcases ht with ⟨x, h⟩|h
  · exact ⟨_, h.ev (ge_mem_nhds (lt_add_one _))⟩
  · exact ⟨_, h.ev (eventually_le_atBot 0)⟩

lemma Early.exp (ht : Early t) {c d : ℝ} (h : d ≤ c) :
    Real.exp (t*c) ≲[b] Real.exp (t*d) := by
  obtain ⟨T, hT⟩ := ht.upper
  apply b.of_at (b.const (Real.exp (T*(c-d))))
  filter_upwards [hT] with i hT
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add,
    Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr h)]

lemma Early.exp_one (ht : Early t) {c : ℝ} (hc : 0 ≤ c) : Real.exp (t*c) ≲[b] 1 := by
  simpa using ht.exp (b := b) hc

private lemma exp_near {t₀ : ℝ} (ht : Near (𝓝 t₀) t) (c d : ℝ) :
    Real.exp (t*c) ≲[b] Real.exp (t*d) := by
  apply b.of_at (b.const (Real.exp (t₀*(c-d)+1)))
  filter_upwards [(ht.mul (.const (c-d))).ev (ge_mem_nhds (lt_add_one _))] with i h
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add,
    Real.exp_le_exp]
  change t*(c-d) ≤ _ at h
  linarith

lemma Slow.rate_pos (hr : Slow r a) : 0 < rate a r :=
  mul_pos (mul_pos (by norm_num) (common_pos _)) hr.κ_pos

lemma Slow.rate_le (hr : Slow r a) : rate a r ≤ r.κ := by
  exact mul_le_of_le_one_left hr.κ_pos.le (by linarith [common_small hr.large])

def momentumScale (r : Rates) (t : ℝ) : V 3 :=
  fun i => Real.exp (t * (r.κ - r.speed i))

lemma lift_eq (r : Rates) (p : ℝ × Phase) :
    Iris.lift r p = (r.dil p.1 * p.2.1, momentumScale r p.1 * p.2.2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change Real.exp _ * ((Real.exp _)⁻¹ * _) = Real.exp _ * _
  rw [mul_sub, Real.exp_sub, div_eq_mul_inv, mul_assoc]

lemma lift_cd (r : Rates) {n : ℕ∞ω} : ContDiff ℝ n (Iris.lift r) := by
  rw [show Iris.lift r = _ from funext (lift_eq r)]
  exact ((contDiff_pi.mpr (fun _ => (contDiff_fst.mul contDiff_const).exp)).mul
    contDiff_snd.fst).prodMk
      ((contDiff_pi.mpr (fun _ => (contDiff_fst.mul contDiff_const).exp)).mul
        contDiff_snd.snd)

lemma deep_dil (hr : r.Valid a) (ht : Near atBot t) :
    Quiet b k (r.dil) t 0 :=
  .pi fun i => (stepId b k t).quiet_exp (vanish_exp ht (hr.speed_pos i))

lemma deep_lift (hr : r.Valid a) (ht : Near atBot p.1)
    {l : Phase} (hl : Near (𝓝 l) p.2) :
    Quiet b k (Iris.lift r) p (0, tx (l.2 0) 0) := by
  have hs : Quiet b k (momentumScale r) p.1 (tx 1 0) := by
    refine .pi fun i => (stepId ..).quiet_exp ?_
    cases i using Fin.cases with
    | zero =>
      simp only [Rates.speed_zero, sub_self, mul_zero, Real.exp_zero]
      exact .const _
    | succ i =>
      exact vanish_exp ht (by
        rw [Rates.speed_succ, ← hr.κ_mul_α, sub_pos]
        exact mul_lt_of_lt_one_right hr.κ_pos ((hr.α_small i).trans (by norm_num)))
  rw [show Iris.lift r = _ from funext (lift_eq r)]
  have i := stepId b k p
  have hc := i.snd.quiet hl
  have e : tx 1 0 * l.2 = tx (l.2 0) 0 := by
    ext i; cases i using Fin.cases <;> simp
  simpa only [zero_mul, e] using
    (((i.fst.thenQuiet (deep_dil hr ht)).mul hc.fst).prodMk
      ((i.fst.thenQuiet hs).mul hc.snd))

lemma Aimed.lift (ha : Aimed p) (hr : r.Valid a) (b : Budget) (k : ℕ) :
    ∃ l : Phase, l.2 ≠ 0 ∧ Quiet b k (Iris.lift r) p l := by
  rcases ha with ⟨p₀, hp, hn⟩|⟨ht, l, hl, hn⟩
  · refine ⟨_, ?_, (Quiet.id hp).post (lift_cd _).contDiffAt⟩
    rw [lift_eq]
    intro e
    exact hn (funext fun i =>
      (mul_eq_zero.mp (show Real.exp _ * p₀.2.2 i = 0 from congrFun e i)).resolve_left
        (Real.exp_ne_zero _))
  · exact ⟨(0, tx (l.2 0) 0), fun e => hn.ne' (congrFun e 0), deep_lift hr ht hl⟩

/-- Price of the aligned variation. -/
def Paid (b : Budget) (k : ℕ) (r : Rates)
    (o : Hy (Lens a)) (p : Hy (ℝ × Phase)) (v : Hy (V 4 → Q)) : Prop :=
  JetAt b k (Real.exp (p.1 * (1/2))) (o.eval r v) p

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : Hy E}

lemma Step.map {f : Hy (E → F)} (hf : Step b k f x) (L : F →L[ℝ] G) :
    Step b k (fun y => L (f y)) x := by
  unfold Step
  simpa only [map_sub] using hf.jet.map L

lemma Step.tx {n : ℕ} {f : Hy (E → ℝ)} {g : Hy (E → V n)}
    (hf : Step b k f x) (hg : Step b k g x) :
    Step b k (fun y => tx (f y) (g y)) x :=
  (hf.prodMk hg).map (txCLE n).toContinuousLinearMap

lemma Quiet.sliced {f : Hy (E → Q)} {q : Q}
    (hf : Quiet b k f x q) (h : Sliced (Reduced.decode q)) :
    Ev (∀ᶠ y in 𝓝 x, Sliced (Reduced.decode (f y))) := by
  have h' := (hf.post (Reduced.decode_cd contDiffAt_id))
  filter_upwards [h'.near.ev (eventually_eventually_nhds.mpr h.eventually_symm),
    h'.jet.cd] with i he hc
  exact (hc.continuousAt.eventually he).mono fun _ h => h (Reduced.decode_sym _)

end

/-! ## One layer -/

def Snapshot.sample (C : Snapshot a) (l : Phase) : Sample a :=
  ((C.s, C.velocity), l, C.q)

namespace Clear

variable (h : Clear b k r o p C) {v : Hy (V 4 → Q)}
include h

attribute [local irreducible] Lens.eval Sample.metric Sample.energy Sample.source
  Reduced.decode Slot.X

lemma sample {l : Phase} (hl : Quiet b k (Iris.lift r) p l) :
    Quiet b k (o.sample r) p (C.sample l) :=
  ((stepId b k p).fst.thenQuiet ((h.slot.prodMk h.velocity).of_le (by omega))).prodMk
    (hl.prodMk h.fieldQ)

lemma ready (ha : Aimed p) (hr : Slow r a) :
    ∃ u : Sample a, u.Safe ∧ Quiet b k (o.sample r) p u := by
  obtain ⟨_, hn, hl⟩ := ha.lift hr.toValid b k
  exact ⟨_, ⟨C.ok, C.sliced, hn⟩, h.sample hl⟩

lemma flux (ha : Aimed p) (hr : Slow r a) (hv : Paid b k r o p v) :
    JetAt b k (Real.exp (p.1 * rate a r)) (o.flux r v) p := by
  obtain ⟨_, hs, hq⟩ := h.ready ha hr
  have hj := ((stepId b k p).fst.exponential (-r.κ)).mul
    ((hq.post hs.source_cd).jet.clm_apply hv (.const k)) (.const k)
  simp only [one_mul, ← Real.exp_add, ← mul_add] at hj
  refine (hj.mono (ha.early.exp (by linarith [hr.rate_le, hr.slow]))).congr ?_
  exact h.agreement.mono fun h => h.mono fun _ hm => hm.flux _

private lemma ham_shallow {p₀ : ℝ × Phase}
    (hp : Near (𝓝 p₀) p) (hn : p₀.2.2 ≠ 0) (hr : Slow r a) :
    JetAt b k (Real.exp (p.1 * rate a r)) (o.ham r) p := by
  obtain ⟨_, hs, hq⟩ := h.ready (.inl ⟨_, hp, hn⟩) hr
  have he := ((stepId b k p).fst.exponential (-r.κ)).mul
    (hq.post hs.energy_cd).jet (.const k)
  simp only [mul_one] at he
  have hslope : ContDiffAt ℝ k (Lens.slope r) p₀ :=
    contDiffAt_snd.snd.dotProduct (contDiffAt_const.mul contDiffAt_snd.fst)
  refine ((he.mono (exp_near hp.fst _ _)).sub ((JetAt.of_near hslope hp).mono ?_)).congr ?_
  · simpa using exp_near (b := b) hp.fst 0 (rate a r)
  · exact h.agreement.mono fun h => h.mono fun _ hm => hm.ham

variable {u : Hy (V 4 → Q)}

/- The ambient surrogate is controlled exactly in the region used for
the Taylor cancellation: a full spatial halo at the current time.
Use it to estimate the potentially large part of the Hamiltonian. -/

private def Ambient (b : Budget) (k : ℕ) (C : Snapshot a) (u : Hy (V 4 → Q)) (t : Hy ℝ) :=
  ∀ x : Hy (V 3), Near (𝓝 (C.s.X 0)) x →
    Quiet b (k+a+2) u (tx t x) C.q

private lemma slot_ok : Ev (∀ᶠ t in 𝓝 p.1, (o.s t).OK) := by
  filter_upwards [h.slot.near.ev C.ok.eventually, h.slot.jet.cd] with i ok hc
  exact hc.continuousAt.eventually ok.eventually

private lemma ambient_pull (hu : Ambient b k C u p.1)
    {y : Hy (V 3)} (hy : Near (𝓝 0) y) :
    Quiet b (k+a+2) (fun z : ℝ × V 3 => u (tx z.1 ((o.s z.1).X z.2))) (p.1, y) C.q := by
  have i := stepId b (k+a+2) (p.1, y)
  have hx := ((i.fst.thenQuiet h.slot).prodMk (i.snd.quiet hy)).post
    (Slot.cd_X contDiffAt_fst contDiffAt_snd)
  exact (i.fst.tx hx.step).thenQuiet (hu _ hx.near)

private lemma ambient_good (hu : Ambient b k C u p.1) :
    Ev (∀ᶠ t in 𝓝 p.1, Good (Reduced.decode ∘ u) t (o.s t)) := by
  have hx := h.slot.post (Slot.cd_X contDiffAt_id (contDiffAt_const (c := 0)))
  have he := hu _ hx.near
  filter_upwards [h.slot_ok, hx.jet.cd, (he.post (Reduced.decode_cd contDiffAt_id)).jet.cd,
    he.sliced C.sliced] with i ok hc hg hs
  have hc' : ContinuousAt (fun t => tx t ((o.s t).X 0)) p.1 :=
    continuousAt_id.tx hc.continuousAt
  filter_upwards [ok, hc'.eventually (hg.eventually (by generalize k+a+2 = m; simp)),
    hc'.eventually (eventually_eventually_nhds.mpr hs)] with t ok hg hs
  exact ⟨ok, ⟨hg.of_le (by norm_cast; omega), hs⟩, hg.of_le (by norm_cast; omega)⟩

private def swap (o : Lens a) (u : V 4 → Q) : Lens a :=
  ⟨Reduced.decode ∘ u, u, o.s⟩

private lemma coherence (hr : Slow r a) (hu : Ambient b k C u p.1)
    (hc : Ev (∀ t, deriv o.s t = Frame.field (Reduced.decode ∘ u) r t (o.s t))) :
    Coherent b k r (Reduced.decode ∘ u) o.s p.1 (C.sample 0).metric := by
  refine ⟨hr.toValid, Sample.metric_sliced C.ok C.sliced, fun y hy => ?_, ?_⟩
  · have i := stepId b (k+a+2) (p.1, y)
    have hslot := i.fst.thenQuiet (h.slot.prodMk h.velocity)
    have hyp := (i.snd.quiet hy).prodMk (.const (.const (0 : V 3)))
    have hj := (hslot.prodMk (hyp.prodMk (h.ambient_pull hu hy))).post (Sample.metric_cd _)
    -- inSlot
    unfold Sample.metric inSlot Slot.metric at *
    exact hj.of_le (by omega)
  · filter_upwards [h.ambient_good hu, hc] with i hg hc
    exact hg.mono fun t h => ⟨h, congrArg Slot.X (hc t)⟩

private lemma ham_under [InstantAPI] (hr : Slow r a)
    (hu : Ambient b k C u p.1)
    (hc : Ev (∀ t, deriv o.s t = Frame.field (Reduced.decode ∘ u) r t (o.s t)))
    (ht : Near atBot p.1) {l : Phase} (hl : Near (𝓝 l) p.2) (hn : 0 < l.2 0) :
    Quiet b k ((swap o u).sample r) p (C.sample (0, tx (l.2 0) 0)) ∧
    JetAt b k (Real.exp (p.1 * rate a r)) ((swap o u).ham r) p := by
  have i := stepId b (k+a+2) p
  have hlift := deep_lift (b := b) (k := k+a+2) hr.toValid ht hl
  have hu' : Quiet b (k+a+2) ((swap o u).eval r u) p C.q := by
    unfold Lens.eval
    exact (i.fst.prodMk hlift.fst.step).thenQuiet (h.ambient_pull hu hlift.fst.near)
  have hj := (i.fst.thenQuiet (h.slot.prodMk h.velocity)).prodMk (hlift.prodMk hu')
  refine ⟨hj.of_le (by omega), (h.coherence hr hu hc).squeeze ht hl hn ?_⟩
  filter_upwards [hu'.sliced C.sliced, h.slot_ok] with i hs ok
  filter_upwards [hs, continuousAt_fst.eventually ok] with z hs ok
  have hm : (swap o u).Matches r z := by unfold Lens.Matches Lens.eval; rfl
  have hg : Sliced ((swap o u).sample r z).metric := Sample.metric_sliced ok hs
  rw [hm.metric] at hg
  exact hg

lemma ham [InstantAPI] (ha : Aimed p) (hr : Slow r a) :
    JetAt b k (Real.exp (p.1 * rate a r)) (o.ham r) p := by
  rcases ha with ⟨_, hp, hn⟩|⟨ht, l, hl, hn⟩
  · exact h.ham_shallow hp hn hr
  obtain ⟨u, hu, hc, hj⟩ := h.under ht
  obtain ⟨hq', hham⟩ := h.ham_under hr hu hc ht hl hn
  have hq := h.sample (deep_lift hr.toValid ht hl)
  have hs : (C.sample (0, tx (l.2 0) 0)).Safe :=
    ⟨C.ok, C.sliced, fun e => hn.ne' (congrFun e 0)⟩
  have hd : JetAt b k (Real.exp (p.1 * (2*r.κ)))
      (fun z => o.sample r z - (swap o u).sample r z) p := by
    have hv := JetAt.prodMk (F := Slot a × Slot a) .zero (JetAt.prodMk (F := Phase) .zero hj)
    refine hv.congr (.of_forall ?_)
    intro i
    apply Eventually.of_forall
    intro z
    dsimp only [Lens.sample, swap, Pi.sub_apply, Prod.mk_sub_mk]
    simp only [sub_self]
    unfold Lens.eval
    rfl
  -- Compare the normalized energies first: the sample difference
  -- gains exp(2κt), so can afford the normalization cost.
  have henergy := hd.comp_sub_of_near hq.jet hq'.jet hs.energy_cd hq.near hq'.near
  have hf := ((stepId b k p).fst.exponential (-r.κ)).mul henergy (.const k)
  simp only [← Real.exp_add, ← mul_add] at hf
  have he : Early p.1 := .inr ht
  refine (hham.add (hf.mono (he.exp (by linarith [hr.rate_le])))).congr ?_
  filter_upwards [h.agreement] with i hm
  filter_upwards [hm] with z hm
  have hm' : (swap o u).Matches r z := by unfold Lens.Matches Lens.eval; rfl
  rw [hm.ham, hm'.ham, mul_sub]
  abel

theorem jet [InstantAPI] (ha : Aimed p) (hr : Slow r a)
    (hv : Paid b k r o p v) :
    JetAt b k (Real.exp (p.1 * rate a r)) (o.feeds r v) p :=
  (h.ham ha hr).prodMk (h.flux ha hr hv)

end Clear

/-! ## C⁰ comparison and regularity -/

attribute [local irreducible] Lens.eval Lens.ham Lens.flux Sample.energy Sample.source

/-- Difference estimate can lose a factor exp(-κt). -/
theorem Clear.compare {b' cost : Budget} {k' : ℕ} {o' : Hy (Lens a)}
    {v v' : Hy (V 4 → Q)} {M : Hy ℝ}
    (h : Clear b k r o p C) (h' : Clear b' k' r o' p C)
    (ha : Aimed p) (hr : Slow r a)
    (hs : ‖o.scan r p - o'.scan r p‖ ≲[cost] M)
    (hv : ‖o.eval r v p - o'.eval r v' p‖ ≲[cost] M)
    (hw : ‖o.eval r v p‖ ≲[cost] 1)
    (hw' : ‖o'.eval r v' p‖ ≲[cost] 1) :
    ‖o.feeds r v p - o'.feeds r v' p‖ ≲[cost] Real.exp (p.1 * -r.κ) * M := by
  obtain ⟨l, hn, hl⟩ := ha.lift hr.toValid b k
  have safe : (C.sample l).Safe := ⟨C.ok, C.sliced, hn⟩
  have ha := (h.sample hl).near
  have ha' : Near (𝓝 (C.sample l)) (o'.sample r p) :=
    (h'.slot.near.prodMk h'.velocity.near).prodMk (hl.near.prodMk h'.fieldQ.near)
  have hd : ‖o.sample r p - o'.sample r p‖ ≲[cost] M := by
    -- same norm
    simpa [Lens.scan, Lens.sample, Prod.norm_def] using hs

  have he := PairAt.of_near (k := 0) safe.energy_cd ha ha' hd
  have hf := (PairAt.of_near (k := 0) safe.source_cd ha ha' hd).clm_apply
    (.const hw hw' hv)
  refine (Budget.Bound.norm_ev_eq ?_).trans
    (norm_scale (he.prodMk hf).val (Real.exp (p.1 * -r.κ)))
  filter_upwards [h.agreement, h'.agreement] with i hm hm'
  unfold Lens.feeds
  have hg := hm.self_of_nhds
  have hg' := hm'.self_of_nhds
  rw [hg.flux, hg'.flux, hg.ham, hg'.ham]
  simp [mul_sub]
where
  norm_scale {z : Hy (ℝ × ℝ)} (hz : ‖z‖ ≲[cost] M) (c : Hy ℝ) :
      ‖c • z‖ ≲[cost] c*M := by
    simp only [norm_smul, Real.norm_eq_abs]
    exact Budget.Bound.mul (.abs .rfl) hz

lemma Clear.safe (h : Clear b k r o p C) (ha : Aimed p) (hr : Slow r a) :
    Ev (o.sample r p).Safe := by
  obtain ⟨_, hn, hl⟩ := ha.lift hr.toValid b k
  filter_upwards [h.slot_ok, h.fieldQ.sliced C.sliced,
    hl.near.snd.ev (eventually_ne_nhds hn)] with i ho hs hn
  exact ⟨ho.self_of_nhds, hs.self_of_nhds, hn⟩

lemma Clear.smooth {v : Hy (V 4 → Q)} (h : Clear b k r o p C) (ha : Aimed p) (hr : Slow r a)
    (hs : Ev (ContDiffAt ℝ ∞ o.s p.1))
    (hq : Ev (ContDiffAt ℝ ∞ (o.eval r o.q) p))
    (hv : Ev (ContDiffAt ℝ ∞ (o.eval r v) p)) :
    Ev (ContDiffAt ℝ ∞ (o.feeds r v) p) := by
  filter_upwards [h.agreement, h.safe ha hr, hs, hq, hv] with i hm safe hs hq hv
  have hd : ContDiffAt ℝ ∞ (deriv o.s) p.1 :=
    (hs.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := 1))
  have hc : ContDiffAt ℝ ∞ (o.sample r) p :=
    ((hs.prodMk hd).comp p contDiffAt_fst).prodMk
      ((lift_cd _).contDiffAt.prodMk hq)
  have hl : ContDiffAt ℝ ∞ (fun p : ℝ × Phase => Real.exp (p.1 * -r.κ)) p :=
    (contDiffAt_fst.mul contDiffAt_const).exp
  have hslope : ContDiffAt ℝ ∞ (Lens.slope r) p :=
    contDiffAt_snd.snd.dotProduct (contDiffAt_const.mul contDiffAt_snd.fst)
  exact (((hl.mul (safe.energy_cd.comp p hc)).sub hslope).prodMk
    (hl.mul ((safe.source_cd.comp p hc).clm_apply hv))).congr_of_eventuallyEq
      (hm.mono fun _ e => Prod.ext e.ham (e.flux _))

end Clear

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris
