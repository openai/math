module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.DSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Spec
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Internal interfaces of D

* `Polished`: version of Supply in global analytic coordinates,
  obtained by approximation.
* `ModelSupply`: what we need from U.
* `Play`: what we obtain for spatial scripts in **test coordinates**,
  from polished supply, model supply, compilation and forcing. From
  here the spatial endgame will use equivariant approximation to get
  arbitrary prescriptions, and saddle connections for access in
  both directions.
* `Sessions`: desired result of the compilation and trace comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D

open Symp Metric Set Filter
open scoped Topology ContDiff

/-- Equivariant positive-factor analytic chart. -/
structure MirrorChart (C : PC 3 ≃ PC 3) : Prop where
  chart : ∃ a > 0, IsChart (std 3) (std 3) C a
  refl : Function.Commute pcRefl C

/-- Implementation in global analytic coordinates. -/
structure Return where
  token : Token
  coords : PC 3 ≃ PC 3
  θ : ℝ
  ε : ℝ
  a : ℂ

def Return.P (w : Return) : PC 3 → PC 3 :=
  w.coords.symm ∘ w.token.step ∘ w.coords

def Return.impl (w : Return) : Impl :=
  ⟨w.token, w.coords, w.P, w.θ, w.ε, w.a⟩

structure Return.Valid (w : Return) (q : Job) (R : Rate) (K θ₀ : ℝ) : Prop where
  valid : w.token.Valid
  chart : MirrorChart w.coords
  bounds : w.impl.Bounds q R K θ₀
  src : MapsTo w.coords (q.tube R K) w.token.src
  δ_eq : w.token.δ = q.model.δ
  /-- Any disk passing a slightly stricter test in our analytic
  coordinates already passes for the token (possibly issued using
  non-analytic coordinates). -/
  transfer (b : Bool) (e : Rn 2 → PC 2) :
    Aimed q.model.δ (q.model.δ / 4) e →
    ∃ e', w.token.Test e' ∧ EqOn (w.token.target b ∘ e')
      (planar w.coords ∘ q.model.target b ∘ e) (ball 0 q.model.δ)

/-- Like Supply, but in global analytic coordinates. -/
def Polished (av : Token → Prop) : Prop :=
  ∀ low : ℕ, ∃ R : Rate, R.Ok ∧ R.low = low ∧
    ∀ q : Job, q.Ok →
    ∃ᶠ K in atTop, ∀ θ₀ ∈ R.angles K,
      ∃ w : Return, av w.token ∧ w.Valid q R K θ₀

/-- Model furnished by U. -/
def ModelSupply : Prop :=
  ∀ (G : GateTest 2) (k : ℕ) (ε δ : ℝ), 0 < ε → BoxRadius G δ →
    ∃ M : Model, M.Valid ∧ M.δ = δ ∧
      ∃ C, G.Return k ε (std 2) M.T C ∧ ∀ b, M.target b = C ∘ G.box b

def annulusX : Bool → ℝ
  | false => 201
  | true => 101

def annulusCenter (b : Bool) : PC 2 :=
  Force.pos 0 (annulusX b)

structure AnnulusDisk (b : Bool) (d : Rn 2 → PC 2) : Prop where
  regular : ∀ x ∈ closedBall (0 : Rn 2) (1 / 4), ContDiffAt ℝ 2 d x
  approx : ∀ x ∈ closedBall (0 : Rn 2) (1 / 4),
    CBound 1 (fun y => d y - (annulusCenter b + (y, 0))) x (1 / 1024)

/-- Planar access to token targets from disks on the two annuli. -/
def Roads (t : Token) (C : PC 3 → PC 3) : Prop :=
  ∀ b d, AnnulusDisk b d →
    ∃ e, t.Test e ∧ ∃ (k : Rn 2 → Rn 2) (n : ℕ),
      ∀ x ∈ ball 0 t.δ,
        k x ∈ ball 0 (1 / 4) ∧ ContDiffAt ℝ 2 k x ∧
        Function.Injective (fderiv ℝ k x) ∧
        ContDiffAt ℝ 2 (t.target b ∘ e) x ∧
        (t.slice .space).Carries b n (C (pcUp (d (k x)))) (pcUp (t.target b (e x)))

def Force.Script.testMap (l : Force.Script) : PC 3 → PC 3 :=
  pcSplit.symm ∘ l.act ∘ pcSplit

/-- Equivariant chart on the test region. -/
structure MirrorLocal (C : PC 3 ≃ PC 3) : Prop where
  analytic : ∀ x ∈ ball 0 512, ContDiffAt ℝ ω C x
  preserves : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ ball 0 512,
    Preserves (a • std 3) (std 3) (fderiv ℝ C x)
  refl : ∀ x ∈ ball 0 512, pcRefl (C x) = C (pcRefl x)

/-- Any valid spatial script can be approximated on its test domain
by a common iterate in good test coordinates, with roads installed
out of and into the two annuli. -/
def Play (av : Token → Prop) : Prop :=
  ∀ (k : ℕ) (l : Force.Script), l.Valid →
    ∀ ε : ℝ, 0 < ε →
      ∃ t, av t ∧ t.Valid ∧
        ∃ C, MirrorLocal C ∧ MapsTo C (ball 0 512) t.cut ∧ Roads t C ∧
          ∃ n : ℕ, 0 < n ∧
            MapsTo C (pcSplit ⁻¹' Force.testDomain l) ((t.slice .space).dom n) ∧
            Small k (pcSplit ⁻¹' Force.testDomain l) ε
              ((C.symm ∘ t.step^[n] ∘ C) - l.testMap)

/-! ## Equivariant charts -/

open Function

namespace MirrorChart

variable {C : PC 3 ≃ PC 3}

theorem symm (h : MirrorChart C) : MirrorChart C.symm where
  chart := by
    obtain ⟨_, ha, hc⟩ := h.chart
    exact ⟨_, inv_pos.mpr ha, hc.symm (isSymp_std 3)⟩
  refl x := by
    apply C.injective
    rw [← h.refl, C.apply_symm_apply, C.apply_symm_apply]

theorem up (h : MirrorChart C) (x : PC 2) : pcUp (planar C x) = C (pcUp x) :=
  up_planar (h.refl _).symm

def plane (h : MirrorChart C) : PC 2 ≃ PC 2 where
  toFun := planar C
  invFun := planar C.symm
  left_inv x := pcUp_injective (by rw [h.symm.up, h.up, C.symm_apply_apply])
  right_inv x := pcUp_injective (by rw [h.up, h.symm.up, C.apply_symm_apply])

theorem plane_apply (h : MirrorChart C) (x : PC 2) : h.plane x = planar C x := rfl

theorem plane_chart (h : MirrorChart C) :
    ∃ a > 0, IsChart (std 2) (std 2) h.plane a := by
  obtain ⟨a, ha, hc⟩ := h.chart
  refine ⟨_, ha, hc.ne, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · exact fun x => contDiffAt_planar hc.analytic.contDiffAt
  · exact fun x => preserves_planar (hc.differentiable _)
      (Eventually.of_forall fun z => (h.refl z).symm) (hc.preserves _)

end MirrorChart

/-! ## Polished return -/

theorem Job.mem_tube {q : Job} {R : Rate} {K : ℝ} {x : PC 3} :
    x ∈ q.tube R K ↔ (pcSplit x).1 ∈ q.disk ∧ ‖(pcSplit x).2‖ ≤ Real.exp (-R.C * K) := by
  rw [← mem_closedBall_zero_iff]
  rfl

theorem Job.up_tube {q : Job} {x : PC 2} (hx : x ∈ q.disk)
    {R : Rate} {K : ℝ} : pcUp x ∈ q.tube R K := by
  rw [mem_tube, pcSplit_up]
  exact ⟨hx, (norm_zero.trans_le (Real.exp_pos _).le)⟩

namespace Return

/-- The planar return (in model coordinates). -/
def Q (w : Return) := planar w.P

theorem coords_P (w : Return) (x : PC 3) :
    w.coords (w.P x) = w.token.step (w.coords x) :=
  w.coords.apply_symm_apply _

namespace Valid

variable {w : Return} {q : Job} {R : Rate} {K θ₀ : ℝ}

private theorem near (h : w.Valid q R K θ₀) {x : PC 3} (hx : x ∈ q.tube R K) :
    ∀ᶠ y in 𝓝 x, w.P (pcRefl y) = pcRefl (w.P y) ∧
      CanAt (std 3) (std 3) w.P y := by
  obtain ⟨_, _, hc⟩ := h.chart.chart
  filter_upwards [hc.analytic.continuous.continuousAt
    (h.valid.src_open.mem_nhds (h.src hx))] with y hy
  constructor
  · simp only [P, comp_apply]
    rw [← h.chart.refl, h.valid.refl _ hy, ← h.chart.symm.refl]
  · have ht : CanAt (std 3) (std 3) w.token.step (w.coords y) :=
      ⟨h.valid.analytic _ hy, h.valid.preserves _ hy⟩
    exact ht.conjugate hc (isSymp_std 3)

theorem canAt (h : w.Valid q R K θ₀) {x : PC 3} (hx : x ∈ q.tube R K) :
    CanAt (std 3) (std 3) w.P x :=
  (h.near hx).self_of_nhds.2

theorem up_Q (h : w.Valid q R K θ₀) {x : PC 2} (hx : x ∈ q.disk) :
    pcUp (w.Q x) = w.P (pcUp x) :=
  up_planar (h.near (Job.up_tube hx)).self_of_nhds.1

theorem near_Q (h : w.Valid q R K θ₀) {x : PC 2} (hx : x ∈ q.disk) :
    ∀ᶠ y in 𝓝 x, CanAt (std 2) (std 2) w.Q y := by
  apply (pcUp.continuous.continuousAt.eventually
    (h.near (Job.up_tube hx)).eventually_nhds).mono
  intro y hy
  have ht := hy.self_of_nhds.2
  refine ⟨contDiffAt_planar ht.analytic, ?_⟩
  have hp : Preserves ((1 : ℝ) • std 3) (std 3) (fderiv ℝ w.P (pcUp y)) :=
    by rw [one_smul]; exact ht.preserves
  simpa only [one_smul] using! preserves_planar ht.differentiableAt (hy.mono fun _ h => h.1) hp

theorem approximation (h : w.Valid q R K θ₀) :
    Small q.high q.disk (R.err K) (w.Q - ⇑q.model.T) :=
  h.bounds.plane

variable {x : PC 2} {n : ℕ}

theorem src_plane (h : w.Valid q R K θ₀) (hx : x ∈ q.disk) :
    h.chart.plane x ∈ (w.token.slice .plane).src := by
  change pcUp (planar w.coords x) ∈ w.token.src
  rw [h.chart.up]
  exact h.src (Job.up_tube hx)

theorem goes (h : w.Valid q R K θ₀) (hx : x ∈ q.disk)
    (a : ∀ j < n, w.Q^[j] x ∈ q.disk) :
    (w.token.slice .space).Goes n (w.coords (pcUp x)) (w.coords (pcUp (w.Q^[n] x))) := by
  induction n with
  | zero => exact .zero (h.valid.src_sub (h.src (Job.up_tube hx)))
  | succ i ih =>
    have ht := a i (Nat.lt_succ_self i)
    rw [iterate_succ_apply', h.up_Q ht, w.coords_P]
    exact (ih (fun j hj => a j (Nat.lt_succ_of_lt hj))).trans
      ((h.valid.slice .space).goes_step (h.src (Job.up_tube ht)))

theorem plane_goes (h : w.Valid q R K θ₀) (hx : x ∈ q.disk)
    (a : ∀ j < n, w.Q^[j] x ∈ q.disk) :
    (w.token.slice .plane).Goes n (h.chart.plane x) (h.chart.plane (w.Q^[n] x)) := by
  have g := h.goes hx a
  rw [← h.chart.up, ← h.chart.up] at g
  have hd : h.chart.plane x ∈ (w.token.slice .plane).dom n := h.valid.up_dom.mp g.1
  exact ⟨hd, Size.plane.up_injective ((h.valid.up_iterate hd).trans g.2)⟩

end Valid

end Return

/-! ## Soft models -/

theorem Model.Valid.eventually_job {M : Model} (h : M.Valid) (high : ℕ) :
    ∀ᶠ radius in atTop, Job.Ok ⟨M, radius, high⟩ := by
  have ev : ∀ᶠ r in atTop, ∀ s, MapsTo (M.target s) M.box (closedBall 0 r) := by
    apply eventually_all.mpr
    intro s
    have hc : ContinuousOn (M.target s) M.box := fun x hx =>
      ((h.smooth s).filter_mono (nhds_le_nhdsSet hx)).self_of_nhds.continuousAt.continuousWithinAt
    obtain ⟨r, hr⟩ :=
      ((isCompact_closedBall _ _).image_of_continuousOn hc).isBounded.subset_closedBall 0
    exact (eventually_ge_atTop r).mono fun _ h' _ hx =>
      closedBall_subset_closedBall h' (hr ⟨_, hx, rfl⟩)
  exact ((eventually_gt_atTop 0).and ev).mono fun _ hr => ⟨h, hr.1, hr.2⟩

theorem modelSupply (hU : U.Spec) : ModelSupply := by
  intro G k ε δ hε hδ
  have hsub : closedBall 0 δ ⊆ G.D ∩ G.A := by
    intro x hx
    have hh := (mem_closedBall_zero_iff.mp hx).trans (le_mul_of_one_le_left hδ.pos.le one_le_two)
    exact hδ.sub (show (x, x) ∈ _ from mem_closedBall_zero_iff.mpr (max_le hh hh))
  obtain ⟨m, b, C, γ, hparams, hret, hγ, hf, hb⟩ := hU G k ε δ hε hδ.pos hδ.le
    (fun _ hx => (hsub hx).1) (fun _ hx => (hsub hx).2)
  refine ⟨⟨m, b, fun s => C ∘ G.box s, δ⟩, ?_, rfl, C, hret, fun _ => rfl⟩
  obtain ⟨_, _, hc⟩ := hret.1
  have hp (s) : PatchEmb (std 2) (G.D ×ˢ G.A) (G.box s) :=
    match s with
    | false => G.exit_patch
    | true => G.entry_patch
  refine ⟨hparams, hδ.pos, hδ.le, ?_, ?_, ?_, γ, hγ, hf, hb⟩
  · intro s
    exact ((hp s).smooth.filter_mono (nhdsSet_mono hδ.sub)).mono
      fun _ hx => hc.contDiff.contDiffAt.comp _ hx
  · intro s x hx y hy he
    exact (hp s).injOn (hδ.sub hx) (hδ.sub hy) (C.injective he)
  · intro s x hx
    have hd := ((hp s).smooth.filter_mono (nhds_le_nhdsSet (hδ.sub hx))).self_of_nhds
    have hpres := ((hp s).preserves.filter_mono (nhds_le_nhdsSet (hδ.sub hx))).self_of_nhds
    change Injective (fderiv ℝ (C ∘ G.box s) x)
    rw [fderiv_comp x (hc.differentiable _) (hd.differentiableAt (by simp))]
    exact ((hc.preserves _).injective ((isSymp_std _).smul hc.ne)).comp
      (hpres.injective (isSymp_std _))

/-!
## The sessions interface

In block D we need to implement a whole spatial script (`Play`).
We have a program (`Force`) asking for certain planar instructions.
These instructions will be implemented *at depth*, via renewal of a
root gate, both in a model and in the system we want.

`Sessions` says that we get a model meeting the detection requirements;
then after fixing the target angle we get a "trial": a polished
implementation supporting our instructions in a depth chart, with
all the estimates needed. Everything in a session is about **planar**
behavior, except for validity and bounds on spatial parameters from the polished
implementation.

This separates the part using renewal (`Depth`) from that proving
the **spatial** accuracy of one period, and playing the program.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

open Force

/-- Trace at step `j`, starting with `f`. -/
def orbit (Q : Plane → Plane) (j : ℕ) (f : Plane → Plane) : Plane → Plane :=
  Q^[j] ∘ f

/-- Good chart into the disk, at a point. -/
structure Lands (X : Set Plane) (d : ℝ) (f : Plane → Plane) (x : Plane) : Prop where
  mem : f x ∈ X
  canAt : CanAt ((d ^ 2) • std 2) (std 2) f x

/-- Roads installed for any allowed initial test frame, in depth chart `A`. -/
def OnRoads (w : Return) (A : Plane → Plane) (σ : ℝ) : Prop :=
  ∀ mark, |mark| ≤ 2 * σ →
    ∀ C : PC 3 → PC 3,
      (∀ x, C (pcUp x) = w.coords (pcUp (A ((rootFrame σ mark).put x)))) → Roads w.token C

/-- A polished implementation, with depth chart into soft coordinates. -/
structure Trial where
  q : Job
  R : Rate
  K : ℝ
  w : Return
  A : Plane ≃ Plane
  d : ℝ

def Trial.walk (t : Trial) (j : ℕ) : Plane → Plane :=
  orbit t.w.Q j t.A

structure Trial.Good (t : Trial) (r : ℕ) (p : Program) (buf cap : ℝ)
    (s : Setting) (m : Force.Model) (θ₀ : ℝ) : Prop where
  valid : t.w.Valid t.q t.R t.K θ₀
  low : r + 10 ≤ t.R.low
  err : t.R.err t.K ≤ s.N ^ (-2000 : ℤ)
  band : (2 ^ s.b : ℝ)⁻¹ ≤ t.w.ε
  d_pos : 0 < t.d
  scale : t.d * p.sigma s ≤ 1
  /-- Test normal scale fits easily within the tube of good spatial estimates. -/
  fits :
    t.d * p.sigma s ≤ Real.exp (-t.R.C * t.K) * (t.w.ε * s.N ^ (-2000 : ℤ))
  chart : ∀ x ∈ ball 0 4096, Lands t.q.disk t.d t.A x
  roads : OnRoads t.w t.A (p.sigma s)
  /-- Traces stay in the disk. -/
  stays : ∀ g ∈ p.gates, ∀ x ∈ thickening buf g.dom,
    Lands t.q.disk t.d t.A x ∧ ∀ j < m.T, t.walk j x ∈ t.q.disk
  /-- Uniform trace bounds and model-read accuracy. -/
  bounds : ∀ g ∈ p.gates, ∀ x ∈ thickening buf g.dom, ∀ j < m.T,
    CBound (r + 6) (m.read j) x cap ∧ CBound (r + 6) (t.walk j) x cap ∧
      CBound (r + 6) (obsX ∘ t.walk j - m.read j) x (s.N ^ (-2000 : ℤ))
  /-- Extra-accurate instruction on completion of a period. -/
  through : ∀ g ∈ p.gates, ∀ x ∈ thickening buf g.dom,
    CBound (r + 6) (t.A.symm ∘ t.walk m.T - g.go) x
      (p.sigma s ^ 2 * (t.w.ε * s.N ^ (-2000 : ℤ)))

/-- For the given order and program, we get fixed positive buffer and trace
bound. We can realize arbitrarily large precision parameter, first giving a
model and then (after target-angle feedback) providing a trial. -/
def Sessions (av : Token → Prop) : Prop :=
  ∀ (r : ℕ) (p : Program), p.Valid →
  ∃ buf > 0, ∃ cap > 0,
    ∀ w₀ : ℕ, ∃ s : Setting, s.Valid ∧ w₀ ≤ s.w ∧
      ∃ m : Force.Model, m.Works r p s ∧
        ∀ θ₀, TargetOK s θ₀ → ∃ t : Trial, av t.w.token ∧ t.Good r p buf cap s m θ₀

end OAI.MathematicalPhysics.NewtonianGravity.Two.D
