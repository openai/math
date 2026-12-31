module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.tralBoundsOnCylinder

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.BoundsAndIdentities
import OAI.Analysis.Calculus.JointSpatial.Calculus


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer.Solver

open Set Spec
open scoped ContDiff FastVector

abbrev State := Bool × R3 → GS

/-- Spatial order left after the loss to source terms. -/
def rhsOrder (Q : ℕ) (vis : Bool) := if vis then Q - 2 else Q

abbrev Path := ℝ → State
abbrev Load := State × Path
abbrev Endo := GS →L[ℝ] GS

def vert₂ (f : R3 → GS) (x : R3) := fderiv ℝ (fderiv ℝ f) x ez ez

/-- The fundamentals for the damping ODE. -/
structure Fund where
  pos : ℝ → Endo
  neg : ℝ → Endo

def Fund.map (f : Fund) (t s : ℝ) : Endo := (f.pos t).comp (f.neg s)

/-- Problem for the spectral solver:
`∂ₜ u = a d² ∂₂² u - D u + source(u)`.
`d` is a vertical scale; `w` describes spectral weights;
`factor` magnifies the secant; `A` sets an amplitude.
`vis` distinguishes viscous and inviscid. -/
structure Problem (Q : ℕ) (vis : Bool) where
  d : ℝ → ℝ
  a : ℝ → ℝ → ℝ
  D : ℝ → Endo
  damp : Fund
  t₀ : ℝ
  t₁ : ℝ
  init : State
  source : ℝ → State → State
  w : Weight
  factor : ℝ
  K : ℝ
  M : ℝ
  A : ℝ

namespace Problem

variable {Q : ℕ} {vis : Bool} (p : Problem Q vis)

def I := Icc p.t₀ p.t₁

/-- Leading linear operator. -/
def linear (t : ℝ) (u : State) : State := fun (b, x) =>
  (p.a t (x 2) * p.d t ^ 2) • vert₂ (fun y => u (b, y)) x - p.D t (u (b, x))

def data (u : Path) : Load := (p.init, fun t => p.source t (u t))

abbrev gauge (q : ℕ) (t : ℝ) : Gauge (Bool × R3) := (Vert p.w (p.d t) q).pair p.factor

abbrev weak : Gauge (Bool × R3) := (Vert Weight.trivial 1 0).pair p.factor

/-- Admissibility and strong bound on the state. -/
structure Test (u : Path) (X : ℝ) : Prop where
  smooth (b : Bool) : SpatialContDiffOn ∞ (fun t x => u t (b, x)) (p.I ×ˢ univ)
  low : ∀ t ∈ p.I, ∀ b, Low p.w (fun x => u t (b, x))
  bounds : ∀ t ∈ p.I, (p.gauge Q t).Bounds (u t) X

/-- The leading heat operator has a slowly varying coefficient,
including at scales given by the earlier diffusion lengths. -/
structure Admissible : Prop where
  d_cont : Continuous p.d
  d_range : ∀ t, p.d t ∈ Icc (Real.exp (-p.w.cap)) 1
  d_local : ∀ t s, |s - t| ≤ p.K⁻¹ → p.d t ≤ p.K * p.d s
  a_smooth : SpatialContDiffOn ∞ p.a univ
  elliptic : vis = true → ∀ t z, p.a t z ∈ Icc p.K⁻¹ p.K
  slow : ∀ s t, s ≤ t → ∀ z, jetSeminorm (Q + 1) 2 (p.d s) (p.a t) z ≤ p.M⁻¹
  zero : vis = false → ∀ t, p.a t = 0
  fixed : vis = false → ∀ t s, p.d t = p.d s

/-- Contracting evolution for `∂ₜ u = -D u`. -/
structure Damping : Prop where
  pos_cont : Continuous p.damp.pos
  neg_cont : Continuous p.damp.neg
  same : ∀ t, p.damp.map t t = 1
  deriv : ∀ t ∈ Ico p.t₀ p.t₁,
    HasDerivWithinAt p.damp.pos (-(p.D t).comp (p.damp.pos t)) (Ici t) t
  contract : ∀ s t, s ≤ t → ‖p.damp.map t s‖ ≤ 1

/-- "K" covers harmless losses; "M" is the much larger gain. -/
structure Good : Prop extends p.Admissible, p.Damping where
  order : 3 ≤ Q
  two_K : 2 ≤ p.K
  M_pos : 0 < p.M
  time : p.t₀ ≤ p.t₁
  duration : p.t₁ - p.t₀ ≤ p.K
  amp : 0 < p.A
  size : p.w.size ≤ p.K
  cap : p.w.cap ≤ p.K
  log : p.M ≤ Real.exp p.K
  initial : (p.gauge Q p.t₀).Bounds p.init (p.A / p.M)
  cont {u} : p.Test u p.A → ∀ t ∈ Ico p.t₀ p.t₁, ∀ x,
    ContinuousWithinAt (fun s => p.source s (u s) x) (Ici t) t
  /-- The source maps an admissible pair-of-pairs to a pair-of-pairs
  of small strength in two fewer derivatives (no loss of derivatives
  in the inviscid case). -/
  small : ∀ t ∈ p.I, ∀ m : ℝ, ∀ f : Bool → State,
    (∀ i b, ContDiff ℝ ∞ (fun y => f i (b, y))) →
    (∀ i b, Low p.w (fun y => f i (b, y))) →
    ((p.gauge Q t).pair m).Bounds (Function.uncurry f) p.A →
    ((p.gauge (rhsOrder Q vis) t).pair m).Bounds
      (fun x => p.source t (f x.1) x.2) (p.A / p.M)

/-- The leading equation with source and initial datum, up to an error
measured in the supremum norm (including for the secant). -/
structure Target (u : Path) (F : Load) (ε : ℝ) : Prop where
  initial : p.weak.Bounds (u p.t₀ - F.1) ε
  deriv : ∀ t ∈ Ico p.t₀ p.t₁, ∃ err : State, p.weak.Bounds err ε ∧
    ∀ x, HasDerivWithinAt (u · x)
      (p.linear t (u t) x + F.2 t x + err x) (Ici t) t

def tolerance := Real.exp (-p.w.cap / 2)

/-- Solution goal: admissibility and equation up to an exponentially small (weak) error. -/
structure Approx (u : Path) : Prop extends
    p.Test u p.A, p.Target u (p.data u) (p.A * p.tolerance)

/-! ## Parametrix iteration

Reduction of the approximate nonlinear problem to one step with the
linear parametrix. Iterate in the source norm (two fewer derivatives
in the viscous case). The horizontal truncations are *not* a
small error in this gauge; instead, the iteration accumulates weak
errors, a very small sum.

We write this as a sequence of corrections, stopping after finitely
many steps. This avoids setting up any Banach space, and also avoids
having to check regularity requirements on a limit.
-/

/-- Admissibility and strong bound for the load (initial datum and source). -/
structure Strong (F : Load) (X : ℝ) : Prop where
  initial : (p.gauge Q p.t₀).Bounds F.1 X
  bounds : ∀ t ∈ p.I, (p.gauge (rhsOrder Q vis) t).Bounds (F.2 t) X
  right : ∀ t ∈ Ico p.t₀ p.t₁, ∀ x, ContinuousWithinAt (F.2 · x) (Ici t) t

/-- The one-step estimate. `G` is a strong error, smaller by a
factor of four; the weak error in `Target` is exponentially small. -/
def Step : Prop :=
  ∀ X : ℝ, 0 < X → ∀ F, p.Strong F (X / p.M) →
    ∃ u G, p.Test u (X / 4) ∧ p.Strong G (X / p.M / 4) ∧
      p.Target u (F - G) (X * p.tolerance / 4)

theorem tolerance_pos : 0 < p.tolerance := Real.exp_pos _

theorem test_zero : p.Test 0 0 := by
  refine ⟨fun _ => cxOn_const 0, fun _ _ _ => ?_, fun _ _ => Gauge.zero _⟩
  apply funext
  intro x
  simp [lowpass_kernel]

theorem target_zero : p.Target 0 0 0 where
  initial := by change p.weak.Bounds ((0 : State) - 0) _; rw [sub_zero]; exact p.weak.zero
  deriv t _ := by
    refine ⟨0, Gauge.zero _, ?_⟩
    rintro ⟨b, x⟩
    simpa [linear, vert₂] using (hasDerivWithinAt_const t (Ici t) (0 : GS))

variable {p} {X Y ε δ : ℝ} {F G : Load} {u v : Path}

theorem to_weak {q : ℕ} {t : ℝ} {f : State} (h : (p.gauge q t).Bounds f X) :
    p.weak.Bounds f X :=
  Gauge.pair_iff.mpr ⟨fun b => vert_trivial.mpr (h.face b).norm_le,
    vert_trivial.mpr h.delta.norm_le⟩

theorem Test.add (h : p.Test u X) (h' : p.Test v Y) :
    p.Test (u + v) (X + Y) where
  smooth b := (h.smooth b).add (h'.smooth b)
  low t ht b := (h.low t ht b).add (h'.low t ht b)
  bounds t ht := (h.bounds t ht).add (h'.bounds t ht)

theorem Test.contDiff {t : ℝ} (h : p.Test u X) (ht : t ∈ p.I) (b) :
    ContDiff ℝ ∞ (fun x => u t (b, x)) := (h.smooth b).contDiff ht

theorem Test.mono (h : p.Test u X) (l : X ≤ Y) :
    p.Test u Y :=
  ⟨h.smooth, h.low, fun t ht => (h.bounds t ht).mono l⟩

theorem Strong.add (h : p.Strong F X) (h' : p.Strong G Y) :
    p.Strong (F + G) (X + Y) where
  initial := h.initial.add h'.initial
  bounds t ht := (h.bounds t ht).add (h'.bounds t ht)
  right t ht x := (h.right t ht x).add (h'.right t ht x)

theorem Test.linear_add {t : ℝ} (h : p.Test u X) (h' : p.Test v Y) (ht : t ∈ p.I) (x) :
    p.linear t ((u + v) t) x = p.linear t (u t) x + p.linear t (v t) x := by
  rcases x with ⟨b, x⟩
  have e := DFunLike.congr_fun (fun_iteratedFDeriv_add_apply (i := 2) (x := x)
    ((h.contDiff ht b).of_le (by decide)).contDiffAt
    ((h'.contDiff ht b).of_le (by decide)).contDiffAt) (fun _ => ez)
  simp only [add_apply, iteratedFDeriv_two_apply] at e
  simp only [linear, vert₂, Pi.add_apply, map_add, e, smul_add]
  exact add_sub_add_comm ..

theorem Target.add (h : p.Target u F ε) (h' : p.Target v G δ)
    (hu : p.Test u X) (hv : p.Test v Y) :
    p.Target (u + v) (F + G) (ε + δ) where
  initial := (h.initial.add h'.initial).congr fun _ => (add_sub_add_comm ..).symm
  deriv t ht := by
    obtain ⟨e, he, de⟩ := h.deriv t ht
    obtain ⟨e', he', de'⟩ := h'.deriv t ht
    refine ⟨e + e', he.add he', fun x => ?_⟩
    rw [hu.linear_add hv (Ico_subset_Icc_self ht)]
    simp only [Prod.snd_add, Pi.add_apply]
    rw [add_add_add_comm (p.linear _ _ _), add_add_add_comm (_ + _) (_ + _) (e x)]
    exact HasDerivWithinAt.add (de x) (de' x)

theorem Target.finish (h : p.Target u (F - G) ε)
    (hG : p.Strong G X) (l : ε + X ≤ δ) : p.Target u F δ where
  initial := ((h.initial.sub (to_weak hG.initial)).mono l).congr fun _ =>
    by rw [Prod.fst_sub, Pi.sub_apply, Pi.sub_apply, sub_sub, sub_add_cancel]; rfl
  deriv t ht := by
    obtain ⟨e, he, de⟩ := h.deriv t ht
    refine ⟨e - G.2 t, (he.sub (to_weak (hG.bounds t (Ico_subset_Icc_self ht)))).mono l,
      fun x => ?_⟩
    rw [Pi.sub_apply, add_assoc, ← add_sub_assoc, add_sub_right_comm, ← add_assoc]
    exact de x

variable (hp : p.Good)
include hp

theorem Good.strong (hu : p.Test u p.A) :
    p.Strong (p.data u) (p.A / p.M) where
  initial := hp.initial
  bounds t ht :=
    (hp.small t ht 1 (fun _ => u t) (fun _ => hu.contDiff ht)
      (fun _ => hu.low t ht) ((hu.bounds t ht).pair 1)).face false
  right := hp.cont hu

theorem Good.contract_data (hX : 0 < X)
    (hu : p.Test u p.A) (hv : p.Test v p.A) (hd : p.Test (v - u) X) :
    p.Strong (p.data v - p.data u) (X / p.M) where
  initial := by
    change (p.gauge ..).Bounds (p.init - p.init) _
    rw [sub_self]
    exact (Gauge.zero _).mono (div_nonneg hX.le hp.M_pos.le)
  right t ht x := (hp.cont hv t ht x).sub (hp.cont hu t ht x)
  bounds t ht := by
    let m := p.A / X
    have hm₀ : 0 < m := div_pos hp.amp hX
    let uv (i : Bool) := cond i v u
    have huv (i) : p.Test (uv i) p.A := by cases i; exact hu; exact hv
    have h := hp.small t ht m (fun i => uv i t) (fun i => (huv i).contDiff ht)
      (fun i => (huv i).low t ht)
      (Gauge.pair_iff.mpr ⟨fun i => (huv i).bounds t ht,
        ((hd.bounds t ht).csmul m).mono (by rw [abs_of_pos hm₀, div_mul_cancel₀ _ hX.ne'])⟩)
    refine ((h.delta.csmul m⁻¹).congr fun x => inv_smul_smul₀ hm₀.ne' _).mono ?_
    rw [abs_of_pos (inv_pos.mpr hm₀), inv_div, ← mul_div_assoc,
      div_mul_cancel₀ _ hp.amp.ne']

theorem Step.approx (hstep : p.Step) : ∃ u, p.Approx u := by
  -- X is the remaining amplitude budget (times two).
  let Progress (X : ℝ) :=
    0 < X ∧ X ≤ p.A ∧ ∃ u F, p.Test u ((p.A - X) / 2) ∧ p.Strong F (X / p.M) ∧
      p.Target u (p.data u - F) ((p.A - X) / 2 * p.tolerance)
  have hnext {X} : Progress X → Progress (X / 2) := by
    rintro ⟨hX, hXA, u, F, hu, hF, ht⟩
    obtain ⟨v, G, hv, hG, hs⟩ := hstep X hX F hF
    have e : (p.A - X / 2) / 2 = (p.A - X) / 2 + X / 4 := by ring
    unfold Progress; rw [e]
    have huv := hu.add hv
    have hsrc := hp.contract_data (X := X / 4) (by positivity)
      (hu.mono (by linarith)) (huv.mono (by linarith)) (by rwa [add_sub_cancel_left])
    refine ⟨half_pos hX, (half_lt_self hX).le.trans hXA, u + v,
      (p.data (u + v) - p.data u) + G, huv, ?_, ?_⟩
    · rw [show X / 2 / p.M = (X / 4) / p.M + X / p.M / 4 by ring]
      exact hsrc.add hG
    · rw [add_mul, div_mul_eq_mul_div X, ← sub_sub, sub_sub_cancel,
          ← sub_add_sub_cancel (p.data u) F G]
      exact ht.add hs hu hv
  have hiter (n : ℕ) : Progress (p.A / 2 ^ n) := by
    induction n with
    | zero =>
      unfold Progress
      rw [pow_zero, div_one, sub_self, zero_div, zero_mul]
      refine ⟨hp.amp, le_rfl, 0, p.data 0, p.test_zero,
        hp.strong (p.test_zero.mono hp.amp.le), ?_⟩
      rw [sub_self]
      exact p.target_zero
    | succ n ih =>
      rw [pow_succ, ← div_div]
      exact hnext ih
  have htend := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop p.A).div_const p.M)
  rw [zero_div] at htend
  obtain ⟨n, hn⟩ := (htend.eventually_lt_const (half_pos (mul_pos hp.amp p.tolerance_pos))).exists
  obtain ⟨hX, hXA, u, F, hu, hF, ht⟩ := hiter n
  refine ⟨u, hu.mono (by linarith), ht.finish hF ?_⟩
  linarith [mul_pos hX p.tolerance_pos]

end Problem
end VorticityPreparation.VortexLayer.Solver

end

end OAI.MathematicalPhysics.NavierStokes
