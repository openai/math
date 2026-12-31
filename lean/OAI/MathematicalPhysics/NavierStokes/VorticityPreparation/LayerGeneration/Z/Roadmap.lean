module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RegAPI
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.AreaStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.PrescribingOutputHorizontalCurl

/-!
# Recovery through the preparation layer

Core analysis for `ZenithTheory`. Two interlocking jobs:
* Amid the overwrites along the ascent, finally present a graph
  state very much like the Euler one.
* Preserve horizontal spectrum with high accuracy — through
  physical motions on potentially very costly scales — and,
  at the checkpoint, **recoup**: the spectral bounds themselves
  recover from the high cost stage.

Starting point for both is a physical recording (`Tape`) with
a successful release verdict from the purifier.
The later continuation relies on the checkpoint paying for
reset; thus it's important that all the early analysis works
on the early part of the tape alone.

See `Assembly` for the whole plot including threading through
the various preparation lemmas.
-/

open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Z

open Set Filter VortexLayer Phys
open scoped ContDiff Topology FastVector

/-! ## Per-leg analysis -/

/-- Physical far field of a Pool, not including reference or velocity defect. -/
def far (d : Rigging) (s : Scan) (f : Pool) (u t : ℝ) :=
  (s.pt u).w t + (biotSavart d.L (f.w u t) - biotSavart (nearScale d / d.R t) (f.w u t))

/-- Graph data for an actual flow (on a chord, in the chosen leg's frame). -/
def input (d : Rigging) (j : Part) (l : Leg) (vis : Bool) (u : ℝ) (s : Scan) (f : Pool) :
    Graph.Input where
  root _ i := if vis then Real.sqrt (1 + (s.pt (d.p.pair u i)).ζ) else 0
  far t i x := (l.effective d j).beta t x (far d s f (d.p.pair u i) t)

/-- Admissibility on a patch. -/
structure Admission (C : ℕ) (S : Graph.Setup) (vis : Bool)
    (w : Graph.Input) (g : Graph.History) : Prop where
  ok : S.OK C
  euler : ∀ t ∈ S.I, EulerScales S.toFrame vis t S.M
  good : S.Good 2 vis w
  actual : S.Actual w g

class AdmissionTheory : Prop where
  admitLeg (k C : ℕ) : AllReady fun d =>
    ∀ {j l c u s f g}, Play d k j l c u s f g →
      ∀ x ∈ j.hearth d 0.15, ∀ cap ∈ capRange d.p,
        Admission C (l.setup d j x cap) c.vis (input d j l c.vis u s f) (hist d.p g u)

/-- Derivative budget a multiple of the target order plus reserve. -/
abbrev level (m k : ℕ) := m * (k+100)

/-- Single-leg propagation of spectrum.

Ribbon at input under one weight; output local, at the patch center,
under another. Also delivers genuine derivative bounds on the
anisotropic states as needed in comparison. Both sides and secant.
-/
def March (d : Rigging) (k q : ℕ) : Prop :=
  ∀ {j l c u s f g}, Play d k j l c u s f g →
  ∀ x ∈ j.hearth d 0.15, ∀ w v, Regular d.p w →
  w.cap ∈ capRange d.p → Discount w v 1 → v.cap ≤ w.cap / 1000 →
  (∀ i : Eye, RibbonOn w (2*q) (l.vertical d c.vis l.a) (i.state d.p g u l.a)
    (box x (j.width d) 12) (l.M / d.p.tierBudget 173000)) →
  ∀ i : Eye, ∀ t ∈ l.I,
    Ribbon v q (l.vertical d c.vis t) (i.state d.p g u t) x (l.M ^ 5) ∧
      DJetAt q (l.vertical d c.vis t) (i.state d.p g u t) x (l.M ^ 5)

/-- Propagation via graph theorem (see `GatherSpectrum`). -/
class MarchTheory : Prop where
  march (k q : ℕ) (hq : 2 ≤ q) (hq' : 2*q ≤ crudeOrder k) :
    AllReady fun d => March d k q

/-! ## Through checkpoint -/

/-- Derivative budget between area-writing and checkpoint. -/
def EarlyJets (d : Rigging) (k : ℕ) (j : Part) (u : ℝ) (g : Plot) : Prop :=
  ∀ i : Eye, ∀ t ∈ Icc d.g d.b,
    DJetOn (level 15 k) (depth d t) (i.state d.p g u t) (j.hearth d 0.40) (d.p.E ^ 500)

/-- At checkpoint before recoupment: good spectral cost, still expensive size. -/
structure Checkpoint (d : Rigging) (k : ℕ) (Λ : Carriers) (v : Tape) (u : ℝ) : Prop where
  jets (j) : EarlyJets d k j u (j.plot v)
  spectrum (quiet : Bool) (fees : Fees d.p Λ quiet) :
    ∀ i : Eye, ∀ x ∈ Part.T.hearth d 0.40, (quiet = true → Reg.near d x 3700) →
      Ribbon fees.after (level 15 k) (depth d d.b)
        (i.state d.p v.slowT u d.b) x (d.p.E ^ 500)

/-- From release (`Purify.Verdict`), propagation on the two legs
before checkpoint. Also yields estimates used for the signed area.
See `GatherSpectrum`. -/
class GatherTheory : Prop where
  gather (k : ℕ) : AllReady fun d =>
    ∀ {Λ D s} {v : Tape} {u₀ f g} {u : ℝ},
      Palette d.p Λ → Scan.OK s d.p d.plan Λ k D →
      v.Early d s k u₀ → |u| ≤ 0.80 →
      Purify.Verdict d.p d.port Λ.base f g (v.dock d) →
      Area.Span d u v ∧ Checkpoint d k Λ v u

/-- On the early slow interval a message received at first in
vertical-integral precision resolves into a very good pointwise
message; moreover vertical derivatives are controlled. See `Cooling`. -/
class CoolTheory : Prop where
  cool (k : ℕ) : AllReady fun d =>
    ∀ {j u s f g}, Play d k j (cooling d) (head d.p k) u s f g →
    EarlyJets d k j u g →
    ∀ (i : Eye) (L : R3 → R3),
      DJetOn (level 15 k) (d.p.V ^ (-0.5:ℝ)) L univ (d.p.tierBudget 171000) →
      Reported d.p (select ∘ i.state d.p g u d.g) L (j.hearth d 0.61) →
      ∀ x ∈ j.hearth d 0.67, Column (level 6 k) (depth d d.b)
        (i.state d.p g u d.b - embed ∘ L) x (d.p.D ^ (0.20:ℝ))

/-- Planar letter, in graph-state space. -/
def msg (Λ : Carriers) (f : Target) := embed ∘ letter (profile Λ f)

/-- Entering close to planar. -/
def Cold (d : Rigging) (Λ : Carriers) (s : Scan) (u : ℝ) (g : Plot) (t : ℝ) : Prop :=
  ∀ i : Eye, ∀ x ∈ Part.T.hearth d 0.69,
    ‖i.state d.p g u t x - msg Λ (i.mail d.p s u) x‖ ≤ d.p.D ^ (0.15:ℝ)

/-- Spectral entrance into late propagation. `z` is vertical jet scale. -/
structure Starts (d : Rigging) (k : ℕ) (Λ : Carriers) (s : Scan) (u : ℝ)
    (g : Plot) (t z : ℝ) : Prop where
  cold : Cold d Λ s u g t
  paid : ∀ (quiet : Bool) (fees : Fees d.p Λ quiet),
    ∀ i : Eye, ∀ x ∈ Part.T.hearth d 0.69, (quiet = true → Reg.near d x 3600) →
      Ribbon fees.late (level 6 k) z (i.state d.p g u t) x (d.p.tierBudget 173000)

/-- Cooling to recover spectrum, pay for gauge reset.
See `Checkpoint`. -/
class CheckpointTheory : Prop where
  recover (k : ℕ) : AllReady fun d =>
    ∀ {Λ D s} {v : Tape} {u₀} {g : Area.Scheme} {r K},
      Palette d.p Λ → Scan.OK s d.p d.plan Λ k D → g.Good d k Λ r K →
      v.Early d s k u₀ →
      (∀ u : ℝ, |u| ≤ 0.80 → Checkpoint d k Λ v u ∧ Area.Trace d Λ g s u v) →
      Reg.Paid d v.slowU ∧ ∀ u : ℝ, |u| ≤ 0.80 →
        Starts d k Λ s u v.slowT d.b (depth d d.b)

/-- Euler plate launches. -/
structure Delivered (d : Rigging) (Λ : Carriers) (s : Scan) (q : Plane) : Prop where
  base : Launches d.plan (profile Λ s.base.f) q.m
  tangent : Launches d.plan (profile Λ s.tan.f) q.δ

/-- Deep comparison plate launch and spectrum. See `Checkpoint`. -/
class EulerPlateTheory : Prop where
  prepare (k : ℕ) : AllReady fun d =>
    ∀ {Λ} {s : Scan}, Palette d.p Λ →
    (∀ u : ℝ, |u| ≤ 1 → EulerData d.p d.plan Λ k (s.pt u)) →
    ∃ q : Plane, q.Good d k ∧ Delivered d Λ s q ∧
      ∀ e : Rival, e.Good q d s k →
        Starts d k Λ s 0 e.plot d.s (allowance d.p)

/-! ## Comparison with deep Euler -/

/-- Jet conclusions on the full late leg (also for the secant). -/
structure Sharp (d : Rigging) (k : ℕ) (u : ℝ) (g : Plot) (I : Set ℝ)
    (z : ℝ → ℝ) : Prop where
  reg : ∀ t ∈ I, Reg.Bounds d k g u t
  pair : ∀ t ∈ I, ∀ i : Eye, DJetOn (level 3 k) (z t)
    (i.state d.p g u t) (Part.T.hearth d 0.73) (d.p.tierBudget 178000)

/-- The two physical recordings with spectral and jet estimates. -/
structure Meet (d : Rigging) (k : ℕ) (v : Tape) (e : Rival) (s s' : Scan) (ε : ℝ) where
  Λ : Carriers
  design : Design
  q : Plane
  ok : d.OK
  pal : Palette d.p Λ
  scan : s.OK d.p d.plan Λ k design
  echo : Echo d.p d.plan Λ k s s' ε
  late : v.Late d s k
  rival : e.Good q d s' k
  cold : Cold d Λ s 0 v.slowT d.b
  cold' : Cold d Λ s' 0 e.plot d.s
  sharp : Sharp d k 0 v.slowT (lateLeg d).I (depth d)
  sharp' : Sharp d k 0 e.plot d.plan.deep (fun _ => allowance d.p)

class ComparisonTheory : Prop where
  compare (k : ℕ) : AllReady fun d =>
    ∀ {v e s s' ε}, Meet d k v e s s' ε →
      Reg.Close d v.slowT e.plot d.f (ε ^ 8) ∧
        DeepMoments d.plan ε v.viscous.base e.deep.ω ∧
        DeepMoments d.plan ε v.viscous.δ e.deep.tangent

/-! ## Shared helpers on messages -/

lemma undamped (q : Frame) (t : ℝ) (x : R3) (i) :
    q.damping t i * embed x i = 0 := by
  rcases weighted_slot i with h|h
  · simp [Frame.damping, h.1]
  · rw [h.2, mul_zero]

section

/-- Across the scan, targets are admissible. Then so is the chord tangent. -/
def Addresses (d : Rigging) (k : ℕ) (Λ : Carriers) (s : Scan) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 → TargetOK d.p d.plan Λ k (s.pt u).f

variable {d : Rigging} {k : ℕ} {Λ : Carriers} {s : Scan}

lemma viscAddresses {D} (h : s.OK d.p d.plan Λ k D) :
    Addresses d k Λ s :=
  fun _ hu => (h _ hu).target

lemma eulerAddresses (h : ∀ u : ℝ, |u| ≤ 1 → EulerData d.p d.plan Λ k (s.pt u)) :
    Addresses d k Λ s :=
  fun _ hu => (h _ hu).target

lemma pt_zero (s : Scan) : s.pt 0 = s.base := by
  simp [Scan.pt]

namespace Addresses

variable (h : Addresses d k Λ s)
include h

lemma base : TargetOK d.p d.plan Λ k s.base.f := by
  rw [← pt_zero]
  exact h _ (by simp)

lemma tan : TargetOK d.p d.plan Λ k s.tan.f :=
  TargetOK.tangent h

lemma mail {u} (hu : |u| ≤ 0.80) (i : Eye) :
    TargetOK d.p d.plan Λ k (i.mail d.p s u) := by
  cases i with
  | side b => exact h _ (d.p.abs_pair_le hu _ (by norm_num))
  | sec => exact h.tan

lemma line (u : ℝ) :
    msg Λ (s.pt u).f = msg Λ s.base.f + u • msg Λ s.tan.f := by
  unfold msg
  rw [Scan.pt, profile_add, profile_smul, letter_line]
  · ext; simp
  · exact (smooth_profile h.base.smooth).differentiable (by simp)
  · exact (smooth_profile h.tan.smooth).differentiable (by simp)

lemma step_msg (u : ℝ) :
    step d.p (fun b => msg Λ (s.pt (d.p.pair u b)).f) =
      msg Λ s.tan.f := by
  simp only [h.line, step_affine]

end Addresses
end

lemma soft_allowance (p : TierBudgets) : Soft p (allowance p) p.mixed := by
  refine ⟨?_, ?_, ?_⟩ <;> payfund []

section

variable {d : Rigging} {k : ℕ} {q : Plane} {e : Rival} {s : Scan} {t : ℝ}

lemma deep_eq (he : e.Good q d s k) (ht : t ∈ d.plan.deep) :
    e.deep.ω t = e.w 0 t ∧ e.deep.tangent t = dParam e.w 0 t :=
  ⟨he.flows.curl_m 0 (by simp [Course.hits, euler]) t ht, (he.spool t ht).curl_pot⟩

end

end VorticityPreparation.LayerGeneration.Z

end

end OAI.MathematicalPhysics.NavierStokes
