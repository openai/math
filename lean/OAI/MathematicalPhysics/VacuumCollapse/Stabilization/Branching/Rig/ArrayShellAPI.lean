module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.ArrayPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Supply
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IntGrad
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Shell estimates for arrays

Contract. Include both the shell weight tests for residuals (Ml4, Xj)
and the metric and optical hypotheses supplied by an array of shaped
fields (Mn1 and weak variant). We use the Boost weights `tw` in all
spaces.

These estimates are applied pointwise on a family. For the strong
metric hypotheses `slit` is used to restrict fields to thin shells;
the complement becomes part of the smooth correction background.
Thus a single threshold is used across the family.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Dome
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Cyl SmoothBranching.Ultra Filter Set
open scoped Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise Topology

sb_fix_matrix

open SmoothBranching.Rig.Spaces Optic

local notation "T₀" => EAlg.Ten ℝ

section
variable [Zoom] [Depth] [Bench]

/-- The metric used in norms. -/
structure Like (d : Hy Kit) (g : Hy Fabric) : Prop where
  good : GoodMetric (met g)
  close {x : Hy (V 4)} (hx : Ev (x ≠ 0)) : RawJet poly r 1 (g - d.g) x

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Spot.like [Early] {d : Hy Kit} (hd : Spot d) :
    Like d d.g where
  good := ⟨fun n => (hd.fair.norm n).mono mac_subp, hd.fair.range⟩
  close hx := by simp only [sub_self]; exact AllJetAt.zero

/-- Norm tests and energy criterion. -/
structure ShellCosts (d : Hy Kit) : Prop where
  y {g : Hy Fabric} (hg : Like d g)
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {A : Hy ℝ} {u : Hy (V 4 → E)}
      (zero : Ev (u 0 = 0))
      (pay : ∀ x : Hy (V 4), Ev (x ≠ 0) → RawJet poly (A * ledger d x) r u x)
      (n : ℕ) :
    u ≲g[poly, Y (met g) (tw r n)] A
  h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {A : Hy ℝ} {u : Hy (V 4 → E)}
      (zero : Ev (u 0 = 0))
      (pay : ∀ x : Hy (V 4), Ev (x ≠ 0) → RawJet poly (A * wool d x) r u x)
      (n : ℕ) :
    u ≲g[poly, H (-1/2) (tw r n)] A
  layer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {σ : Hy ℝ} {u : Hy (V 4 → E)}
      (pay : ∀ x : Hy (V 4), Ev (x ≠ 0) → RawJet poly (σ * r * fee d x) r u x) :
    Solve.Layer u σ
  x {g : Hy Fabric} (hg : Like d g) {A : Hy ℝ} {f : Hy (Fans T₀)}
      (hf : Mold d A f) (n : ℕ) :
    chorus f ≲g[poly, Spaces.X (met g) (tw r n)] A * r

/-- Narrow shell field. -/
abbrev core : Hy (Kit → ℝ → Fans T₀ → Fabric) :=
  fun d τ f => chorus (slit d τ f)

/-- Complement. -/
abbrev skirt : Hy (Kit → ℝ → Fans T₀ → Fabric) :=
  fun d τ f => chorus f - core d τ f

/-- Strong shell conclusions for an array with its model. -/
structure StrongArms (d : Hy Kit) (τ : Hy ℝ) (f : Hy (Fans T₀)) (w : Hy (ℕ → Fabric)) : Prop where
  shell : StrongShell d (core d τ f) w
  graze : StrongGraze d (core d τ f)
  outer : Exit.Refracts d (core d τ f)
  shield {g : Hy Fabric} (hg : Like d g) :
    Shield (met g) (core d τ f) (b ^ (0.39 : ℝ))
  grad (j : Hy ℤ) :
    intGrad ringSet (recenter j (core d τ f)) ≲[subp] b ^ (0.01 : ℝ)
  dose : Dose subp .one (r / b ^ (1.1 : ℝ)) (fun j z => ‖skirt d τ f (dy j z)‖)

/-- A common threshold yielding these conclusions. -/
structure SlitGood (τ : Hy ℝ) : Prop where
  pos : Ev (0 < τ)
  width : 1 ≲[poly] τ
  arms {d : Hy Kit} (hd : Spot d)
      {f : Hy (Fans T₀)} {w : Hy (ℕ → Fabric)}
      (hf : Mold d √b f) (hi : StrongInset d f w) :
    StrongArms d τ f w

/-- Weak shell conclusions. -/
structure WeakArms (d : Hy Kit) (f : Hy (Fans T₀)) (w : Hy (ℕ → Fabric)) : Prop where
  shell : WeakShell d (chorus (largeSlots d f)) w
  tiny {i : Hy Lift} (hi : Ev (i.1 ∈ d.tiny)) {y : Hy (V 4)} (hy : ‖y‖ ≲[poly] 1) :
    AllJetAt poly (r ^ 2) (inFrame r (d.vertex i) (chorus f) - tinyKey d i.1) y
  shield : Shield (met d.g) (chorus f) (r ^ (0.49 : ℝ))
  grad (j : Hy ℤ) :
    intGrad ringSet (recenter j (chorus f)) ≲[subp] b ^ (0.01 : ℝ)

end

class ShellAPI : Prop where
  costs [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief]
      {d : Hy Kit} (hd : Spot d) :
    ShellCosts d
  strong [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] (hw : weak = false) :
    ∃ τ : Hy ℝ, SlitGood τ
  weakArms [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] (hw : weak = true)
      {d : Hy Kit} (hd : Spot d) {f : Hy (Fans T₀)} {w : Hy (ℕ → Fabric)}
      (hf : WeakMold d f) (hi : WeakInset d f w) :
    WeakArms d f w

/-- Escape-size estimate including tiny sites, on the unseparated total. -/
lemma WeakArms.total [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief]
    {d : Hy Kit} {f : Hy (Fans T₀)} {w : Hy (ℕ → Fabric)}
    (a : WeakArms d f w) (hd : Venue d) (hf : WeakMold d f)
    (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    RawJet poly (r ^ (1.2 : ℝ) / d.rel r x) r (chorus f) x := by
  have h : Ev (0 ≤ d.distTo x ∧ d.distTo x ≤ ‖x‖) :=
    .of_forall ⟨d.distTo_nonneg _, d.distTo_le _⟩
  have ht : Ev (0 < d.rel r x) ∧ d.rel r x ≲ 1 := by
    unfold Kit.rel; ugrow [r_pos, r_lt, h, radius_tick x]
  let A : Hy ℝ := r ^ (1.2 : ℝ) / d.rel r x
  have j : RawJet poly A r (chorus (smallSlots d f)) x :=
    ((hf.small.size hd hx).solo.mono_budget subp_poly).mono (by unfold A; ugrow [ht, r_pos, r_lt])
  have k : RawJet poly A r (chorus (largeSlots d f)) x :=
    (a.shell.size x hx).mono (by unfold A; ugrow [r_pos, r_lt])
  apply (k.add j).congr
  filter_upwards [hf.mold.support.chorus_slots hd] with _ e
  rw [e]; exact .rfl

end Dome

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
