module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolCalc

/-!
# Geometry of symbols: API

Covectors can be given by frame or chart components; Poisson brackets
transform accordingly. Includes differentiation of symbols by the frame
vector fields, a criterion for homogeneous symbols, and the spatial-only
version of the bracket formula.

Further APIs (`SymbolAlgebra.Global`, `SymbolAlgebra.Division`): transfer
between cylinder and torus including frequency cutoffs; division formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section
open scoped Extensions.Matrix

open Filter Topology
open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Spatial analogue of `Patch.inChart`. -/
@[expose] def SPatch.inChart {E : Type} (s : SPatch) (a : S3 → V 3 → E) (z : PS 3) : E :=
  a (s.pt z.1) (s.freq z.1 *ᵥ z.2)

/-- Geometry of symbols on the Einstein cylinder. -/
class SymbolAlg : Prop where

  /-- One may use larger chart domains than the cube in the definition. -/
  jet_big [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (ha : Symbol b A m a)
      (s : Hy Patch) (x p : Hy (V 4)) (hx : Ev (‖x‖ ≤ 25 / 64)) (hp : Ev (1 < ‖p‖)) :
    SymbolAt b A m (fun z => a (s.pt z.1) z.2) x p

  /-- Changing from frame to coordinate covector components. -/
  inChart_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (s : Hy Patch) (x ξ : Hy (V 4)) (hx : Ev (‖x‖ ≤ 25 / 64)) :
    SymbolAt b A m (s.inChart a) x ξ ↔
      SymbolAt b A m (fun z => a (s.pt z.1) z.2) x (s.freq x *ᵥ ξ)

  /-- Pulling a local symbol from chart t into chart s, with frequency
  change (the conclusion in *frame* frequency variables). -/
  rechart [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (PS 4 → E)}
      (s t : Hy Patch) (x p : Hy (V 4))
      (ha : SymbolAt b A m a (t.focus (s.pt x)) (t.cot (t.focus (s.pt x)) *ᵥ p))
      (hx : Ev (‖x‖ ≤ 25 / 64))
      (hv : Ev (t.valid (s.pt x))) (hy : Ev (‖t.focus (s.pt x)‖ ≤ 25 / 64)) :
    SymbolAt b A m (fun z => let y := t.focus (s.pt z.1); a (y, t.cot y *ᵥ z.2)) x p

  of_inChart [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (hper : Ev (∀ p, 1 < ‖p‖ → Per (fun q => a q p)))
      (h : ∀ (s : Hy Patch) (x ξ : Hy (V 4)),
        Ev (‖x‖ ≤ 1 / 4) → Ev (1 < ‖s.freq x *ᵥ ξ‖) → SymbolAt b A m (s.inChart a) x ξ) :
    Symbol b A m a

  val [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (ha : Symbol b A m a) (q : Hy ESU) (p : Hy (V 4)) (hp : Ev (1 < ‖p‖)) :
    ‖a q p‖ ≲[b] A * brk p ^ m

  reg [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (ha : Symbol b A m a) (k : ℕ) :
    Ev (∀ q p, 1 < ‖p‖ → CmAt ESU k (fun y => a y p) q ∧ ContDiffAt ℝ k (a q) p)

  frameD [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (ha : Symbol b A m a) (i : Fin 4) :
    Symbol b A m (fun q p => Ederiv i (fun y => a y p) q)

  /-- Unit-frequency criterion for positively homogeneous symbols. Evaluate
  ordinary jets in the ambient space using radial extension. -/
  of_ambient [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (hper : Ev (∀ p, 1 < ‖p‖ → Per (fun q => a q p)))
      (hom : Ev (FrameHomog m a))
      (h : ∀ (q : Hy ESU) (p : Hy (V 4)), Ev (p ⬝ᵥ p = 1) →
        AllJetAt b A (fun z : (ℝ × V 4) × V 4 => a (z.1.1, sph.toSph z.1.2) z.2)
          ((q.1, q.2.val), p)) :
    Symbol b A m a

  ambient [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b : Budget} {A : Hy ℝ} {m : ℝ} {a : Hy (ESU → V 4 → E)}
      (ha : Symbol b A m a) (hom : Ev (FrameHomog m a))
      (q : Hy ESU) (p : Hy (V 4)) (hp : Ev (p ⬝ᵥ p = 1)) :
    AllJetAt b A (fun z : (ℝ × V 4) × V 4 => a (z.1.1, sph.toSph z.1.2) z.2)
      ((q.1, q.2.val), p)

  /-- Canonical formula for the bracket. -/
  poisson_inChart {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [HMul E F G] [BracketMul E F G]
      {a : ESU → V 4 → E} {c : ESU → V 4 → F} (s : Patch) (z : PS 4)
      (ha : ContDiffAt ℝ 1 (fun w : PS 4 => a (s.pt w.1) w.2) (z.1, s.freq z.1 *ᵥ z.2))
      (hc : ContDiffAt ℝ 1 (fun w : PS 4 => c (s.pt w.1) w.2) (z.1, s.freq z.1 *ᵥ z.2)) :
    s.inChart (poisson a c) z = ∑ i : Fin 4,
      (pξ i (s.inChart a) z * px i (s.inChart c) z -
        px i (s.inChart a) z * pξ i (s.inChart c) z)

  spatialPoisson_inChart {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [HMul E F G] [BracketMul E F G]
      {a : S3 → V 3 → E} {c : S3 → V 3 → F} (s : SPatch) (z : PS 3)
      (ha : ContDiffAt ℝ 1 (fun w : PS 3 => a (s.pt w.1) w.2) (z.1, s.freq z.1 *ᵥ z.2))
      (hc : ContDiffAt ℝ 1 (fun w : PS 3 => c (s.pt w.1) w.2) (z.1, s.freq z.1 *ᵥ z.2)) :
    s.inChart (spatialPoisson a c) z = ∑ i : Fin 3,
      (pξ i (s.inChart a) z * px i (s.inChart c) z -
        px i (s.inChart a) z * pξ i (s.inChart c) z)

  /-- Map bracket through linear maps intertwining the products. For
  example, complexifying real matrices. -/
  poisson_map {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [HMul E F G]
      {E' F' G' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [NormedAddCommGroup F'] [NormedSpace ℝ F']
      [NormedAddCommGroup G'] [NormedSpace ℝ G'] [HMul E' F' G']
      (L : E →L[ℝ] E') (M : F →L[ℝ] F') (K : G →L[ℝ] G')
      (h : ∀ u v, L u * M v = K (u * v))
      {a : ESU → V 4 → E} {c : ESU → V 4 → F} {q : ESU} {p : V 4}
      (ha : CmAt ESU 1 (fun y => a y p) q) (hc : CmAt ESU 1 (fun y => c y p) q)
      (ha' : DifferentiableAt ℝ (a q) p) (hc' : DifferentiableAt ℝ (c q) p) :
    poisson (fun y ξ => L (a y ξ)) (fun y ξ => M (c y ξ)) q p = K (poisson a c q p)

export SymbolAlg (poisson_map)
alias Patch.poisson_inChart := SymbolAlg.poisson_inChart
alias SPatch.poisson_inChart := SymbolAlg.spatialPoisson_inChart

namespace SymbolAt

export SymbolAlg (inChart_iff rechart)

end SymbolAt

namespace Symbol

export SymbolAlg (jet_big of_inChart val reg frameD of_ambient ambient)

variable [SymbolAlg] [HPeriod]

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {b : Budget} {A B : Hy ℝ} {m l : ℝ}
variable {a : Hy (ESU → V 4 → E)} {c : Hy (ESU → V 4 → F)}

theorem inChart (ha : Symbol b A m a) (s : Hy Patch) (x ξ : Hy (V 4))
    (hx : Ev (‖x‖ ≤ 25 / 64)) (hp : Ev (1 < ‖s.freq x *ᵥ ξ‖)) :
    SymbolAt b A m (s.inChart a) x ξ :=
  (SymbolAt.inChart_iff _ _ _ hx).mpr (ha.jet_big s x _ hx hp)

omit [SymbolAlg] in
private theorem bracket_cost (v : V 3) :
    Symbol b 1 1 (fun _ p => -2 * (space p ⬝ᵥ v)) := by
  have hd : Symbol b 1 1 (fun _ p => space p ⬝ᵥ v) := by
    unfold dotProduct
    refine sum ?_
    intro i _
    simpa only [mul_one, add_zero] using!
      (coord (b := b) i.succ).mul (const (v := v i) (.const _))
  simpa only [one_mul, zero_add] using! (const (v := fun [_] => (-2 : ℝ)) (.const _)).mul hd

/-- Order of a bracket (also for matrix symbols). -/
protected theorem poisson [HMul E F G] [BracketMul E F G]
    (ha : Symbol b A m a) (hc : Symbol b B l c) :
    Symbol b (A * B) (m + l - 1) (poisson a c) := by
  unfold RM.poisson
  refine add (sum ?_) (sum ?_)
  · intro i _
    exact (((ha.pd i).mul (hc.frameD i)).of_le (by rw [sub_add_eq_add_sub])).sub
      (((ha.frameD i).mul (hc.pd i)).of_le (by rw [← add_sub_assoc]))
  · intro i _
    refine sum ?_
    intro j _
    exact ((bracket_cost _).smul ((ha.pd i.succ).mul (hc.pd j.succ))).adjust
      (.of_ev_eq (.of_forall (one_mul _))) (by
        rw [← add_assoc, add_comm 1, sub_add_cancel, add_sub_assoc])

end Symbol

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
