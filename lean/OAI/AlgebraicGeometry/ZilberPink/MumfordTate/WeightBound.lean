module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ApproxFlag
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Depth
public import OAI.AlgebraicGeometry.ZilberPink.Availability.InducedGauge

/-!
# Pressure criterion
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid ValuedLattice

variable [M : World] [Arith M] [BandRules M]
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {k β : ★ℝ} {F : Tape (★ℂ) I} {f : Matrix I J (★ℤ)} {w : I → ℤ}

/-- Ringing, in external framing. -/
def WeightThreshold (w : I → ℤ) (f : Matrix I J (★ℤ)) (F : Tape (★ℂ) I) : Prop :=
  ∃ σ, 1 ≤ |((f.map zReal).submatrix σ id).det| ∧
    2 * ht (FlagInterpolation.pull ((f.map zReal).map cxMap) F) ≤ ∑ j, w (σ j)

def WeightLower (k : ★ℝ) (f : Matrix I J (★ℤ)) (F : Tape (★ℂ) I) : Prop :=
  ∃ G, SplitMono (Poly k) G F ((f.map zReal).map cxMap)

def Cheap (k : ★ℝ) (f : Matrix I J (★ℤ)) :=
  Inherit (Subpower k) 1 1 (f.map zReal)

omit [BandRules M] [DecidableEq I] in
lemma split_fits {n} {p : ★ℝ → Prop} {G : Tape (★ℂ) J} {A}
    (s : SplitMono p G F A) (f : Fits n F) :
    Fits n G := by
  rw [← s.pull_eq]
  obtain ⟨r,h,-⟩ := s
  apply f.preimage
  exact Function.LeftInverse.injective (g := r.mulVec) (fun x => by rw [mulVec_mulVec,h.1,one_mulVec])

variable [FrameIx I] [FrameIx J]
variable {b : ValuedLattice (sLog k)} {v n : ℕ} {N : ℕ → ℕ} {K : Band}

lemma weigh (d : Measure k β v N b) (a : Availability.Wide k (N n) K)
    (c : Cheap k f)
    {X : Case J} {Y : Case I} (h : Y.Costs k n)
    (fg : SplitMono (Poly (swell k β)) X.F Y.F ((f.map zReal).map cxMap))
    (gg : SplitMono (Poly k) X.G Y.G ((f.map zReal).map cxMap))
    (e : Inherit (Subpower k) X.D Y.D (f.map zReal)) :
    size (ValuedLattice.pull (K.zMap f) (d.run K Y)) =
      2 * (Fintype.card J * K.right (sLog k) + X.score k d.η) := by
  have := d.giant
  have low : X.Costs k n := ⟨split_fits fg h.active, split_fits gg h.dormant,
    e.bound c h.gauge⟩
  rw [d.into a low h ⟨ComparisonGauge.unit.mp c.1,fg,gg,e⟩, d.size a low]

lemma score_below {D} (d : Measure k β v N b) (a : Availability.Wide k (N n) K)
    (h : Case.Costs k n ⟨F,F,D⟩) (float : GaugeLogBounds k w D)
    (c : Cheap k f) (s : WeightLower k f F) (r : WeightThreshold w f F) :
    size (ValuedLattice.pull (K.zMap f) (d.run K ⟨F,F,D⟩)) ≤ room k J K := by
  have := d.giant
  obtain ⟨E,e⟩ := exists_inherit (Subpower k) D (Inherit.inj c)
  obtain ⟨G,g⟩ := s
  rw [weigh d a c (X:=⟨G,G,E⟩) h (g.relax d.gap.poly) g e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_of_nonpos_right
  obtain ⟨σ,one,wt⟩ := r
  rw [g.pull_eq] at wt
  dsimp [Case.score]
  linarith [float.below e.1 one wt]

variable [AutWorld M]
variable {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]
local notation "W" => Ix.E (X.track e)

/-- Chromainess suffices at each return; this keeps the adapter costs
out of the width requirement. -/
structure HeightControlled (R : ExpressionBounds X e) (k : ★ℝ) (m : ℤ)
    (f : Matrix W J (★ℤ)) (z : Matrix W Unit (★ℤ)) (y : Head X) : Prop where
  cheap : Cheap k f
  high : Both (Poly k) (Availability.chroma X e y) → WeightLower k f (asleep X e R.d y)
  rung : WeightThreshold (fun i => R.w i - m) f (asleep X e R.d y)
  leans : ApproxFlag k (asleep X e R.d y) (sea z)
  small : MaxEntry (Subpower k) (z.map zReal)
  low : ∀ i j, (z.map zReal) i j ≠ 0 → R.w i - m ≤ 0

lemma manifest {D r} (p : DyadicStep (2*D) r k) (R : ExpressionBounds X e) (m : ℤ) :
    ∃ δ N, Limited (level (sLog k) δ) ∧
      ∀ {f : Matrix W J (★ℤ)} {z y}, HeightControlled R k m f z y → LoadControl R k δ N f z y := by
  obtain ⟨δ,l,g⟩ := p.tilt m
  obtain ⟨n,h⟩ : Limited (lg k (twoRaised δ).val) := by rw [lg_twoRaised]; exact l
  refine ⟨δ,R.N (n+R.B),l,?_⟩
  intro f z y s cost chroma b β d K a
  have := d.giant
  have float := (gaugeLogBounds d.huge R.w).down g
  have c := cost.shift h
  exact ⟨score_below d a c float s.cheap (s.high chroma) s.rung,
    s.leans.arrow (float.gaze s.small s.low) c.good a.1 d.toBandSelector⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
