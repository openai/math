module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Low
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
Venue for propagation estimates. Built at one representative place; the low data persist across nearby embeddings via links.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2

open scoped BSD.Common.Analytic
open BasisRatio
open Set Metric
namespace Propagation
variable {T : Tower} {S U : DivTable T} {C : Scene T}
  {σ τ : Emb} {ι : Type} {V : ι → DivTable T}


open Real (exp sqrt)

/-- Reciprocal FS weight on an affine chart. -/
def spanFS (z : ℂ) := sqrt (1 + ‖z‖^2)

def halfDisk (r : ℝ) : Set ℂ := {z | z.re ≤ 0} ∩ closedBall 0 r

lemma mem_halfDisk {r : ℝ} {z : ℂ} : z ∈ halfDisk r ↔ z.re ≤ 0 ∧ ‖z‖ ≤ r := by simp [halfDisk]

lemma halfDisk_mono {r s : ℝ} (h : r ≤ s) : halfDisk r ⊆ halfDisk s :=
  inter_subset_inter_right _ (closedBall_subset_closedBall h)

structure PlateDisk (D : Type*) [TopologicalSpace D] where
  val : ℂ → D
  r : ℝ
  pos : 0 < r
  cont : ContinuousOn val (closedBall 0 r)
  heart : Set ℂ
  sub : heart ⊆ closedBall 0 r
  covers : val '' heart ∈ 𝓝 (val 0)

/-- A holomorphic cap in a local frame where the metric is 1/spanFS(t).
Cap norm beats 1 on the opening and loses on the rim. -/
def Cap {D : Type} [TopologicalSpace D] (p : PlateDisk D) (ε : ℝ) (t : ℂ → ℂ) : Prop :=
  ∃ c : ℂ → ℂ, AnalyticOnNhd ℂ c (closedBall 0 p.r) ∧
    (∀ z ∈ p.heart, spanFS (t z) ≤ ‖c z‖ * exp (-ε)) ∧
    (∀ z, ‖z‖ = p.r → ‖c z‖ ≤ spanFS (t z) * exp (-ε))

namespace Scene

def foot (C : Scene T) (x : C.D) : T.C.pt C.τ := T.j.app C.τ (C.π x)

def Access.foot (A : C.Access σ) (x : C.D) : T.C.pt σ := T.j.app σ (A.π x)

def Radial (M : C.Mark U) : Prop :=
  ∀ a, ∀ z ∈ ball 0 M.r, On T.refLow (C.foot (M.d a z)) ∧
    ratio T.refLow U.low (C.foot (M.d a z)) = z^U.mult a

def Launch (M : C.Mark S) (p : PlateDisk C.D) (ε : ℝ) : Prop :=
  p.r ≤ M.r/2 ∧ ∃ (a : S.I) (l : C.Word), l.length ≤ 1 ∧
    p.val = C.act l ∘ M.d a ∧ Cap p ε (fun z => z^S.mult a)

end Scene
open Scene

def Scene.Reversible (C : Scene T) : Prop :=
  ∀ g : C.moves, ∃ h : C.moves, Function.RightInverse h.val g.val

structure Stadium {C : Scene T} (M : C.Mark S) where
  reversible : C.Reversible
  short : M.r ≤ 1
  rack : Set (PlateDisk C.D)
  rack_finite : rack.Finite
  opens : ∀ x ∈ C.core, ∃ p ∈ rack, ∃ z ∈ p.heart, p.val z = x
  ε : ℝ
  pos : 0 < ε
  X : ℝ
  ge : 1 ≤ X
  cover : ∀ p ∈ rack, ∀ z, ‖z‖ ≤ p.r →
    ∃ (g : C.moves) (x : C.D), g.val x = p.val z ∧
      (x ∈ C.core ∨ ∃ κ ∈ C.cusps, ∃ w ∈ halfDisk X, κ w = x)
  bottom : ∀ κ ∈ C.cusps, ∀ z : ℂ, z.re = 0 →
    ∃ (l : C.Word), l.length ≤ ‖z‖ + 1 ∧ ∃ x ∈ C.core, C.act l x = κ z
  safe : Set (T.C.pt C.τ)
  compact : IsCompact safe
  good : ∀ x ∈ safe, On S.low x
  radial : Radial M
  boundary : ∀ p ∈ rack, ∀ z, ‖z‖ = p.r → C.foot (p.val z) ∈ safe
  disks : ∀ p ∈ rack, Launch M p ε ∨
    ((∃ s, closedBall 0 p.r ⊆ s ∧ IsPlot C.π p.val s) ∧
      (∀ z, ‖z‖ ≤ p.r → On S.low (C.foot (p.val z))) ∧
      Cap p ε (ratio S.low T.refLow ∘ C.foot ∘ p.val))
  cusp_safe : ∀ κ ∈ C.cusps, ∀ z : ℂ, z.re ≤ 0 → C.foot (κ z) ∈ safe

structure Venue (S : DivTable T) {ι : Type} (V : ι → DivTable T) extends Backdrop S V where
  cov : IsCoveringMap scene.π
  stadium : Stadium source
  goal : ∀ i, Radial (dest i)

/-- Simulation of low picture across embeddings. -/
structure Link (T : Tower) (τ σ : Emb) where
  compactMap : T.C.pt τ → T.C.pt σ
  openMap : T.O.pt τ → T.O.pt σ
  isoCompact : ∃ f : T.C.toSch.bc τ ≅ T.C.toSch.bc σ, compactMap = f.hom.onPts ℂ
  isoOpen : ∃ f : T.O.bc τ ≅ T.O.bc σ, openMap = f.hom.onPts ℂ
  continuousC : Continuous compactMap
  continuousO : Continuous openMap
  analytic {d : ℂ → T.O.pt τ} {z} : T.O.AnalyticPtAt d z → T.O.AnalyticPtAt (openMap ∘ d) z
  comm (x) : T.j.app σ (openMap x) = compactMap (T.j.app τ x)
  ref {x} : On T.refLow x → On T.refLow (compactMap x)

namespace Link

structure Sync (L : Link T τ σ) (U : DivTable T) : Prop where
  pt (a) : L.openMap (T.O.map τ rfl (U.pt a)) = T.O.map σ rfl (U.pt a)
  on {x} : On U.low x → On U.low (L.compactMap x)
  showRatio {x} (h : On T.refLow x) :
    ratio T.refLow U.low (L.compactMap x) = ratio T.refLow U.low x
  revRatio {x} (h : On U.low x) :
    ratio U.low T.refLow (L.compactMap x) = ratio U.low T.refLow x

def Agrees {Y : Sch ℚ} (L : Link T τ σ)
    (f : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))) : Prop :=
  ∀ x, target f σ (L.openMap x) = target f τ x

def access (C : Scene T) (L : Link T C.τ σ) : C.Access σ where
  π := L.openMap ∘ C.π
  cont := L.continuousO.comp C.cont
  act := by simp

lemma visits {L : Link T C.τ σ} (h : L.Sync U) (N : C.Mark U) :
    (L.access C).Visits N := by
  intro a
  change L.openMap _ = _
  rw [N.pt,h.pt]

end Link

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
