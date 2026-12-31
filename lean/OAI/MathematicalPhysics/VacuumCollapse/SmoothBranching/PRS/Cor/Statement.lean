module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor.Bulk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor.Rectangle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Limits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineContrast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability

/-!
# Independent limits of the two radiation fields

Diagonal statement, applying to any input rectangle and any reference sequence
as in the tangent theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Elementwise ContDiff
open ADS ADS.Tangent

/-- Reference sequence usable for the corollary. These are scale goodness and
the exact-charge full-tail conclusion for all regular tangent experiments,
both given by "Bulk and both radiation fields". -/
structure Reference (R : ℕ → Scale) (O : ℕ → Offset) : Prop where
  good : ∀ n, (R n).Good (n+1)
  experiments : ∀ E ∈ Eligible,
    ∃ (X : ℕ → Universe) (o : ℕ → Offset),
      (∀ᶠ n in atTop, (R n).Exact (X n).data ∧ (R n).Comp (n+1) (X n) ∧
        (X n).data.grade ≠ (R n).ref.data.grade) ∧ E.Occurs R O X o

/-! ## Trials -/

/-- At one index: reflecting universe (including data), clock offsets,
placement of a region of the filled diamond. -/
structure Frame where
  X : Universe
  o : Offset
  a : Placement (flat 4) X

namespace Frame
variable (f : Frame)

abbrev g (r : Scale) : Lor (flat 4) :=
  f.a.induced r.m

def sample (r : Scale) (p : Bool) : cyl → cyl :=
  stamp r.m (pol p) (f.o (pol p))

/-- Profile measured in ordinary marked frames (sampling, not tensor pullback).
Used where sample is in wallTimes. -/
def reading (r : Scale) (p : Bool) : Signal :=
  r.m • (f.X.stress ∘ f.sample r p)

structure Valid (σ : V 3 → V 4) (n : ℕ) (r : Scale) : Prop where
  exact : r.Exact f.X.data
  comparison : r.Comp (n+1) f.X
  distinct : f.X.data.grade ≠ r.ref.data.grade
  regular : (f.g r).Regular ∞ f.a.source
  temporal : ∀ x ∈ f.a.source, Temporal (f.g r) x
  placement : f.a.Valid r (f.g r) σ

end Frame

/-- Full-tail trial. See `Frame.Valid`: reference charges exactly, scale
comparisons, placement by embeddings in initial futures, centered at Cauchy slices.
Coordinate time is temporal even at this finite stage (we don't ask for a
particular cone-overlap with the singular metric uniformly down to O).
Offset and center assertions as in `Experiment.Occurs` and `Realization`. -/
structure Trial (σ : V 3 → V 4) (R : ℕ → Scale) (O : ℕ → Offset) (f : ℕ → Frame) : Prop where
  valid : ∀ᶠ n in atTop, (f n).Valid σ n (R n)
  monotone : Monotone (fun n => (f n).a.source)
  exhaustion : ∀ K : Set (V 4), IsCompact K → ∀ᶠ n in atTop, K ⊆ (f n).a.source
  center : ∀ k, ∀ᶠ n in atTop, (f n).a.center.Valid k (R n).T
  sync : ∀ k, ∀ᶠ n in atTop, Fits (R n) (O n) (f n).o k
  sampled : ∀ p, ∀ K, IsCompact K → ∀ᶠ n in atTop,
    MapsTo ((f n).sample (R n) p) K (wallTimes (f n).X)

/-! ## Profiles -/

/-- Regularity accompanying the jet tests: sampling with clock offsets (not
a tensor pullback) indeed tests smooth tensors. -/
lemma tensorAt_sample {q : cyl} {τ : cyl → Mat 3 3}
    {m : ℝ} {p : Pol} {t : sph 2 → ℝ} {k : ℕ∞ω}
    (ht : Cd (sph 2) line k t) (hτ : cyl.TensorAt k τ (stamp m p t q)) :
    cyl.TensorAt k (m • (τ ∘ stamp m p t)) q := by
  intro a ha
  have ha' : stamp m p t q ∈ (cyl.chart a).source := ⟨⟨trivial, ha.1.2⟩, trivial⟩
  rw [Mfd.inChart_smul, inChart_sample τ (stamp m p t) (fun _ => rfl)]
  refine ContDiffAt.const_smul m (ContDiffAt.comp _ ?_ ((cd_stamp ht).cdAt.contDiffAt ha ha'))
  rw [inCharts, Function.comp_apply, Function.comp_apply, (cyl.chart a).left_inv ha]
  exact hτ a ha'

/-- Readings smooth where tested; `hw` supplied by MarkingLaws.ward. -/
lemma Trial.reading_regular {σ R O f} (h : Trial σ R O f)
    (hw : ∀ X : Universe, X.MG → IsStress ∞ X.dom X.stress)
    (p : Bool) (K : Set cyl) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ q ∈ K, cyl.TensorAt ∞ ((f n).reading (R n) p) q := by
  filter_upwards [h.valid, h.sampled p K hK, h.sync 0] with n hv hs ho q hq
  obtain ⟨_, hc⟩ := hv.comparison
  exact tensorAt_sample (ho.smooth (pol p)) ((hw _ hc.mg).tensorAt _ (hs hq).1)

/-- Embedding in the smooth compact-open sense: even point evaluations suffice
to detect label convergence (`pointwise` uses product topology).
Nearly verbatim jet test from the tangent theorem. -/
structure Embeds (F : Label → Signal) : Prop where
  tensor : ∀ a q, cyl.TensorAt ∞ (F a) q
  pointwise : IsEmbedding F
  smooth_limit : ∀ a, ∀ K, IsCompact K → ∀ k, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ b in 𝓝 a, ∀ q ∈ K, TraceClose k ε (F b) (F a) q

/-- Pointwise profile convergence (a weaker test for subsequences). -/
def Pointwise (R : ℕ → Scale) (f : ℕ → Frame) (Φ : Bool → Signal) : Prop :=
  Tendsto (fun n => (f n).reading (R n)) atTop (𝓝 Φ)

/-- Smooth convergence on compacta; used on trials (or subsequences), so
samples lie on wall eventually on any compact. -/
structure Profiles (R : ℕ → Scale) (f : ℕ → Frame) (Φ : Bool → Signal) : Prop where
  pointwise : Pointwise R f Φ
  jets : ∀ p, ∀ K, IsCompact K → ∀ k, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ q ∈ K, TraceClose k ε ((f n).reading (R n) p) (Φ p) q

/-! ## Bulk convergence -/

/-- Smooth off O, strong on filled interior. Tests are understood on
compact subsets where, eventually, the placements are valid. -/
structure FieldLimit (f : ℕ → Bulk.Field) (g : Bulk.Field) : Prop where
  smooth : ∀ K, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (f n) x
  jets : ∀ K, IsCompact K → 0 ∉ K → ∀ k, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ x ∈ K, JetClose k ε (f n) g x
  strong : Bulk.StrongLimit f g

/-- Limit in both profiles and bulk. Both metric and inverse. -/
structure Canvas.Limit (C : Canvas) (R : ℕ → Scale) (f : ℕ → Frame) (a : Pair) : Prop where
  profiles : Profiles R f (C.pair a)
  bulk : ∀ d, FieldLimit (fun n => field d ((f n).g (R n))) (field d (C.g a))

/-! ## Joint statement -/

/-- Independent limits. `tail` realizes any label pair.
`single` gives one sequence with limit set the product:
every pair occurs; even on any pointwise-convergent profile subsequence
we get a pair and full profile and bulk convergence on that subsequence. -/
structure Canvas.Output (C : Canvas) (R : ℕ → Scale) (O : ℕ → Offset) : Prop where
  vacuum (a) : (C.g a).Vacuum ∞ ({0}ᶜ : Set (V 4))
  temporal (a) : ∀ x : V 4, x ≠ 0 → Temporal (C.g a) x
  regular : ∀ a d, Bulk.Regular (field d (C.g a))
  weak : ∀ a, Bulk.WeakVacuum (field false (C.g a))
  embeds : ∀ p, Embeds (C.F p)
  tail : ∀ a, ∃ f, Trial C.σ R O f ∧ C.Limit R f a
  single : ∃ f, Trial C.σ R O f ∧
    (∀ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ C.Limit (R ∘ φ) (f ∘ φ) a) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ Φ, Pointwise (R ∘ φ) (f ∘ φ) Φ →
      ∃ a, Φ = C.pair a ∧ C.Limit (R ∘ φ) (f ∘ φ) a)

def DiagonalResult : Prop :=
  ∀ R O, Reference R O → ∀ C : Canvas, C.Input → C.Output R O

class DiagonalAPI : Prop where
  result : DiagonalResult

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor
