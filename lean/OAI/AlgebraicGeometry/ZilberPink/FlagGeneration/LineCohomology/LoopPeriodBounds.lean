module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.MonodromyMatrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LoopParameterBounds

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Period bound on a marked ride

Analytic estimate by derivative. As e.g. CurveDetection.Out.Crosscut.
-/
open _root_.Topology Filter Matrix
open scoped unitInterval
open FiberVariation

lemma pathVariationBound {Y : Type} [TopologicalSpace Y] {z : Y → ℂ}
    (lh : IsLocalHomeomorph z)
    (p : C(I,Y)) {f g : Y → ℂ}
    (d : ∀ {y t}, Branch z y t → HasDerivAt (f ∘ y) (g (y t)) t)
    (w : ℝ → ℂ) (dw : Differentiable ℝ w)
    (r : ∀ t : I, z (p t) = w t)
    {b : ℝ} (h : ∀ t : I, ‖g (p t) * deriv w t‖ ≤ b) :
    ‖f (p 1) - f (p 0)‖ ≤ b := by
  let q := p ∘ Set.projIcc (0:ℝ) 1 zero_le_one
  have c : Continuous q := p.continuous.comp continuous_projIcc
  have e {t} (m : t ∈ I) : q t = p ⟨t,m⟩ := congrArg p (Set.projIcc_of_mem _ m)
  have k t (m : t ∈ I) :
      HasDerivWithinAt (f ∘ q) (g (q t) * deriv w t) I t := by
    obtain ⟨a,u,rfl⟩ := lh (q t)
    have eq {s} (v : s ∈ I) : w s = a (q s) := by rw [e v,r]
    have l : HasDerivAt (f ∘ a.symm) (g (q t)) (w t) := by
      rw [eq m]
      have n := a.map_source u
      exact (d ⟨a.symm.continuousAt n,a.eventually_right_inverse n⟩).congr_deriv
        (congrArg g (a.left_inv u))
    refine (l.comp t (dw t).hasDerivAt).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ m
    filter_upwards [self_mem_nhdsWithin,
      c.continuousAt.continuousWithinAt (a.open_source.mem_nhds u)] with s v j
    simp only [Function.comp_apply,eq v,a.left_inv j]
  have hg t (m : t ∈ I) : ‖g (q t) * deriv w t‖ ≤ b := by rw [e m]; exact h ⟨t,m⟩
  have l := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le k hg
    (show (0:ℝ) ∈ I from (0:I).prop) (show (1:ℝ) ∈ I from (1:I).prop)
  simpa [e (t := 1) (1:I).prop,e (t := 0) (0:I).prop] using l

open _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}
variable {C : Cart G} {n : Type} [Fintype n] [DecidableEq n]
namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M) (r : C.MarkedLoop)
include h

def center (a) := h.normalizedPrimitive _ (h.track r none 0) a

def loopIntegrand (a i t) := L.note (h.lens _) (h.track r i t) a

lemma jingle_bound (a) {H} (p : C.BoundedLoops r.v H) (nH : 0 ≤ H)
    {u} (price : ∀ i t j, ‖h.loopIntegrand r a i t j‖ ≤ u) (k) :
    ‖(L.wheel r *ᵥ h.center r a) k‖ ≤ u * H := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (LoopEquations.ix G).surjective k
  have k : (L.wheel r *ᵥ h.center r a) (LoopEquations.ix G (i,j)) =
      topV (h.normalizedPrimitive _ (h.track r i 1) a - h.normalizedPrimitive _ (h.track r none 0) a) j :=
    h.hot_test (u := h.track r none 0) (v := fun i => h.track r i 1) r.arrive (h.hot _ _) i j
  rw [k,
    show h.track r none 0 = h.track r i 0 from Subtype.ext (r.start i).symm]
  have d := (C.z_smooth r.v.2 i).differentiable one_ne_zero
  refine pathVariationBound (f := fun y => topV (h.normalizedPrimitive _ y a) j)
    (g := fun y => L.note (h.lens _) y a j)
    (h.lens _).lh (h.track r i)
    (fun e => hasDerivAt_pi.mp (h.spark_top_der a e) j) _ d (h.track_z r i) (fun t => ?_)
  have l : LipschitzOnWith ⟨H,nH⟩ (C.z r.v.2 i) (Set.Icc (-1) 2) :=
    LipschitzOnWith.of_dist_le_mul fun s m t v => (p i).2 s t m v
  have e := (d (t:ℝ)).hasDerivAt.le_of_lipschitzOn
    (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) t.prop.1)
      (lt_of_le_of_lt t.prop.2 (by norm_num))) l
  rw [norm_mul]
  exact mul_le_mul_of_nonneg (price i t j) e (norm_nonneg _) nH
