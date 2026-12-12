module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.RelativeForms
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PartialDerivatives

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Analyticity of primitives

Slide along the plot at constant z. The primitive difference
between any two points, slid this way, is holomorphic: true
locally by joint holomorphicity of its z derivative (Air,
GrowthData), then by connectedness.

Apply this to pairs over the same location. They are related
by shifts with constant matrices. This implies holomorphicity
of the full primitive at any one point by LoopEquations.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ
variable {y : ℂ → B.U.Mark} {t z : ℂ}

/-- Primitive (with quotient periods) for a regular family. -/
def ray (u : M.Fiber b) (x : Col n B.A) : Sp :=
  h.normalizedPrimitive b u (specializeColumn b x)

lemma der_ray {v : ℂ → M.Fiber b} (e : Branch (h.lens b).z v z) (x) :
    HasDerivAt (fun w => h.ray (v w) x) (riseV (h.surf (v z) x)) z :=
  (h.hot b (specializeColumn b x)).warm e

variable (g : Glass y t)

/-- A choice of sliding point. -/
def slide (u : M.Fiber (y t)) (r) : M.Fiber (y r) :=
  (h.sheet g u).choose (r,(h.lens _).z u)

lemma slide_self (u) : h.slide g u t = u := (h.sheet g u).choose_spec.2

namespace LocalSheet
variable {h} {σ : Sheet M y}

lemma slide_eq (s : h.LocalSheet σ t z) :
    ∀ᶠ r in 𝓝 t, h.slide s.base (σ (t,z)) r = σ (r,z) := by
  let u : M.Fiber (y t) := σ (t,z)
  have e : (h.lens _).z u = z := s.center
  let τ := (h.sheet s.base u).choose
  have spec : h.LocalSheet τ t ((h.lens _).z u) ∧ τ (t,(h.lens _).z u) = u :=
    (h.sheet s.base u).choose_spec
  obtain ⟨a,b⟩ := spec
  rw [e] at a b
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (a.uniq s b)] with r d
  change τ (r,(h.lens _).z u) = _
  rw [e]; exact d

lemma hol_ray_sub (s : h.LocalSheet σ t z) (x) :
    AnalyticAt ℂ (fun p => h.ray (σ p) x - h.ray (σ (p.1,z)) x) (t,z) :=
  prim_sub (((riseV (m := n) (n := G.Index n)).toContinuousLinearMap.analyticAt _).comp (s.hol_surf x))
    (s.eventually.mono fun _ s => h.der_ray s.vertical x)

end LocalSheet

def run (u : M.Fiber (y t)) (x) (r) := h.ray (h.slide g u r) x

lemma run_local (u : M.Fiber (y t)) (x) :
    ∀ᶠ v in 𝓝 u, AnalyticAt ℂ (h.run g v x - h.run g u x) t := by
  let z := (h.lens _).z u
  obtain ⟨σ,s,b⟩ := h.sheet g u
  have f : Tendsto (fun v => (t,(h.lens _).z v)) (𝓝 u) (𝓝 (t,z)) :=
    tendsto_const_nhds.prodMk_nhds (h.lens _).lh.continuous.continuousAt
  have e := s.near
  rw [b] at e
  filter_upwards [e, f.eventually s.eventually,
    f.eventually (s.hol_ray_sub x).eventually_analyticAt] with v e r a
  refine (side a).congr ?_
  filter_upwards [r.slide_eq,s.slide_eq] with w c d
  rw [e] at c
  rw [b] at d
  rw [Pi.sub_apply,run,run,c,d]

lemma run_sub (u v : M.Fiber (y t)) (x) :
    AnalyticAt ℂ (h.run g v x - h.run g u x) t := by
  have := h.choice.simple (y t)
  have lc : IsLocallyConstant (fun v => AnalyticAt ℂ (h.run g v x - h.run g u x) t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    filter_upwards [h.run_local g a x] with w r
    apply propext
    constructor
    · intro k
      rw [← sub_add_sub_cancel _ (h.run g w x) _, ← neg_sub]
      exact r.neg.add k
    · intro k
      rw [← sub_add_sub_cancel _ (h.run g a x) _]
      exact r.add k
  rw [lc.apply_eq_of_preconnectedSpace v u, sub_self]
  exact analyticAt_const

lemma slide_good (u) :
    ∀ᶠ r in 𝓝 t, ContinuousAt (fun w => (h.slide g u w).val) r ∧
      (h.lens _).z (h.slide g u r) = (h.lens _).z u := by
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (h.sheet g u).choose_spec.1.eventually] with r s
  exact ⟨s.cont.self_of_nhds.tendsto.comp (continuousAt_id.prodMk_nhds continuousAt_const), s.center⟩

lemma run_step (u v : M.Fiber (y t)) (e : G.U.loc u = G.U.loc v) (x) :
    ∀ᶠ r in 𝓝 t, stepMat L.L e *ᵥ h.run g u x r = h.run g v x r := by
  obtain ⟨a,ap,H⟩ := Metric.mem_nhds_iff.mp ((h.slide_good g u).and (h.slide_good g v))
  let S := Metric.ball t a
  have ht : t ∈ S := Metric.mem_ball_self ap
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_ball _ _).isPathConnected ⟨_,ht⟩)
  let U : C(S,G.U.Mark) := ⟨_,ContinuousOn.domRestrict (fun _ hr => (H hr).1.1.continuousWithinAt)⟩
  let V : C(S,G.U.Mark) := ⟨_,ContinuousOn.domRestrict (fun _ hr => (H hr).2.1.continuousWithinAt)⟩
  have eq (r : S) : G.U.loc (U r) = G.U.loc (V r) :=
    h.same rfl (((H r.prop).1.2.trans (h.same_z e)).trans (H r.prop).2.2.symm)
  filter_upwards [Metric.ball_mem_nhds t ap] with r hr
  have k : stepMat L.L e = stepMat L.L (eq ⟨t,ht⟩) := by
    have eu : U ⟨t,ht⟩ = u := congrArg Subtype.val (slide_self h g u)
    have ev : V ⟨t,ht⟩ = v := congrArg Subtype.val (slide_self h g v)
    congr 1 <;> symm <;> assumption
  rw [k,step_const L.L U V eq _ ⟨r,hr⟩]
  exact h.spark_step (h.slide g u r) (h.slide g v r) _ _

lemma hol_run (u : M.Fiber (y t)) (x) :
    AnalyticAt ℂ (h.run g u x) t := by
  let V := h.lens (y t)
  let z := V.proj u
  obtain ⟨j,gen⟩ := h.generators _ z
  let s : Curves.Pfiber V.proj z := ⟨u,rfl⟩
  let v i := V.covering.monodromy (j i) s
  have e (i) : G.U.loc u = G.U.loc (v i).val :=
    h.same rfl (congrArg Subtype.val (Eq.symm (v i).prop))
  have det := (h.existsLoopCorrection gen s (fun i => (v i).val) (fun _ => rfl) e).1
  have a : AnalyticAt ℂ (fun r => L.test e *ᵥ h.run g u x r) t := by
    apply analyticAt_pi_iff.mpr
    intro i
    obtain ⟨⟨k,m⟩,rfl⟩ := (LoopEquations.ix G).surjective i
    refine (analyticAt_pi_iff.mp (h.run_sub g u (v k) x) (.inl m)).congr ?_
    filter_upwards [h.run_step g u (v k) (e k) x] with r f
    rw [test_apply,f]; rfl
  refine (analytic_mulVec (A := fun _ => (L.test e)⁻¹) analyticAt_const a).congr ?_
  filter_upwards with r
  rw [mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp det),one_mulVec]

include g in
lemma hol_fiberPeriod (x) :
    AnalyticAt ℂ (fun r => h.fiberPeriod (y r) (specializeColumn (y r) x)) t := by
  let u := (h.lens (y t)).ne.some
  exact (((baseV (m := n) (n := G.Index n)).toContinuousLinearMap.analyticAt _).comp
    (h.hol_run g u x)).congr (.of_forall fun r => h.spark_base (h.slide g u r) _)

namespace LocalSheet
variable {h} {σ : Sheet M y}

lemma hol_ray (s : h.LocalSheet σ t z) (x) :
    AnalyticAt ℂ (fun p => h.ray (σ p) x) (t,z) := by
  refine ((s.hol_ray_sub x).add
    ((h.hol_run s.base (σ (t,z)) x).comp (analyticAt_fst (p := (t,z))))).congr ?_
  filter_upwards [continuousAt_fst.eventually s.slide_eq] with p e
  simp only [Pi.add_apply,Function.comp_apply,run,e,sub_add_cancel]
