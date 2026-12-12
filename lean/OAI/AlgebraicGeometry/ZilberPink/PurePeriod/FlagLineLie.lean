module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.CoefficientDerivationMatrix
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineRepresentation
import OAI.AlgebraicGeometry.ZilberPink.AG.WildDeriv
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsTwist
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixLocal
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lie action through a FlagLine representation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG

namespace FlagLine
variable {s : PureDomain} (L : FlagLine s)

lemma qmorph : QMorph L.R := qmorph_iff_equivariantOver.mpr ⟨L.morph,L.rational⟩

lemma diff (A) : DifferentiableAt ℂ L.R A :=
  (holAt_iff.mp (L.hol A)).differentiableAt

lemma chain (δ : CDer) (A : Mat s.n) :
    (L.R A).map δ = fderiv ℂ L.R A (A.map δ) := by
  let z (M : Mat s.n) (i : s.n × s.n) := M i.1 i.2
  have qz : QMorph z := QMorph.pi fun _ => qmorph_matrix_apply _ _
  have : _root_.AlgebraicGeometry.Smooth (model (Mat s.n)).π :=
    smooth_pi fun _ => smooth_pi fun _ => smooth_complex
  have ez : EtaleCoord z A :=
    ⟨smoothPt A,qz.morph.morphAt A,qz.morph.holAt A,fun v => .of fun i j => v (i,j),
      regAt_matrix.mpr (fun i j => regAt_id.apply (i,j)),.rfl,.rfl⟩
  obtain ⟨c,hc0,hc,h⟩ := curve ez.holIsoAt (δ ∘ z A)
  subst A
  have der : HasDerivAt c ((c 0).map δ) 0 := by
    let Z : (s.n × s.n → ℂ) →L[ℂ] Mat s.n := LinearMap.toContinuousLinearMap
      { toFun := fun v => .of fun i j => v (i,j), map_add' := by intros; rfl,
        map_smul' := by intros; rfl }
    exact Z.hasFDerivAt.comp_hasDerivAt _ h
  erw [← (along ez.holIsoAt hc h (L.hol (c 0))).unique
      ((L.diff _).hasFDerivAt.comp_hasDerivAt _ der)]
  ext i j
  exact (ez.wild δ (qz.qmorphAt _) ((L.qmorph.qmorphAt _).entry i j)).trans
    (chart_entry ez.holIsoAt (L.hol _) (δ ∘ z (c 0)) i j)

def lie := fderiv ℂ L.R 1

lemma dleft (A X : Mat s.n) :
    fderiv ℂ L.R A (X * A) = L.lie X * L.R A := by
  let f (t : ℂ) := 1 + t • X
  have h : HasDerivAt f X 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℂ)).smul_const X).const_add 1
  have e : f 0 = 1 := by simp [f]
  have a := (L.diff _).hasFDerivAt.comp_hasDerivAt _ (h.mul_const A)
  have b := ((L.diff _).hasFDerivAt.comp_hasDerivAt _ h).mul_const (L.R A)
  simp only [Function.comp_def,map_mul,e,one_mul] at a b
  exact a.unique b

lemma dright (A X : Mat s.n) :
    fderiv ℂ L.R A (A * X) = L.R A * L.lie X := by
  let f (t : ℂ) := 1 + t • X
  have h : HasDerivAt f X 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℂ)).smul_const X).const_add 1
  have e : f 0 = 1 := by simp [f]
  have a := (L.diff _).hasFDerivAt.comp_hasDerivAt _ (h.const_mul A)
  have b := ((L.diff _).hasFDerivAt.comp_hasDerivAt _ h).const_mul (L.R A)
  simp only [Function.comp_def,map_mul,e,mul_one] at a b
  exact a.unique b

lemma act_matrix (δ : CDer) (A X Y : Mat s.n) :
    (ms δ (L.lie X) (L.lie Y)).act (L.R A) =
      fderiv ℂ L.R A ((ms δ X Y).act A) := by
  rw [ms_act,ms_act,map_sub,map_add,L.chain,L.dleft,L.dright]

lemma coefficientDeriv {X I : Type} [TopologicalSpace X] [Plots X] [Fintype I] {z : X → I → ℂ}
    {x : X} {e : X → Mat s.n} (hz : HolIsoAt z x) (he : HolAt e x)
    (δ : CDer) (β : X → Mat s.n) :
    matrixDeriv z δ (L.lie ∘ β) 0 (L.R ∘ e) x =
      fderiv ℂ L.R (e x) (matrixDeriv z δ β 0 e x) := by
  obtain ⟨c,rfl,hc,h⟩ := curve hz (δ ∘ z x)
  rw [matrixDeriv,matrixDeriv,PurePeriod.coefficientDeriv,PurePeriod.coefficientDeriv,map_sub,
    (along hz hc h ((L.hol _).comp he)).unique
      ((L.diff _).hasFDerivAt.comp_hasDerivAt _ (along hz hc h he))]
  have a := L.act_matrix δ (e (c 0)) (β (c 0)) 0
  rw [map_zero] at a
  exact congrArg (· - _) a

lemma lie_line {d} {X : Mat s.n}
    (hx : ∀ p v, v ∈ s.F d p → X *ᵥ v ∈ s.F d p)
    {v} (hv : v ∈ L.line d) :
    L.lie X *ᵥ v ∈ L.line d := by
  let f (t : ℂ) := 1 + t • X
  have h : HasDerivAt f X 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℂ)).smul_const X).const_add 1
  have e : f 0 = 1 := by simp [f]
  have tn : Tendsto (slope (L.R ∘ f) 0) (𝓝[≠] 0) (𝓝 (L.lie X)) := by
    simpa only [lie,e] using! ((L.diff _).hasFDerivAt.comp_hasDerivAt _ h).tendsto_slope
  have u : ∀ᶠ t in 𝓝 (0:ℂ), IsUnit (f t) := by
    simp only [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact (show Continuous f from by unfold f; fun_prop).matrix_det.continuousAt.eventually_ne (by simp [e])
  apply (L.line d).closed_of_finiteDimensional.mem_of_tendsto
    (((show Continuous (fun M : Mat L.m => M *ᵥ v) from by fun_prop).tendsto _).comp tn)
  filter_upwards [u.filter_mono nhdsWithin_le_nhds] with t ut
  have push : Spec.push (f t) (s.F d) = s.F d := by
    refine push_eq_of_maps ut (fun _ => le_rfl) fun p w hw => ?_
    unfold f
    rw [add_mulVec,one_mulVec,smul_mulVec]
    exact add_mem hw (Submodule.smul_mem _ _ (hx p w hw))
  rw [Function.comp_apply,slope_def_module,Function.comp_apply,Function.comp_apply,e,map_one,
      smul_mulVec,sub_mulVec,one_mulVec]
  exact Submodule.smul_mem _ _ (sub_mem (show _ ∈ L.flagSpace (s.F d) from by
    rw [← push]; exact (L.mem_move_iff (s.color d) ut).mpr hv) hv)

end FlagLine
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
