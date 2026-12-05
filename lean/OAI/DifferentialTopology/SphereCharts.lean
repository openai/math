module

public import OAI.DifferentialTopology.StereographicCharts

/-! Coordinates on a sphere associated to an orthogonal splitting of its ambient space. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

namespace OrthogonalSplit

variable {E F G : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable (p : OrthogonalSplit E F G)
      {x : unitSphere E} {y : unitSphere F×G}

lemma pair_ne_zero (a : unitSphere F×G) :
    p.equiv.symm (a.1.val, a.2) ≠ 0 := by
 intro e
 have := congrArg (fun q => (p.equiv q).1) e
 simp [a.1.ne] at this

/-- Hemisphere with pole space F. Normalized join. -/
def productChart (a : unitSphere F×G) : unitSphere E :=
   normalize (z := p.equiv.symm (a.1.val, a.2)) (p.pair_ne_zero a)

lemma lin_productChart (a : unitSphere F×G) :
    p.equiv (p.productChart a).val =
      ‖p.equiv.symm (a.1.val, a.2)‖⁻¹ • (a.1.val, a.2) := by
 simp [productChart, normalize]

lemma productChart_first (a : unitSphere F×G) :
    (p.equiv (p.productChart a).val).1 ≠ 0 := by
 simp [lin_productChart, p.pair_ne_zero a, a.1.ne]

def inverseProductChart [Nonempty (unitSphere F)] (x : unitSphere E) : unitSphere F×G :=
 (radialDirection (p.equiv x.val).1,‖(p.equiv x.val).1‖⁻¹ • (p.equiv x.val).2)

@[simp] lemma un_productChart [Nonempty (unitSphere F)] (a : unitSphere F×G) :
    p.inverseProductChart (p.productChart a) = a := by
 have h : 0<‖p.equiv.symm (a.1.val, a.2)‖⁻¹ := inv_pos_of_pos (norm_pos_iff.mpr (p.pair_ne_zero _))
 rw[inverseProductChart, p.lin_productChart]
 simp only [Prod.smul_fst, Prod.smul_snd]
 rw[radialDirection_smul h, radialDirection_at, norm_smul, a.1.unit, mul_one, Real.norm_of_nonneg h.le, inv_smul_smul₀ h.ne']

lemma productChart_radialDirection [Nonempty (unitSphere E)] (a : unitSphere F×G) :
    p.productChart a = radialDirection (p.equiv.symm (a.1.val, a.2)) := Subtype.ext (radialDirection_val (p.pair_ne_zero _) |>.symm)

lemma productChart_un [Nonempty (unitSphere F)] (n : (p.equiv x.val).1 ≠ 0) :
    p.productChart (p.inverseProductChart x) = x := by
 have : Nonempty (unitSphere E) := ⟨x⟩
 have h : 0<‖(p.equiv x.val).1‖⁻¹ := by positivity
 simp only [inverseProductChart, p.productChart_radialDirection]
 rw [radialDirection_val n]
 change radialDirection (p.equiv.symm (‖(p.equiv x.val).1‖⁻¹ • p.equiv x.val)) = _
 rw [map_smul, radialDirection_smul h, p.equiv.symm_apply_apply, radialDirection_at]

lemma range_productChart :
    range p.productChart = {x|(p.equiv x.val).1 ≠ 0} := by
 ext u; refine ⟨by rintro ⟨a, rfl⟩; exact p.productChart_first _, ?_⟩
 intro e
 have : Nonempty (unitSphere F) := ⟨normalize e⟩
 exact ⟨_, p.productChart_un e⟩

@[fun_prop] lemma smoothAt_productChart (a : unitSphere F×G) :
    SmoothAt p.productChart a := by
 have : Nonempty (unitSphere E) := ⟨p.productChart a⟩
 rw[show p.productChart = _ from funext p.productChart_radialDirection]
 have n := p.pair_ne_zero a
 fun_prop

@[fun_prop] lemma smoothAt_inverseProductChart [Nonempty (unitSphere F)] (n : (p.equiv x.val).1 ≠ 0) :
    SmoothAt p.inverseProductChart x := by unfold inverseProductChart; fun_prop (disch := positivity)

lemma inverseGerms_productChart [Nonempty (unitSphere F)] (a : unitSphere F×G) :
    InverseGerms p.productChart p.inverseProductChart a := by
 refine ⟨⟨p.smoothAt_productChart a, p.smoothAt_inverseProductChart (p.productChart_first _), Eventually.of_forall p.un_productChart⟩, ?_⟩
 exact ((show Continuous (fun u : unitSphere E => (p.equiv u.val).1) by fun_prop).continuousAt.eventually
    (eventually_ne_nhds (p.productChart_first _))).mono fun _ h => p.productChart_un h

lemma productChart_inj : Injective p.productChart := by
 intro a b
 have : Nonempty (unitSphere F) := ⟨a.1⟩
 exact (show LeftInverse p.inverseProductChart p.productChart from p.un_productChart).injective (a₁ := a) (a₂ := b)

lemma diffeoOn_productChart : DiffeoOn p.productChart univ := ⟨
 fun x _ => by have : Nonempty (unitSphere F) := ⟨x.1⟩; exact (p.inverseGerms_productChart _).localDiffeoAt,
 p.productChart_inj.injOn⟩

lemma productChart_swap {t : ℝ} (n : 0<t) (u : unitSphere F) (v : unitSphere G) :
    p.productChart (u, t • v.val) = p.swap.productChart (v, t⁻¹ • u.val) := by
 have : Nonempty (unitSphere E) := ⟨p.productChart (u, 0)⟩
 rw[p.swap.productChart_radialDirection, p.lin_swap_symm,←radialDirection_smul n, p.productChart_radialDirection, ←map_smul]
 simp [smul_inv_smul₀ n.ne']

end OrthogonalSplit
end DifferentialTopology

end

end

end OAI
