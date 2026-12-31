module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinearDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Linearity of the pair equation
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

variable {ι E F : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma smooth {y : YData E} (h : YHas 4 y) (x : X 3) :
    CAt 2 y.1 x ∧ CAt 1 y.2 x :=
  ⟨(h.1.contDiff (k := 2) (by norm_num)).contDiffAt,
    (h.2.contDiff (k := 1) (by norm_num)).contDiffAt⟩

lemma WP.spatial_sub (p : WP) {y z : YData E} (hy : YHas 4 y) (hz : YHas 4 z) (x : X 3) :
    p.spatial (y-z) x = p.spatial y x - p.spatial z x := by
  obtain ⟨a, b⟩ := smooth hy x
  obtain ⟨c, d⟩ := smooth hz x
  change p.spatial ((fun w => y.1 w - z.1 w), (fun w => y.2 w - z.2 w)) x = _
  simp only [spatial, pds_sub [_, _] a c, pd_sub _ b.diff1 d.diff1, smul_sub,
    Finset.sum_sub_distrib]
  exact sub_add_sub_comm ..

private lemma spatial_map (p : Coeff ι) {y : YData (ι → E)}
    (hy : YHas 4 y) (x : X 3) (L : E →L[ℝ] F) :
    p.spatial (y.mapVal L) x = L ∘ (p.spatial y x) := by
  obtain ⟨a, b⟩ := smooth hy x
  let T := ContinuousLinearMap.piMap (fun _ : ι => L)
  let z : YData (ι → F) := ((fun w => T (y.1 w)), (fun w => T (y.2 w)))
  have eq : z.jet x = fun i => T (y.jet x i) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact pd_clm j T (a.differentiableAt (by norm_num))
  have low : p.lower (z.jet x) = T (p.lower (y.jet x)) := by
    rw [eq]
    exact p.lower_clm L _
  change p.spatial z x = T (p.spatial y x)
  rw [Coeff.spatial, Coeff.spatial, low]
  simp only [z, WP.spatial, pds_clm T [_, _] a, pd_clm _ T b.diff1, map_add, map_sum, map_smul]

variable {A : LinearEq ι} {y z f g : ℝ → YData (ι → E)} {I : Set ℝ}

/-- Transform pair equation by applying the same linear map to every component
(e.g., for complexification). -/
lemma LinearEq.pairEq.mapVal (h : A.pairEq f y I) (hy : YPath 4 I y)
    (L : E →L[ℝ] F) :
    A.pairEq (fun t => (f t).mapVal L) (fun t => (y t).mapVal L) I := by
  intro t ht x
  let T := ContinuousLinearMap.piMap (fun _ : ι => L)
  convert! (T.prodMap T).hasFDerivAt.comp_hasDerivWithinAt t (h t ht x) using 1
  change (T ((y t).2 x) + T ((f t).1 x),
    (slice A t x).spatial _ _ + T ((f t).2 x)) = (T (_+_), T (_+_))
  rw [map_add, map_add, spatial_map _ (hy.has t ht)]
  rfl

lemma LinearEq.pairEq.sub (h : A.pairEq f y I) (k : A.pairEq g z I)
    (hy : YPath 4 I y) (hz : YPath 4 I z) :
    A.pairEq (f-g) (y-z) I := by
  intro t ht x
  have diff : A.spatial t (y t - z t) = A.spatial t (y t) - A.spatial t (z t) := by
    have a := hy.has t ht
    have b := hz.has t ht
    refine Prod.ext rfl (funext fun w => ?_)
    let c := slice A t w
    change c.spatial (y t - z t) w = c.spatial (y t) w - c.spatial (z t) w
    rw [Coeff.spatial, Coeff.spatial, Coeff.spatial, WP.spatial_sub _ a b,
      a.jet_sub b (by decide), Pi.sub_apply, sub_eq_add_neg (YData.jet _ _) _,
      Coeff.lower_add, Coeff.lower_neg, ← sub_eq_add_neg, sub_add_sub_comm]
  rw [Pi.sub_apply, Pi.sub_apply, diff, sub_add_sub_comm]
  exact (h t ht x).sub (k t ht x)

lemma LinearEq.pairEq.add (h : A.pairEq f y I) (k : A.pairEq g z I)
    (hy : YPath 4 I y) (hz : YPath 4 I z) :
    A.pairEq (f+g) (y+z) I := by
  have neg : A.pairEq (-g) (-z) I := k.mapVal hz (-ContinuousLinearMap.id ℝ E)
  simpa using h.sub neg hy hz.neg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
