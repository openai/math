module

public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.AlgebraicGeometry.Langlands.Betti.An
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm
import OAI.AlgebraicGeometry.Langlands.Betti.An.AnLocal
import OAI.NumberTheory.Langlands.AG.Finite
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The two charts and overlap band -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

namespace Sphere

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space Topology Filter Function

abbrev P := Over.mk (Lyn.π (spec ℂ))
abbrev A := Over.mk (Bar.π (spec ℂ))

abbrev c (i) := Lyn.chart (spec ℂ) i
abbrev chart (i : Fin 2) : A ⟶ P := Over.homMk (c i) rfl

abbrev bandSpace := pb (c 0) (c 1)

abbrev l : bandSpace ⟶ A.left := pb.fst _ _
abbrev r : bandSpace ⟶ A.left := pb.snd _ _

lemma sq : IsPullback l r (c 0) (c 1) := pb.isPullback _ _

abbrev W := Over.mk (l ≫ A.hom)

abbrev left : W ⟶ A := Over.homMk l rfl

variable {R : CommAlgCat.{0} ℤ}

def powerAt (n : ℕ) (x : A.left R) : A.left R := (x.1,fun _ => x.2 () ^ n)

lemma overlap (x : bandSpace R) :
    x.val.1.1 = x.val.2.1 ∧ x.val.1.2 () * x.val.2.2 () = 1 :=
  (Lyn.chart_overlap (by decide) _ _).mp x.property

def power (n : ℕ) : bandSpace ⟶ bandSpace where
  app x := ⟨(powerAt n x.val.1,powerAt n x.val.2), by
    apply (Lyn.chart_overlap (by decide) _ _).mpr
    exact ⟨(overlap x).1,by simp [powerAt,← mul_pow,(overlap x).2]⟩⟩
  naturality φ x := by
    refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)) <;>
      exact funext fun _ => (map_pow φ.hom _ _).symm

lemma power_over (n) : power n ≫ W.hom = W.hom := rfl

def val (x : An A) : ℂ := x.val.2 ()
def put (z : ℂ) : An A := ⟨(𝟙 _,fun _ => z),rfl⟩

lemma put_val (x : An A) : put (val x) = x :=
  An.ext (Prod.ext x.over.symm (funext fun _ => rfl))

lemma continuous_val : Continuous val := by
  apply An.continuous_of_family
  rintro T _ p t ⟨A,x,v,h⟩
  apply ContinuousAt.congr (mem_of_mem_nhds h |>.2 (x.2 ()))
  exact h.mono fun _ hs => congrArg (fun y => y.2 ()) hs.1

lemma continuous_put : Continuous put := by
  let R := An.topRegular ℂ
  let b : complexTest ⟶ An.testAlg R Set.univ :=
    An.buildTest (fun _ => 𝟙 _) (fun _ _ _ => continuousAt_const)
  let z : An.testAlg R Set.univ := ⟨id, fun _ _ => continuousAt_id⟩
  exact continuous_iff_continuousAt.mpr fun _ =>
    (An.test_family (R := R) univ_mem (b, fun _ => z) (fun _ _ => rfl)).continuousAt

def home : An A ≃ₜ ℂ where
  toFun := val
  invFun := put
  left_inv := put_val
  right_inv _ := rfl
  continuous_toFun := continuous_val
  continuous_invFun := continuous_put

def enter (z : ℂ) (h : z ≠ 0) : An W where
  val := ⟨((put z).val,(put z⁻¹).val),
    (Lyn.chart_overlap (by decide) _ _).mpr ⟨rfl,mul_inv_cancel₀ h⟩⟩
  over := rfl

abbrev atUnit (z : ℂ) (h : z ≠ 0) : spec ℂ ⟶ bandSpace := (enter z h).hom

def coord : Gm.Section bandSpace :=
  .ofMul <| Units.mkOfMulEqOne
    (Gm.Func.pull l (Bar.T _)) (Gm.Func.pull r (Bar.T _))
    (Gm.Func.ext (fun _ x => (overlap x).2))

lemma pull_coord (n) : Gm.res (power n) coord = n • coord :=
  Gm.ext fun _ x => by
    rw [Gm.eval_res,map_nsmul]
    exact congrArg Additive.ofMul (Units.ext (Units.val_pow_eq_pow_val
      ((Gm.eval x) coord).toMul n).symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma read_coord (z h) :
    (Gm.eval (𝟙 complexTest) (Gm.res (atUnit z h) coord)).toMul.val = z := by
  rw [Gm.eval_res]
  unfold atUnit An.hom
  rw [ofPoint_id]
  rfl

variable [LynFacts]

lemma chart_open (i) : OpenImm (c i) := (Lyn.facts _).chart_open i

lemma open_l : OpenImm l := (chart_open 1).pb_fst _

lemma emb : IsOpenEmbedding (An.map left) :=
  An.open_embedding open_l

omit [LynFacts] in
lemma put_enter (z h) : An.map left (enter z h) = put z := rfl

lemma unit_power (n : ℕ) (z h) (e : z^n = (1 : ℂ)) :
    atUnit z h ≫ power n = atUnit 1 one_ne_zero := by
  let f : W ⟶ W := Over.homMk (power n) (power_over n)
  change (enter z h).hom ≫ f.left = _
  rw [← An.hom_map]
  apply congrArg An.hom
  apply emb.injective
  exact home.injective e

lemma conn : PreconnectedSpace (An W) := by
  let f (z : ℂ) := enter (Complex.exp z) (Complex.exp_ne_zero _)
  have c : Continuous f := emb.continuous_iff.mpr (continuous_put.comp Complex.continuous_exp)
  have surj : Surjective f := fun x => by
    let z := val (An.map left x)
    have h : z ≠ 0 := left_ne_zero_of_mul_eq_one (overlap x.val).2
    exact ⟨Complex.log z,emb.injective (home.injective (Complex.exp_log h))⟩
  exact ⟨Set.range_eq_univ.mpr surj ▸ isPreconnected_range c⟩

lemma schemeP : IsScheme P.left :=
  (Lyn.facts _).proper.finiteType.representable.scheme

lemma schemeA : IsScheme A.left :=
  letI : IsScheme (Lyn (spec ℂ)) := schemeP
  (chart_open 0).scheme

lemma schemeW : IsScheme W.left :=
  letI := schemeA
  open_l.scheme

end Sphere
end OAI.AlgebraicGeometry.Langlands.Betti.Nest
