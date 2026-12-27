module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BiPrimitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SeeSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion

/-! # Néron–Severi

On an AV line bundles algebraically equivalent to zero are precisely
those with trivial cross bundle; NS as isomorphism classes modulo this.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open BSD.Common CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K]

abbrev NS (A : AV K) := A.space.Pics ⧸ A.crossCls.ker

namespace NS

def cl (A : AV K) : A.space.Pics →+ NS A :=
  QuotientAddGroup.mk' _

lemma cl_surjective (A : AV K) : Function.Surjective (cl A) :=
  QuotientAddGroup.mk'_surjective _

lemma cl_eq_zero (A : AV K) (p) :
    cl A p = 0 ↔ A.crossCls p = 0 :=
  QuotientAddGroup.eq_zero_iff _

/-- Connected to zero by a family over an integral base. -/
def Family (A : AV K) (p : A.space.Pics) : Prop :=
  ∃ Z : Sch K, AlgebraicGeometry.IsIntegral Z.scheme.left ∧
    LocallyOfFiniteType Z.scheme.hom ∧
    ∃ (zero one : Z.Const) (q : (A.space.prod Z).Pics),
      (zero.right _).pullCls q = 0 ∧ (one.right _).pullCls q = p

section Cube

open GS Var

variable {A : AV K} {Z X : Sch K} (q : (A.space.prod Z).Pics)

private def atZ (x : A.Var X) (z : X ⟶ Z) :=
  (Sch.prodLift x.mor z).pullCls q

private def cross (x y : A.Var X) (z : X ⟶ Z) :=
  atZ q (x+y) z - atZ q x z - atZ q y z + atZ q 0 z


variable {Y : Sch K}

private lemma pull_atZ (x : A.Var X) (z : X ⟶ Z) (u : Y ⟶ X) :
    u.pullCls (atZ q x z) = atZ q (precomp u x) (u ≫ z) :=
  Sch.pullCls_pullCls u _ _

private lemma pull_cross (x y : A.Var X) (z : X ⟶ Z) (u : Y ⟶ X) :
    u.pullCls (cross q x y z) =
      cross q (precomp u x) (precomp u y) (u ≫ z) := by
  simp [cross, pull_atZ]

private lemma atZ_const (x : A.Var X) (z : Z.Const) :
    atZ q x (z.hom X) = x.pullCls ((z.right _).pullCls q) :=
  (Sch.pullCls_pullCls x.mor (z.right _) q).symm

private lemma cross_const (x y : A.Var X) (z : Z.Const) :
    cross q x y (z.hom X) = pairCls x y (A.crossCls ((z.right _).pullCls q)) := by
  rw [cross, pair_cross, atZ_const, atZ_const, atZ_const, atZ_const]


theorem zero_of_family {p} (h : Family A p) : cl A p = 0 := by
  obtain ⟨Z, _, _, c, d, q, hq, rfl⟩ := h
  let T := A.space.prod Z
  let f := (Sch.prodSnd A.space Z).scheme
  have : Smooth f.left := Sch.prodSnd_prop _ inferInstance
  have : GeometricallyIntegral f.left := Sch.prodSnd_prop _ inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian Z.scheme.hom
  have : AlgebraicGeometry.IsIntegral T.scheme.left :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian f.left
  have : LocallyOfFiniteType T.scheme.hom := by
    rw [← Over.w f]
    infer_instance
  let x := Var.fst A.toGS T
  let y := precomp (Sch.prodSnd A.space T) (Var.fst A.toGS Z)
  let z := Sch.prodSnd A.space T ≫ Sch.prodSnd A.space Z
  have main : cross q x y z = 0 := by
    apply A.seeSaw.cube A.seeSaw.scalars _ A.originConst A.originConst c
    · rw [pull_cross]
      change cross q 0 _ _ = 0
      rw [cross, zero_add]
      abel
    · rw [pull_cross]
      change cross q _ 0 _ = 0
      rw [cross, add_zero]
      abel
    · rw [pull_cross]
      change cross q _ _ (c.hom _) = 0
      rw [cross_const, hq, map_zero, map_zero]
  let u := Sch.cross (𝟙 A.space) (d.right A.space)
  have := congrArg u.pullCls main
  rw [map_zero, pull_cross] at this
  change cross q (Var.fst ..) (Var.snd ..) (d.hom _) = 0 at this
  rw [cross_const, pairCls_fst_snd] at this
  exact (cl_eq_zero ..).mpr this


theorem zero_iff (A : AV K) (p) :
    cl A p = 0 ↔ Family A p := by
  refine ⟨fun h => ?_,zero_of_family⟩
  have hp : A.Primitive p := by
    intro X a b
    have := pair_cross p a b
    rw [(cl_eq_zero ..).mp h, map_zero, zero_pullCls_local] at this
    linear_combination (norm := abel) -this
  obtain ⟨y, rfl⟩ := A.poincare_complete.surj hp
  exact ⟨A.dual.space, A.dual.integral_space, inferInstance,
    .of (0 : A.dual.pts K), .of y, A.poincare.line.cl, map_zero A.poincare.pointClass, rfl⟩

end Cube


/-! ## Base change -/

variable {L M : Type} [Field L] [Field M]

def bc (A : AV K) (i : K →+* L) :
    NS A →+ NS (A.bc i) :=
  QuotientAddGroup.map _ _ (A.space.bcCls i) (by
    intro p (hp : A.crossCls p = 0)
    change (A.toGS.bc i).crossCls _ = 0
    erw [← GS.bc_cross, hp, map_zero])

lemma bc_cl (A : AV K) (i : K →+* L) (p) :
    bc A i (cl A p) = cl (A.bc i) (A.space.bcCls i p) :=
  rfl

def bcAlong (A : AV K) {i : K →+* L} {k : K →+* M} (j : L →+* M)
    (h : j.comp i = k) :
    NS (A.bc i) →+ NS (A.bc k) := by
  subst k
  exact bc (A.bc i) j

end NS

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
