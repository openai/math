module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Triple


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

variable {S : Scene ι T} {C : Type*} [Category* C] [Abelian C] {L A B : Finset ι}

namespace Triple

variable (X : Triple S C L A B)
variable {x a b i j k : ι} {F : List (Edge ι)}

abbrev coArm (hi : i ∈ B) (ha : a ∈ A) := (X.coeval.cap hi).t ha

/-- Lift to the evaluation pair on an (a,i) edge. Both the
L-subtuple and the i-component are used. -/
def refineArm (hi : i ∈ B) (ha : a ∈ A) :
    On [(a,i)] X.joint.tuple ((X.tip.row hi).v ha) :=
  ((X.ev hi).atRow ha).lift (.one X.la ha i)
    ((X.coArm hi ha).pre X.jointLeft)
    ((X.joint.leg (Finset.mem_union_right _ hi)).more .nil)
    (by
      intro x hx F e f
      have g := Scene.Covers.guard (X.lab hx ha hi) f e
      rw [On.pre_ar, PosSys.Cap.arm, On.pre_ar,
        Category.assoc, (X.co hi ha).map_leg_assoc, X.snake hi ha hx F f e g,
        X.joint.res_leg_assoc Finset.subset_union_left hx,
        X.joint.law _ _ _ _ g]
      rfl)

@[reassoc]
lemma refineArm_short (hi : i ∈ B) (ha : a ∈ A) (e : S.Covers F [(a,i)]) :
    (X.refineArm hi ha).ar F e ≫ ((X.ev hi).atRow ha).short.ar F .nil =
      X.jointLeft.ar F .nil ≫ (X.coArm hi ha).ar F e :=
  ((X.ev hi).atRow ha).lift_short _ _ _ _ e

@[reassoc]
lemma refineArm_top (hi : i ∈ B) (ha : a ∈ A) (e : S.Covers F [(a,i)]) :
    (X.refineArm hi ha).ar F e ≫ ((X.ev hi).atRow ha).top.ar F .nil =
      (X.joint.leg (Finset.mem_union_right _ hi)).ar F .nil :=
  ((X.ev hi).atRow ha).lift_top _ _ _ _ e

/-- Refined coevaluation over the evaluation tip. -/
abbrev refined : Coeval X.tip (PosSys.const X.joint.tuple X.right.guard) where
  cap hi :=
    { t := X.refineArm hi
      guard := fun ha hb lt => X.aab ha hb lt hi
      tri := fun ha hb lt _ e f g => by
        have ee := Scene.Covers.guard (X.aab ha hb lt hi) .head .tail
        apply On.tri (g.cons f) .tail ee .head
        apply ((X.ev hi).atRow ha).ext (.two X.la ha hb lt.ne _ _)
        · rw [Category.assoc, (X.ev hi).transport_short, refineArm_short_assoc,
            (X.coeval.cap hi).tri ha hb lt _ ee .tail .head, refineArm_short]
        · rw [Category.assoc, (X.ev hi).transport_top, refineArm_top_assoc, refineArm_top]
          exact Category.comp_id _ }
  guard := X.abb
  mix hi hj ij ha _ e f g := by
    have ee := Scene.Covers.guard (X.abb hi hj ij ha) .tail .head
    apply On.square (e.cons f) .tail .head .head ee
    apply ((X.ev hj).atRow ha).ext (X.outside hi ha _ _)
    · rw [Category.assoc, Category.assoc, (X.transition hi hj ij).v_short, refineArm_short_assoc,
        X.coeval.mix hi hj ij ha _ .head .tail ee, refineArm_short]
      simp [PosSys.const]
    · rw [Category.assoc, Category.assoc, (X.transition hi hj ij).v_top,
        refineArm_top_assoc, refineArm_top, X.joint.law _ _ ij _ .head]
      exact (Category.id_comp _).symm

abbrev d' : On [] X.joint.tuple X.refined.pair.tuple := X.refined.fwd
abbrev beta' : On [] X.tip.base.tuple X.refined.pair.tuple := X.refined.back

abbrev forget : Coeval.Link [] X.refined X.coeval where
  sub := Finset.Subset.refl _
  outIn := .nil
  out := .nil
  base := X.project
  roof :=
    { v := fun _ => X.jointLeft
      sq := fun _ _ _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  arm hi ha _ _ e := by
    rw [NegSys.Cap.arm, NegSys.Cap.arm, On.post_ar, On.post_ar, Category.assoc,
      (X.ev hi).short.map_leg, refineArm_short_assoc]

abbrev gamma : On [] X.refined.pair.tuple X.coeval.pair.tuple :=
  X.forget.pair.map .nil

@[reassoc]
lemma beta_gamma : X.beta'.hom ≫ X.gamma.hom = X.alpha.hom ≫ X.beta.hom :=
  X.forget.back .refl

@[reassoc]
lemma d_gamma : X.d'.hom ≫ X.gamma.hom = X.jointLeft.hom ≫ X.d.hom :=
  X.forget.emit X.jointLeft
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm) .refl

/-- Map from refined coevaluation pair to the B-cell:
descend from both legs, with agreement by `refineArm_top`. -/
def extRow (hi : i ∈ B) : On [] (X.refined.pair.v hi) (X.right.v hi) :=
  (X.refined.atRow hi).desc .nil (X.contract.v hi)
    (X.joint.leg (Finset.mem_union_right _ hi)) (by
      intro a ha F _ e
      rw [NegSys.Cap.arm, On.post_ar, Category.assoc, (X.ev hi).fwd_leg, refineArm_top])

@[reassoc]
lemma extRow_short (hi : i ∈ B) (F : List (Edge ι)) :
    (X.refined.atRow hi).short.ar F .nil ≫ (X.extRow hi).ar F .nil =
      (X.contract.v hi).ar F .nil :=
  (X.refined.atRow hi).desc_short _ _ _ _ _

@[reassoc]
lemma extRow_top (hi : i ∈ B) (F : List (Edge ι)) :
    (X.refined.atRow hi).top.ar F .nil ≫ (X.extRow hi).ar F .nil =
      (X.joint.leg (Finset.mem_union_right _ hi)).ar F .nil :=
  (X.refined.atRow hi).desc_top _ _ _ _ _

abbrev extend : PosSys.Hom [] X.refined.pair X.right where
  v := X.extRow
  sq hi hj ij _ _ e := by
    apply On.square e .nil .refl .refl .nil
    apply (X.refined.atRow hi).ext (.one X.ab hi _)
    · rw [extRow_short_assoc, X.refined.transport_short_assoc, extRow_short]
      exact X.contract.sq hi hj ij _ .nil .refl
    · rw [extRow_top_assoc, X.refined.transport_top_assoc, extRow_top,
        X.joint.law _ _ ij _ .refl]
      exact (Category.id_comp _).symm

abbrev ell : On [] X.refined.pair.tuple X.right.tuple :=
  X.extend.map .nil

@[reassoc]
lemma beta_ell : X.beta'.hom ≫ X.ell.hom = X.e.hom := by
  suffices X.beta'.ar [] .nil ≫ X.ell.ar [] .nil = X.e.ar [] .nil from this
  apply X.right.ext .nil
  intro i hi
  rw [Category.assoc, X.extend.map_leg, X.refined.short.map_leg_assoc, extRow_short, X.contract.map_leg]

@[reassoc]
lemma d_ell : X.d'.hom ≫ X.ell.hom = X.jointRight.hom := by
  suffices X.d'.ar [] .nil ≫ X.ell.ar [] .nil = X.jointRight.ar [] .nil from this
  apply X.right.ext .nil
  intro i hi
  rw [Category.assoc, X.extend.map_leg, X.refined.fwd_leg_assoc, extRow_top,
    X.joint.res_leg Finset.subset_union_right]

lemma relation_of_iso {D : Type*} [Category* D] (M : (T ⥤ C) ⥤ D)
    (ha : IsIso (M.map X.alpha.hom)) (hb : IsIso (M.map X.beta.hom))
    (hr : IsIso (M.map X.beta'.hom)) {U : D}
    (y : U ⟶ M.obj X.joint.tuple.obj)
    (z : U ⟶ M.obj X.tip.base.tuple.obj)
    (h : y ≫ M.map X.jointLeft.hom ≫ M.map X.d.hom =
      z ≫ M.map X.alpha.hom ≫ M.map X.beta.hom) :
    y ≫ M.map X.jointRight.hom = z ≫ M.map X.e.hom := by
  have t : IsIso (M.map X.gamma.hom) := by
    have hc : IsIso (M.map X.beta'.hom ≫ M.map X.gamma.hom) := by
      rw [← M.map_comp, beta_gamma, M.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_left (M.map X.beta'.hom) _
  have p : y ≫ M.map X.d'.hom = z ≫ M.map X.beta'.hom := by
    rw [← cancel_mono (M.map X.gamma.hom), Category.assoc, Category.assoc,
      ← M.map_comp, ← M.map_comp, d_gamma, beta_gamma, M.map_comp, M.map_comp]
    exact h
  rw [← d_ell, ← beta_ell, M.map_comp, M.map_comp, ← Category.assoc, p, Category.assoc]

end Triple

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
