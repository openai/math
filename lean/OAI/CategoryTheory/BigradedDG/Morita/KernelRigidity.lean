import OAI.CategoryTheory.BigradedDG.Morita.Adjunction
import OAI.CategoryTheory.BigradedDG.Morita.KernelRefinement

/-!
Representation of basepoint endomorphisms by a kernel is stable under composition at either end.
-/

/-! ## Rigidity, and a criterion for a projector -/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG DG.DerivedHom _root_.CategoryTheory Function
open OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : PointedCategory}
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
variable {i : I} {j : J} {k : K}

namespace KernelClass
section Raw

def RepresentsBasepointEnd {P : Morita.Bimodule A B} (t : P.cohomology i j) : Prop :=
  ∀ f : DerivedHom P P, fiberH f t = t → IsIso f

private lemma RepresentsBasepointEnd.test {P Q R : Morita.Bimodule A B}
    {s : P.cohomology i j} {t : Q.cohomology i j} {u : R.cohomology i j}
      (h : RepresentsBasepointEnd t)
    (a : DerivedHom Q P) [IsIso a] (ha : fiberH a t = s)
    (b : DerivedHom R Q) [IsIso b] (hb : fiberH b u = t)
    (f : DerivedHom P R) (hf : fiberH f s = u) :
    IsIso f := by
  have := h (a ≫ f ≫ b) (by rw [fiberH_comp, ha, fiberH_comp, hf, hb])
  have : IsIso (f ≫ b) := IsIso.of_isIso_comp_left a _
  exact IsIso.of_isIso_comp_right f b

/-- Prepending a full kernel, with injectivity on marks. -/
lemma RepresentsBasepointEnd.prepend {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
    {t : P.cohomology i j} {s : Q.cohomology j k} (h : RepresentsBasepointEnd s)
    (inj : Injective fun x : Q.cohomology j k => t ⋈ x)
    (surj : Surjective fun f : DerivedHom Q Q => DerivedHom.prepend P f) :
    RepresentsBasepointEnd (t ⋈ s) := by
  intro f m
  obtain ⟨f, rfl⟩ := surj f
  rw [prepend_barPair] at m
  have := h f (inj m)
  infer_instance

lemma RepresentsBasepointEnd.append {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
    {t : P.cohomology i j} {s : Q.cohomology j k} (h : RepresentsBasepointEnd t)
    (inj : Injective fun x : P.cohomology i j => x ⋈ s)
    (surj : Surjective fun f : DerivedHom P P => DerivedHom.append f Q) :
    RepresentsBasepointEnd (t ⋈ s) := by
  intro f m
  obtain ⟨f, rfl⟩ := surj f
  rw [append_barPair] at m
  have := h f (inj m)
  infer_instance

end Raw

def Rigid (c : KernelClass X Y) : Prop :=
  ∀ (P Q : PointedBimodule X.A Y.A X.basepoint Y.basepoint),
    P.kernelClass = c → Q.kernelClass = c →
    ∀ f : DerivedHom P.bimodule Q.bimodule, fiberH f P.point = Q.point → IsIso f

lemma Rigid.test {P Q : Morita.Bimodule A B} {t : P.cohomology i j} {s : Q.cohomology i j}
    {c : KernelClass (atObject A i) (atObject B j)} (h : c.Rigid)
    (gt : Homogeneous 0 t) (gs : Homogeneous 0 s)
    (p : (PointedBimodule.mk P t gt).kernelClass = c) (q : (PointedBimodule.mk Q s gs).kernelClass =
        c)
    (f : DerivedHom P Q) (hf : fiberH f t = s) :
    IsIso f :=
  h _ _ p q f hf

lemma rigid_iff {P : PointedBimodule A B i j} :
    P.kernelClass.Rigid ↔ RepresentsBasepointEnd P.point := by
  refine ⟨fun h => h P P rfl rfl, ?_⟩
  intro h Q R q r
  obtain ⟨a⟩ := eq_iff.mp q.symm
  obtain ⟨b⟩ := eq_iff.mp r
  exact h.test a.map.derivedHom ((a.map.derivedHom_cohomology _).trans a.map_point)
    b.map.derivedHom ((b.map.derivedHom_cohomology _).trans b.map_point)

lemma Rigid.test_zig {P Q : Morita.Bimodule A B} {t : P.cohomology i j} {s : Q.cohomology i j}
    {c : KernelClass (atObject A i) (atObject B j)} (h : c.Rigid)
    (gt : Homogeneous 0 t) (gs : Homogeneous 0 s)
    (p : (PointedBimodule.mk P t gt).kernelClass = c) (q : (PointedBimodule.mk Q s gs).kernelClass =
        c)
    (f : DerivedMap P Q) (hf : f.cohomMap t = s) (i j) :
    Bijective (f.cohomMap (i := i) (j := j)) := by
  have := h.test gt gs p q f.derivedHom ((f.derivedHom_cohomology _).trans hf)
  rw [← funext f.derivedHom_cohomology]
  exact fiberH_bijective _ _ _

lemma Rigid.projector {c : KernelClass X X} (h : c.Rigid)
    (sq : c ≫ᶜ c = c) (unit : unit X ≪ᶜ c) :
    c.Projector := by
  induction c using ind with | pt P =>
  obtain ⟨u⟩ := refines_iff.mp unit
  have g : Homogeneous 0 (X.A.diagonalUnit X.basepoint) := X.A.one_degree X.basepoint
  have m : u.map.cohomMap (X.A.diagonalUnit X.basepoint) = P.point := u.map_point
  refine ⟨P, rfl, u, ?_, ?_⟩

  · exact h.test_zig (P.point_degree.barPairing_zero g)
      (P.point_degree.barPairing_zero P.point_degree)
      (compose_unit P.kernelClass) sq (u.map.prepend P.bimodule)
      ((u.map.prepend_barPairing _ _).trans (congrArg (P.point ⋈ ·) m))
  · exact h.test_zig (g.barPairing_zero P.point_degree)
      (P.point_degree.barPairing_zero P.point_degree)
      (unit_compose P.kernelClass) sq (u.map.append P.bimodule)
      ((u.map.append_barPairing _ _).trans (congrArg (· ⋈ P.point) m))

lemma rigid_unit (A : Morita.DGAlgebra) : (unit (alg A)).Rigid := by
  rw [unit, rigid_iff]
  change RepresentsBasepointEnd (A.diagonalUnit ())
  intro f m
  apply isIso_of_fiberH
  rintro ⟨⟩ ⟨⟩
  have e (x : A.diagonal.cohomology () ()) : fiberH f x = x := by
    let y : A.cohomHom () () := x
    have z : A.diagonalUnit () ◁ y = x := id_cohomComp y
    rw [← z, fiberH_rightAct, m]
  rw [funext e]
  exact bijective_id

namespace Rigid

open PointedFunctor (kernel_pointedFunctor rightAdjoint_pointedFunctor fullyFaithful_pointedFunctor)

variable {f : I → J} {F : QuasiFunctor A B f} (r : RightAdjoint F)

lemma append_kernel {c : KernelClass X Y} (h : c.Rigid)
    {v : PointedFunctor Y Z} (ff : v.FullyFaithful) :
    (c ≫ᶜ v.kernel).Rigid := by
  induction c using KernelClass.ind with | pt P =>
  induction v using PointedFunctor.ind with | ofPointedQuasiFunctor S a G =>
  rw [fullyFaithful_pointedFunctor] at ff
  rw [kernel_pointedFunctor, ← comp_eq, rigid_iff]
  rw [rigid_iff] at h
  exact h.append ((ff.corep Y.basepoint).barPairing_bij P.bimodule X.basepoint).injective
    (ff.append_bijective P.bimodule P.bimodule).surjective

private lemma representsBasepoint_rightAdjoint_kernel (ff : F.FullyFaithful)
    (P : Morita.Bimodule A C) {s : P.cohomology i k}
    (h : RepresentsBasepointEnd s) :
    RepresentsBasepointEnd (r.generator i ⋈ s) := by
  have := r.leftAdj_unit_iso (C := C) ff
  exact h.prepend (r.enter_bij_left ff P i k).injective
    (r.leftAdj.fullyFaithfulLOfIsIsoUnit.map_bijective (Ho.of P) _).surjective

attribute [local irreducible] QuasiFunctor.rightAdjointData

lemma prepend_rightAdjoint {c : KernelClass X Z} (h : c.Rigid)
    {v : PointedFunctor X Y} (ff : v.FullyFaithful) :
    (v.rightAdjoint ≫ᶜ c).Rigid := by
  induction c using KernelClass.ind with | pt P =>
  induction v using PointedFunctor.ind with | ofPointedQuasiFunctor S a G =>
  rw [fullyFaithful_pointedFunctor] at ff
  rw [rightAdjoint_pointedFunctor G.rightAdjointData, ← comp_eq, rigid_iff]
  rw [rigid_iff] at h
  exact representsBasepoint_rightAdjoint_kernel G.rightAdjointData ff P.bimodule h

lemma counit_iso (h : (KernelClass.unit (atObject B (f i))).Rigid)
    (e : (F.pointed i).rightAdjoint ≫ᶜ (F.pointed i).kernel = KernelClass.unit _) :
    IsIso r.counit.derivedHom := by
  rw [rightAdjoint_pointedFunctor r, kernel_pointedFunctor] at e
  have t : Homogeneous 0 (B.diagonalUnit (f i)) := B.one_degree _
  exact h.test ((r.generator_gr i).barPairing_zero (F.degree_mark i)) t e rfl r.counit.derivedHom
    ((r.counit.derivedHom_cohomology _).trans (r.generator_contract i))

private lemma representsBasepoint_append_rightAdjoint (w : IsIso r.counit.derivedHom)
    (P : Morita.Bimodule C B) (s : P.cohomology k (f i)) (h : RepresentsBasepointEnd s) :
    RepresentsBasepointEnd (s ⋈ r.generator i) := by
  have hc : IsIso (r.rightAdj (C := C)).counit := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro X
    rw [r.rightAdj_counit]
    exact r.capRight_iso w _
  exact h.append (r.enter_bij P k i).injective
    (r.rightAdj.fullyFaithfulROfIsIsoCounit.map_bijective (Ho.of P) _).surjective

private lemma representsBasepoint_prepend_kernel (w : IsIso r.counit.derivedHom)
    (P : Morita.Bimodule B C) (s : P.cohomology (f i) k) (h : RepresentsBasepointEnd s) :
    RepresentsBasepointEnd (F.mark i ⋈ s) := by
  have hc : IsIso (r.leftAdj (C := C)).counit := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro X
    rw [r.leftAdj_counit]
    exact r.capLeft_iso w _
  exact h.prepend (F.barPairing_bij P i k).injective
    (r.leftAdj.fullyFaithfulROfIsIsoCounit.map_bijective (Ho.of P) _).surjective

lemma append_rightAdjoint {c : KernelClass X Z} (h : c.Rigid)
    {v : PointedFunctor Y Z} (hz : (KernelClass.unit Z).Rigid)
    (e : v.rightAdjoint ≫ᶜ v.kernel = KernelClass.unit _) :
    (c ≫ᶜ v.rightAdjoint).Rigid := by
  induction v using PointedFunctor.ind with | ofPointedQuasiFunctor S a G =>
  induction c using KernelClass.ind with | pt P =>
  rw [rightAdjoint_pointedFunctor G.rightAdjointData, ← comp_eq, rigid_iff]
  rw [rigid_iff] at h
  exact representsBasepoint_append_rightAdjoint G.rightAdjointData
    (counit_iso G.rightAdjointData hz e) P.bimodule _ h

lemma prepend_kernel {c : KernelClass Y Z} (h : c.Rigid)
    {v : PointedFunctor X Y} (hy : (KernelClass.unit Y).Rigid)
    (e : v.rightAdjoint ≫ᶜ v.kernel = KernelClass.unit _) :
    (v.kernel ≫ᶜ c).Rigid := by
  induction v using PointedFunctor.ind with | ofPointedQuasiFunctor S a G =>
  induction c using KernelClass.ind with | pt P =>
  rw [kernel_pointedFunctor, ← comp_eq, rigid_iff]
  rw [rigid_iff] at h
  exact representsBasepoint_prepend_kernel G.rightAdjointData (counit_iso G.rightAdjointData hy e)
    P.bimodule _ h

end Rigid

end KernelClass

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
