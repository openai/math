import OAI.CategoryTheory.DG.MarkedComparison
import OAI.CategoryTheory.DG.MoritaBicategory

/-!
A scalar endomorphism criterion forces two comparisons of a marked arrow to differ by a common
scalar.
-/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory Category
open DG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {P P' : Morita.Bimodule A B} {Q : Morita.Bimodule B C}

namespace BigradedDG.Morita.Bimodule

/-- Scalar on a kernel. -/
def scale (P : Morita.Bimodule A B) (c : ℂ) : P ⟶ P :=
  ⟨{
    f j i := {
      map := c • LinearMap.id
      preservesDegree := fun _ _ h => Submodule.smul_mem _ _ h
      comm := fun x => (map_smul (P.underlying.C j i).cx.d c x).symm
    }
    left_natural := fun i j k x y => (map_smul ((P.underlying.leftAct i j k).e x) c y).symm
    right_natural := fun i j k x y => (map_smul ((P.underlying.rightAct i j k).e.flip y) c x).symm
  }⟩

theorem scale_app (P : Morita.Bimodule A B) (c : ℂ) (i j x) :
    (scale P c).app i j x = c • x := rfl

theorem scale_comm (f : DerivedHom P P') (c : ℂ) :
    f ≫ ho (scale P' c) = ho (scale P c) ≫ f := by
  refine Ho.naturality (𝟭 _) (𝟭 _) (fun P => ho (scale P c)) ?_ f
  intro _ _ g
  change ho g ≫ ho _ = ho _ ≫ ho g
  rw [← ho_comp, ← ho_comp]
  refine congrArg ho (app_ext fun _ _ _ => ?_)
  simp only [comp_app, scale_app]
  exact (CochainMap.map_smul ..).symm

end BigradedDG.Morita.Bimodule
open BigradedDG.Morita.Bimodule

namespace DG.DerivedHom

theorem scalarEnd_fiberH (c : ℂ) {i j} (x : P.cohomology i j) :
    fiberH (ho (scale P c)) x = c • x := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  rw [fiberH_ho, Morita.BimoduleMap.cl]
  exact Cochain.cl_smul (P.c i j) _ c

theorem scalarEnd_append (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (c : ℂ) :
    append (ho (scale P c)) Q = ho (scale (P ⊚ Q) c) := by
  rw [append_ho]
  refine congrArg ho (app_ext fun i k x => ?_)
  induction x using wordInduction P Q with
  | zero => simp [CochainMap.map_zero]
  | add => simp [CochainMap.map_add, *]
  | word =>
    rw [barMap_word, scale_app, id_app, map_smul, LinearMap.smul_apply, scale_app]

theorem scalarEnd_prepend (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (c : ℂ) :
    prepend P (ho (scale Q c)) = ho (scale (P ⊚ Q) c) := by
  rw [prepend_ho]
  refine congrArg ho (app_ext fun i k x => ?_)
  induction x using wordInduction P Q with
  | zero => simp [CochainMap.map_zero]
  | add => simp [CochainMap.map_add, *]
  | word => rw [barMap_word,scale_app,id_app,map_smul,scale_app]

theorem scalarEnd_ext {c d : ℂ}
    (h : ∀ i j (x : P.cohomology i j), c • x = d • x) :
    ho (scale P c) = ho (scale P d) := by
  by_cases e : c = d
  · rw [e]
  have w : WeakEq (scale P 0) := by
    intro i j
    rw [quasi_iff_total]
    have a (x : P.cohomology i j) : x = 0 :=
      (smul_eq_zero.mp (show (c-d) • x = 0 by rw [sub_smul, h, sub_self])).resolve_left
        (sub_ne_zero.mpr e)
    exact ⟨fun {x y} _ => (a x).trans (a y).symm,
      fun _ => ⟨0, (a _).trans (a _).symm⟩⟩
  rw [← cancel_mono w.isoHo.hom, WeakEq.isoHo_hom, ← ho_comp, ← ho_comp]
  refine congrArg ho (app_ext fun i j x => ?_)
  simp only [comp_app, scale_app, zero_smul]

end DG.DerivedHom

namespace DG

def ScalarEnd (P : Morita.Bimodule A B) : Prop :=
  ∀ u : DerivedHom P P, ∃ c : ℂ, u = ho (scale P c)

theorem ScalarEnd.transfer {M N : Type} {D : Morita.IndexedCategory M}
    {E : Morita.IndexedCategory N} {R : Morita.Bimodule D E}
    (f : DerivedHom P P → DerivedHom R R) (sc : ∀ c, f (ho (scale P c)) = ho (scale R c))
    (bij : Function.Bijective f) :
    ScalarEnd P ↔ ScalarEnd R := by
  constructor
  · intro h v
    obtain ⟨u, rfl⟩ := bij.surjective v
    obtain ⟨c, rfl⟩ := h u
    exact ⟨c, sc c⟩
  · intro h u
    obtain ⟨c, e⟩ := h (f u)
    exact ⟨c, bij.injective (e.trans (sc c).symm)⟩

structure CoherentScalarEnd (P : Morita.Bimodule A B) : Prop where
  liftsCones : LiftsCones P P
  scalar : ScalarEnd P

theorem ScalarEnd.detectedOnCohomology (h : ScalarEnd P) : DetectedOnCohomology P P := by
  intro u v e
  obtain ⟨c, rfl⟩ := h u
  obtain ⟨d, rfl⟩ := h v
  exact DerivedHom.scalarEnd_ext
    (fun i j x => by rw [← DerivedHom.scalarEnd_fiberH, e, DerivedHom.scalarEnd_fiberH])

theorem CoherentScalarEnd.iso (h : CoherentScalarEnd P) (e : Ho.of P ≅ Ho.of P') :
    CoherentScalarEnd P' := by
  refine ⟨h.liftsCones.iso e e, ?_⟩
  intro v
  obtain ⟨c, t⟩ := h.scalar (e.hom ≫ v ≫ e.inv)
  refine ⟨c, ?_⟩
  rw [← cancel_epi e.hom, scale_comm, ← t]
  simp

namespace MarkedDG

variable {X Y : MarkedDG} {a b : X ⟶ Y}

/-- End-discreteness + scalar test on an enhancement. -/
def CoherentScalar (a : X ⟶ Y) : Prop := CoherentScalarEnd a.rep.bimodule

theorem CoherentScalar.coherentEnd (h : CoherentScalar a) : CoherentEnd a :=
  ⟨h.1, h.2.detectedOnCohomology⟩

theorem CoherentScalar.comparison (h : CoherentScalar a) {p} (e : Comparison a b p) :
    CoherentScalar b :=
  CoherentScalarEnd.iso h e.models.some

theorem coherentScalar_marked {f} (F : Morita.QuasiFunctor A B f) :
    CoherentScalar F.markedMap ↔ CoherentScalarEnd F.bimodule := by
  obtain ⟨k⟩ := marked_eq.mp (rep_marked F.markedMap)
  exact ⟨fun h => CoherentScalarEnd.iso h k.eqv.derivedIso,
    fun h => h.iso k.eqv.derivedIso.symm⟩

/-- If two enhanced isos out of an `CoherentScalar`, differ by one scalar across all marks.
First state the loop version. -/
theorem CoherentScalar.scalar_loop (h : CoherentScalar a) {p} (e : Comparison a a p) :
    ∃ c : ℂ, ∀ i, (p i : ArrowMonoid Y.dg) = ArrowMonoid.tag (c • Y.dg.one (a.obj i)) := by
  obtain ⟨r, t, ⟨v⟩⟩ := e
  obtain ⟨c, g⟩ := h.2 v.eqv.derivedHom
  refine ⟨c, fun i => ?_⟩
  rw [← t, ArrowUnit.val_ofIso]
  refine congrArg ArrowMonoid.tag ((a.rep.universal i _).injective ?_)
  rw [map_smul, Morita.rightAction_one, ← v.app, ← Morita.Zigzag.derivedHom_cohomology, g,
      DerivedHom.scalarEnd_fiberH]

/-- Ratios of enhanced isos are scalar across all marks. -/
theorem CoherentScalar.proportional (h : CoherentScalar a) {p q} (e : Comparison a b p)
    (f : Comparison a b q) :
    ∃ c : ℂ, ∀ i (x : Y.dg.cohomHom (a.obj i) (b.obj i)),
      (q i : ArrowMonoid Y.dg) = ArrowMonoid.tag x → (p i : ArrowMonoid Y.dg) =
        ArrowMonoid.tag (c • x) := by
  obtain ⟨c, r⟩ := h.scalar_loop (e.trans f.symm)
  refine ⟨c, fun i x hx => ?_⟩
  calc
    _ = (((p * q⁻¹) i : ArrowUnit Y.dg) : ArrowMonoid Y.dg) * (q i : ArrowMonoid Y.dg) := by
      rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    _ = _ := by rw [r,hx,← ArrowMonoid.tag_mul,map_smul,Morita.cohomComp_id]

namespace CoherentScalar

def PureDegreeZero (X : Cochain) : Prop :=
  ∀ d (x : Morita.Cohomology X), Morita.Homogeneous d x → x ≠ 0 → d.1 = 0

/-- Scalar test on a family. No end enhancement needed here. -/
def Simple (a : X ⟶ Y) (g : I → X.Obj) : Prop :=
  ∀ u : ∀ i, Y.dg.cohomHom (a.obj (g i)) (a.obj (g i)),
    (∀ i, Morita.Homogeneous 0 (u i)) →
    (∀ i j (x : X.dg.cohomHom (g i) (g j)), u j ⋄ a.map x = a.map x ⋄ u i) →
    ∃ c : ℂ, ∀ i, u i = c • Y.dg.one _

class Rules : Prop where
  pre_iff {X Y Z : MarkedDG} {f : X ⟶ Y} (ff : QuasiFullyFaithful f)
      (gen : Y.dg.bundled.Generates f.obj) (b : Y ⟶ Z) :
    CoherentScalar (f ≫ b) ↔ CoherentScalar b
  post_iff {X Y Z : MarkedDG} (a : X ⟶ Y) {f : Y ⟶ Z} (ff : QuasiFullyFaithful f) :
    CoherentScalar (a ≫ f) ↔ CoherentScalar a
  of_simple {X Y : MarkedDG} {a : X ⟶ Y} {I : Type} {g : I → X.Obj}
      (gen : X.dg.bundled.Generates g)
      (src : ∀ i j, PureDegreeZero (X.dg.homComplex (g i) (g j)))
      (dst : ∀ i j, PureDegreeZero (Y.dg.homComplex (a.obj (g i)) (a.obj (g j))))
      (scalar : Simple a g) : CoherentScalar a

export Rules (pre_iff post_iff of_simple)

end CoherentScalar
end MarkedDG
end DG

end

end OAI.CategoryTheory
