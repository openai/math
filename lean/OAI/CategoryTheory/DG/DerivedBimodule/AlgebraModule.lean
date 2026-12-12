import OAI.CategoryTheory.DG.DGModule.ExternalTensor

/-!
Bar homology tests maps of algebra-module pairs with varying base algebra.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

abbrev AlgebraModule := TotalRepOver Morita.DGAlgebra.asCategory

variable {X Y Z : AlgebraModule}

def module (X : AlgebraModule) : Morita.LeftModule X.base :=
  Morita.Bimodule.fromLeft X.rep.toLeftModule X.rep.unit

def moduleMapOver (f : X ⟶ Y) : BimoduleMapOver f.base (.id _) (module X) (module Y) where
  app i _ := f.app i
  left a x := f.hom.linear a x
  right {i _ _} x b := (f.app i).map_smul x (b : ℂ)

def barHom (f : X ⟶ Y) (R : Morita.RightModule Y.base) :
    Morita.BimoduleMap (R.resR f.base ⊚ module X) (R ⊚ module Y) :=
  ((BimoduleMapOver.res R (.id _) f.base).horiz (moduleMapOver f)).cut

def mapBarH (f : X ⟶ Y) (R : Morita.RightModule Y.base) :
    Morita.CohomologyMap ((R.resR f.base ⊚ module X).c () ()) ((R ⊚ module Y).c () ()) :=
  (barHom f R).mapCohomology

def IndependentBelow {ι : Type*} [Fintype ι] {X : ι → AlgebraModule}
    (f : ∀ i, X i ⟶ Y) (R : Morita.RightModule Y.base) (n : ℤ) : Prop :=
  ∀ g, totalDegree g < n →
    ∀ x : ∀ i, (R.resR (f i).base ⊚ module (X i)).cohomology () (),
      (∀ i, Morita.Homogeneous g (x i)) → (∑ i, mapBarH (f i) R (x i)) = 0 → ∀ i, x i = 0

lemma mapBarH_barPair (f : X ⟶ Y) (R : Morita.RightModule Y.base)
    (x : (R.resR f.base).cohomology () ()) (y : (module X).cohomology () ()) :
    mapBarH f R (x ⋈ y) = (show R.cohomology () () from x) ⋈ (moduleMapOver f).classMap y := by
  let p := BimoduleMapOver.res R (.id _) f.base
  have e : p.classMap x = (show R.cohomology () () from x) :=
    Morita.BimoduleMap.id_h (P := R) (i := ()) (j := ()) x
  have h := p.horiz_barPair (moduleMapOver f) x y
  rw [e] at h
  exact h

lemma classMap_vert {A B C D E F : Morita.DGAlgebra} {f : A ⟶ C} {g : B ⟶ D}
    {f' : C ⟶ E} {g' : D ⟶ F}
    {P : Morita.Bimodule A B} {P' : Morita.Bimodule C D} {P'' : Morita.Bimodule E F}
    (p : BimoduleMapOver f g P P') (p' : BimoduleMapOver f' g' P' P'') (x : P.cohomology () ()) :
    (p.vert p').classMap x = p'.classMap (p.classMap x) := by
  obtain ⟨_, _, rfl⟩ := (P.c ..).surj x
  rfl

lemma mapBarH_comp (f : X ⟶ Y) (g : Y ⟶ Z) (R : Morita.RightModule Z.base)
    (x : (R.resR (f ≫ g).base ⊚ module X).cohomology () ()) :
    mapBarH (f ≫ g) R x = mapBarH g R (mapBarH f (R.resR g.base) x) := by
  let p := BimoduleMapOver.res (R.resR g.base) (.id _) f.base
  let q := BimoduleMapOver.res R (.id _) g.base
  change ((p.vert q).horiz ((moduleMapOver f).vert (moduleMapOver g))).classMap x = _
  rw [BimoduleMapOver.vert_horiz]
  exact classMap_vert _ _ _

end

end OAI.CategoryTheory.DG.DerivedBimodule

/-! ## Homotopical properties of the hall of modules -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

namespace AlgebraModule

abbrev algebra : AlgebraModule ⥤ Morita.DGAlgebra := TotalRepOver.π _

def underlyingComplex : AlgebraModule ⥤ Cochain where
  obj X := X.rep.C ()
  map f := f.app ()
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y Z : AlgebraModule}

lemma underlyingComplex_ext {f g : X ⟶ Y} (hb : algebra.map f = algebra.map g)
    (h : underlyingComplex.map f = underlyingComplex.map g) : f = g :=
  TotalRepOver.hom_ext hb (fun _ => heq_of_eq h)

private lemma tests (f : X ⟶ Y) :
    WeakEq f.base ∧ WeakEq f.hom ↔ WeakEq (algebra.map f) ∧ WeakEq (underlyingComplex.map f) :=
  ⟨fun h => ⟨h.1, h.2 ()⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

instance : Relative (TotalRepOver Morita.DGAlgebra.asCategory) where
  weakEq _ _ f := WeakEq f.base ∧ WeakEq f.hom
  iso f _ := (tests f).mpr ⟨WeakEq.iso _, WeakEq.iso _⟩
  three := {
    comp_mem := by
      intro X Y Z f g hf hg
      obtain ⟨a, b⟩ := (tests f).mp hf
      obtain ⟨c, d⟩ := (tests g).mp hg
      exact (tests _).mpr ⟨a.comp c, b.comp d⟩
    of_postcomp := by
      intro X Y Z f g hg hfg
      obtain ⟨a, b⟩ := (tests g).mp hg
      obtain ⟨c, d⟩ := (tests _).mp hfg
      exact (tests _).mpr ⟨a.left.mp c, b.left.mp d⟩
    of_precomp := by
      intro X Y Z f g hf hfg
      obtain ⟨a, b⟩ := (tests f).mp hf
      obtain ⟨c, d⟩ := (tests _).mp hfg
      exact (tests _).mpr ⟨a.right.mp c, b.right.mp d⟩ }

theorem weakEq_iff (f : X ⟶ Y) : WeakEq f ↔ WeakEq f.base ∧ WeakEq f.hom := .rfl

theorem weakEq (f : X ⟶ Y) :
    WeakEq f ↔ WeakEq (algebra.map f) ∧ WeakEq (underlyingComplex.map f) :=
  tests f

theorem homotopical_algebra : Homotopical algebra := fun _ _ f h => ((weakEq f).mp h).1

end AlgebraModule

end

end OAI.CategoryTheory.DG.DerivedBimodule
