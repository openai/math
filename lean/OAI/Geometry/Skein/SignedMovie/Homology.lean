import OAI.Geometry.Skein.Lee.MultilinearHomology

/-!
A filtered Lee cochain map induces a map on bigraded Khovanov homology. The Künneth equivalence
identifies tensor products of such maps with maps on disjoint unions.
-/

/-! ## Closed arrows -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov
open scoped BigOperators Matrix

/-- Lee matrix with quantum degree (filtration shift) `q`. -/
@[ext] structure FilteredMap (X Y : FilteredComplex) where
  shift : ℤ
  matrix : X.Matrices Y
  isFilteredMap : X.IsChainMap Y shift matrix

namespace FilteredMap

variable {W X Y Z : FilteredComplex}

def evaluate (l : Operation X Y) : FilteredMap X Y :=
  ⟨l.deg, l.eval Movie.EventMaps.standard,
    l.isMap _ Movie.EventMaps.correct⟩

def id (X : FilteredComplex) : FilteredMap X X := ⟨0, 1, X.one⟩

def thenMap (a : FilteredMap W X) (b : FilteredMap X Y) : FilteredMap W Y :=
  ⟨a.shift+b.shift, b.matrix*a.matrix, b.isFilteredMap.mul a.isFilteredMap⟩

def scale (c : ℂ) (a : FilteredMap X Y) : FilteredMap X Y :=
  ⟨a.shift, c • a.matrix,
    fun i j h => a.isFilteredMap.1 i j (right_ne_zero_of_smul (show c • _ ≠ _ from h)),
    by rw [Matrix.mul_smul, Matrix.smul_mul, a.isFilteredMap.2]⟩

def tensor (a : FilteredMap W X) (b : FilteredMap Y Z) : FilteredMap (W.tensor Y) (X.tensor Z) :=
  ⟨a.shift+b.shift, GradedBasis.gradedTensor 0 a.matrix b.matrix,
      a.isFilteredMap.tensor b.isFilteredMap⟩

@[simp] theorem evaluate_id : evaluate (.unit X) = id X := rfl

@[simp] theorem evaluate_thenMap (l : Operation X Y) (n : Operation Y Z) :
  evaluate (l.comp n) = (evaluate l).thenMap (evaluate n) := rfl

@[simp] theorem thenMap_shift (a : FilteredMap W X) (b : FilteredMap X Y) :
    (a.thenMap b).shift = a.shift+b.shift := rfl

@[simp] theorem tensor_shift (a : FilteredMap W X) (b : FilteredMap Y Z) :
    (a.tensor b).shift = a.shift+b.shift := rfl

@[simp] theorem id_thenMap (a : FilteredMap X Y) : (id X).thenMap a = a :=
  FilteredMap.ext (zero_add _) (Matrix.mul_one _)

@[simp] theorem thenMap_id (a : FilteredMap X Y) : a.thenMap (id Y) = a :=
  FilteredMap.ext (add_zero _) (Matrix.one_mul _)

@[simp] theorem scale_one (a : FilteredMap X Y) : a.scale 1 = a :=
  FilteredMap.ext rfl (one_smul ..)

theorem thenMap_scale (a : FilteredMap W X) (b : FilteredMap X Y) (c d : ℂ) :
    (a.scale c).thenMap (b.scale d) = (a.thenMap b).scale (c*d) := by
  refine FilteredMap.ext rfl ?_
  change d • b.matrix * (c • a.matrix) = (c*d) • _
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; rfl

theorem tensor_scale (a : FilteredMap W X) (b : FilteredMap Y Z) (c d : ℂ) :
    (a.scale c).tensor (b.scale d) = (a.tensor b).scale (c*d) := by
  refine FilteredMap.ext rfl <| Matrix.ext fun _ _ => ?_
  simp only [scale, tensor, GradedBasis.gradedTensor, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
  ring

/-- Equality of degrees, and filtered chain homotopy. -/
def Homotopic (a b : FilteredMap X Y) : Prop :=
  a.shift = b.shift ∧ X.Homotopic Y a.shift a.matrix b.matrix

instance : Setoid (FilteredMap X Y) where
  r := Homotopic
  iseqv := {
    refl a := ⟨rfl, .refl _⟩
    symm := by rintro a b ⟨d,h⟩; exact ⟨d.symm, d ▸ h.symm⟩
    trans := by rintro a b c ⟨d,h⟩ ⟨e,g⟩; exact ⟨d.trans e, h.trans (d.symm ▸ g)⟩
  }

variable {a b : FilteredMap W X} {c d : FilteredMap X Y}

theorem evaluate_homotopic {m n : Operation W X} (h : m.Homotopic n) : evaluate m ≈ evaluate n :=
  h _ Movie.EventMaps.correct

theorem matrix_homotopic (h : a ≈ b) : W.Homotopic X a.shift a.matrix b.matrix := h.2

theorem shift_eq (h : a ≈ b) : a.shift = b.shift := h.1

theorem homotopic_scale (s : ℂ) (p : a ≈ b) : a.scale s ≈ b.scale s := by
  obtain ⟨k, h, e⟩ := matrix_homotopic p
  exact ⟨p.1, s • k, fun i j n => h i j
    (right_ne_zero_of_smul (show s • _ ≠ _ from n)), by
      change s • _ - s • _ = _
      rw [← smul_sub, e, smul_add, Matrix.mul_smul, Matrix.smul_mul]⟩

/-- Ordinary special fiber action on chains. -/
abbrev associatedGraded (f : FilteredMap W X) : W.Matrices X :=
  W.gradedMatrix X f.shift f.matrix

@[simp] theorem associatedGraded_scale (u : ℂ) (a : FilteredMap W X) :
    (a.scale u).associatedGraded = u • a.associatedGraded :=
  GradedBasis.gradedPart_smul _ _ _ u _

abbrev gradedMap (a : FilteredMap W X) : W.Chains →ₗ[ℂ] X.Chains :=
  Matrix.mulVecLin a.associatedGraded

theorem gradedMap_cycle (a : FilteredMap W X) {t x} (h : W.Cycle t x) :
    X.Cycle (t+quantumShift a.shift) (a.gradedMap x) := a.isFilteredMap.cycle h

@[simp] theorem gradedMap_id (x : W.Chains) : (id W).gradedMap x = x := W.gradedMap_one _

@[simp] theorem gradedMap_thenMap (a : FilteredMap W X) (b : FilteredMap X Y) (x) :
    (a.thenMap b).gradedMap x = b.gradedMap (a.gradedMap x) :=
      b.isFilteredMap.compose a.isFilteredMap _

@[simp] theorem gradedMap_scale (u : ℂ) (a : FilteredMap W X) (x) :
    (a.scale u).gradedMap x = u • a.gradedMap x := by
  simp only [gradedMap, associatedGraded_scale, Matrix.mulVecLin_apply, Matrix.smul_mulVec]

@[simp] theorem gradedMap_tensor (a : FilteredMap W X) (b : FilteredMap Y Z) (x y) :
    (a.tensor b).gradedMap (W.pair Y x y) = X.pair Z (a.gradedMap x) (b.gradedMap y) :=
  a.isFilteredMap.pair b.isFilteredMap ..

end FilteredMap

end

end OAI.Geometry.Skein.SignedMovie

/-! The entire mixed complex homology fiber. -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov
open scoped DirectSum

abbrev HomologyPiece (X : FilteredComplex) (t : Bidegree) : Type := X.homology t

/-- Ordinary graded gl₂, at a representative. -/
abbrev Homology (X : FilteredComplex) := ⨁ t, HomologyPiece X t

namespace Homology
variable {X Y : FilteredComplex} {t s : Bidegree}

abbrev incl (X : FilteredComplex) (t) := DirectSum.lof ℂ Bidegree (HomologyPiece X) t

abbrev Homogeneous (t : Bidegree) (v : Homology X) : Prop :=
  v ∈ LinearMap.range (incl X t)

theorem homogeneous_incl (x : HomologyPiece X t) : Homogeneous t (incl X t x) := ⟨_, rfl⟩

theorem congr_incl {x : HomologyPiece X s} {y : HomologyPiece X t}
    (e : s = t) (h : x.val = y.val) :
    incl X s x = incl X t y := by subst e; rw [Subtype.ext h]

theorem hom_ext {N : Type*} [AddCommMonoid N] [Module ℂ N] {f g : Homology X →ₗ[ℂ] N}
    (h : ∀ t x (c : X.Cycle t x),
      f (incl X t ⟨X.cls x, X.mem_homology_iff.mpr ⟨x, c, rfl⟩⟩) =
      g (incl X t ⟨X.cls x, X.mem_homology_iff.mpr ⟨x,c,rfl⟩⟩)) : f = g := by
  apply DirectSum.linearMap_ext
  intro t; ext ⟨c, hc⟩
  obtain ⟨x, b, rfl⟩ := X.mem_homology_iff.mp hc
  exact h t x b

end Homology

namespace FilteredMap
open Homology

variable {X Y Z : FilteredComplex}

/-- Restricted map of slices on the ordinary homology groups. -/
def degreeMap (a : FilteredMap X Y) (t : Bidegree) :
    HomologyPiece X t →ₗ[ℂ] HomologyPiece Y (t+quantumShift a.shift) :=
  (a.isFilteredMap.map.domRestrict (X.homology t)).codRestrict (Y.homology _) fun x => by
    obtain ⟨u, h, e⟩ := X.mem_homology_iff.mp x.property
    exact Y.mem_homology_iff.mpr ⟨_, a.gradedMap_cycle h, by rw [LinearMap.domRestrict_apply, ←e]; rfl⟩

theorem degreeMap_class (a : FilteredMap X Y) (t : Bidegree) (x : HomologyPiece X t) {u}
    (e : x.val = X.cls u) :
    (a.degreeMap t x).val = Y.cls (a.gradedMap u) := by
  change a.isFilteredMap.map x.val = _
  rw [e]; rfl

/-- Induced map on the label. -/
def homologyMap (a : FilteredMap X Y) : Homology X →ₗ[ℂ] Homology Y :=
  DirectSum.toModule ℂ _ _ (fun t => (incl Y _).comp (a.degreeMap t))

theorem homologyMap_incl (a : FilteredMap X Y) (t) (x : HomologyPiece X t) :
    a.homologyMap (incl X t x) = incl Y _ (a.degreeMap t x) := by
  unfold homologyMap incl
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

theorem homogeneous_homologyMap (a : FilteredMap X Y) {t x} :
    Homogeneous t x → Homogeneous (t+quantumShift a.shift) (a.homologyMap x) := by
  rintro ⟨x, rfl⟩
  rw [homologyMap_incl]; exact homogeneous_incl _

@[simp] theorem homologyMap_id (X : FilteredComplex) : (id X).homologyMap = LinearMap.id := by
  refine hom_ext fun t x _ => ?_
  rw [homologyMap_incl, LinearMap.id_apply]
  exact congr_incl (add_zero _) ((degreeMap_class _ t _ (u := x) rfl).trans (by rw [gradedMap_id]))

@[simp] theorem homologyMap_thenMap (a : FilteredMap X Y) (b : FilteredMap Y Z) :
    (a.thenMap b).homologyMap = b.homologyMap.comp a.homologyMap := by
  refine hom_ext fun t x _ => ?_
  rw [LinearMap.comp_apply, homologyMap_incl, homologyMap_incl, homologyMap_incl]
  exact congr_incl (by rw [thenMap_shift, quantumShift_add, add_assoc])
    ((degreeMap_class _ t _ (u:=x) rfl).trans <| by rw [gradedMap_thenMap,b.degreeMap_class _ _ (a.degreeMap_class t _ rfl)])

@[simp] theorem homologyMap_scale (s : ℂ) (a : FilteredMap X Y) :
    (a.scale s).homologyMap = s • a.homologyMap := by
  refine hom_ext fun t x _ => ?_
  rw [LinearMap.smul_apply, homologyMap_incl, homologyMap_incl, ← map_smul (incl _ _)]
  exact congr_incl rfl ((degreeMap_class _ t _ (u := x) rfl).trans (by
    rw [gradedMap_scale, map_smul]
    exact rfl))

theorem homologyMap_eq {a b : FilteredMap X Y} (p : a ≈ b) : a.homologyMap = b.homologyMap := by
  refine hom_ext fun t x c => ?_
  rw [homologyMap_incl, homologyMap_incl]
  refine congr_incl (by rw [shift_eq p]) ?_
  change Y.cls (X.gradedMap Y _ _ x) = Y.cls (X.gradedMap Y _ _ x)
  rw [← shift_eq p]
  exact (matrix_homotopic p).cls c.2

end FilteredMap

namespace Homology
open Lee.Khovanov.FilteredComplex (unitComplex)

def unitClass : HomologyPiece unitComplex 0 :=
  ⟨_, unitComplex.mem_homology_iff.mpr ⟨_, FilteredComplex.vacuum_isCycle, rfl⟩⟩
/-- Vacuum 1 in the fiber of the empty word. -/
def unit : Homology unitComplex := incl _ _ unitClass

theorem homogeneous_unit : Homology.Homogeneous 0 unit := homogeneous_incl _

end Homology

end

end OAI.Geometry.Skein.SignedMovie

/-! ## Künneth for homology labels -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

open Lee Lee.Khovanov
open scoped DirectSum TensorProduct

namespace Homology
variable {X Y Z : FilteredComplex} {s t : Bidegree}

/-- Injection from homogeneous slices to total quotient. -/
def toTotal (X : FilteredComplex) : Homology X →ₗ[ℂ] X.ChainsModBoundaries :=
  DirectSum.toModule ℂ _ _ (fun t => (X.homology t).subtype)

@[simp] theorem toTotal_incl (t) (x : HomologyPiece X t) : toTotal X (incl X t x) = x.val :=
  DirectSum.toModule_lof ..

private def projectChain (X : FilteredComplex) (t : Bidegree) : X.Chains →ₗ[ℂ] X.Chains where
  toFun := X.component t
  map_add' _ _ := funext fun i => by by_cases h:X.degree i=t <;> simp [FilteredComplex.component,h]
  map_smul' _ _ := funext fun i => by by_cases h:X.degree i=t <;> simp [FilteredComplex.component,h]

def projectTotal (X : FilteredComplex) (t : Bidegree) :
    X.ChainsModBoundaries →ₗ[ℂ] X.ChainsModBoundaries :=
  (LinearMap.range X.differential).liftQ (X.cls.comp (projectChain X t)) fun _ ⟨x, h⟩ =>
    h ▸ show X.cls (X.component t (X.differential x)) = 0 by rw [X.component_D,X.cls_D]

@[simp] theorem projectTotal_toTotal (t) (u : Homology X) :
    projectTotal X t (toTotal X u) = (u t).val := by
  have : (projectTotal X t).comp (toTotal X) =
      (X.homology t).subtype.comp (DirectSum.component ℂ _ _ t) := by
    refine hom_ext fun s x c => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, toTotal_incl]
    change X.cls (X.component t x) = (X.homology t).subtype
      ((DirectSum.component ℂ _ _ t) (incl X s _))
    by_cases h : s = t
    · subst s; rw [X.component_get c.1, DirectSum.component.lof_self]; rfl
    rw [DirectSum.component.of, dite_eq_right h, map_zero]
    refine (congrArg X.cls ?_).trans (map_zero _)
    exact (funext fun i => by
      by_cases e : X.degree i = t
      · exact (ite_eq_left e).trans (c.1 i fun d => h (d.symm.trans e))
      exact ite_eq_right e)
  exact LinearMap.congr_fun this _

theorem toTotal_injective (X) : Function.Injective (toTotal X) :=
  fun x y h => DFinsupp.ext fun t =>
    Subtype.ext ((projectTotal_toTotal t x).symm.trans ((congrArg _ h).trans
          (projectTotal_toTotal t y)))

theorem exists_retraction (X) :
    ∃ g : X.ChainsModBoundaries →ₗ[ℂ] Homology X, g.comp (toTotal X) = LinearMap.id :=
  by
    have h := (@LinearMap.ker_eq_bot ℂ ℂ (Homology X) X.ChainsModBoundaries
      _ _ _ _ _ _ _ (toTotal X)).mpr (toTotal_injective X)
    exact LinearMap.exists_leftInverse_of_injective (K := ℂ) (V := Homology X)
      (V' := X.ChainsModBoundaries) (toTotal X) h

def ofTotal (X) := (exists_retraction X).choose

@[simp] theorem ofTotal_toTotal (x : Homology X) : ofTotal X (toTotal X x) = x :=
  LinearMap.congr_fun (exists_retraction X|>.choose_spec) _

/-- Inclusion of a **cycle class**. -/
abbrev cycleClass {X : FilteredComplex} (t) (x : X.Chains) (c : X.Cycle t x) :=
  incl X t ⟨_, X.mem_homology_iff.mpr ⟨x, c, rfl⟩⟩

@[simp] theorem toTotal_cycleClass (t x c) : toTotal X (cycleClass t x c) = X.cls x :=
  toTotal_incl ..

@[simp] theorem ofTotal_class {x} (c : X.Cycle t x) : ofTotal X (X.cls x) = cycleClass t x c := by
  conv => lhs; rw [←toTotal_cycleClass _ _ c, ofTotal_toTotal]

def project (X) : X.Chains →ₗ[ℂ] Homology X := (ofTotal X).comp X.cls

@[simp] theorem project_boundary (x : X.Chains) : project X (X.differential x) = 0 := by
  simp [project]

@[simp] theorem project_cycle {x} (c : X.Cycle t x) : project X x = cycleClass t x c :=
  ofTotal_class c

private lemma exists_degreeSection (X : FilteredComplex) (t : Bidegree) :
    ∃ j : HomologyPiece X t →ₗ[ℂ] X.Chains,
      ∀ x, X.cls (j x) = x.val ∧ X.Cycle t (j x) := by
  let f : X.cycles t →ₗ[ℂ] HomologyPiece X t :=
    (X.cls.comp (X.cycles t).subtype).codRestrict (X.homology t) fun x => X.mem_homology_iff.mpr ⟨_, x.property, rfl⟩
  have r : f.range = ⊤ := LinearMap.range_eq_top.mpr <| by
    intro x
    obtain ⟨u, c, h⟩ := X.mem_homology_iff.mp x.property
    exact ⟨⟨u, c⟩, Subtype.ext h⟩
  obtain ⟨g, h⟩ := LinearMap.exists_rightInverse_of_surjective f r
  exact ⟨(X.cycles t).subtype.comp g, fun x =>
    ⟨congrArg Subtype.val (LinearMap.congr_fun h x), (g x).property⟩⟩

def representative (X : FilteredComplex) : Homology X →ₗ[ℂ] X.Chains :=
  DirectSum.toModule ℂ _ _ fun t => (exists_degreeSection X t).choose

theorem representative_cycle (x : HomologyPiece X t) :
    X.Cycle t (representative X (incl X t x)) := by
  rw [representative, incl, DirectSum.toModule_lof]
  exact ((exists_degreeSection X t).choose_spec x).2

theorem class_representative (x : Homology X) : X.cls (representative X x) = toTotal X x := by
  have : X.cls.comp (representative X) = toTotal X := by
    apply DirectSum.linearMap_ext
    intro s
    apply LinearMap.ext; intro y
    simp only [LinearMap.comp_apply, representative, toTotal, DirectSum.toModule_lof]
    exact ((exists_degreeSection X s).choose_spec y).1
  exact LinearMap.congr_fun this _

abbrev basis (X : FilteredComplex) : Module.Basis X.Index ℂ X.Chains := Pi.basisFun ℂ X.Index

lemma homogeneous_basis (i : X.Index) : X.Homogeneous (X.degree i) (basis X i) := fun j e => by
  rw [basis, Pi.basisFun_apply, Pi.single_apply, ite_eq_right (fun h => e (congrArg _ h))]

lemma basis_pair (i : X.Index) (j : Y.Index) :
    basis (X.tensor Y) (i, j) = X.pair Y (basis X i) (basis Y j) := by
  ext ⟨a, b⟩
  change _ = _*_
  simp only [basis, Pi.basisFun_apply, Pi.single_apply, Prod.mk.injEq]; split_ifs <;> simp_all

def tensorChainEquiv (X Y : FilteredComplex) : X.Chains ⊗[ℂ] Y.Chains ≃ₗ[ℂ] (X.tensor Y).Chains :=
  ((basis X).tensorProduct (basis Y)).equiv (basis (X.tensor Y)) (.refl _)

@[simp] theorem tensorChainEquiv_tmul (x : X.Chains) (y : Y.Chains) :
    tensorChainEquiv X Y (x ⊗ₜ y) = X.pair Y x y := by
  have h : (tensorChainEquiv X Y).toLinearMap = TensorProduct.lift
      (LinearMap.mk₂ ℂ (X.pair Y)
        (X.pair_addL Y) (X.pair_smulL Y) (X.pair_addR Y) (X.pair_smulR Y)) := by
    refine ((basis X).tensorProduct (basis Y)).ext ?_
    intro ⟨i, j⟩
    rw [tensorChainEquiv, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Module.Basis.tensorProduct_apply, TensorProduct.lift.tmul]
    exact basis_pair ..
  rw [←LinearEquiv.coe_coe, h, TensorProduct.lift.tmul]
  rfl

def productMap (X Y : FilteredComplex) : Homology X ⊗[ℂ] Homology Y →ₗ[ℂ] Homology (X.tensor Y) :=
  (project _).comp ((tensorChainEquiv X Y).toLinearMap.comp (TensorProduct.map (representative X)
        (representative Y)))

@[simp] theorem productMap_tmul {x : X.Chains} {y : Y.Chains} (c : X.Cycle s x) (d : Y.Cycle t y) :
    productMap X Y (cycleClass s x c ⊗ₜ cycleClass t y d) =
    cycleClass (s+t) (X.pair Y x y) (c.pair d) := by
  simp only [productMap, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      tensorChainEquiv_tmul]
  rw [←project_cycle (c.pair d), project]
  simp only [LinearMap.comp_apply]
  have i := representative_cycle (X := X) (t := s) ⟨_, X.mem_homology_iff.mpr ⟨_, c, rfl⟩⟩
  have j := representative_cycle (X := Y) (t := t) ⟨_, Y.mem_homology_iff.mpr ⟨_, d, rfl⟩⟩
  exact congrArg _ ((FilteredComplex.pair_cls_homotopicL i c
        ((class_representative (cycleClass _ _ c)).trans (toTotal_cycleClass _ _ _)) j).trans
    (FilteredComplex.pair_cls_homotopicR c ((class_representative (cycleClass _ _ d)).trans (toTotal_cycleClass _ _ _))))

private def splitTotal (X Y : FilteredComplex) :
    (X.tensor Y).ChainsModBoundaries →ₗ[ℂ] Homology X ⊗[ℂ] Homology Y :=
  @Submodule.liftQ ℂ (X.tensor Y).Chains _ _ _ (LinearMap.range (X.tensor Y).differential)
    ℂ (Homology X ⊗[ℂ] Homology Y) _ (TensorProduct.addCommGroup (R := ℂ) (M := Homology X)
        (N := Homology Y)) _ (RingHom.id ℂ)
    ((TensorProduct.map (project X) (project Y)).comp (tensorChainEquiv X Y).symm.toLinearMap)
    <| by
      have h :
          ((TensorProduct.map (project X) (project Y)).comp
            (tensorChainEquiv X Y).symm.toLinearMap).comp (X.tensor Y).differential = 0 := by
        apply (basis _).ext
        intro ⟨i, j⟩
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [basis_pair i j, (homogeneous_basis i).dpair, ←tensorChainEquiv_tmul,
            ←tensorChainEquiv_tmul]
        simp [←tensorChainEquiv_tmul]
      rintro _ ⟨z, rfl⟩; exact LinearMap.congr_fun h z

def splitMap (X Y : FilteredComplex) :
    Homology (X.tensor Y) →ₗ[ℂ] Homology X ⊗[ℂ] Homology Y :=
  (splitTotal X Y).comp (toTotal _)

theorem splitMap_cycleClass {x : X.Chains} {y : Y.Chains} (c : X.Cycle s x) (d : Y.Cycle t y) :
    splitMap X Y (cycleClass _ _ (c.pair d)) = cycleClass s x c ⊗ₜ cycleClass t y d := by
  rw [splitMap, LinearMap.comp_apply, toTotal_cycleClass]
  change TensorProduct.map (project X) (project Y) ((tensorChainEquiv X Y).symm (X.pair Y x y)) = _
  rw [←tensorChainEquiv_tmul, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
    project_cycle c, project_cycle d]

theorem ext_tmul {N : Type*} [AddCommMonoid N] [Module ℂ N]
    {f g : Homology X ⊗[ℂ] Homology Y →ₗ[ℂ] N}
    (h : ∀ s t (x y) (c : X.Cycle s x) (d : Y.Cycle t y),
      f (cycleClass s x c ⊗ₜ cycleClass t y d) = g (cycleClass s x c ⊗ₜ cycleClass t y d)) : f = g := by
  apply TensorProduct.ext
  exact hom_ext fun s x c => hom_ext fun t y d => h _ _ _ _ c d

theorem leftInverse_productMap :
    Function.LeftInverse (splitMap X Y) (productMap X Y) := by
  have : (splitMap X Y).comp (productMap X Y) = LinearMap.id := by
    refine ext_tmul fun s t x y c d => ?_
    rw [LinearMap.comp_apply, productMap_tmul, splitMap_cycleClass, LinearMap.id_apply]
  exact LinearMap.congr_fun this

theorem ext_pair {N : Type*} [AddCommMonoid N] [Module ℂ N]
    {f g : Homology (X.tensor Y) →ₗ[ℂ] N}
    (h : ∀ s t (x y) (c : X.Cycle s x) (d : Y.Cycle t y),
      f (cycleClass _ _ (c.pair d)) = g (cycleClass _ _ (c.pair d))) : f = g := by
  refine hom_ext fun p z c => ?_
  let s' := ofTotal (X.tensor Y)
  let S := LinearMap.eqLocus (f.comp s') (g.comp s')
  have k := FilteredComplex.span_pairs X Y S p (fun s t x y a b _ =>
    show f (ofTotal _ _) = g (ofTotal _ _) by rw [ofTotal_class (a.pair b), h s t x y a b])
  have n : (X.tensor Y).cls z ∈ S :=
    k ((X.tensor Y).mem_homology_iff.mpr ⟨_, c, rfl⟩)
  change f (ofTotal _ _) = g (ofTotal _ _) at n
  rw [ofTotal_class c] at n; exact n

theorem rightInverse_productMap : Function.RightInverse (splitMap X Y) (productMap X Y) := by
  have h : (productMap X Y).comp (splitMap X Y) = LinearMap.id := by
    refine ext_pair fun s t x y c d => ?_
    rw [LinearMap.comp_apply, splitMap_cycleClass c d, productMap_tmul, LinearMap.id_apply]
  exact LinearMap.congr_fun h

def kunnethEquiv (X Y : FilteredComplex) :
    Homology X ⊗[ℂ] Homology Y ≃ₗ[ℂ] Homology (X.tensor Y) where
  __ := productMap X Y
  invFun := splitMap X Y
  left_inv := leftInverse_productMap
  right_inv := rightInverse_productMap

def pair (X Y : FilteredComplex) : Homology X →ₗ[ℂ] Homology Y →ₗ[ℂ] Homology (X.tensor Y) :=
  TensorProduct.curry (kunnethEquiv X Y).toLinearMap

theorem pair_cycleClass {x : X.Chains} {y : Y.Chains} (c : X.Cycle s x) (d : Y.Cycle t y) :
    Homology.pair X Y (cycleClass _ _ c) (cycleClass _ _ d) = cycleClass _ _ (c.pair d) :=
  productMap_tmul c d

theorem tmul_ne_zero {M N : Type*}
   [AddCommGroup M] [AddCommMonoid N] [Module ℂ M] [Module ℂ N]
   {x : M} {y : N} (h : x ≠ 0) (k : y ≠ 0) :
    x ⊗ₜ[ℂ] y ≠ 0 := by
  let p := LinearMap.toSpanSingleton ℂ _ x
  have e : p.ker = ⊥ := le_bot_iff.mp <| by
    intro u hu
    exact (smul_eq_zero.mp (show _ = _ from hu)).resolve_right h
  obtain ⟨g, z⟩ := LinearMap.exists_leftInverse_of_injective p e
  have s : g x = 1 := by
    simpa [p] using LinearMap.congr_fun z 1
  intro u
  exact k (by
    simpa [s] using congrArg
      (fun w => TensorProduct.lid ℂ N ((TensorProduct.map g LinearMap.id : _ →ₗ[ℂ] ℂ ⊗[ℂ] N) w)) u)

theorem pair_ne_zero {x : Homology X} {y : Homology Y}
    (h : x ≠ 0) (k : y ≠ 0) : Homology.pair X Y x y ≠ 0 :=
  fun z => (tmul_ne_zero (M := Homology X) h k) ((kunnethEquiv X Y).injective
      (z.trans (map_zero _).symm))

theorem exists_cycleClass {u : Homology X} (h : Homogeneous t u) :
    ∃ x, ∃ c : X.Cycle t x, u = cycleClass _ _ c := by
  obtain ⟨⟨v, i⟩, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := X.mem_homology_iff.mp i
  exact ⟨_,‹_›, rfl⟩

theorem homogeneous_pair {x : Homology X} {y : Homology Y}
    (h : Homogeneous t x) (k : Homogeneous s y) :
    Homogeneous (t+s) (Homology.pair X Y x y) := by
  obtain ⟨_, _, rfl⟩ := exists_cycleClass h
  obtain ⟨_, _, rfl⟩ := exists_cycleClass k
  rw [pair_cycleClass]
  exact homogeneous_incl _

theorem span_pairs {S : Submodule ℂ (Homology (X.tensor Y))}
    (h : ∀ s t x y, Homology.pair X Y (incl X s x) (incl Y t y) ∈ S) :
    S = ⊤ := by
  have e : ∀ p x, incl (X.tensor Y) p x ∈ S := by
    intro p x
    have k := FilteredComplex.span_pairs X Y (S.comap (ofTotal _)) p (fun s t x y c d _ =>
      show ofTotal _ _ ∈ S by rw [ofTotal_class (c.pair d),←pair_cycleClass c d]; exact h _ _ _ _)
    rw [←ofTotal_toTotal (incl (X.tensor Y) p x), toTotal_incl]
    exact k x.property
  refine top_unique fun z _ => DirectSum.induction_on z S.zero_mem e (fun _ _ => S.add_mem)

end Homology

namespace FilteredMap
open Homology

variable {W X Y Z : FilteredComplex}

@[simp] theorem homologyMap_cycleClass {t : Bidegree} (a : FilteredMap X Y) {x} (c : X.Cycle t x) :
    a.homologyMap (cycleClass _ _ c) = cycleClass _ _ (a.gradedMap_cycle c) :=
  homologyMap_incl ..

@[simp] theorem homologyMap_tensor (a : FilteredMap W X) (b : FilteredMap Y Z)
    (x : Homology W) (y : Homology Y) :
    (a.tensor b).homologyMap (Homology.pair W Y x y) = Homology.pair X Z (a.homologyMap x)
      (b.homologyMap y) := by
  have : (a.tensor b).homologyMap.comp (productMap _ _) =
      (productMap _ _).comp (TensorProduct.map a.homologyMap b.homologyMap) := by
    refine ext_tmul fun s t u v c d => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, productMap_tmul, homologyMap_cycleClass,
      TensorProduct.map_tmul, homologyMap_cycleClass, homologyMap_cycleClass, productMap_tmul]
    exact toTotal_injective _ (by rw [toTotal_cycleClass, toTotal_cycleClass, gradedMap_tensor])
  exact LinearMap.congr_fun this _

end FilteredMap

end

end OAI.Geometry.Skein.SignedMovie
