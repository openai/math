import OAI.Geometry.ExoticSphere.JetCharts.LocalizationSquare
import OAI.Geometry.ExoticSphere.JetCharts.RetractDescent

/-!
Tensoring coefficient maps with test modules detects vanishing and injectivity below a specified
degree.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetCharts.ModuleTests
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory Function

variable {A B C : Morita.DGAlgebra}

abbrev Representation (A : Morita.DGAlgebra) := DGModule A.toCategory

def bimodule (P : Representation A) : Morita.LeftModule A :=
  module ⟨A, P⟩

def algebraModule (P : Representation A) : AlgebraModule :=
  ⟨A, P⟩

/-- Underlying strict Hall arrow. -/
def CoefficientMap (f : A ⟶ B) (P : Representation A) (Q : Representation B) :=
  P ⟶ DGModule.restrict (Morita.DGAlgebra.asCategory.map f) Q

variable {f : A ⟶ B} {g : B ⟶ C} {P : Representation A} {Q : Representation B}
  {R : Representation C}

def pairMap (u : CoefficientMap f P Q) : algebraModule P ⟶ algebraModule Q := ⟨f, u⟩

def clipMap (u : CoefficientMap f P Q) : BimoduleMapOver f (.id _) (bimodule P) (bimodule Q) :=
  moduleMapOver (pairMap u)

abbrev bar (P : Representation A) (M : Morita.RightModule A) :=
  (M ⊚ bimodule P).c () ()

def read (u : CoefficientMap f P Q) (M : Morita.RightModule B) :
    Morita.CohomologyMap (bar P (M.resR f)) (bar Q M) :=
  DerivedBimodule.mapBarH (pairMap u) M

def comp (u : CoefficientMap f P Q) (v : CoefficientMap g Q R) :
    CoefficientMap (f ≫ g) P R :=
  (pairMap u ≫ pairMap v).hom

lemma pairMap_then (u : CoefficientMap f P Q) (v : CoefficientMap g Q R) :
    pairMap (comp u v) = pairMap u ≫ pairMap v := rfl

lemma read_then (u : CoefficientMap f P Q) (v : CoefficientMap g Q R) (M : Morita.RightModule C)
    (x : Morita.Cohomology (bar P (M.resR (f ≫ g)))) :
    read (comp u v) M x = read v M (read u (M.resR g) x) :=
  DerivedBimodule.mapBarH_comp (pairMap u) (pairMap v) M x

def bimoduleMap {P Q : Representation A} (u : CoefficientMap (𝟙 _) P Q) :
    bimodule P ⟶ bimodule Q :=
  (clipMap u).cut.asHom

def action {P Q : Representation A} (u : CoefficientMap (𝟙 _) P Q) (M : Morita.RightModule A) :
    Morita.CohomologyMap (bar P M) (bar Q M) :=
  read u M

lemma action_atH {P Q : Representation A} (u : CoefficientMap (𝟙 _) P Q)
    (M : Morita.RightModule A) :
    action u M = ModuleDescent.atH (Morita.Bimodule.barMap (𝟙 M) (bimoduleMap u)) := by rfl

def cls (u : CoefficientMap f P Q) :
    Morita.CohomologyMap ((bimodule P).c () ()) ((bimodule Q).c () ()) :=
  (clipMap u).classMap

lemma pairMap_injective {u v : CoefficientMap f P Q} (h : pairMap u = pairMap v) : u = v := by
  have k {x y : algebraModule P ⟶ algebraModule Q} (e : x = y) : HEq x.hom y.hom := by
    subst y
    rfl
  exact eq_of_heq (k h)

attribute [local irreducible] Morita.Bimodule.comp read
lemma read_square {P' : Representation A} {Q' : Representation B}
    {u : CoefficientMap f P Q} {v : CoefficientMap f P' Q'}
    {i : CoefficientMap (𝟙 _) P P'} {j : CoefficientMap (𝟙 _) Q Q'}
    (e : pairMap u ≫ pairMap j = pairMap i ≫ pairMap v)
    (M : Morita.RightModule B) (x : Morita.Cohomology (bar P (M.resR f))) :
    action j M (read u M x) = read v M (action i (M.resR f) x) := by
  let r : CoefficientMap f P Q' := comp i v
  unfold action
  have a := read_then u j M x
  have b := read_then i v M x
  have t : (show CoefficientMap f P Q' from comp u j) = r := pairMap_injective e
  exact a.symm.trans ((congrArg (fun w => read w M x) t).trans b)

attribute [local semireducible] Morita.Bimodule.comp read
lemma read_enter (u : CoefficientMap f P Q) (M : Morita.RightModule B)
    (x : (M.resR f).cohomology () ()) (y : (bimodule P).cohomology () ()) :
    read u M (x ⋈ y) = (show M.cohomology () () from x) ⋈ cls u y :=
  DerivedBimodule.mapBarH_barPair (pairMap u) M x y

lemma actsBijectively_read (u : CoefficientMap f P Q) :
    ActsBijectively (pairMap u) ↔ ∀ M, Bijective (read u M) := .rfl

attribute [local irreducible] Morita.Bimodule.comp read
def InjectiveBelow (u : CoefficientMap f P Q) (M : Morita.RightModule B) (d : ℤ) :=
  ∀ ⦃g⦄, totalDegree g < d → ∀ ⦃x⦄, Morita.Homogeneous g x → read u M x = 0 → x = 0

lemma InjectiveBelow.of_injective {u : CoefficientMap f P Q} {M d}
    (h : Injective (read u M)) : InjectiveBelow u M d :=
  fun _ _ _ _ t => h (t.trans (map_zero _).symm)

lemma InjectiveBelow.of_actsBijectively {u : CoefficientMap f P Q}
    (h : ActsBijectively (pairMap u)) (M : Morita.RightModule B) (d) : InjectiveBelow u M d :=
  .of_injective ((actsBijectively_read u).mp h M).1

lemma InjectiveBelow.trans {u : CoefficientMap f P Q} {v : CoefficientMap g Q R} {M d}
    (h : InjectiveBelow u (M.resR g) d) (k : InjectiveBelow v M d) :
    InjectiveBelow (comp u v) M d := by
  intro t l x gx z
  rw [read_then] at z
  exact h l gx (k l ((read u (M.resR g)).map_degree gx) z)

lemma InjectiveBelow.change {f' : A ⟶ B} {u : CoefficientMap f P Q} {v : CoefficientMap f' P Q}
    {M d}
    (h : InjectiveBelow u M d) (e : pairMap u = pairMap v) : InjectiveBelow v M d := by
  obtain rfl : f = f' := congrArg (fun z => z.base) e
  rwa [← pairMap_injective e]

variable {I : Type} [Fintype I] {k : I → (A ⟶ B)}
  {D : Morita.DGAlgebra} {W : I → Representation A}

/-- Joint low injection. -/
def VanishesBelow (v : ∀ i, CoefficientMap (k i) (W i) Q) (M : Morita.RightModule B) (d : ℤ) :=
  ∀ g, totalDegree g < d →
    ∀ x : ∀ i, Morita.Cohomology (bar (W i) (M.resR (k i))),
      (∀ i, Morita.Homogeneous g (x i)) → (∑ i, read (v i) M (x i)) = 0 → ∀ i, x i = 0

attribute [local semireducible] Morita.Bimodule.comp read
lemma vanishesBelow_pairMap (v : ∀ i, CoefficientMap (k i) (W i) Q) (M : Morita.RightModule B)
    (d : ℤ) :
    VanishesBelow v M d ↔ IndependentBelow (fun i => pairMap (v i)) M d := .rfl

attribute [local irreducible] Morita.Bimodule.comp read
lemma VanishesBelow.change {k' : I → (A ⟶ B)}
    {u : ∀ i, CoefficientMap (k i) (W i) Q}
    {v : ∀ i, CoefficientMap (k' i) (W i) Q} {M d}
    (h : VanishesBelow u M d) (e : ∀ i, pairMap (u i) = pairMap (v i)) :
    VanishesBelow v M d := by
  rwa [vanishesBelow_pairMap, ← funext e, ← vanishesBelow_pairMap]

lemma VanishesBelow.of_post {u : ∀ i, CoefficientMap (k i) (W i) Q}
    {v : CoefficientMap g Q R} {M : Morita.RightModule C} {d}
    (h : VanishesBelow (fun i => comp (u i) v) M d) :
    VanishesBelow u (M.resR g) d := by
  intro t l x gx z
  refine h _ l x gx ?_
  simp only [read_then, ← map_sum, z, map_zero]

lemma VanishesBelow.pre {W' : I → Representation D} {k' : I → (D ⟶ A)}
    {v : ∀ i, CoefficientMap (k i) (W i) Q} {M d}
    (h : VanishesBelow v M d)
    {u : ∀ i, CoefficientMap (k' i) (W' i) (W i)}
    (step : ∀ i, InjectiveBelow (u i) (M.resR (k i)) d) :
    VanishesBelow (fun i => comp (u i) (v i)) M d := by
  intro t l x gx z i
  simp only [read_then] at z
  exact step i l (gx i)
    (h t l _ (fun i => (read (u i) (M.resR (k i))).map_degree (gx i)) z i)

lemma vanishesBelow_action {Q : Representation A} (u : ∀ i, CoefficientMap (𝟙 _) (W i) Q)
    (M : Morita.RightModule A) (d : ℤ) :
    VanishesBelow u M d ↔
      ∀ g, totalDegree g < d → ∀ x : ∀ i, Morita.Cohomology (bar (W i) M),
        (∀ i, Morita.Homogeneous g (x i)) → (∑ i, action (u i) M (x i)) = 0 → ∀ i, x i = 0 :=
  .rfl

lemma InjectiveBelow.of_square {P' : Representation A} {Q' : Representation B}
    {u : CoefficientMap f P Q} {v : CoefficientMap f P' Q'}
    {i : CoefficientMap (𝟙 _) P P'} {j : CoefficientMap (𝟙 _) Q Q'}
    (e : pairMap u ≫ pairMap j = pairMap i ≫ pairMap v)
    {M : Morita.RightModule B} {d}
    (h : ∀ ⦃g⦄, totalDegree g < d → ∀ ⦃x⦄, Morita.Homogeneous g x → action i (M.resR f) x = 0 → x =
        0)
    (k : InjectiveBelow v M d) :
    InjectiveBelow u M d := by
  intro g l x gx z
  apply h l gx
  apply k l ((action i (M.resR f)).map_degree gx)
  rw [← read_square e, z, map_zero]

lemma tensorBound_of_actsBijectively {u : CoefficientMap f P Q} {D d}
    (h : ActsBijectively (pairMap u)) (k : StableClosure f (LocalModule D))
      (m : (bimodule Q).ShiftsBound d) :
    TensorBound D (bimodule P) d :=
  fun M t _ low => k (retractStable_bound _ _)
    (fun _ ell _ _ => (m ell _ _).of_inj ((actsBijectively_read u).mp h _).1) M t low

lemma retractStable_vanishesBelow (v : ∀ i, CoefficientMap (k i) (W i) Q) (d : ℤ) :
    RetractStable (fun M => VanishesBelow v M d) := by
  simp only [vanishesBelow_pairMap]
  exact retractStable_independent (fun i => pairMap (v i)) d

lemma action_enter {P Q : Representation A} (u : CoefficientMap (𝟙 _) P Q)
    (M : Morita.RightModule A)
    (x : M.cohomology () ()) (y : (bimodule P).cohomology () ()) :
    action u M (x ⋈ y) = x ⋈ cls u y :=
  read_enter u M x y

lemma bimoduleMap_then {P Q R : Representation A}
    (u : CoefficientMap (𝟙 _) P Q) (v : CoefficientMap (𝟙 _) Q R) :
    bimoduleMap (comp u v) = bimoduleMap u ≫ bimoduleMap v := rfl

lemma action_then {P Q R : Representation A}
    (u : CoefficientMap (𝟙 _) P Q) (v : CoefficientMap (𝟙 _) Q R)
    (M : Morita.RightModule A) (x : Morita.Cohomology (bar P M)) :
    action (comp u v) M x = action v M (action u M x) := by
  rw [action_atH, bimoduleMap_then, action_atH, action_atH, ← ModuleDescent.map_comp,
      ← Morita.Bimodule.barMap_comp]
  rw [Category.id_comp]

end JetCharts.ModuleTests

end

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG
open ModuleTests

variable {P N G P' N' G' : Type}
  [Group P] [Group N] [Group G] [Group P'] [Group N'] [Group G']
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
  {X : ParameterSpace S} {Y : ParameterSpace S'}
  {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]

abbrev ceRepresentation (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :
    Representation (ceAlgebra B X) :=
  ceModule B C

section

variable {C : DifferentialFamily X U} {D : DifferentialFamily X V} {E : DifferentialFamily X W}

def evaluatePolynomialHom (B : SemidirectProduct S R O) (i : C.Hom D) :
    CoefficientMap (𝟙 _) (ceRepresentation B C) (ceRepresentation B D) :=
  ceModuleArrow B i

lemma render_hom (B : SemidirectProduct S R O) (i : C.Hom D) :
    pairMap (evaluatePolynomialHom B i) = cePairHom (.id B) i := by
  refine TotalRepOver.fac_ext (ceAlgebraHom_id ..).symm fun _ _ => ?_
  exact heq_of_eq rfl

lemma evaluatePolynomialHom_comp (B : SemidirectProduct S R O) (i : C.Hom D) (j : D.Hom E) :
    evaluatePolynomialHom B (j.comp i) = comp (evaluatePolynomialHom B i)
      (evaluatePolynomialHom B j) := by
  apply pairMap_injective
  erw [render_hom, pairMap_then, render_hom, render_hom, ←cePairHom_comp]
  exact cePairHom_congr (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

abbrev barComplex (B : SemidirectProduct S R O) (C : DifferentialFamily X V)
    (M : Morita.RightModule (ceAlgebra B X)) :=
  bar (ceRepresentation B C) M

abbrev coefficientModule (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :=
  bimodule (ceRepresentation B C)

abbrev applyToModule (B : SemidirectProduct S R O) (i : C.Hom D)
    (M : Morita.RightModule (ceAlgebra B X)) :
    Morita.CohomologyMap (barComplex B C M) (barComplex B D M) :=
  action (evaluatePolynomialHom B i) M

lemma applyToModule_comp (B : SemidirectProduct S R O) (i : C.Hom D) (j : D.Hom E)
    (M : Morita.RightModule (ceAlgebra B X)) (x : Morita.Cohomology (barComplex B C M)) :
    applyToModule B (j.comp i) M x = applyToModule B j M (applyToModule B i M x) := by
  unfold applyToModule
  rw [evaluatePolynomialHom_comp]
  exact action_then _ _ _ _

end

variable (m : B'.Map B) {f : Y.Map X m.p} {C : DifferentialFamily X U} {D : DifferentialFamily Y V}

def evaluatePolynomialMap (F : C.Map D f) :
    CoefficientMap (ceAlgebraHom m f) (ceRepresentation B C) (ceRepresentation B' D) :=
  ceModuleHom m F

lemma render_map (F : C.Map D f) :
    pairMap (evaluatePolynomialMap m F) = cePairHom m F := rfl

lemma map_square {T : Type} [AddCommGroup T] [Module ℂ T]
    {C' : DifferentialFamily X W} {D' : DifferentialFamily Y T}
    (F : C.Map D f) (F' : C'.Map D' f)
    (i : C.Hom C') (j : D.Hom D')
    (h : ∀ y x, j.val y (F.val y x) = F'.val y (i.val (f y) x)) :
    pairMap (evaluatePolynomialMap m F) ≫ pairMap (evaluatePolynomialHom B' j) =
      pairMap (evaluatePolynomialHom B i) ≫ pairMap (evaluatePolynomialMap m F') := by
  erw [render_map, render_hom, render_hom, render_map,
    ←cePairHom_comp, ←cePairHom_comp]
  exact cePairHom_congr (fun _ => rfl) (fun _ => rfl) h

def changeCoefficients (f : Y.Map X m.p) (C : DifferentialFamily X U) :
    CoefficientMap (ceAlgebraHom m f) (ceRepresentation B C) (ceRepresentation B'
        (C.base f m.arrow)) :=
  evaluatePolynomialMap m (C.toBase f m.arrow)

lemma PolynomialDescent.stableClosure (h : PolynomialDescent m f) :
    StableClosure (ceAlgebraHom m f) :=
  .we h.quasi_algebra

variable {Z : ParameterSpace S} {l : Z.Map X (.id P)}

lemma LocalizesInvariants.stableClosure (L : Morita.FractionCalculus) {K}
    (h : LocalizesInvariants l K) (B : SemidirectProduct S R O) :
    StableClosure (ceAlgebraHom (.id B) l) (LocalModule (invariantClass B X '' K)) :=
  .localization L (h.loc B)

lemma LocalizesInvariants.outlet (L : Morita.FractionCalculus) {K} (h : LocalizesInvariants l K)
    (B : SemidirectProduct S R O)
    (C : DifferentialFamily X U) :
    ActsBijectively (pairMap (changeCoefficients (.id B) l C)) :=
  (h.localizesCohomology B (Saturation.trivialOnFibers_base C l)).actsBijectively L (h.loc B)

variable {I : Type} {k : I → invariantAlgebra Z}

lemma DegreeZeroBasis.stableClosure [Nonempty I] (h : DegreeZeroBasis l k)
    (B : SemidirectProduct S R O) :
    StableClosure (ceAlgebraHom (.id B) l) :=
  (h.centralCycleBasis B).stableClosure

lemma DegreeZeroBasis.outlet (h : DegreeZeroBasis l k) (B : SemidirectProduct S R O)
    (C : DifferentialFamily X U) :
    ActsBijectively (pairMap (changeCoefficients (.id B) l C)) :=
  (h.centralCycleBasis B).actsBijectively (h.cycleActionBasis B
      (Saturation.trivialOnFibers_base C l))

set_option backward.isDefEq.respectTransparency false in
lemma stableClosure_gaugeSpace_comp {K T J : GaugeSpace} {f : T.Map K} {g : J.Map T} {s}
    (h : StableClosure (ceAlgebraHom (.id GL2Jet.split) f.actionMap) s)
    (k : StableClosure (ceAlgebraHom (.id GL2Jet.split) g.actionMap)) :
    StableClosure (ceAlgebraHom (.id GL2Jet.split) (f.comp g).actionMap) s := by
  have t := h.trans k
  rwa [← ceAlgebraHom_comp] at t

lemma pivot_gaugeSpace_comp {K T J : GaugeSpace} {f : T.Map K} {g : J.Map T}
    (C : DifferentialFamily K.rove U)
    (h : ActsBijectively (pairMap (changeCoefficients (.id GL2Jet.split) f.actionMap C)))
    (k : ActsBijectively (pairMap (changeCoefficients (.id GL2Jet.split) g.actionMap
            (C.rebase f.actionMap)))) :
    ActsBijectively (pairMap (changeCoefficients (.id GL2Jet.split) (f.comp g).actionMap C)) := by
  have t := h.trans k
  unfold changeCoefficients at *
  erw [render_map, render_map, ← cePairHom_comp] at t
  exact t

section

open OAI.RepresentationTheory.Graded.GL2Jet

variable (s : Surface) (d : Bool)

abbrev forgetRootMap :=
  ceAlgebraHom (.id GL2Jet.split) (underlyingHolonomy s d).actionMap

lemma forgetRootMap_stableClosure (L : Morita.FractionCalculus) :
    StableClosure (forgetRootMap s d) (LocalModule (surfaceAlgebras.algebraDenominators s d)) := by
  have t :=
    (ParameterDenominators.holonomyDenominators_localizesInvariants s d).stableClosure L
      GL2Jet.split
  rw [← ParameterDenominators.imageDenominators_holonomyDenominators] at t
  apply stableClosure_gaugeSpace_comp
  · exact t.tighten (fun M h z hz => h z (ParameterDenominators.imageDenominators_subset s d hz))
  · exact (holonomyRoot s d).degreeZeroBasis.stableClosure _

lemma forgetRootMap_actsBijectively (L : Morita.FractionCalculus)
    (C : DifferentialFamily (gaugeAction s) U) :
    ActsBijectively (pairMap (changeCoefficients (.id GL2Jet.split)
          (underlyingHolonomy s d).actionMap C)) :=
  pivot_gaugeSpace_comp C ((ParameterDenominators.holonomyDenominators_localizesInvariants s
        d).outlet L _ _) ((holonomyRoot s d).degreeZeroBasis.outlet _ _)

end

abbrev BoundedDegrees (L : Grading ℂ U) (d n : ℤ) :=
  SupportedIn L (fun i => d ≤ totalDegree i ∧ totalDegree i ≤ n)

lemma boundedDegrees_boundedBelow {L : Grading ℂ U} {d n} (h : BoundedDegrees L d n) :
    JetCharts.BoundedBelow L d := h.mono (fun _ h => h.1)

def RespectsLowerBound (B : SemidirectProduct S R O) (X : ParameterSpace S) :=
  ∀ {U : Type} [AddCommGroup U] [Module ℂ U] (C : DifferentialFamily X U)
    {d n : ℤ}, BoundedDegrees C.L d n → (coefficientModule B C).ShiftsBound d

open OAI.RepresentationTheory.Graded.GL2Jet

lemma forgetRootMap_tensorBound (L : Morita.FractionCalculus)
    (s : Surface) (dia : Bool)
    (r : RespectsLowerBound GL2Jet.split (holonomyCover s dia).rove)
    (C : DifferentialFamily (gaugeAction s) U)
    {d n : ℤ} (g : BoundedDegrees C.L d n) :
    TensorBound (surfaceAlgebras.algebraDenominators s dia) (coefficientModule GL2Jet.split C) d :=
  tensorBound_of_actsBijectively (forgetRootMap_actsBijectively s dia L C) (forgetRootMap_stableClosure s dia L)
    (r (C.rebase (underlyingHolonomy s dia).actionMap) g)

lemma CoefficientFamilies.weightBounds_of_respectsLowerBound (e : CoefficientFamilies)
    (L : Morita.FractionCalculus)
    (r : ∀ s, RespectsLowerBound GL2Jet.split (holonomyCover s false).rove)
    (h : e.Band) :
    e.layers.WeightBounds where
  degree_bounds := e.edge_vanishesBelow h
  tensor_bounds s p n _ w :=
    forgetRootMap_tensorBound L s false (r s) (e.layer s p n).differentialFamily
      (n := n) (fun _ _ hx hn =>
        let b := h s p n hx hn
        ⟨(w b.1).trans b.2.1, b.2.2⟩)

end JetCharts

end

end OAI.Geometry.ExoticSphere
