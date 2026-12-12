import OAI.CategoryTheory.DG.DGModule.ExternalTensor
import OAI.CategoryTheory.GroupoidCoefficients.CoordinateFunctions
import OAI.CategoryTheory.HorizontalBar.FreeBasis
import OAI.Geometry.ExoticSphere.JetCharts.JetPolynomials

/-!
The Chevalley–Eilenberg algebra acts on coefficient modules, and invariant sections give cohomology
classes.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory

variable {P N G P' N' G' : Type}
  [Group P] [Group N] [Group G] [Group P'] [Group N'] [Group G']
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
  {X : ParameterSpace S} {Y : ParameterSpace S'}

abbrev CESections (B : SemidirectProduct S R O) (X : ParameterSpace S) :=
  B.invariantAlgebra X.compatibleAction_coordinateRing

def ceAlgebra (B : SemidirectProduct S R O) (X : ParameterSpace S) : Morita.DGAlgebra :=
  ofDGAlgebra (B.dg X.compatibleAction_coordinateRing)

def pullCESections (c : B.Map B') (f : X.Map Y c.p) :
    CESections B' Y →ₐ[ℂ] CESections B X :=
  c.invariantAlgMap (l := f.take) Y.compatibleAction_coordinateRing
    X.compatibleAction_coordinateRing f.inducedAction_take f.dmap_take

theorem dmap_pullCESections (c : B.Map B') (f : X.Map Y c.p) :
    IsDGMap (B'.dg Y.compatibleAction_coordinateRing) (B.dg X.compatibleAction_coordinateRing)
      (pullCESections c f) :=
  c.dmap (l := f.take) Y.compatibleAction_coordinateRing X.compatibleAction_coordinateRing
    f.inducedAction_take f.dmap_take

def ceAlgebraHom (c : B.Map B') (f : X.Map Y c.p) :
    ceAlgebra B' Y ⟶ ceAlgebra B X :=
  ofDGAlgebraFun (dmap_pullCESections c f)

theorem onCh_ceAlgebraHom (c : B.Map B') (f : X.Map Y c.p) (x : CESections B' Y) :
    Morita.DGAlgebra.chainMap (ceAlgebraHom c f) x = pullCESections c f x := rfl

variable {P'' N'' G'' : Type}
  [Group P''] [Group N''] [Group G'']
  {S'' : DilationGroup P''} {R'' : DilationGroup N''} {O'' : CoordinateRing G''}
  {B'' : SemidirectProduct S'' R'' O''} {Z : ParameterSpace S''}

section
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]

lemma raw_comp (c : B.Map B') (c' : B'.Map B'')
    (l : V →ₗ[ℂ] U) (k : W →ₗ[ℂ] V) (x) :
    (c'.comp c).raw (l.comp k) x = c.raw l (c'.raw k x) := by
  induction x with
  | add => simp [*]
  | tmul => rw [SemidirectProduct.Map.raw_tmul,SemidirectProduct.Map.raw_tmul,SemidirectProduct.Map.raw_tmul,SemidirectProduct.Map.forms_comp]; rfl

lemma raw_id (l : V →ₗ[ℂ] U) :
    (SemidirectProduct.Map.id B).raw l = l.lTensor _ := by
  unfold SemidirectProduct.Map.raw
  rw [SemidirectProduct.Map.forms_id]; rfl

end

lemma ceAlgebraHom_congr {c d : B.Map B'} {f : X.Map Y c.p} {g : X.Map Y d.p}
    (hp : ∀ p, c.p p = d.p p) (h : ∀ x, f x = g x) :
    ceAlgebraHom c f = ceAlgebraHom d g := by
  obtain rfl := SemidirectProduct.Map.ext hp
  rw [f.ext g h]

lemma ceAlgebraHom_comp (c : B.Map B') (c' : B'.Map B'')
    (f : X.Map Y c.p) (g : Y.Map Z c'.p) :
    ceAlgebraHom (c'.comp c) (g.comp f) = ceAlgebraHom c' g ≫ ceAlgebraHom c f := by
  apply Morita.DGAlgebra.hom_ext; intro x
  change pullCESections (c'.comp c) (g.comp f) x = pullCESections c f (pullCESections c' g x)
  apply Subtype.ext
  exact raw_comp c c' f.take.toLinearMap g.take.toLinearMap x.val

set_option backward.isDefEq.respectTransparency false in
lemma ceAlgebraHom_id (B : SemidirectProduct S R O) (X : ParameterSpace S) :
    ceAlgebraHom (.id B) (.id X) = 𝟙 _ := by
  apply Morita.DGAlgebra.hom_ext; intro x
  change pullCESections (.id B) (.id X) x = x
  apply Subtype.ext
  change (SemidirectProduct.Map.id B).raw LinearMap.id x.val = _
  rw [raw_id]; simp

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

variable {P N G P' N' G' : Type}
  [Group P] [Group N] [Group G] [Group P'] [Group N'] [Group G']
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
  {X : ParameterSpace S} {Y : ParameterSpace S'}
  {V W M : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup M]
  [Module ℂ V] [Module ℂ W] [Module ℂ M]
  {C : DifferentialFamily X V} {D : DifferentialFamily Y W}

def inclusion (B : SemidirectProduct S R O) (X : ParameterSpace S) :
    CESections B X →ₗ[ℂ] R.Form True ⊗[ℂ] X.CoordinateRing :=
  (B.sections X.inducedAction).subtype

lemma inclusion_injective : Function.Injective (inclusion B X) :=
  fun _ _ => Subtype.ext

lemma inclusion_pullCESections (c : B.Map B') (f : X.Map Y c.p) (x : CESections B' Y) :
    inclusion B X (pullCESections c f x) = c.raw f.take.toLinearMap (inclusion B' Y x) := rfl

lemma inclusion_mul (x y : CESections B X) :
    inclusion B X (x*y) = SemidirectProduct.cup R X.levelsOfFunctions
      (LinearMap.mul ℂ X.CoordinateRing) (inclusion B X x) (inclusion B X y) :=
  SemidirectProduct.formsWithCoefficients_mul x.val y.val

lemma inclusion_one :
    inclusion B X 1 = (1 : R.Form True) ⊗ₜ[ℂ] (1 : X.CoordinateRing) := rfl

lemma cup_tmul (l : X.CoordinateRing →ₗ[ℂ] V →ₗ[ℂ] W)
    (a b : R.Form True) (s : X.CoordinateRing) (v : V) :
    SemidirectProduct.cup R X.levelsOfFunctions l (a ⊗ₜ[ℂ] s) (b ⊗ₜ[ℂ] v) =
      (a*b) ⊗ₜ[ℂ] l s v := by
  induction s using X.induction_coordinateRing with
  | add => simp [TensorProduct.tmul_add, *]
  | loop n s hs =>
    unfold SemidirectProduct.cup
    rw [tensor_left _ _ hs, signElement_loop, RationalRep.one]; rfl

abbrev CEComponents (B : SemidirectProduct S R O) (C : DifferentialFamily X V) := B.sections C.gauge

lemma gauge_scalar (C : DifferentialFamily X V) (g : P) (f : X.CoordinateRing) (t) :
    DifferentialFamily.scalar X V (X.inducedAction g f) (C.gauge g t) =
      C.gauge g (DifferentialFamily.scalar X V f t) :=
  (C.gauge_smul g f t).symm

def sectionAction (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :
    CESections B X →ₗ[ℂ] CEComponents B C →ₗ[ℂ] CEComponents B C :=
  B.pair X.compat_coordinateRing (gauge_scalar C)

lemma sectionAction_val (x : CESections B X) (y : CEComponents B C) :
    (sectionAction B C x y).val = SemidirectProduct.cup R X.levelsOfFunctions
      (DifferentialFamily.scalar X V) (inclusion B X x) y.val := rfl

lemma sectionAction_ok (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :
    IsChainPairing (B.dg X.compatibleAction_coordinateRing).toComplex (B.ce C.fit) (B.ce C.fit)
      (sectionAction B C) :=
  B.pair_ok X.compatibleAction_coordinateRing.compatibleAction C.fit C.fit
    (gauge_scalar C) C.pair_scalar

lemma sectionAction_one (y : CEComponents B C) :
    sectionAction B C 1 y = y := by
  apply Subtype.ext
  rw [sectionAction_val, inclusion_one]
  induction y.val with
  | add => simp [*]
  | tmul => rw [cup_tmul,one_mul,DifferentialFamily.scalar_apply,one_smul]

lemma sectionAction_mul (x y : CESections B X) (z : CEComponents B C) :
    sectionAction B C (x*y) z = sectionAction B C x (sectionAction B C y z) := by
  apply Subtype.ext
  rw [sectionAction_val, sectionAction_val, sectionAction_val, inclusion_mul]
  induction z.val with
  | add => simp [*]
  | tmul =>
    induction inclusion B X y with
    | add => simp [*]
    | tmul =>
      induction inclusion B X x with
      | add => simp [*]
      | tmul =>
        simp only [cup_tmul, LinearMap.mul_apply', DifferentialFamily.scalar_apply, mul_assoc,
            mul_smul]

def ceModule (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :
    DGModule (ceAlgebra B X).toCategory where
  C _ := Cochain.bundle (B.ce C.fit)
  act _ _ := (sectionAction_ok B C).pair
  assoc' x y z := (sectionAction_mul x y z).symm
  unit := fun _ => sectionAction_one

variable (c : B.Map B') {f : X.Map Y c.p} (F : D.Map C f)

lemma mapSections_equivariant : c.Equivariant D.gauge C.gauge F.pull := F.gauge

def mapSections : CEComponents B' D →ₗ[ℂ] CEComponents B C :=
  c.invariantMap (mapSections_equivariant c F)

lemma mapSections_val (y : CEComponents B' D) :
    (mapSections c F y).val = c.raw F.pull y.val := rfl

lemma link_mapSections : ChainCompatible (B'.ce D.fit) (B.ce C.fit) (mapSections c F) :=
  c.chainCompatible D.fit C.fit (mapSections_equivariant c F) F.link

lemma mapSections_sectionAction (x : CESections B' Y) (y : CEComponents B' D) :
    mapSections c F (sectionAction B' D x y) = sectionAction B C (pullCESections c f x)
      (mapSections c F y) := by
  apply Subtype.ext
  rw [mapSections_val, sectionAction_val, sectionAction_val, inclusion_pullCESections,
      mapSections_val]
  induction y.val with
  | add => simp [*]
  | tmul =>
    induction inclusion B' Y x with
    | add => simp [*]
    | tmul =>
      rw [cup_tmul, SemidirectProduct.Map.raw_tmul, SemidirectProduct.Map.raw_tmul,
          SemidirectProduct.Map.raw_tmul, cup_tmul,
        DifferentialFamily.scalar_apply, F.smul, map_mul]; rfl

def ceModuleHom :
    ceModule B' D ⟶ DGModule.restrict (Morita.DGAlgebra.asCategory.map (ceAlgebraHom c f))
      (ceModule B C) where
  app _ := (link_mapSections c F).map
  linear x y := mapSections_sectionAction c F x y

def cePair (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :
    TotalRepOver Morita.DGAlgebra.asCategory :=
  ⟨_, ceModule B C⟩

def cePairHom : cePair B' D ⟶ cePair B C :=
  ⟨_, ceModuleHom c F⟩

variable {P'' N'' G'' : Type}
  [Group P''] [Group N''] [Group G'']
  {S'' : DilationGroup P''} {R'' : DilationGroup N''} {O'' : CoordinateRing G''}
  {B'' : SemidirectProduct S'' R'' O''} {Z : ParameterSpace S''}
  {E : DifferentialFamily Z M} (c' : B'.Map B'') {f' : Y.Map Z c'.p} (F' : E.Map D f')

lemma mapSections_comp (z : CEComponents B'' E) :
    mapSections (c'.comp c) (F.comp F') z = mapSections c F (mapSections c' F' z) := by
  apply Subtype.ext
  erw [mapSections_val, mapSections_val, mapSections_val, F.pull_comp, raw_comp]

lemma mapSections_id (z : CEComponents B C) :
    mapSections (.id B) (DifferentialFamily.Map.id C) z = z := by
  apply Subtype.ext
  erw [mapSections_val, DifferentialFamily.Map.pull_id, raw_id]
  simp

lemma cePairHom_comp :
    cePairHom (c'.comp c) (F.comp F') = cePairHom c' F' ≫ cePairHom c F := by
  refine TotalRepOver.fac_ext (ceAlgebraHom_comp ..) fun _ z => heq_of_eq ?_
  exact mapSections_comp c F c' F' z

lemma cePairHom_id :
    cePairHom (.id B) (DifferentialFamily.Map.id C) = 𝟙 _ := by
  refine TotalRepOver.fac_ext (ceAlgebraHom_id ..) fun _ z => heq_of_eq ?_
  exact mapSections_id z

lemma cePairHom_congr {c d : B.Map B'} {f : X.Map Y c.p} {g : X.Map Y d.p}
    {F : D.Map C f} {F' : D.Map C g}
    (hp : ∀ p, c.p p = d.p p) (hf : ∀ x, f x = g x) (h : ∀ x w, F.val x w = F'.val x w) :
    cePairHom c F = cePairHom d F' := by
  obtain rfl := SemidirectProduct.Map.ext hp
  obtain rfl := f.ext g hf
  rw [F.ext F' h]

variable {C' : DifferentialFamily X W}

def ceModuleArrow (B : SemidirectProduct S R O) (F : C'.Hom C) : ceModule B C' ⟶ ceModule B C where
  app _ := (link_mapSections (.id B) F).map
  linear x y := by
    change mapSections (.id B) F (sectionAction B C' x y) = sectionAction B C x _
    erw [mapSections_sectionAction, ←onCh_ceAlgebraHom, ceAlgebraHom_id]
    rfl

end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory

variable {P N G P' N' G' : Type}
  [Group P] [Group N] [Group G] [Group P'] [Group N'] [Group G']
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
  {X : ParameterSpace S} {Y : ParameterSpace S'}

namespace HorizontalForms
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : RationalRep S.O V} {C : Complex ℂ V}

/-- Inserting invariant coefficients. -/
def hold (B : SemidirectProduct S R O) (ρ : RationalRep S.O V) :
    ρ.invariants →ₗ[ℂ] B.sections ρ :=
  ((TensorProduct.mk ℂ (R.Form True) V 1).comp (ρ.invariants.subtype)).codRestrict
    _ (fun v g => by
      change B.diagonalAction ρ g (1 ⊗ₜ[ℂ] v.val) = _
      rw [B.diagonalAction_tmul, B.reductiveAction.forms_one, v.property]; rfl)

lemma hold_val (v : ρ.invariants) :
    (hold B ρ v).val = 1 ⊗ₜ[ℂ] v.val := rfl

lemma hold_grade (h : S.CompatibleAction C ρ) {i} {v : ρ.invariants} (hv : v.val ∈ C.component i) :
    hold B ρ v ∈ (B.ce h).component i := by
  apply (B.mem_ce h).mpr
  rw [hold_val, ←zero_add i]
  exact degree_tmul (R.form True).one_mem hv

lemma hold_cycle (h : S.CompatibleAction C ρ) {v : ρ.invariants} (dv : C.d v.val = 0) :
    (B.ce h).d (hold B ρ v) = 0 := by
  apply Subtype.ext
  rw [B.ce_d, hold_val]
  have hi : v.val ∈ (B.onN ρ).invariants := fun _ => v.property _
  have step := (R.twistingCochain_tau True).d_tmul_inv (B.compatibleAction h) 1 hi
  rw [(derives_d _).unit, dv, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero] at step
  exact step

end HorizontalForms

variable (X)

def invariantAlgebra : Subalgebra ℂ X.CoordinateRing where
  carrier := X.inducedAction.invariants
  zero_mem' := fun _ => map_zero _
  add_mem' ha hb g := by rw [map_add, ha g,hb g]
  one_mem' := X.compatibleAction_coordinateRing.acts.one
  mul_mem' ha hb g := by rw [X.compatibleAction_coordinateRing.acts.mul,ha g,hb g]
  algebraMap_mem' z g := by rw [Algebra.algebraMap_eq_smul_one,map_smul,X.compatibleAction_coordinateRing.acts.one]

variable {X}

lemma mem_invariantAlgebra {x : X.CoordinateRing} :
    x ∈ invariantAlgebra X ↔ ∀ g z, X.eval (X.act g z) x = X.eval z x := by
  constructor
  · intro h g z
    have h' := congrArg (X.eval z) (h g⁻¹)
    rw [X.eval_inducedAction, inv_inv] at h'; exact h'
  · exact fun h g => X.eval_ext fun z => h g⁻¹ z

def invariantAlgebraMap {p : P →* P'} (f : X.Map Y p) :
    invariantAlgebra Y →ₐ[ℂ] invariantAlgebra X :=
  (f.take.comp (invariantAlgebra Y).val).codRestrict _ fun y g =>
    (f.inducedAction_take g y.val).symm.trans (congrArg f.take (y.property _))

lemma invariantAlgebraMap_val {p : P →* P'} (f : X.Map Y p) (y) :
    (invariantAlgebraMap f y).val = f.take y.val := rfl

lemma invariantAlgebra_unit (x : invariantAlgebra X) (h : IsUnit x.val) : IsUnit x := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  have i : y ∈ invariantAlgebra X := by
    intro g
    have e : x.val * X.inducedAction g y = 1 := by
      rw [←x.property g, ←X.compatibleAction_coordinateRing.acts.mul, hy,
          X.compatibleAction_coordinateRing.acts.one]
    exact h.mul_right_inj.mp (e.trans hy.symm)
  exact isUnit_iff_exists_inv.mpr ⟨⟨y, i⟩, Subtype.ext hy⟩

private def invariantLinearMap (B : SemidirectProduct S R O) (X : ParameterSpace S) :
    invariantAlgebra X →ₗ[ℂ] CESections B X :=
  HorizontalForms.hold B X.inducedAction

private lemma inclusion_invariantLinearMap (x : invariantAlgebra X) :
    inclusion B X (invariantLinearMap B X x) = 1 ⊗ₜ[ℂ] x.val := rfl

def invariantMap (B : SemidirectProduct S R O) (X : ParameterSpace S) :
    invariantAlgebra X →ₐ[ℂ] CESections B X :=
  AlgHom.ofLinearMap (invariantLinearMap B X)
    (inclusion_injective (by rw [inclusion_invariantLinearMap, inclusion_one]; rfl))
    (fun _ _ => inclusion_injective (by
      rw [inclusion_mul, inclusion_invariantLinearMap, inclusion_invariantLinearMap,
          inclusion_invariantLinearMap,
        cup_tmul, one_mul]
      rfl))

lemma inclusion_invariantMap (x : invariantAlgebra X) :
    inclusion B X (invariantMap B X x) = 1 ⊗ₜ[ℂ] x.val := rfl

lemma invariantMap_grade {x : invariantAlgebra X} {i}
    (hx : x.val ∈ X.levelsOfFunctions.component i) :
    invariantMap B X x ∈ (B.dg X.compatibleAction_coordinateRing).component i :=
  HorizontalForms.hold_grade (v := x) X.compatibleAction_coordinateRing.compatibleAction hx

lemma invariantMap_cycle (x : invariantAlgebra X) :
    (B.dg X.compatibleAction_coordinateRing).d (invariantMap B X x) = 0 :=
  HorizontalForms.hold_cycle (v := x) X.compatibleAction_coordinateRing.compatibleAction rfl

lemma invariantMap_comm (x : invariantAlgebra X) (y : CESections B X) :
    Commute (invariantMap B X x) y := by
  apply inclusion_injective
  rw [inclusion_mul, inclusion_mul, inclusion_invariantMap]
  induction inclusion B X y with
  | add => simp [*]
  | tmul => rw [cup_tmul,cup_tmul,one_mul,mul_one]; simp [mul_comm]

lemma pullCESections_invariantMap (c : B.Map B') (f : X.Map Y c.p) (x : invariantAlgebra Y) :
    pullCESections c f (invariantMap B' Y x) = invariantMap B X (invariantAlgebraMap f x) := by
  apply inclusion_injective
  rw [inclusion_pullCESections, inclusion_invariantMap, inclusion_invariantMap,
      invariantAlgebraMap_val, SemidirectProduct.Map.raw_tmul, map_one]
  rfl

lemma inclusion_invariantMap_mul (x : invariantAlgebra X) (y : CESections B X) :
    inclusion B X (invariantMap B X x * y) =
      ((LinearMap.mul ℂ X.CoordinateRing x.val).lTensor _) (inclusion B X y) := by
  rw [inclusion_mul, inclusion_invariantMap]
  induction inclusion B X y with
  | add => simp [*]
  | tmul => rw [cup_tmul,one_mul]; rfl

lemma sectionAction_invariantMap_val {V : Type} [AddCommGroup V] [Module ℂ V]
    {C : DifferentialFamily X V}
    (x : invariantAlgebra X) (y : CEComponents B C) :
    (sectionAction B C (invariantMap B X x) y).val =
      ((DifferentialFamily.scalar X V x.val).lTensor _) y.val := by
  rw [sectionAction_val, inclusion_invariantMap]
  induction y.val with
  | add => simp [*]
  | tmul => rw [cup_tmul,one_mul]; rfl

abbrev ceDifferential (B : SemidirectProduct S R O) (X : ParameterSpace S) :=
  B.dg X.compatibleAction_coordinateRing

def ceClass (x : CESections B X) (h : (ceDifferential B X).d x = 0) :
    Morita.AlgebraCohomology (ceAlgebra B X) := cycleClass (ceDifferential B X) x h

lemma ceClass_congr {x y : CESections B X} {hx : (ceDifferential B X).d x = 0}
    {hy : (ceDifferential B X).d y = 0}
    (e : x = y) : ceClass x hx = ceClass y hy := by subst y; rfl

lemma ceClass_surj (z : Morita.AlgebraCohomology (ceAlgebra B X)) : ∃ x h, ceClass x h = z :=
  (ceAlgebra B X).complex.surj z.val

lemma ceClass_gr {d} {x : CESections B X} (h : (ceDifferential B X).d x = 0)
    (g : x ∈ (ceDifferential B X).component d) :
    Morita.Homogeneous d (ceClass x h).val := cycleClass_gr _ g

lemma ceClass_add {x y : CESections B X} (hx : (ceDifferential B X).d x = 0)
    (hy : (ceDifferential B X).d y = 0) :
    ceClass x hx + ceClass y hy = ceClass (x+y) (by rw [map_add, hx, hy, add_zero]) :=
  (cycleClass_add hx hy).symm

lemma ceClass_smul {x : CESections B X} (hx : (ceDifferential B X).d x = 0) (c : ℂ) :
    c • ceClass x hx = ceClass (c • x) (by rw [map_smul, hx, smul_zero]) :=
  (cycleClass_smul hx c).symm

lemma ceClass_mul {x y : CESections B X} (hx : (ceDifferential B X).d x = 0)
    (hy : (ceDifferential B X).d y = 0) :
    ceClass x hx * ceClass y hy = ceClass (x*y)
      (by rw [d_mul, hx, hy, zero_mul, mul_zero, add_zero]) :=
  (cycleClass_mul hx hy).symm

abbrev cePullback (c : B.Map B') (f : X.Map Y c.p) :
    Morita.AlgebraMorphism (ceAlgebra B' Y) (ceAlgebra B X) :=
  Morita.toQuasiFunctor (ceAlgebraHom c f)

lemma cePullback_ceClass (c : B.Map B') (f : X.Map Y c.p)
    {x : CESections B' Y} (h : (ceDifferential B' Y).d x = 0) :
    (cePullback c f).ring (ceClass x h) =
      ceClass (pullCESections c f x) (by rw [←(dmap_pullCESections c f).d, h, map_zero]) :=
  ofDGAlgebraArr_cycleClass (dmap_pullCESections c f) h

def invariantClass (B : SemidirectProduct S R O) (X : ParameterSpace S) :
    invariantAlgebra X →ₐ[ℂ] Morita.AlgebraCohomology (ceAlgebra B X) :=
  AlgHom.ofLinearMap
    { toFun := fun x => ceClass (invariantMap B X x) (invariantMap_cycle x)
      map_add' := fun x y => by rw [ceClass_add]; exact ceClass_congr (map_add ..)
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ceClass_smul]; exact ceClass_congr (map_smul ..) }
    (ceClass_congr (hy := (derives_d _).unit) (map_one _))
    (fun _ _ => (ceClass_congr (map_mul ..)).trans (ceClass_mul _ _).symm)

lemma invariantClass_eq (x : invariantAlgebra X) :
    invariantClass B X x = ceClass (invariantMap B X x) (invariantMap_cycle x) := rfl

lemma invariantClass_gr {x : invariantAlgebra X} {i} (g : x.val ∈ X.levelsOfFunctions.component i) :
    Morita.Homogeneous i (invariantClass B X x).val :=
  ceClass_gr _ (invariantMap_grade g)

lemma invariantClass_comm (x : invariantAlgebra X) (z : Morita.AlgebraCohomology (ceAlgebra B X)) :
    Commute (invariantClass B X x) z := by
  obtain ⟨y, h, rfl⟩ := ceClass_surj z
  unfold Commute SemiconjBy
  rw [invariantClass_eq, ceClass_mul, ceClass_mul]
  exact ceClass_congr (invariantMap_comm x y)

lemma cePullback_invariantClass (c : B.Map B') (f : X.Map Y c.p) (y : invariantAlgebra Y) :
    (cePullback c f).ring (invariantClass B' Y y) = invariantClass B X
      (invariantAlgebraMap f y) := by
  rw [invariantClass_eq, cePullback_ceClass, invariantClass_eq]
  exact ceClass_congr (pullCESections_invariantMap c f y)

end JetCharts

end

end OAI.Geometry.ExoticSphere
