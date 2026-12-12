import OAI.CategoryTheory.DG.DerivedBimodule.AlgebraModule
import OAI.Geometry.ExoticSphere.JetCharts.InvariantSections
import OAI.Geometry.ExoticSphere.JetCharts.TensorBases

/-!
Clearing central denominators controls the kernel and image under change of coordinates or
coefficient modules.
-/

/-! Saturation calculus for central denominators. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open scoped Classical TensorProduct

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Algebraic
  Function

variable {D : Type} [CommMonoid D] {S : Submonoid D}
variable {I : Type}

structure SaturatedMap {V W : Type} [Zero V] [Zero W] (S : Submonoid D)
    (a : D → V → V) (b : D → W → W) (f : V → W) : Prop where
  ker (x) : f x = 0 → ∃ d ∈ S, a d x = 0
  sur (y) : ∃ d ∈ S, ∃ x, b d y = f x

abbrev MonoidAction (D V : Type) [CommMonoid D] [AddCommGroup V] [Module ℂ V] :=
  D →* Module.End ℂ V

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

structure EquivariantSaturation (S : Submonoid D) (a : MonoidAction D V) (b : MonoidAction D W)
    (f : V →ₗ[ℂ] W) :
    Prop extends SaturatedMap S (fun d x => a d x) (fun d y => b d y) f where
  step (d x) : f (a d x) = b d (f x)

def MonoidAction.lTensor (a : MonoidAction D V) (U : Type) [AddCommGroup U] [Module ℂ U] :
    MonoidAction D (U ⊗[ℂ] V) where

  toFun d := (a d).lTensor U
  map_mul' _ _ := by rw [map_mul,LinearMap.lTensor_mul]
  map_one' := by rw [map_one]; exact LinearMap.lTensor_id ..

def MonoidAction.rTensor (a : MonoidAction D V) (U : Type) [AddCommGroup U] [Module ℂ U] :
    MonoidAction D (V ⊗[ℂ] U) where
  toFun d := (a d).rTensor U
  map_mul' _ _ := by rw [map_mul,LinearMap.rTensor_mul]
  map_one' := by rw [map_one]; exact LinearMap.rTensor_id ..

variable {a : MonoidAction D V} {b : MonoidAction D W} {f : V →ₗ[ℂ] W}

private lemma mop (p : W → Prop) (hb : ∀ d, ∀ x, p x → p (b d x))
    (y : I → W) (s : Finset I) (h : ∀ i ∈ s, ∃ d ∈ S, p (b d (y i))) :
    ∃ d ∈ S, ∀ i ∈ s, p (b d (y i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,S.one_mem,by simp⟩
  | insert i s hi ih =>
    obtain ⟨d, hd, m⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨e, he, n⟩ := h i (by simp)
    refine ⟨e*d, S.mul_mem he hd, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [mul_comm, map_mul, Module.End.mul_apply]
      exact hb _ _ n
    · rw [map_mul, Module.End.mul_apply]
      exact hb _ _ (m j hj)

lemma EquivariantSaturation.directSumBasis (h : EquivariantSaturation S a b f)
    {V' W' : Type} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    {a' : MonoidAction D V'} {b' : MonoidAction D W'} {f' : V' →ₗ[ℂ] W'}
    {l : I → V →ₗ[ℂ] V'} {k : I → W →ₗ[ℂ] W'}
    (hl : DirectSumBasis l) (hk : DirectSumBasis k)
    (ea : ∀ d i x, a' d (l i x) = l i (a d x))
    (eb : ∀ d i y, b' d (k i y) = k i (b d y))
    (ef : ∀ i x, f' (l i x) = k i (f x)) :
    EquivariantSaturation S a' b' f' where
  step d x := by
    obtain ⟨x, s, rfl⟩ := hl.spans x
    simp only [map_sum, ea, eb, ef, h.step]
  ker x hx := by
    obtain ⟨x, s, rfl⟩ := hl.spans x
    simp only [map_sum, ef] at hx
    obtain ⟨d, hd, m⟩ := mop (b := a) (· = 0) (by rintro _ _ rfl; exact map_zero _)
      x s (fun i hi => h.ker _ (hk.independent _ _ hx i hi))
    refine ⟨d, hd, ?_⟩
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [ea,m i hi,map_zero]
  sur y := by
    obtain ⟨y, s, rfl⟩ := hk.spans y
    obtain ⟨d, hd, m⟩ := mop (b := b) (fun y => ∃ x, y = f x)
      (by rintro _ _ ⟨x, rfl⟩; exact ⟨_, (h.step _ x).symm⟩) y s

      (fun i _ => h.sur _)
    choose! x hx using m
    refine ⟨d, hd,∑ i ∈ s, l i (x i), ?_⟩
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [ef,eb,hx i hi]

lemma EquivariantSaturation.lTensor (h : EquivariantSaturation S a b f) (U : Type) [AddCommGroup U]
    [Module ℂ U] :
    EquivariantSaturation S (a.lTensor U) (b.lTensor U) (f.lTensor U) :=
  let c := Module.Free.chooseBasis ℂ U
  h.directSumBasis (DirectSumBasis.basisLeft c) (DirectSumBasis.basisLeft c) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl)

lemma EquivariantSaturation.rTensor (h : EquivariantSaturation S a b f) (U : Type) [AddCommGroup U]
    [Module ℂ U] :
    EquivariantSaturation S (a.rTensor U) (b.rTensor U) (f.rTensor U) :=
  let c := Module.Free.chooseBasis ℂ U
  h.directSumBasis (DirectSumBasis.basisRight c) (DirectSumBasis.basisRight c) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl)

variable {G : Type} [Group G] {O : CoordinateRing G} {ρ : RationalRep O V} {σ : RationalRep O W}

lemma EquivariantSaturation.invariants (h : EquivariantSaturation S a b f) (r : Reductive O)
    {a' : MonoidAction D ρ.invariants} {b' : MonoidAction D σ.invariants}
    {f' : ρ.invariants →ₗ[ℂ] σ.invariants}
    (maps : ρ.Intertwines σ f)
    (ea : ∀ d x, (a' d x).val = a d x.val)
    (eb : ∀ d y, (b' d y).val = b d y.val)
    (ef : ∀ x, (f' x).val = f x.val) :

    EquivariantSaturation S a' b' f' where
  step d x := Subtype.ext (by rw [ef, ea, h.step, eb, ef])
  ker x hx := by
    obtain ⟨d, hd, e⟩ := h.ker x.val (by rw [←ef, hx]; rfl)
    exact ⟨d, hd, Subtype.ext ((ea d x).trans e)⟩
  sur y := by
    obtain ⟨d, hd, x, m⟩ := h.sur y.val
    obtain ⟨v, hv, e⟩ := r.invariants_lift maps (b' d y).property
      ⟨x, by rw [eb, m]⟩
    exact ⟨d, hd, ⟨v, hv⟩, Subtype.ext (e.symm.trans (ef ⟨v, hv⟩).symm)⟩

lemma DirectSumBasis.invariants {l : I → V →ₗ[ℂ] W}
    (h : DirectSumBasis l)
    {l' : I → ρ.invariants →ₗ[ℂ] σ.invariants}
    (maps : ∀ i, ρ.Intertwines σ (l i))
    (e : ∀ i x, (l' i x).val = l i x.val) :
    DirectSumBasis l' := by
  apply DirectSumBasis.of_directSumBasis
  · intro x s z i hi
    have z' := congrArg σ.invariants.subtype z
    simp only [map_sum, map_zero, Submodule.subtype_apply, e] at z'
    exact Subtype.ext (h.independent _ s z' i hi)
  · intro y
    obtain ⟨v, s, m⟩ := h.spans y.val
    have hv : ∀ i ∈ s, v i ∈ ρ.invariants := by
      intro i hi g
      apply sub_eq_zero.mp
      refine h.independent (fun i => ρ g (v i) - v i) s ?_ i hi
      simp only [map_sub, maps _ _ _, Finset.sum_sub_distrib, ←map_sum, m]
      rw [y.property, sub_self]

    refine ⟨fun i => if hi : i ∈ s then ⟨v i, hv i hi⟩ else 0, s,
      σ.invariants.subtype_injective ?_⟩
    rw [map_sum]
    exact Eq.trans (Finset.sum_congr rfl (fun i hi => by
      simp [e, hi])) m

end

variable {X Y Z : Cochain}

/-- Induced operation on cohomology for a commuting map. -/
structure CohomologyAction (m : X →ₗ[ℂ] Y) (p : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y) :
    Prop where
  diff (x) : Y.d (m x) = m (X.d x)
  cls (x) (dx : X.d x = 0) :
    p (X.cl x dx) = Y.cl (m x) (by rw [diff, dx, map_zero])

lemma CohomologyAction.hom (f : Hom X Y) : CohomologyAction f.map (mapH f).map where
  diff x := (f.comm x).symm
  cls _ dx := mapH_cl f dx

lemma CohomologyAction.comp {f : X →ₗ[ℂ] Y} {g : Y →ₗ[ℂ] Z}
    {p : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y}
      {q : Morita.Cohomology Y →ₗ[ℂ] Morita.Cohomology Z}
    (k : CohomologyAction g q) (h : CohomologyAction f p) :
    CohomologyAction (g.comp f) (q.comp p) where
  diff _ := by rw [LinearMap.comp_apply,k.diff,h.diff]; rfl
  cls _ _ := by rw [LinearMap.comp_apply,h.cls,k.cls]; rfl

lemma CohomologyAction.invariantSeries (m : Pairing X Y Z) {x : X} (dx : X.d x = 0)
    {i} (gx : x ∈ X.G i) (e : sign ℂ i = 1) :
    CohomologyAction (m.e x) (m.H.e (X.cl x dx)) where
  diff _ := by rw [m.diff gx,dx,map_zero,LinearMap.zero_apply,e,one_smul,zero_add]
  cls _ _ := m.H_cl dx _

lemma cl_vanish {x : X} (dx : X.d x = 0) :
    X.cl x dx = 0 ↔ ∃ y, X.d y = x := by
  rw [←X.cl_zero (map_zero _), X.cl_eq, sub_zero]
  rfl

lemma EquivariantSaturation.coh {a : MonoidAction D X} {b : MonoidAction D Y} {f : X →ₗ[ℂ] Y}
    (h : EquivariantSaturation S a b f)
    {p : D → Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology X} {q : D →
        Morita.Cohomology Y →ₗ[ℂ] Morita.Cohomology Y}
      {g : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y}
    (wa : ∀ d ∈ S, CohomologyAction (a d) (p d)) (wb : ∀ d ∈ S, CohomologyAction (b d) (q d))

    (wf : CohomologyAction f g) :
    SaturatedMap S (fun d x => p d x) (fun d y => q d y) g where
  ker x hx := by
    obtain ⟨x, dx, rfl⟩ := X.surj x
    rw [wf.cls, cl_vanish] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨d, hd, z, m⟩ := h.sur y
    obtain ⟨e, he, t⟩ := h.ker (X.d z - a d x) (by
      rw [map_sub, h.step, ←wf.diff, ←m, (wb d hd).diff, hy, sub_self])
    refine ⟨e*d, S.mul_mem he hd, ?_⟩
    rw [(wa _ (S.mul_mem he hd)).cls, cl_vanish]
    refine ⟨a e z, ?_⟩
    rw [(wa _ he).diff, map_mul, Module.End.mul_apply, ←sub_eq_zero, ←map_sub, t]
  sur y := by
    obtain ⟨y, dy, rfl⟩ := Y.surj y
    obtain ⟨d, hd, x, m⟩ := h.sur y
    obtain ⟨e, he, t⟩ := h.ker (X.d x) (by rw [←wf.diff, ←m, (wb d hd).diff, dy, map_zero])
    refine ⟨e*d, S.mul_mem he hd, X.cl (a e x) (by rw [(wa _ he).diff, t]), ?_⟩
    rw [(wb _ (S.mul_mem he hd)).cls, wf.cls]
    apply Cochain.cl_congr
    rw [h.step, map_mul, Module.End.mul_apply, m]

lemma cl_sum (x : I → X) (dx : ∀ i, X.d (x i) = 0) (s : Finset I) :
    ∑ i ∈ s, X.cl (x i) (dx i) =
      X.cl (∑ i ∈ s, x i) (by simp [map_sum, dx]) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ←X.cl_zero (map_zero _)]
    exact Cochain.cl_congr _ (Finset.sum_empty.symm)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ←X.cl_add]
    exact Cochain.cl_congr _ (Finset.sum_insert hi).symm

lemma DirectSumBasis.induct {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] {l : I → V →ₗ[ℂ] W}
    (h : DirectSumBasis l) {q : W → Prop}
    (zero : q 0) (add : ∀ x y, q x → q y → q (x+y))
    (row : ∀ i x, q (l i x)) (y) :
    q y := by
  obtain ⟨x, s, rfl⟩ := h.spans y
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact add _ _ (row ..) ih

lemma DirectSumBasis.reconstruct {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] {l : I → V →ₗ[ℂ] W}
    (h : DirectSumBasis l) (y : W) :
    ∃ s : Finset I, ∑ i ∈ s, l i (h.proj i y) = y := by
  obtain ⟨x, s, rfl⟩ := h.spans y

  exact ⟨s, Finset.sum_congr rfl fun i hi => by simp [proj_apply, hi]⟩

lemma DirectSumBasis.comm {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] {l : I → V →ₗ[ℂ] W}
    (h : DirectSumBasis l) (a : V →ₗ[ℂ] V) (b : W →ₗ[ℂ] W)
    (e : ∀ i x, b (l i x) = l i (a x)) (i y) :
    a (h.proj i y) = h.proj i (b y) := by
  induction y using h.induct with
  | zero => simp
  | add => simp [*]
  | row j x =>
    rw [e, proj_apply, proj_apply]
    split <;> simp

lemma DirectSumBasis.coh {l : I → X →ₗ[ℂ] Y} {p : I → Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y}
    (h : DirectSumBasis l) (w : ∀ i, CohomologyAction (l i) (p i)) :
    DirectSumBasis p := by
  have df := h.comm X.d Y.d (fun i => (w i).diff)
  apply of_directSumBasis
  · intro x s m i hi
    choose x' dx mx using fun i => X.surj (x i)
    have z : (∑ i ∈ s, p i (X.cl (x' i) (dx i))) = 0 := by simpa only [mx]
    simp only [(w _).cls] at z
    rw [cl_sum, cl_vanish] at z
    obtain ⟨y, hy⟩ := z
    rw [←mx, cl_vanish]
    exact ⟨h.proj i y, by simp [df, hy, proj_apply, hi]⟩

  · intro y
    obtain ⟨y, dy, rfl⟩ := Y.surj y
    obtain ⟨s, m⟩ := h.reconstruct y
    refine ⟨fun i => X.cl (h.proj i y) (by rw [df, dy, map_zero]), s, ?_⟩
    simp only [(w _).cls]
    rw [cl_sum]
    exact Cochain.cl_congr _ m

lemma DirectSumBasis.finite_iff {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] {l : I → V →ₗ[ℂ] W} [Fintype I] :
    DirectSumBasis l ↔ Bijective (fun x : I → V => ∑ i, l i (x i)) := by
  unfold DirectSumBasis
  rw [← Bijective.of_comp_iff (Finsupp.lsum ℂ l) (Finsupp.equivFunOnFinite.symm.bijective)]
  rw [show (Finsupp.lsum ℂ l) ∘ Finsupp.equivFunOnFinite.symm =
      (fun x : I → V => ∑ i, l i (x i)) by
    funext x
    rw [Function.comp_apply, Finsupp.lsum_apply, Finsupp.sum_fintype _ _ (by simp)]
    rfl]

end JetCharts

end

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

variable {P N G : Type} [Group P] [Group N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {B : SemidirectProduct S R O}
  {X Y : ParameterSpace S}
  {f : Y.Map X (.id P)}
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace Saturation

def HomogeneousWeight (a : invariantAlgebra X) :=
  ∃ n, a.val ∈ X.levelsOfFunctions.component (loopDegree n)

lemma HomogeneousWeight.one (X : ParameterSpace S) : HomogeneousWeight (X := X) 1 :=
  ⟨0, by rw [loop_zero]; exact X.coordinateDGA.one_mem⟩

lemma HomogeneousWeight.mul {a b : invariantAlgebra X} (ha : HomogeneousWeight a)
    (hb : HomogeneousWeight b) :
    HomogeneousWeight (a*b) := by
  obtain ⟨n, ha⟩ := ha
  obtain ⟨m, hb⟩ := hb
  exact ⟨n+m, by rw [loop_add]; exact X.coordinateDGA.mul_mem ha hb⟩

lemma HomogeneousWeight.map {a : invariantAlgebra X} (ha : HomogeneousWeight a)
    (f : Y.Map X (.id P)) :
    HomogeneousWeight (invariantAlgebraMap f a) := by
  obtain ⟨n, h⟩ := ha
  exact ⟨n, f.dmap_take.graded h⟩

def invariant (X : ParameterSpace S) : MonoidAction (invariantAlgebra X) X.CoordinateRing :=
  ((Algebra.lmul ℂ _).comp (invariantAlgebra X).val).toMonoidHom

lemma invariant_maps (a : invariantAlgebra X) :
    X.inducedAction.Intertwines X.inducedAction (invariant X a) := by
  intro g x
  change a.val * X.inducedAction g x = X.inducedAction g (a.val*x)
  rw [X.compatibleAction_coordinateRing.acts.mul, a.property]

def scalarAction (B : SemidirectProduct S R O) (X : ParameterSpace S) :
    MonoidAction (invariantAlgebra X) (CESections B X) :=
  ((Algebra.lmul ℂ _).comp (invariantMap B X)).toMonoidHom

lemma scalarAction_val (a : invariantAlgebra X) (x : CESections B X) :
    inclusion B X (scalarAction B X a x) = ((invariant X a).lTensor _) (inclusion B X x) :=
  inclusion_invariantMap_mul a x

lemma scalarAction_cohomologyAction (B : SemidirectProduct S R O) {a : invariantAlgebra X}
    (h : HomogeneousWeight a) :
    CohomologyAction (X := (ceAlgebra B X).complex) (Y := (ceAlgebra B X).complex)
      (scalarAction B X a) ((ceAlgebra B X).mul (invariantClass B X a).val) := by
  obtain ⟨n, h⟩ := h
  exact CohomologyAction.invariantSeries ((ceAlgebra B X).compPair ..) (invariantMap_cycle a)
    (invariantMap_grade h) (loop_eps n)

lemma pullCESections_cohomologyAction (B : SemidirectProduct S R O) (f : Y.Map X (.id P)) :
    CohomologyAction (X := (ceAlgebra B X).complex) (Y := (ceAlgebra B Y).complex)
      (pullCESections (.id B) f).toLinearMap
      ((cePullback (.id B) f).mapCohomology (i := ()) (i' := ())).toLinearMap := by
  let u := Morita.DGAlgebra.chainMap (ceAlgebraHom (.id B) f)

  have : ((cePullback (.id B) f).mapCohomology (i := ()) (i' := ())).toLinearMap = (mapH u).map :=
    LinearMap.ext (Morita.toQuasiFunctor_cohomology _ () ())
  rw [this]
  exact CohomologyAction.hom u

abbrev TrivialOnFibers {C : DifferentialFamily X V} {D : DifferentialFamily Y V} (F : C.Map D f) :=
  ∀ y, F.val y = LinearMap.id

lemma trivialOnFibers_base (C : DifferentialFamily X V) (f : Y.Map X (.id P)) :
    TrivialOnFibers (C.toBase f (.id _)) := fun _ => rfl

lemma invariant_rTensor (a : invariantAlgebra X) :
    (invariant X a).rTensor V = DifferentialFamily.scalar X V a.val := by
  apply LinearMap.ext; intro x
  induction x with
  | add => simp [*]
  | tmul =>
    rw [LinearMap.rTensor_tmul, DifferentialFamily.scalar_apply, TensorProduct.smul_tmul']
    rfl

lemma intertwines_invariant (C : DifferentialFamily X V) (a : invariantAlgebra X) :
    C.gauge.Intertwines C.gauge ((invariant X a).rTensor V) := by
  rw [invariant_rTensor]
  intro g t; rw [← gauge_scalar, a.property]

def inducedAction (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :
    MonoidAction (invariantAlgebra X) (CEComponents B C) where
  toFun a := sectionAction B C (invariantMap B X a)
  map_one' := LinearMap.ext fun _ => by rw [map_one,sectionAction_one]; rfl
  map_mul' _ _ := LinearMap.ext fun _ => by rw [map_mul,sectionAction_mul]; rfl

lemma inducedAction_val {C : DifferentialFamily X V} (a : invariantAlgebra X)
    (x : CEComponents B C) :
    (inducedAction B C a x).val = (((invariant X a).rTensor V).lTensor _) x.val := by
  rw [invariant_rTensor]
  exact sectionAction_invariantMap_val a x

abbrev coefficientComplex (B : SemidirectProduct S R O) (C : DifferentialFamily X V) :=
  (DerivedBimodule.module (cePair B C)).c () ()

abbrev cycleAction (B : SemidirectProduct S R O) (C : DifferentialFamily X V)
    (a : invariantAlgebra X) :
    Morita.Cohomology (coefficientComplex B C) →ₗ[ℂ] Morita.Cohomology (coefficientComplex B C) :=
  (DerivedBimodule.module (cePair B C)).leftAction (invariantClass B X a).val

lemma inducedAction_cohomologyAction (B : SemidirectProduct S R O) (C : DifferentialFamily X V)
    {a : invariantAlgebra X} (h : HomogeneousWeight a) :
    CohomologyAction (inducedAction B C a) (cycleAction B C a) := by
  obtain ⟨n, h⟩ := h
  exact CohomologyAction.invariantSeries ((DerivedBimodule.module (cePair B C)).pairLeft () () ())
    (invariantMap_cycle a) (invariantMap_grade h) (loop_eps n)

lemma mapSections_cohomologyAction (B : SemidirectProduct S R O) {C : DifferentialFamily X V}
    {D : DifferentialFamily Y V} (F : C.Map D f) :
    CohomologyAction (X := coefficientComplex B C) (Y := coefficientComplex B D)
      (mapSections (.id B) F)
      ((DerivedBimodule.moduleMapOver (cePairHom (.id B) F)).classMap (i := ())
          (j := ())).toLinearMap :=
  CohomologyAction.hom ((cePairHom (.id B) F).app ())

end Saturation

open Saturation

structure LocalizesCohomology {X Y : DerivedBimodule.AlgebraModule} (g : X ⟶ Y)
    (D : Set (Morita.AlgebraCohomology X.base)) : Prop where
  ker (x : (DerivedBimodule.module X).cohomology () ()) :
    (DerivedBimodule.moduleMapOver g).classMap x = 0 →
    ∃ a ∈ Submonoid.closure D, a.val ▷ x = 0
  sur (y : (DerivedBimodule.module Y).cohomology () ()) :
    ∃ a ∈ Submonoid.closure D, ∃ x : (DerivedBimodule.module X).cohomology () (),
      ((Morita.toQuasiFunctor g.base).ring a).val ▷ y = (DerivedBimodule.moduleMapOver g).classMap x

structure LocalizesInvariants (f : Y.Map X (.id P)) (D : Set (invariantAlgebra X)) : Prop where
  loop : ∀ a ∈ D, HomogeneousWeight a
  localizes : Localizes ((invariantAlgebra X).val '' D) f.take

namespace LocalizesInvariants

variable {D : Set (invariantAlgebra X)} (h : LocalizesInvariants f D)

include h

lemma loop_mem {a} (ha : a ∈ Submonoid.closure D) : HomogeneousWeight a :=
  Submonoid.closure_induction h.loop (.one X) (fun _ _ _ _ => HomogeneousWeight.mul) ha

lemma run :
    EquivariantSaturation (Submonoid.closure D) (invariant X)
      ((invariant Y).comp (invariantAlgebraMap f).toMonoidHom) f.take.toLinearMap where
  step _ _ := map_mul f.take _ _
  ker x hx := by
    obtain ⟨d, hd, m⟩ := h.localizes.ker x hx
    obtain ⟨a, ha, rfl⟩ := Localizes.image hd
    exact ⟨a, ha, m⟩

  sur y := by
    obtain ⟨d, hd, x, m⟩ := h.localizes.sur y
    obtain ⟨a, ha, rfl⟩ := Localizes.image hd
    exact ⟨a, ha, x, m⟩

lemma pullCESections_run (B : SemidirectProduct S R O) :
    EquivariantSaturation (Submonoid.closure D) (scalarAction B X)
      ((scalarAction B Y).comp (invariantAlgebraMap f).toMonoidHom)
        (pullCESections (.id B) f).toLinearMap := by
  refine (h.run.lTensor _).invariants B.reductive
    (B.diagonalAction_maps (ρ := X.inducedAction) (σ := Y.inducedAction) f.inducedAction_take)
    (fun _ _ => scalarAction_val ..) (fun _ _ => scalarAction_val (invariantAlgebraMap f _) _) ?_
  intro x
  exact (inclusion_pullCESections (.id B) f x).trans (by rw [raw_id]; rfl)

lemma loc (B : SemidirectProduct S R O) :
    Morita.IsLocalization (Morita.generatedFamilies (invariantClass B X '' D))
      (cePullback (.id B) f) := by
  apply Localizes.loc
  · have r := (h.pullCESections_run B).coh
      (X := (ceAlgebra B X).complex) (Y := (ceAlgebra B Y).complex)
      (fun a ha => scalarAction_cohomologyAction B (h.loop_mem ha))
      (fun a ha => scalarAction_cohomologyAction B ((h.loop_mem ha).map f))
      (pullCESections_cohomologyAction B f)
    constructor
    · rintro _ ⟨a, ha, rfl⟩
      erw [cePullback_invariantClass]
      exact (invariantAlgebra_unit _ (h.localizes.inv _ ⟨a, ha, rfl⟩)).map _
    · intro x hx
      obtain ⟨a, ha, e⟩ := r.ker x.val hx
      exact ⟨_, Localizes.mem ha, e⟩
    · intro y
      obtain ⟨a, ha, x, e⟩ := r.sur y.val
      exact ⟨_, Localizes.mem ha, x, by erw [cePullback_invariantClass]; exact e⟩

  · apply Morita.CentralFractions.centralAntidiagonal_ore
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, ga⟩ := h.loop a ha
    rw [show loopDegree n = Morita.CentralFractions.antidiagonal
        n by simp [loopDegree, ofDiagonal, Morita.CentralFractions.antidiagonal]] at ga
    exact ⟨⟨n, invariantClass_gr ga⟩, invariantClass_comm a⟩

variable {C : DifferentialFamily X V} {E : DifferentialFamily Y V} {F : C.Map E f}

lemma mapSections_run (B : SemidirectProduct S R O) (e : TrivialOnFibers F) :
    EquivariantSaturation (W := CEComponents B E) (Submonoid.closure D) (inducedAction B C)
      ((inducedAction B E).comp (invariantAlgebraMap f).toMonoidHom) (mapSections (.id B) F) := by
  have k := h.run.rTensor V
  have t : f.take.toLinearMap.rTensor V = F.pull :=
    (F.pull_constant _ e).symm
  rw [t] at k
  refine (k.lTensor _).invariants B.reductive
    (B.diagonalAction_maps (ρ := C.gauge) (σ := E.gauge) F.gauge)
    (fun _ _ => inducedAction_val ..) (fun _ _ => inducedAction_val (invariantAlgebraMap f _) _) ?_
  intro x
  erw [mapSections_val, raw_id]
  rfl

lemma localizesCohomology (B : SemidirectProduct S R O) (e : TrivialOnFibers F) :
    LocalizesCohomology (cePairHom (.id B) F) (invariantClass B X '' D) := by
  have r := (h.mapSections_run B e).coh (X := coefficientComplex B C) (Y := coefficientComplex B E)
    (fun a ha => inducedAction_cohomologyAction B C (h.loop_mem ha))
    (fun a ha => inducedAction_cohomologyAction B E ((h.loop_mem ha).map f))
    (mapSections_cohomologyAction B F)
  constructor
  · intro x hx
    obtain ⟨a, ha, z⟩ := r.ker x hx
    exact ⟨_, Localizes.mem ha, z⟩

  · intro y
    obtain ⟨a, ha, x, z⟩ := r.sur y
    refine ⟨_, Localizes.mem ha, x, ?_⟩
    erw [cePullback_invariantClass (.id B) f a]
    exact z

end LocalizesInvariants

variable {I : Type}

/-- Rows from a central chain basis. -/
structure CentralCycleBasis {A B : Morita.DGAlgebra} (g : A ⟶ B) (z : I → B.complex) : Prop where
  degree (i) : z i ∈ B.complex.G 0
  cycle (i) : B.complex.d (z i) = 0
  comm (i y) : (B.compPair () () ()).e (z i) y = (B.compPair () () ()).e y (z i)
  directSumBasis : DirectSumBasis (fun i => ((B.compPair () () ()).e (z i)).comp (Morita.DGAlgebra.chainMap g).map)

def CycleActionBasis {X Y : DerivedBimodule.AlgebraModule} (g : X ⟶ Y)
    (z : I → Morita.AlgebraCohomology Y.base) :
    Prop :=
  DirectSumBasis (fun i => ((DerivedBimodule.module Y).leftAction (z i).val).comp
    ((DerivedBimodule.moduleMapOver g).classMap (i := ()) (j := ())).toLinearMap)

namespace CentralCycleBasis

variable {A B : Morita.DGAlgebra} {g : A ⟶ B} {z : I → B.complex} (h : CentralCycleBasis g z)

def cycleClass (i : I) : Morita.AlgebraCohomology B := Morita.toEnd (B.complex.cl (z i) (h.cycle i))

lemma gr (i) : Morita.Homogeneous 0 (h.cycleClass i).val :=
  B.complex.cl_G _ (h.degree i)

lemma central (i) (y : Morita.AlgebraCohomology B) : Commute (h.cycleClass i) y := by
  obtain ⟨y, dy, rfl⟩ := B.complex.surj y.val
  exact Cochain.cl_congr B.complex (h.comm i y)

lemma columns : DirectSumBasis (fun i =>
      (LinearMap.mul ℂ (Morita.AlgebraCohomology B) (h.cycleClass i)).comp (Morita.toQuasiFunctor g).ring.toLinearMap) := by

  change DirectSumBasis (fun i => (B.mul (h.cycleClass i).val).comp
      ((Morita.toQuasiFunctor g).mapCohomology (i := ()) (i' := ())).toLinearMap)
  have t : ((Morita.toQuasiFunctor g).mapCohomology (i := ()) (i' := ())).toLinearMap =
      (mapH (Morita.DGAlgebra.chainMap g)).map := LinearMap.ext (Morita.toQuasiFunctor_cohomology _ () ())
  simp only [t]
  exact h.directSumBasis.coh (X := A.complex) (Y := B.complex) fun i =>
    (CohomologyAction.invariantSeries (B.compPair () () ()) (h.cycle i) (h.degree i) (loop_eps 0)).comp (CohomologyAction.hom _)

lemma multiplication_basis : DirectSumBasis (fun i =>
      ((LinearMap.mul ℂ (Morita.AlgebraCohomology B)).flip (h.cycleClass i)).comp (Morita.toQuasiFunctor g).ring.toLinearMap) := by
  convert h.columns using 1
  funext i; exact LinearMap.ext fun _ => (h.central i _).eq.symm

end CentralCycleBasis

structure DegreeZeroBasis (f : Y.Map X (.id P)) (z : I → invariantAlgebra Y) : Prop where
  degree (i) : (z i).val ∈ Y.levelsOfFunctions.component 0
  directSumBasis : DirectSumBasis (fun i => (invariant Y (z i)).comp f.take.toLinearMap)

namespace DegreeZeroBasis

variable {z : I → invariantAlgebra Y} (h : DegreeZeroBasis f z)

include h

lemma centralCycleBasis (B : SemidirectProduct S R O) :
    CentralCycleBasis (ceAlgebraHom (.id B) f) (fun i => invariantMap B Y (z i)) where
  degree i := invariantMap_grade (h.degree i)
  cycle i := invariantMap_cycle _
  comm _ _ := invariantMap_comm _ _
  directSumBasis := by
    change DirectSumBasis (X := CESections B X) (Y := CESections B Y)
      (fun i => (scalarAction B Y (z i)).comp (pullCESections (.id B) f).toLinearMap)
    refine (h.directSumBasis.lTensor _).invariants (fun i =>
      B.diagonalAction_maps ((invariant_maps _).comp f.inducedAction_take)) ?_
    intro i x

    exact (scalarAction_val (z i) (pullCESections (.id B) f x)).trans
      (by rw [inclusion_pullCESections (.id B) f x, raw_id, LinearMap.lTensor_comp]; rfl)

lemma cycleActionBasis (B : SemidirectProduct S R O)
    {C : DifferentialFamily X V} {D : DifferentialFamily Y V} {F : C.Map D f}
      (e : TrivialOnFibers F) :
    CycleActionBasis (cePairHom (.id B) F) (fun i => invariantClass B Y (z i)) := by
  have t : DirectSumBasis (X := CEComponents B C) (Y := CEComponents B D)
      (fun i => (inducedAction B D (z i)).comp (mapSections (.id B) F)) := by
    have r := h.directSumBasis.rTensor V
    have eq : f.take.toLinearMap.rTensor V = F.pull :=
      (F.pull_constant _ e).symm
    simp only [LinearMap.rTensor_comp, eq] at r
    refine (r.lTensor _).invariants (fun i =>
      B.diagonalAction_maps ((intertwines_invariant D _).comp F.gauge)) ?_
    intro i x
    exact (inducedAction_val (z i) (mapSections (.id B) F x)).trans
      (by rw [mapSections_val (.id B) F x, raw_id, LinearMap.lTensor_comp]; rfl)
  exact t.coh (X := coefficientComplex B C) (Y := coefficientComplex B D) (fun i =>
    (inducedAction_cohomologyAction B D ⟨0, h.degree i⟩).comp (mapSections_cohomologyAction B F))

lemma multiplication_basis (B : SemidirectProduct S R O) :
    DirectSumBasis (fun i =>
      ((LinearMap.mul ℂ _).flip (invariantClass B Y (z i))).comp
        (cePullback (.id B) f).ring.toLinearMap) :=
  (h.centralCycleBasis B).multiplication_basis

end DegreeZeroBasis

end JetCharts

end

end OAI.Geometry.ExoticSphere
