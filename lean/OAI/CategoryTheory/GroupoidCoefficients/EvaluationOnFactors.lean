import OAI.CategoryTheory.GroupoidCoefficients.FreeFactors

/-!
Evaluation on the free factors respects grading and scaling and is compatible with disjoint unions.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory SuperAlgebra

variable {P : Type} [Group P] {S : DilationGroup P} {X Y : PresentedGroupoid}

namespace CoefficientSystem

variable (O : GroupoidCoefficients.CoefficientSystem S)

/-- Section as viewed in the fiber. -/
abbrev evaluate (X : PresentedGroupoid) (x : (X.holonomySpace S).X) :
    (O.groupoidSystem.algebra X).A →ₗ[ℂ] (O.family X).A :=
  (X.holonomySpace S).evalTensor x

theorem evaluate_diff (x) (a) :
    O.evaluate X x ((O.groupoidSystem.algebra X).dg.d a) =
      (O.family X).algebraFamily.d x (O.evaluate X x a) :=
  (O.family X).algebraFamily.toDifferentialFamily.eval_diff ..

theorem evaluate_gauge (g x a) :
    O.evaluate X x ((O.groupoidSystem.algebra X).ρ g a) =
      (O.family X).algebraFamily.ρ g
        (O.evaluate X ((X.holonomySpace S).act g⁻¹ x) a) :=
  (O.family X).algebraFamily.toDifferentialFamily.eval_gauge ..

theorem evaluate_scale (z x a) :
    O.evaluate X x (scale (O.groupoidSystem.algebra X).dg.toGrading z a) =
      scale (O.family X).algebraFamily.L z
        (O.evaluate X ((X.holonomySpace S).ν z x) a) :=
  (O.family X).algebraFamily.toDifferentialFamily.eval_scale ..

theorem evaluate_ext {a b} (e : ∀ x, O.evaluate X x a = O.evaluate X x b) :
    a = b := (X.holonomySpace S).evalTensor_ext e

theorem evaluate_weights (x a) :
    O.evaluate X x ((O.weights.step X).h a) =
      (O.family X).weightOperator (O.evaluate X x a) :=
  (O.family X).eval_operator a x

theorem evaluate_row (F : X.V ⥤ Y.V) (y a) :
    O.evaluate Y y ((O.groupoidSystem.induced F).h a) =
      (O.map F).val y (O.evaluate X (PresentedGroupoid.pullback S F y) a) :=
  (O.map F).eval_take ..

/-- Constant operation on fibers. -/
def gradeOperator (X : PresentedGroupoid) (l : (O.family X).A →ₗ[ℂ] (O.family X).A) :
    (O.groupoidSystem.algebra X).A →ₗ[ℂ] (O.groupoidSystem.algebra X).A :=
  TensorProduct.map LinearMap.id l

theorem evaluate_gradeOperator (l x a) :
    O.evaluate X x (O.gradeOperator X l a) = l (O.evaluate X x a) :=
  (X.holonomySpace S).evalTensor_map ..

namespace FreeFactors

variable {O} (L : FreeFactors O)

def supportedOn (X : PresentedGroupoid) (I : Set X.V) (J : Set X.E) :
    Submodule ℂ (O.groupoidSystem.algebra X).A :=
  ⨅ x, (L.part X I J).comap (O.evaluate X x)

theorem mem_supportedOn {I J a} :
    a ∈ L.supportedOn X I J ↔ ∀ x, O.evaluate X x a ∈ L.part X I J :=
  Submodule.mem_iInf _

section
variable {I : Set X.V} {J : Set X.E} {a : (O.groupoidSystem.algebra X).A}

theorem supportedOn_grade (I J) :
    GradedSubspace (O.groupoidSystem.algebra X).dg.toGrading (L.supportedOn X I J) := by
  intro z a ha
  rw [L.mem_supportedOn] at *
  intro x
  rw [O.evaluate_scale]
  exact L.part_grade _ _ _ (ha _)

theorem supportedOn_gauge (I J) :
    (O.groupoidSystem.algebra X).ρ.Stable (L.supportedOn X I J) := by
  intro g a ha
  rw [L.mem_supportedOn] at *
  intro x
  rw [O.evaluate_gauge]
  exact L.part_gauge _ _ _ (ha _)

theorem supportedOn_weights (ha : a ∈ L.supportedOn X I J) :
    (O.weights.step X).h a ∈ L.supportedOn X I J := by
  rw [L.mem_supportedOn] at *
  intro x
  rw [O.evaluate_weights]
  exact L.part_weightOperator (ha _)

theorem supportedOn_mono {I' J'} (hi : I ⊆ I') (hj : J ⊆ J') :
    L.supportedOn X I J ≤ L.supportedOn X I' J' :=
  fun _ ha => L.mem_supportedOn.mpr (fun x => L.part_mono hi hj (L.mem_supportedOn.mp ha x))

theorem supportedOn_intermediateSubspace {e} (both : ∀ j ∈ J, X.src j ∈ I ∧ X.tgt j ∈ I)
    (hi : X.src e ∉ I) (ht : X.tgt e ∈ I) :
    IntermediateSubspace (L.supportedOn X I J) (L.supportedOn X I (insert e J))
      (L.supportedOn X (insert (X.src e) I) (insert e J))
      (O.groupoidSystem.algebra X).dg.d (O.gradeOperator X (L.projectEdge e)) := by
  have p := L.intermediateSubspace both hi ht
  refine ⟨L.supportedOn_mono le_rfl (Set.subset_insert _ _),
    L.supportedOn_mono (Set.subset_insert _ _) le_rfl, ?_, ?_, ?_, ?_⟩ <;> intro a ha
  · rw [L.mem_supportedOn] at *
    intro x; rw [O.evaluate_gradeOperator]
    exact (p x).image (ha x)
  · refine O.evaluate_ext (fun x => ?_)
    rw [map_zero, O.evaluate_gradeOperator]
    exact (p x).vanishes (L.mem_supportedOn.mp ha x)
  · rw [L.mem_supportedOn] at *
    intro x; rw [map_add, O.evaluate_diff, O.evaluate_gradeOperator]
    exact (p x).back (ha x)
  · rw [L.mem_supportedOn] at *
    intro x; rw [map_add, O.evaluate_gradeOperator, O.evaluate_diff]
    exact (p x).homotopy_d_mem (ha x)

end

/-- Exhaustion when finite pieces cover each generator. -/
theorem supportedOn_exhaust {M : Type} [Preorder M] [Nonempty M] [IsDirectedOrder M]
    {I : M → Set X.V} {J : M → Set X.E}
    (mi : Monotone I) (mj : Monotone J)
    (vi : ∀ i, ∃ m, i ∈ I m) (vj : ∀ j, ∃ m, j ∈ J m)
    (a : (O.groupoidSystem.algebra X).A) :
    ∃ m, a ∈ L.supportedOn X (I m) (J m) := by
  let m₀ := Classical.ofNonempty (α := M)
  have hit (a : (O.family X).A) : ∃ m, a ∈ L.part X (I m) (J m) := by
    induction a using (L.vertexEdgeFactors X).induction with
    | dot i q =>
      obtain ⟨m, h⟩ := vi i
      exact ⟨m, L.vertexInclusion_part h q⟩
    | rope j u =>
      obtain ⟨m, h⟩ := vj j
      exact ⟨m, L.edgeInclusion_part h u⟩
    | scalar => exact ⟨m₀,Subalgebra.algebraMap_mem _ _⟩
    | add _ _ hx hy =>
      obtain ⟨m, hx⟩ := hx
      obtain ⟨n, hy⟩ := hy
      obtain ⟨k, p, q⟩ := exists_ge_ge m n
      exact ⟨k, Submodule.add_mem _ (L.part_mono (mi p) (mj p) hx)
        (L.part_mono (mi q) (mj q) hy)⟩
    | mul _ _ hx hy =>
      obtain ⟨m, hx⟩ := hx
      obtain ⟨n, hy⟩ := hy
      obtain ⟨k, p, q⟩ := exists_ge_ge m n
      exact ⟨k, L.mul_part (L.part_mono (mi p) (mj p) hx)
        (L.part_mono (mi q) (mj q) hy)⟩
  induction a using TensorProduct.inductionOn with
  | tmul f a =>
    obtain ⟨m, h⟩ := hit a
    refine ⟨m, L.mem_supportedOn.mpr (fun x => ?_)⟩
    erw [CoefficientSystem.evaluate, ParameterSpace.evalTensor_tmul]
    exact Submodule.smul_mem _ _ h
  | add _ _ hx hy =>
    obtain ⟨m, hx⟩ := hx
    obtain ⟨n, hy⟩ := hy
    obtain ⟨k, p, q⟩ := exists_ge_ge m n
    exact ⟨k, Submodule.add_mem _ (L.supportedOn_mono (mi p) (mj p) hx)
      (L.supportedOn_mono (mi q) (mj q) hy)⟩

variable {F : X.V ⥤ Y.V} {φ : X.E → Y.E}

theorem mapFactors_injective (iv : Function.Injective F.obj) (ie : Function.Injective φ) :
    Function.Injective (L.mapFactors F φ) :=
  (L.vertexEdgeFactors X).reindex_injective _ _ _ iv ie (O.family Y).scalar_injective

theorem induced_eq_tensorMap (t : PreservesGenerators F φ) (a) :
    (O.groupoidSystem.induced F).h a =
      TensorProduct.map (PresentedGroupoid.pullback S F).take.toLinearMap
        (L.mapFactors F φ).lin a :=
  O.evaluate_ext fun y => by
    rw [O.evaluate_row, L.map _ _ t]
    exact (ParameterSpace.Map.evalTensor_take (PresentedGroupoid.pullback S F)
        (L.mapFactors F φ).lin a y).symm

end FreeFactors

end CoefficientSystem

namespace PreservesGenerators

theorem pullback_edge (S : DilationGroup P) {F : X.V ⥤ Y.V} {φ}
    (t : PreservesGenerators F φ) (y) (e) :
    PresentedGroupoid.pullback S F y e = y (φ e) := by
  change Y.pathProduct y (F.map (X.edge e)) = _
  have z {a b : Y.V} (e : a = b) : Y.pathProduct y (eqToHom e) = 1 := by
    subst b
    exact Y.pathProduct_id ..
  rw [t.map, Y.pathProduct_comp, Y.pathProduct_comp, Y.pathProduct_edge, z, z, one_mul, mul_one]

variable {Z : PresentedGroupoid}

private def amalgam (S : DilationGroup P) (F : X.V ⥤ Z.V) (G : Y.V ⥤ Z.V) :
    ((X.holonomySpace S).CoordinateRing ⊗[ℂ] (Y.holonomySpace S).CoordinateRing) →ₗ[ℂ]
      (Z.holonomySpace S).CoordinateRing :=
  TensorProduct.lift (pairProduct (PresentedGroupoid.pullback S F).take
      (PresentedGroupoid.pullback S G).take)

private theorem amalgam_bijective (S : DilationGroup P) {F : X.V ⥤ Z.V} {G : Y.V ⥤ Z.V} {φ ψ}
    (t : PreservesGenerators F φ) (u : PreservesGenerators G ψ)
    (h : Bijective (Sum.elim φ ψ)) :
    Bijective (amalgam S F G) := by
  let j := Equiv.ofBijective _ h
  refine ParameterSpace.two_sided (X := X.holonomySpace S) (Y := Y.holonomySpace S)
    (Z := Z.holonomySpace S)
    (PresentedGroupoid.pullback S F) (PresentedGroupoid.pullback S G) (fun z => Sum.elim z.1 z.2 ∘ j.symm)
    ?_ ?_ ?_ ?_ _ ?_
  · apply IsRegular.pi
    intro i
    simp only [Function.comp_apply]
    cases j.symm i with
    | inl e => exact (IsRegular.eval (fun _ => S.O) e).comp IsRegular.fst
    | inr e => exact (IsRegular.eval (fun _ => S.O) e).comp IsRegular.snd
  · intro x y
    exact funext fun e => (t.pullback_edge ..).trans
      (congrArg (Sum.elim x y) (j.symm_apply_apply (.inl e)))
  · intro x y
    exact funext fun e => (u.pullback_edge ..).trans
      (congrArg (Sum.elim x y) (j.symm_apply_apply (.inr e)))
  · intro z; funext e
    obtain ⟨e, rfl⟩ := j.surjective e
    rw [Function.comp_apply, j.symm_apply_apply]
    cases e with
    | inl e => exact t.pullback_edge ..
    | inr e => exact u.pullback_edge ..
  · intro a b z
    change (Z.holonomySpace S).eval z ((PresentedGroupoid.pullback S F).take a *
        (PresentedGroupoid.pullback S G).take b) = _
    rw [map_mul, ParameterSpace.Map.eval_take, ParameterSpace.Map.eval_take]

theorem refl (X : PresentedGroupoid) : PreservesGenerators (𝟭 X.V) id where
  src _ := rfl
  tgt _ := rfl
  map e := by
    change X.edge e = 𝟙 _ ≫ X.edge e ≫ 𝟙 _
    simp

theorem west (X Y : PresentedGroupoid) : PreservesGenerators (X.west Y) Sum.inl where
  src _ := rfl
  tgt _ := rfl
  map e := by
    change (X.disjointUnion Y).edge (.inl e) = 𝟙 _ ≫ (X.disjointUnion Y).edge (.inl e) ≫ 𝟙 _
    simp

theorem east (X Y : PresentedGroupoid) : PreservesGenerators (X.east Y) Sum.inr where
  src _ := rfl
  tgt _ := rfl
  map e := by
    change (X.disjointUnion Y).edge (.inr e) = 𝟙 _ ≫ (X.disjointUnion Y).edge (.inr e) ≫ 𝟙 _
    simp

end PreservesGenerators

namespace CoefficientSystem.FreeFactors

section
variable {R A T B N C K : Type}
  [AddCommGroup R] [Module ℂ R] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]

open TensorProduct

private theorem pullCoordinates_two (f : R ⊗[ℂ] T →ₗ[ℂ] N) (g : A ⊗[ℂ] B →ₗ[ℂ] C)
    (k : T ⊗[ℂ] B →ₗ[ℂ] K)
    (m : (R ⊗[ℂ] A) ⊗[ℂ] K →ₗ[ℂ] (N ⊗[ℂ] C))
    (hf : Bijective f) (hg : Bijective g) (hk : Bijective k)
    (h : ∀ r a t b, m ((r ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] k (t ⊗ₜ[ℂ] b)) =
                   f (r ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] g (a ⊗ₜ[ℂ] b)) :
    Bijective m := by
  have e : m ∘ₗ TensorProduct.map LinearMap.id k =
      TensorProduct.map f g ∘ₗ (tensorTensorTensorComm ℂ R A T B).toLinearMap := by
    ext
    simp [h]
  apply (Bijective.of_comp_iff m
    (map_bijective (f := LinearMap.id) Function.bijective_id hk)).mp
  rw [← LinearMap.coe_comp, e]
  exact (map_bijective hf hg).comp (LinearEquiv.bijective _)

end

variable {O : GroupoidCoefficients.CoefficientSystem S} (L : FreeFactors O)
variable {I : Type} {D : SuperAlgebra}

private theorem holonomySpace (M : VertexEdgeFactors I X.E L.Q L.H D)
    {d : I → X.V} (hd : Function.Injective d) :
    ∃ k : (X.holonomySpace S).CoordinateRing ⊗[ℂ] D →ₗ[ℂ]
          L.supportedOn X (Set.range d) Set.univ,
      Bijective k ∧ ∀ r a, (k (r ⊗ₜ[ℂ] a)).val =
        r ⊗ₜ[ℂ] (M.reindex (L.vertexEdgeFactors X) d id a) := by
  let f := M.reindex (L.vertexEdgeFactors X) d id
  have inj : Function.Injective f.lin :=
    M.reindex_injective _ _ _ hd Function.injective_id (O.family X).scalar_injective
  have range : f.lin.range = L.part X (Set.range d) Set.univ := by
    have e := M.reindex_range (L.vertexEdgeFactors X) d id
    rw [Set.range_id] at e
    exact congrArg Subalgebra.toSubmodule e
  let Xs := X.holonomySpace S
  let W := L.supportedOn X (Set.range d) Set.univ
  let i := TensorProduct.map (LinearMap.id (M := Xs.CoordinateRing)) f.lin
  have mem (a) : i a ∈ W := by
    rw [show W = _ from rfl, L.mem_supportedOn]
    intro x
    rw [← range]
    exact ⟨Xs.evalTensor x a, (Xs.evalTensor_map _ _ _).symm⟩
  refine ⟨i.codRestrict W mem, ⟨?_, ?_⟩, fun r a => TensorProduct.map_tmul ..⟩
  · intro a b e
    refine Xs.evalTensor_ext fun x => inj ?_
    rw [← Xs.evalTensor_map, ← Xs.evalTensor_map]
    exact congrArg (fun a => O.evaluate X x a.val) e
  · obtain ⟨l, h⟩ := f.lin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    intro a
    refine ⟨TensorProduct.map LinearMap.id l a.val, Subtype.ext ?_⟩
    change i _ = _
    apply Xs.evalTensor_ext
    intro x
    unfold i
    erw [Xs.evalTensor_map, Xs.evalTensor_map]
    obtain ⟨b, e⟩ := show Xs.evalTensor x a.val ∈ f.lin.range from
      range.symm ▸ L.mem_supportedOn.mp a.property x
    rw [← e, show l (f.lin b) = b from DFunLike.congr_fun h b]

variable {Z : PresentedGroupoid}

private theorem tensorFactor_bijective {K : Type} [AddCommGroup K] [Module ℂ K]
    {F : X.V ⥤ Z.V} {G : Y.V ⥤ Z.V} {φ ψ}
    (t : PreservesGenerators F φ) (u : PreservesGenerators G ψ)
    (M : VertexEdgeFactors I Y.E L.Q L.H D) (d : I → Y.V)
    (v : Bijective (Sum.elim F.obj (G.obj ∘ d)))
    (e : Bijective (Sum.elim φ ψ))
    (k : (Y.holonomySpace S).CoordinateRing ⊗[ℂ] D →ₗ[ℂ] K)
    (m : (O.groupoidSystem.algebra X).A ⊗[ℂ] K →ₗ[ℂ] (O.groupoidSystem.algebra Z).A)
    (bk : Bijective k)
    (fm : ∀ x r a, m (x ⊗ₜ[ℂ] k (r ⊗ₜ[ℂ] a)) =
      (O.groupoidSystem.induced F).h x *
        (O.groupoidSystem.induced G).h (r ⊗ₜ[ℂ] (M.reindex (L.vertexEdgeFactors Y) d id a))) :
    Bijective m := by
  let p := pair (L.mapFactors F φ) (M.reindex (L.vertexEdgeFactors Z) (G.obj ∘ d) ψ)
  have bp : Bijective p := (L.vertexEdgeFactors X).mapFactors_tensor M (L.vertexEdgeFactors Z) v e
  refine pullCoordinates_two (PreservesGenerators.amalgam S F G)
    (p.lin ∘ₗ (toTensor (O.family X).superAlgebra D).symm.toLinearMap) k m
    (PreservesGenerators.amalgam_bijective S t u e)
    (by rw [LinearMap.coe_comp]; exact bp.comp (toTensor (O.family X).superAlgebra D |>.symm.bijective)) bk ?_
  intro r a s b
  have c : L.mapFactors G ψ (M.reindex (L.vertexEdgeFactors Y) d id b) =
      M.reindex (L.vertexEdgeFactors Z) (G.obj ∘ d) ψ b :=
    DFunLike.congr_fun (M.reindex_comp (L.vertexEdgeFactors Y) d id (L.vertexEdgeFactors Z) G.obj ψ) b
  erw [fm, L.induced_eq_tensorMap t, L.induced_eq_tensorMap u, TensorProduct.map_tmul,
      TensorProduct.map_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]
  change _ ⊗ₜ[ℂ] (_ * L.mapFactors G ψ _) =
    _ ⊗ₜ[ℂ] p (tmul _ _ a b)
  unfold p
  rw [c, SuperAlgebra.pair_tmul]
  rfl

/-- Extension by an edge set with *no new vertices*, disjointly. Y may have its own vertices,
but we use only its edges' coefficients. -/
theorem free {F : X.V ⥤ Z.V} {G : Y.V ⥤ Z.V} {φ ψ}
    (t : PreservesGenerators F φ) (u : PreservesGenerators G ψ)
    (v : Bijective F.obj)
    (e : Bijective (Sum.elim φ ψ))
    (m : (O.groupoidSystem.algebra X).A ⊗[ℂ] (L.supportedOn Y ∅ Set.univ) →ₗ[ℂ]
        (O.groupoidSystem.algebra Z).A)
    (hm : ∀ x a, m (x ⊗ₜ[ℂ] a) =
      (O.groupoidSystem.induced F).h x * (O.groupoidSystem.induced G).h a.val) :
    Bijective m := by
  let d : Empty → Y.V := Empty.elim
  let M := VertexEdgeFactors.free Empty Y.E L.Q L.H
  have h := L.holonomySpace M (d := d) (fun {i} => Empty.elim i)
  rw [Set.range_eq_empty] at h
  obtain ⟨k, bk, f⟩ := h
  refine L.tensorFactor_bijective t u M d ?_ e k m bk ?_
  · constructor
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (v.injective h)
      · cases y
      · cases x
      · cases x
    · intro z
      obtain ⟨x, rfl⟩ := v.surjective z
      exact ⟨.inl x, rfl⟩
  · intro x r a; rw [hm, f]

include L
theorem tensorComparison {F : X.V ⥤ Z.V} {G : Y.V ⥤ Z.V} {φ ψ}
    (t : PreservesGenerators F φ) (u : PreservesGenerators G ψ)
    (v : Bijective (Sum.elim F.obj G.obj))
    (e : Bijective (Sum.elim φ ψ)) :
    Bijective (O.groupoidSystem.pair F G) := by
  refine L.tensorFactor_bijective t u (L.vertexEdgeFactors Y) id v e LinearMap.id _
    Function.bijective_id ?_
  intro x r a
  have l : (L.vertexEdgeFactors Y).reindex (L.vertexEdgeFactors Y) id id = 𝟙 _ :=
    (L.vertexEdgeFactors Y).ext (by intros; rw [VertexEdgeFactors.reindex_vertexInclusion]; rfl)
      (by intros; rw [VertexEdgeFactors.reindex_edgeInclusion]; rfl)
  rw [l]
  rfl

theorem monoidal : O.groupoidSystem.Monoidal where
  disjointUnion X Y := by
    have sum {I J : Type} : Bijective (Sum.elim Sum.inl Sum.inr : I ⊕ J → _) := by
      rw [show Sum.elim Sum.inl Sum.inr = (id : I ⊕ J → _) from
        funext fun x => by cases x <;> rfl]
      exact Function.bijective_id
    exact L.tensorComparison (PreservesGenerators.west X Y) (PreservesGenerators.east X Y) sum sum
  empty I _ := by
    let x : ((discretePresentation I).holonomySpace S).X := default
    have hv : IsEmpty (discretePresentation I).V := ‹IsEmpty I›
    have he : IsEmpty (discretePresentation I).E := inferInstanceAs (IsEmpty Empty)
    have mon : Bijective (algebraMap ℂ (O.family (discretePresentation I)).A) :=
      (L.vertexEdgeFactors (discretePresentation I)).scalar_bijective
    have there (c : ℂ) :
        O.evaluate (discretePresentation I) x (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
      (((discretePresentation I).holonomySpace S).evalAlg x).commutes c
    constructor
    · intro c d h
      exact mon.injective (by rw [← there, ← there, h])
    · intro a
      obtain ⟨c, hc⟩ := mon.surjective (O.evaluate (discretePresentation I) x a)
      refine ⟨c, O.evaluate_ext fun y => ?_⟩
      rw [Subsingleton.elim y x, there, hc]

end CoefficientSystem.FreeFactors

end

end OAI.CategoryTheory.GroupoidCoefficients
