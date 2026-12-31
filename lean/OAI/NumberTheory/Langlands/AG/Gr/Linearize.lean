module

public import OAI.NumberTheory.Langlands.AG.Gr.Linear
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Linearizing regular functions on an affine group

Any finite list `z` of functions is read by an orbit in a finite-dimensional
representation. We include a spanning property suited to applications.
-/

public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {G : Space k} [Gr G] {J : Type}

/-- Linearization of a family of regular functions. -/
structure Linearize (z : ∀ {A}, G A → J → A) where
  ι : Type
  [finite : Finite ι]
  rep : Rep G ι
  read (A : CommAlgCat.{0} k) : (ι → A) →ₗ[A] (J → A)
  map_read {A B} (φ : A ⟶ B) (v) :
    read B (φ ∘ v) = φ ∘ (read A v)
  hit {A} (x : G A) : ∃ v, read A v = z x
  /-- Response after arbitrary translations agrees with a linear functional
  applied to the values of z on translates in some test ring. -/
  spans {A : CommAlgCat.{0} k} (v : ι → A) :
    ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B) (x : G B) (t : B →+ A),
      (∀ (a : A) b, t (φ a * b) = a * t b) ∧
      ∀ g : G A, read A (rep.act g v) = t ∘ z (G.map φ g * x)

attribute [instance] Linearize.finite

end OAI.NumberTheory.Langlands.AG.Gr
end
end

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {G : Space k} [Gr G] {J : Type}

namespace Linearize

open scoped TensorProduct

variable {R A B : CommAlgCat.{0} k} {I : Type}

abbrev Tensor (R A : CommAlgCat.{0} k) := CommAlgCat.of k (R ⊗[k] A)
def left (A) : R ⟶ Tensor R A := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
def right (R) : A ⟶ Tensor R A := CommAlgCat.ofHom Algebra.TensorProduct.includeRight

def probe (l : R →ₗ[k] k) : Tensor R A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap.comp (l.rTensor A)

lemma probe_tmul (l : R →ₗ[k] k) (r : R) (a : A) :
    probe l (r ⊗ₜ[k] a) = l r • a := by
  simp [probe]

lemma probe_left (l : R →ₗ[k] k) (r : R) :
    probe l (left A r) = l r • 1 :=
  probe_tmul l r (1 : A)

lemma probe_mul (l : R →ₗ[k] k) (v : Tensor R A) (a : A) :
    probe l (v * right R a) = probe l v * a := by
  induction v using TensorProduct.inductionOn with
  | add _ _ h h' => rw [add_mul, map_add, map_add, add_mul, h, h']
  | tmul r b =>
    have e : (r ⊗ₜ[k] b) * right R a = r ⊗ₜ[k] (b*a) := by
      change _ * (1 ⊗ₜ[k] a) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [e, probe_tmul, probe_tmul, smul_mul_assoc]

variable (e : Spec R ≅ G) {T : Type} (b : Module.Basis T k R)

def ev (x : G A) : R ⟶ A := e.inv.app x
def η : G R := e.hom.app (𝟙 R)

omit [Gr G] in
lemma ev_map (φ : A ⟶ B) (x : G A) (r : R) :
    ev e (G.map φ x) r = φ (ev e x r) :=
  congrArg (fun f : R ⟶ B => f r) (e.inv.naturality φ x)

omit [Gr G] in
lemma ev_η (r : R) : ev e (η e) r = r :=
  congrArg (fun f : R ⟶ R => f r) (inv_hom_app e (𝟙 R))

omit [Gr G] in
lemma map_η (x : G A) : G.map (ev e x) (η e) = x := by
  unfold η ev
  erw [← Hom.naturality]
  exact hom_inv_app e x

def terms (r : R) : T →₀ R := by
  classical
  exact TensorProduct.equivFinsuppOfBasisLeft b
    (ev e (G.map (left _) (η e) * G.map (right _) (η e)) r)

lemma expand (r : R) (x y : G A) :
    ev e (x*y) r = ∑ t ∈ (terms e b r).support,
      ev e x (b t) * ev e y (terms e b r t) := by
  classical
  let p := G.map (left _) (η e) * G.map (right _) (η e)
  have z : ev e p r =
      ∑ t ∈ (terms e b r).support, b t ⊗ₜ[k] (terms e b r t) := by
    have h := (TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply (ev e p r)
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at h
    exact h.symm
  let φ : Tensor R R ⟶ A := CommAlgCat.ofHom <|
    Algebra.TensorProduct.lift (ev e x).hom (ev e y).hom (fun _ _ => Commute.all ..)
  have tm (a c : R) : φ (a ⊗ₜ[k] c) = ev e x a * ev e y c :=
    Algebra.TensorProduct.lift_tmul (hfg := fun _ _ => Commute.all ..) ..
  have f : left _ ≫ φ = ev e x := by
    ext a
    change φ (a ⊗ₜ[k] 1) = _
    rw [tm,map_one,mul_one]
  have g : right _ ≫ φ = ev e y := by
    ext c
    change φ (1 ⊗ₜ[k] c) = _
    rw [tm,map_one,one_mul]
  have h : G.map φ p = x*y := by
    unfold p
    rw [base_mul, ← map_comp, ← map_comp, f, g, map_η, map_η]
  rw [← h, ev_map, z, map_sum]
  simp only [tm]


lemma extract (r : R) (x : G A) (t : T) :
    probe (b.coord t)
      (ev e (G.map (left _) (η e) * G.map (right _) x) r)
      = ev e x (terms e b r t) := by
  classical
  rw [expand e b, map_sum]
  simp -index only [ev_map, ev_η, probe_mul, probe_left, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : t ∈ (terms e b r).support
  · rw [Finset.sum_eq_single_of_mem t h]
    · simp
    · intro i _ hi; simp [hi]
  · rw [Finset.sum_eq_zero]
    · simp [Finsupp.notMem_support_iff.mp h]
    · intro i hi; have : i ≠ t := by rintro rfl; contradiction
      simp [this]


structure System (r : J → R) where
  ι : Type
  [ft : Fintype ι]
  u : ι → R
  ind : LinearIndependent k u
  origin (i : ι) : ∃ j t, u i = terms e b (r j) t
  d : J → ι → R
  fact {A : _} (x y : G A) (j : J) :
    ev e (x*y) (r j) = ∑ i, ev e x (d j i) * ev e y (u i)

attribute [instance] System.ft

lemma system [Finite J] (r : J → R) : Nonempty (System e b r) := by
  classical
  let s := ⋃ j, Set.range (terms e b (r j))
  have fs : s.Finite := Set.finite_iUnion fun j => Finsupp.finite_range _
  obtain ⟨I,sub,h,ind⟩ := exists_linearIndependent k s
  let := (fs.subset sub).fintype
  have mem (j : J) (t : T) :
      terms e b (r j) t ∈ Submodule.span k (Set.range (Subtype.val : I → R)) := by
    rw [Subtype.range_coe, h]
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, t, rfl⟩)
  choose c hc using fun j t => (Submodule.mem_span_range_iff_exists_fun k).mp (mem j t)
  let d (j : J) (i : I) := ∑ t ∈ (terms e b (r j)).support, c j t i • b t
  refine ⟨⟨I,Subtype.val,ind,?_,d,?_⟩⟩
  · intro i
    obtain ⟨j,t,e⟩ := Set.mem_iUnion.mp (sub i.property)
    exact ⟨j,t,e.symm⟩
  · intro A x y j
    rw [expand e b]
    simp only [d,map_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hc, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul, mul_smul_comm, smul_mul_assoc]


namespace System
variable {e b} {r : J → R} (s : System e b r)

lemma matrix (i : s.ι) : ∃ m : s.ι → R, ∀ {A : _} (x y : G A),
    ev e (x*y) (s.u i) = ∑ h, ev e x (m h) * ev e y (s.u h) := by
  obtain ⟨j,t,et⟩ := s.origin i
  refine ⟨fun h => terms e b (s.d j h) t, ?_⟩
  intro A x y
  rw [et, ← extract, base_mul, ← mul_assoc, s.fact, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ev_map, probe_mul, extract]

def val (x : G A) (i : s.ι) := ev e x (s.u i)


lemma gener (v : s.ι → A) :
    ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B) (g : G B) (t : B →+ A),
      (∀ (a : A) b, t (φ a * b) = a * t b) ∧
      v = t ∘ s.val g := by
  classical
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp s.ind)
  let d (i : s.ι) := Finsupp.lapply i ∘ₗ f
  have du (i j : s.ι) : d i (s.u j) = if j = i then 1 else 0 := by
    have h := LinearMap.congr_fun hf (Finsupp.single j 1)
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
        LinearMap.id_apply] at h
    change f (s.u j) i = _
    rw [h,Finsupp.single_apply]
  let t : Tensor R A →+ A :=
    { toFun := fun x => ∑ i, probe (d i) x * v i
      map_zero' := by simp
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib] }
  refine ⟨_,right R,G.map (left _) (η e),t,?_,?_⟩
  · intro a b
    rw [mul_comm]
    change ∑ i, probe (d i) (b * right R a) * v i =
      a * ∑ i, probe (d i) b * v i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [probe_mul, ← mul_assoc, mul_comm a]
  · funext j
    change v j = ∑ i, probe (d i) (ev e (G.map (left _) (η e)) (s.u j)) * v i
    rw [ev_map, ev_η]
    rw [Finset.sum_eq_single j]
    · rw [probe_left, du, ite_eq_left rfl, one_smul, one_mul]
    · intro i _ h
      rw [probe_left, du, ite_eq_right (Ne.symm h), zero_smul, zero_mul]
    · simp

def op (x : G A) : (s.ι → A) →ₗ[A] (s.ι → A) where
  toFun v i := ∑ h, ev e x ((s.matrix i).choose h) * v h
  map_add' v w := funext fun _ => by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma op_val (x y : G A) : s.op x (s.val y) = s.val (x*y) :=
  funext fun i => ((s.matrix i).choose_spec x y).symm

lemma op_pull (φ : A ⟶ B) (t : B →+ A) (ht : ∀ a b, t (φ a * b) = a * t b)
    (x : G A) (w : s.ι → B) :
    s.op x (t ∘ w) = t ∘ s.op (G.map φ x) w := by
  funext i
  change ∑ h, ev e x ((s.matrix i).choose h) * t (w h) =
    t (∑ h, ev e (G.map φ x) ((s.matrix i).choose h) * w h)
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [ev_map, ht]

def rep : Rep G s.ι where
  act := s.op
  one v := by
    obtain ⟨_,φ,_,_,ht,rfl⟩ := s.gener v
    rw [op_pull _ φ _ ht, op_val, base_one, one_mul]
  mul x y v := by
    obtain ⟨_,φ,_,_,ht,rfl⟩ := s.gener v
    rw [op_pull _ φ _ ht, op_pull _ φ _ ht, op_pull _ φ _ ht,
      op_val, op_val, op_val, base_mul, mul_assoc]
  map φ x v := by
    funext i
    change ∑ h, ev e (G.map φ x) ((s.matrix i).choose h) * φ (v h) =
      φ (∑ h, ev e x ((s.matrix i).choose h) * v h)
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [ev_map,map_mul]

def read (A : CommAlgCat.{0} k) : (s.ι → A) →ₗ[A] (J → A) where
  toFun v j := ∑ h, ev e 1 (s.d j h) * v h
  map_add' v w := funext fun _ => by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma read_val (x : G A) : s.read A (s.val x) = fun j => ev e x (r j) := by
  funext j
  have h := s.fact 1 x j
  rw [one_mul] at h
  exact h.symm

lemma read_pull (φ : A ⟶ B) (t : B →+ A) (ht : ∀ a b, t (φ a * b) = a * t b)
    (w : s.ι → B) :
    s.read A (t ∘ w) = t ∘ s.read B w := by
  funext j
  change ∑ h, ev e 1 (s.d j h) * t (w h) =
    t (∑ h, ev e 1 (s.d j h) * w h)
  rw [map_sum, ← base_one (G := G) φ]
  exact Finset.sum_congr rfl fun _ _ => by rw [ev_map, ht]

def lin : Linearize (fun x => fun j => ev e x (r j)) where
  ι := s.ι
  rep := s.rep
  read := s.read
  map_read φ v := by
    funext j
    change ∑ h, ev e 1 (s.d j h) * φ (v h) =
      φ (∑ h, ev e 1 (s.d j h) * v h)
    rw [map_sum, ← base_one (G := G) φ]
    exact Finset.sum_congr rfl fun _ _ => by rw [ev_map,map_mul]
  hit x := ⟨_,s.read_val x⟩
  spans v := by
    obtain ⟨_,φ,g,t,ht,rfl⟩ := s.gener v
    refine ⟨_,φ,g,t,ht,fun x => ?_⟩
    change s.read _ (s.op _ _) = _
    rw [op_pull _ φ _ ht, op_val, read_pull _ φ _ ht, read_val]

end System
end Linearize

open Linearize

public lemma exists_linearize [Finite J] (h : IsAffine G)
    (z : ∀ {A}, G A → J → A)
    (hz : ∀ {A B} (φ : A ⟶ B) (g : G A) (j),
      z (G.map φ g) j = φ (z g j)) :
    Nonempty (Linearize z) := by
  obtain ⟨R,⟨e⟩⟩ := h
  obtain ⟨s⟩ := system e (Module.Free.chooseBasis k R) (z (η e))
  have eq : @z = fun _ x j => ev e x (z (η e) j) := by
    funext A x j
    rw [← hz, map_η]
  rw [eq]
  exact ⟨s.lin⟩

end OAI.NumberTheory.Langlands.AG.Gr
