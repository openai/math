module

public import OAI.NumberTheory.BSD.Cat.Mat.Copower
public import OAI.NumberTheory.BSD.Cat.Mat.Reindex
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Copower functoriality, associativity and tensor

* `AddFun.Link.copower` (for linear addfun it relates `copIn`).
* `AddFun.copIn_epi`, `AddFun.cop_ext` (joint epi image under additive functor).
* `Scalars.copAssoc`.
* `KLin.copTensor`, `KLin.copJoin`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj Function Module
open scoped TensorProduct

variable {C D : Stage} {K : Type*} [Field K]
variable {V W U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup U] [Module K U] [FiniteDimensional K U]
variable {X Y Z : C.Obj} {x y z : D.Obj}

namespace AddFun

variable (F : AddFun C D) (S : C.Scalars K) (T : D.Scalars K)

lemma cop_resolution (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (X : C.Obj) :
    ∑ i, F.map (S.copIn X (finBasis K V i)) ∘ₒ F.map (S.copProj X i) =
    (F.obj (S.copower V X)).id := by
  simp_rw [← F.map_comp]
  rw [← F.map_sum, S.cop_sum_id, F.map_id]

lemma cop_ext {f g : F.obj (S.copower V X) ⟶ₒ y}
    (h : ∀ v, f ∘ₒ F.map (S.copIn X v) = g ∘ₒ F.map (S.copIn X v)) : f = g := by
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← F.cop_resolution, Hom.comp_sum, Hom.comp_sum]
  simp_rw [← Hom.assoc, h]

lemma copIn_epi {u : (F.obj (S.copower V X)).Cut}
    (h : ∀ v, (F.map (S.copIn X v)).range ≤ u) : u = ⊤ := by
  refine top_unique ?_
  intro p _
  rw [← id_apply p, ← F.cop_resolution, Hom.sum_apply]
  exact sum_mem fun i _ => h _ (Hom.mem_range.mpr ⟨_,rfl⟩)

lemma copOut_joint {p q : F.obj (S.copower V X)}
    (h : ∀ φ, F.map (S.copOut X φ) p = F.map (S.copOut X φ) q) : p = q := by
  rw [← id_apply p, ← id_apply q, ← F.cop_resolution, Hom.sum_apply, Hom.sum_apply]
  simp_rw [Hom.comp_apply, ← S.copOut_coord, h]

namespace Link
variable {F} (l : F.Link X x) {m : F.Link Y y}

/-- Comparison based on finite-dimensional coordinates. For linear functors
it matches all `copIn` and `copOut` arrows. -/
@[xfer] def copower (V : Type*) [AddCommGroup V] [Module K V] :
    F.Link (S.copower V X) (T.copower V x) :=
  pi (fun _ => l)

omit [FiniteDimensional K V] in
@[xfer] lemma rel_copProj (i : Fin (finrank K V)) :
    (l.copower S T V).relHom l (S.copProj X i) (T.copProj x i) :=
  rel_eval (fun _ => l) i

variable {S T} (h : F.Linear S T)
include h

@[xfer] lemma rel_copIn (v : V) :
    l.relHom (l.copower S T V) (S.copIn X v) (T.copIn x v) := by
  apply Hom.ext
  intro a
  apply T.copProj_joint
  intro i
  exact DFunLike.congr_fun
    (((l.rel_copProj S T i).comp (l.rel_map _ _)).unique (h.rel_scalar l _)) a

/-- Show two arrows out of the copowers related by checking that for all `copIn`
the composites are related. -/
lemma rel_cop_ext {f : S.copower V X ⟶ₒ Y} {f' : T.copower V x ⟶ₒ y}
    (hf : ∀ v, l.relHom m (f ∘ₒ S.copIn X v) (f' ∘ₒ T.copIn x v)) :
    (l.copower S T V).relHom m f f' := by
  apply T.cop_ext
  intro v
  exact (((l.copower S T V).rel_map m f).comp (l.rel_copIn h v)).unique (hf v)

@[xfer] lemma rel_copOut (φ : V →ₗ[K] K) :
    (l.copower S T V).relHom l (S.copOut X φ) (T.copOut x φ) :=
  l.rel_cop_ext h fun v => by
    rw [S.copOut_copIn, T.copOut_copIn]
    exact h.rel_scalar l _

@[xfer] lemma rel_copMap (g : V →ₗ[K] W) {f : X ⟶ₒ Y} {f' : x ⟶ₒ y}
    (hf : l.relHom m f f') :
    (l.copower S T V).relHom (m.copower S T W) (S.copMap g f) (T.copMap g f') :=
  l.rel_cop_ext h fun v => by
    rw [S.copMap_copIn, T.copMap_copIn]
    exact (m.rel_copIn h _).comp hf

@[xfer] lemma rel_copIso (g : V ≃ₗ[K] W) {f : X ≅ₒ Y} {f' : x ≅ₒ y}
    (hf : l.relIso m f f') :
    (l.copower S T V).relIso (m.copower S T W) (S.copIso g f) (T.copIso g f') :=
  l.rel_copMap h g.toLinearMap hf.hom

@[xfer] lemma rel_copUnit :
    (l.copower S T K).relIso l (S.copUnit X) (T.copUnit x) :=
  l.rel_copOut h LinearMap.id

end Link

def copowerIso (V : Type*) [AddCommGroup V] [Module K V] (X : C.Obj) :
    F.obj (S.copower V X) ≅ₒ T.copower V (F.obj X) :=
  ((F.root X).copower S T V).iso

variable {F S T} (h : F.Linear S T)
include h

lemma copowerIso_copIn (X : C.Obj) (v : V) :
    (F.copowerIso S T V X).hom ∘ₒ F.map (S.copIn X v) = T.copIn (F.obj X) v :=
  ((F.root X).rel_copIn h v).comm.trans (Hom.comp_id _)

lemma copOut_copowerIso (X : C.Obj) (φ : V →ₗ[K] K) :
    T.copOut (F.obj X) φ ∘ₒ (F.copowerIso S T V X).hom = F.map (S.copOut X φ) :=
  ((F.root X).rel_copOut h φ).comm.symm.trans (Hom.id_comp _)

lemma copowerIso_nat (g : V →ₗ[K] W) (f : X ⟶ₒ Y) :
    (F.copowerIso S T W Y).hom ∘ₒ F.map (S.copMap g f) =
    T.copMap g (F.map f) ∘ₒ (F.copowerIso S T V X).hom :=
  ((F.root X).rel_copMap h g (F.root_rel_map f)).comm

end AddFun

namespace Scalars
variable (S : C.Scalars K)

lemma cop_tmul_ext {f g : S.copower (V ⊗[K] W) X ⟶ₒ Y}
    (h : ∀ (v : V) (w : W),
      f ∘ₒ S.copIn X (v ⊗ₜ[K] w) = g ∘ₒ S.copIn X (v ⊗ₜ[K] w)) :
    f = g := by
  apply S.cop_ext
  intro t
  induction t with
  | tmul v w => exact h v w
  | add t t' ih ih' => rw [copIn_add, Hom.comp_add, Hom.comp_add, ih, ih']

lemma cop_cop_ext {f g : S.copower V (S.copower W X) ⟶ₒ Y}
    (h : ∀ (v : V) (w : W), f ∘ₒ S.copIn _ v ∘ₒ S.copIn X w =
      g ∘ₒ S.copIn _ v ∘ₒ S.copIn X w) : f = g :=
  S.cop_ext fun v => S.cop_ext fun w => h v w

variable (V W) in
def copAssoc (X : C.Obj) :
    S.copower (V ⊗[K] W) X ≅ₒ S.copower V (S.copower W X) :=
  (S.copBasis ((finBasis K V).tensorProduct (finBasis K W)) X).trans
    (piProd (fun _ => X))

lemma copAssoc_copIn (X : C.Obj) (v : V) (w : W) :
    (S.copAssoc V W X).hom ∘ₒ S.copIn X (v ⊗ₜ[K] w) =
      S.copIn _ v ∘ₒ S.copIn X w := by
  ext a
  apply S.copProj_joint
  intro i
  apply S.copProj_joint
  intro j
  rw [Hom.comp_apply, Hom.comp_apply]
  conv_lhs =>
    change S.copBasis _ X (S.copIn X (v ⊗ₜ[K] w) a) (i,j)
    rw [copBasis_copIn_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, map_mul]
  conv_rhs =>
    rw [← Hom.comp_apply (S.copProj _ i), copProj_copIn, ← S.comm_apply (S.copIn X w),
      ← Hom.comp_apply, copProj_copIn]
  rfl

@[simp] lemma copAssoc_copIn_apply (v : V) (w : W) (a : X) :
    S.copAssoc V W X (S.copIn X (v ⊗ₜ[K] w) a) =
      S.copIn _ v (S.copIn X w a) :=
  DFunLike.congr_fun (S.copAssoc_copIn X v w) a

@[simp] lemma copAssoc_symm_copIn_apply (v : V) (w : W) (a : X) :
    (S.copAssoc V W X).symm (S.copIn _ v (S.copIn X w a)) =
      S.copIn X (v ⊗ₜ[K] w) a := by
  apply (S.copAssoc V W X).injective
  simp

end Scalars

variable (V W) in
@[xfer] lemma AddFun.Link.rel_copAssoc {S : C.Scalars K} {T : D.Scalars K}
    {F : AddFun C D} (l : F.Link X x) (h : F.Linear S T) :
    (l.copower S T (V ⊗[K] W)).relIso ((l.copower S T W).copower S T V)
      (S.copAssoc V W X) (T.copAssoc V W x) := by
  apply T.cop_tmul_ext
  intro v w
  apply (((l.copower S T _).rel_map _ _).comp (l.rel_copIn h _)).unique
  rw [S.copAssoc_copIn, T.copAssoc_copIn]
  exact ((l.copower S T W).rel_copIn h v).comp (l.rel_copIn h w)

namespace KLin
variable [C.Tensor] (S : C.KLin K)

variable (V) in
def copTens (X Y : C.Obj) :
    S.copower V X ⊗ₒ Y ≅ₒ S.copower V (X ⊗ₒ Y) :=
  Y.tensRight.copowerIso S.toScalars S.toScalars V X

lemma copTens_copIn (X Y : C.Obj) (v : V) :
    (S.copTens V X Y).hom ∘ₒ (S.copIn X v).tens Y.id = S.copIn _ v :=
  AddFun.copowerIso_copIn (S.tensRight_linear Y) X v

variable (V) in
def tensCop (X Y : C.Obj) :
    X ⊗ₒ S.copower V Y ≅ₒ S.copower V (X ⊗ₒ Y) :=
  X.tensLeft.copowerIso S.toScalars S.toScalars V Y

lemma tensCop_copIn (X Y : C.Obj) (v : V) :
    (S.tensCop V X Y).hom ∘ₒ X.id.tens (S.copIn Y v) = S.copIn _ v :=
  AddFun.copowerIso_copIn (S.tensLeft_linear X) Y v

variable (V W) in
/-- Copower of the tensor product. -/
def copTensor (X Y : C.Obj) :
    S.copower V X ⊗ₒ S.copower W Y ≅ₒ S.copower (V ⊗[K] W) (X ⊗ₒ Y) :=
  (S.copTens V X _).trans <|
    (S.copIso (.refl K V) (S.tensCop W X Y)).trans (S.copAssoc V W _).symm

lemma copTensor_copIn (X Y : C.Obj) (v : V) (w : W) :
    (S.copTensor V W X Y).hom ∘ₒ (S.copIn X v).tens (S.copIn Y w) =
    S.copIn _ (v ⊗ₜ[K] w) := by
  rw [Hom.tens_gf, copTensor, Iso.trans_hom, Hom.assoc, ← Hom.assoc (Iso.hom (S.copTens ..)),
    S.copTens_copIn]
  ext a
  have hw : S.tensCop W X Y ((X.id ⊗ₕ S.copIn Y w) a) = S.copIn _ w a :=
    DFunLike.congr_fun (S.tensCop_copIn X Y w) a
  simp [Iso.hom_apply, hw]

@[simp] lemma copTensor_copIn_apply (v : V) (w : W) (a : X ⊗ₒ Y) :
    S.copTensor V W X Y ((S.copIn X v ⊗ₕ S.copIn Y w) a) =
    S.copIn _ (v ⊗ₜ[K] w) a :=
  DFunLike.congr_fun (S.copTensor_copIn X Y v w) a

@[simp] lemma copTensor_symm_copIn_apply (v : V) (w : W) (a : X ⊗ₒ Y) :
    (S.copTensor V W X Y).symm (S.copIn _ (v ⊗ₜ[K] w) a) =
    (S.copIn X v ⊗ₕ S.copIn Y w) a := by
  apply (S.copTensor V W X Y).injective
  simp

/-- Multiplication-type map with bilinear coefficients. -/
def copJoin (μ : V →ₗ[K] W →ₗ[K] U) (f : X ⊗ₒ Y ⟶ₒ Z) :
    S.copower V X ⊗ₒ S.copower W Y ⟶ₒ S.copower U Z :=
  S.copMap (TensorProduct.lift μ) f ∘ₒ (S.copTensor V W X Y).hom

lemma copJoin_copIn (μ : V →ₗ[K] W →ₗ[K] U) (f : X ⊗ₒ Y ⟶ₒ Z) (v : V) (w : W) :
    S.copJoin μ f ∘ₒ S.copIn X v ⊗ₕ S.copIn Y w =
      S.copIn Z (μ v w) ∘ₒ f := by
  rw [copJoin, Hom.assoc, S.copTensor_copIn, S.copMap_copIn, TensorProduct.lift.tmul]

@[simp] lemma copJoin_copIn_apply (μ : V →ₗ[K] W →ₗ[K] U)
    (f : X ⊗ₒ Y ⟶ₒ Z) (v : V) (w : W) (a : X ⊗ₒ Y) :
    S.copJoin μ f ((S.copIn X v ⊗ₕ S.copIn Y w) a) = S.copIn Z (μ v w) (f a) :=
  DFunLike.congr_fun (S.copJoin_copIn μ f v w) a

end KLin

section
variable [C.Tensor] (F : AddFun C D) (S : C.Scalars K)

lemma AddFun.cop_tens_ext {f g : F.obj (S.copower V X ⊗ₒ S.copower W Y) ⟶ₒ z}
    (h : ∀ v w, f ∘ₒ F.map (S.copIn X v ⊗ₕ S.copIn Y w) =
      g ∘ₒ F.map (S.copIn X v ⊗ₕ S.copIn Y w)) :
    f = g := by
  apply (F.comp (S.copower W Y).tensRight).cop_ext S
  intro v
  change f ∘ₒ F.map (S.copIn X v ⊗ₕ _) = g ∘ₒ F.map (S.copIn X v ⊗ₕ _)
  apply (F.comp X.tensLeft).cop_ext S
  intro w
  specialize h v w
  rw [Hom.tens_gf, F.map_comp] at h
  exact h

lemma Scalars.cop_tens_ext {f g : S.copower V X ⊗ₒ S.copower W Y ⟶ₒ Z}
    (h : ∀ v w, f ∘ₒ S.copIn X v ⊗ₕ S.copIn Y w =
      g ∘ₒ S.copIn X v ⊗ₕ S.copIn Y w) :
    f = g :=
  (AddFun.id C).cop_tens_ext S h

lemma AddFun.copIn_tens_epi {u : (F.obj (S.copower V X ⊗ₒ S.copower W Y)).Cut}
    (h : ∀ v w, (F.map (S.copIn X v ⊗ₕ S.copIn Y w)).range ≤ u) : u = ⊤ := by
  have e : u.proj = 0 := F.cop_tens_ext S fun v w => by
    simpa [← Hom.range_le_ker] using h v w
  rw [← u.ker_proj, e, Hom.ker_zero]

lemma Scalars.copIn_tens_epi {u : (S.copower V X ⊗ₒ S.copower W Y).Cut}
    (h : ∀ v w, (S.copIn X v ⊗ₕ S.copIn Y w).range ≤ u) : u = ⊤ :=
  (AddFun.id C).copIn_tens_epi S h
end

section
variable [C.Tensor] (S : C.KLin K)

lemma KLin.copTensor_nat {V' W' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
    [AddCommGroup W'] [Module K W'] [FiniteDimensional K W']
    {X' Y' : C.Obj} (g : V →ₗ[K] V') (h : W →ₗ[K] W') (a : X ⟶ₒ X') (b : Y ⟶ₒ Y') :
    (S.copTensor V' W' X' Y').hom ∘ₒ S.copMap g a ⊗ₕ S.copMap h b =
      S.copMap (TensorProduct.map g h) (a ⊗ₕ b) ∘ₒ (S.copTensor V W X Y).hom := by
  apply S.cop_tens_ext
  intro v w
  rw [Hom.assoc, Hom.tens_comp_tens, S.copMap_copIn, S.copMap_copIn, ← Hom.tens_comp_tens,
    ← Hom.assoc, S.copTensor_copIn, Hom.assoc, S.copTensor_copIn, S.copMap_copIn,
    TensorProduct.map_tmul]

end

namespace AddFun.Link
variable [C.Tensor] [D.Tensor] {S : C.KLin K} {T : D.KLin K} {F : AddFun C D} [F.Monoidal]
variable (l : F.Link X x) (m : F.Link Y y) (h : F.Linear S.toScalars T.toScalars)
include h

variable (V) in
@[xfer] lemma rel_copTens :
    ((l.copower S.toScalars T.toScalars V).tens m).relIso
      ((l.tens m).copower S.toScalars T.toScalars V)
      (S.copTens V X Y) (T.copTens V x y) := by
  apply y.tensRight.cop_ext T.toScalars
  intro v
  apply ((((l.copower _ _ _).tens m).rel_map _ _).comp
    ((l.rel_copIn h v).tens m.rel_id)).unique
  rw [tensRight_map, S.copTens_copIn, T.copTens_copIn]
  exact (l.tens m).rel_copIn h v

variable (V) in
@[xfer] lemma rel_tensCop :
    (l.tens (m.copower S.toScalars T.toScalars V)).relIso
      ((l.tens m).copower S.toScalars T.toScalars V)
      (S.tensCop V X Y) (T.tensCop V x y) := by
  apply x.tensLeft.cop_ext T.toScalars
  intro v
  apply (((l.tens (m.copower _ _ _)).rel_map _ _).comp
    (l.rel_id.tens (m.rel_copIn h v))).unique
  rw [tensLeft_map, S.tensCop_copIn, T.tensCop_copIn]
  exact (l.tens m).rel_copIn h v

variable (V W) in
@[xfer] lemma rel_copTensor :
    ((l.copower S.toScalars T.toScalars V).tens (m.copower S.toScalars T.toScalars W)).relIso
      ((l.tens m).copower S.toScalars T.toScalars (V ⊗[K] W))
      (S.copTensor V W X Y) (T.copTensor V W x y) := by
  unfold KLin.copTensor
  exact (l.rel_copTens V _ h).trans
    (((l.tens (m.copower _ _ _)).rel_copIso h _ (l.rel_tensCop W m h)).trans
      ((l.tens m).rel_copAssoc V W h).symm)

@[xfer] lemma rel_copJoin {n : F.Link Z z}
    {f : X ⊗ₒ Y ⟶ₒ Z} {f' : x ⊗ₒ y ⟶ₒ z} (μ : V →ₗ[K] W →ₗ[K] U)
    (hf : (l.tens m).relHom n f f') :
    ((l.copower S.toScalars T.toScalars V).tens (m.copower S.toScalars T.toScalars W)).relHom
      (n.copower S.toScalars T.toScalars U)
      (S.copJoin μ f) (T.copJoin μ f') :=
  ((l.tens m).rel_copMap h (TensorProduct.lift μ) hf).comp (l.rel_copTensor V W m h).hom

end AddFun.Link
end OAI.NumberTheory.ShaFiniteness.Stage
