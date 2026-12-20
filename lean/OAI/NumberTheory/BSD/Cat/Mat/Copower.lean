module

public import OAI.NumberTheory.BSD.Cat.Mat.Scalars
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-dimensional copowers

In a stage with scalars `S : C.Scalars K`, the object `S.copower V X`
models tensoring a finite-dimensional vector space `V` with a stage
object `X`. (Intended only for finite dimensions.)

* `S.copIn X (v : V)`: inclusion, linear in `v`.
* `S.cop_ext`, `S.copDesc`: universal property.
* `S.copMap (g : V →ₗ[K] W) (f : X ⟶ₒ Y)`: induced map.
* `S.copIso`.
* `S.copOut X (φ : V →ₗ[K] K)`: evaluate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Scalars
open Obj Function Module

variable {C : Stage} {K : Type*} [Field K] (S : C.Scalars K)

/-- Finite-dimensional copower. -/
def copower (_S : C.Scalars K) (V : Type*) [AddCommGroup V] [Module K V] (X : C.Obj) : C.Obj :=
  C.copies (Fin (finrank K V)) X

variable {V W U : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup U] [Module K U] [FiniteDimensional K U]
variable {X Y Z : C.Obj}

omit [FiniteDimensional K V] in
lemma vol_copower (V : Type*) [AddCommGroup V] [Module K V] (X : C.Obj) :
    (S.copower V X).vol = finrank K V * X.vol := by
  simp [copower, copies, vol_pi]

/-- Insert vector in copower. -/
def copIn (X : C.Obj) (v : V) : X ⟶ₒ S.copower V X :=
  Hom.pi (fun i => S.map X ((finBasis K V).coord i v))

def copProj (X : C.Obj) (i : Fin (finrank K V)) : S.copower V X ⟶ₒ X :=
  eval _ i

lemma copProj_copIn (X : C.Obj) (i : Fin (finrank K V)) (v : V) :
    S.copProj X i ∘ₒ S.copIn X v = S.map X ((finBasis K V).coord i v) := rfl

omit [FiniteDimensional K V] in
lemma copProj_joint {x y : S.copower V X}
    (h : ∀ i, S.copProj X i x = S.copProj X i y) : x = y :=
  funext h

lemma copIn_add (X : C.Obj) (v w : V) :
    S.copIn X (v + w) = S.copIn X v + S.copIn X w := by
  ext x
  apply S.copProj_joint
  intro i
  rw [Hom.add_apply, map_add]
  simp only [← Hom.comp_apply, copProj_copIn, map_add]
  rfl

lemma copIn_smul (X : C.Obj) (r : K) (v : V) :
    S.copIn X (r • v) = S.act r (S.copIn X v) := by
  ext x
  apply S.copProj_joint
  intro i
  rw [← Hom.comp_apply, ← Hom.comp_apply _ _ x, comp_act, copProj_copIn,
    copProj_copIn, map_smul, smul_eq_mul, map_mul]
  rfl

@[simp] lemma copIn_zero (X : C.Obj) : S.copIn X (0 : V) = 0 := by
  simpa using S.copIn_smul X 0 (0 : V)

lemma copIn_basis (X : C.Obj) (i) :
    S.copIn X (finBasis K V i) = single (fun _ => X) i := by
  ext x
  funext j
  change S.map X ((finBasis K V).repr _ j) x = _
  rw [Basis.repr_self_apply]
  rcases eq_or_ne j i with rfl | h
  · simp
    exact (single_apply_same (A := fun _ => X) j x).symm
  · simp [h.symm]
    exact (single_apply_of_ne (A := fun _ => X) h x).symm

lemma cop_sum_id (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (X : C.Obj) :
    ∑ i, S.copIn X (finBasis K V i) ∘ₒ S.copProj X i = (S.copower V X).id := by
  simp_rw [copIn_basis]
  ext x
  rw [Hom.sum_apply]
  exact sum_single x

lemma cop_ext {f g : S.copower V X ⟶ₒ Y}
    (h : ∀ v : V, f ∘ₒ S.copIn X v = g ∘ₒ S.copIn X v) : f = g := by
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← cop_sum_id, Hom.comp_sum, Hom.comp_sum]
  simp_rw [← Hom.assoc, h]

lemma cop_ext' {f g : S.copower V X ⟶ₒ Y}
    (h : ∀ (v : V) (x : X), f (S.copIn X v x) = g (S.copIn X v x)) : f = g :=
  S.cop_ext fun v => Hom.ext (h v)

/-- Descend a linear family `g` along `copIn`. -/
def copDesc (g : V → X ⟶ₒ Y) : S.copower V X ⟶ₒ Y :=
  Hom.descPi fun i => g (finBasis K V i)

lemma copDesc_copIn (g : V → X ⟶ₒ Y)
    (ha : ∀ v w, g (v + w) = g v + g w)
    (hs : ∀ r v, g (r • v) = S.act r (g v))
    (v : V) :
    S.copDesc g ∘ₒ S.copIn X v = g v := by
  let := S.homModule X Y
  let G : V →ₗ[K] (X ⟶ₒ Y) := ⟨⟨g,ha⟩,hs⟩
  let H : V →ₗ[K] (X ⟶ₒ Y) := {
    toFun := fun v => S.copDesc g ∘ₒ S.copIn X v
    map_add' := fun v w => by rw [copIn_add, Hom.comp_add]
    map_smul' := fun r v => by rw [copIn_smul, comp_act]; rfl
  }
  have h : H = G := (finBasis K V).ext (fun i => by
    change S.copDesc g ∘ₒ S.copIn X _ = _
    rw [copIn_basis]
    ext
    exact Hom.descPi_single _ _ _)
  exact DFunLike.congr_fun h v

def copMap (g : V →ₗ[K] W) (f : X ⟶ₒ Y) : S.copower V X ⟶ₒ S.copower W Y :=
  S.copDesc (fun v => S.copIn Y (g v) ∘ₒ f)

lemma copMap_copIn (g : V →ₗ[K] W) (f : X ⟶ₒ Y) (v : V) :
    S.copMap g f ∘ₒ S.copIn X v = S.copIn Y (g v) ∘ₒ f :=
  S.copDesc_copIn _
    (fun v w => by rw [map_add, copIn_add, Hom.add_comp])
    (fun r v => by rw [map_smul, copIn_smul, act_comp]) v

@[simp] lemma copMap_copIn_apply (g : V →ₗ[K] W) (f : X ⟶ₒ Y) (v : V) (x : X) :
    S.copMap g f (S.copIn X v x) = S.copIn Y (g v) (f x) :=
  DFunLike.congr_fun (S.copMap_copIn g f v) x

@[simp] lemma copMap_id (X : C.Obj) :
    S.copMap (V := V) LinearMap.id X.id = (S.copower V X).id := by
  apply S.cop_ext'; simp

lemma copMap_comp (g : V →ₗ[K] W) (f : X ⟶ₒ Y) (g' : W →ₗ[K] U) (f' : Y ⟶ₒ Z) :
    S.copMap (g'.comp g) (f' ∘ₒ f) = S.copMap g' f' ∘ₒ S.copMap g f := by
  apply S.cop_ext'; simp

lemma copMap_add (g g' : V →ₗ[K] W) (f : X ⟶ₒ Y) :
    S.copMap (g + g') f = S.copMap g f + S.copMap g' f := by
  apply S.cop_ext'; simp [copIn_add]

lemma copMap_add' (g : V →ₗ[K] W) (f f' : X ⟶ₒ Y) :
    S.copMap g (f + f') = S.copMap g f + S.copMap g f' := by
  apply S.cop_ext'; simp

lemma copMap_smul (g : V →ₗ[K] W) (f : X ⟶ₒ Y) (r : K) :
    S.copMap (r • g) f = S.act r (S.copMap g f) := by
  apply S.cop_ext'; simp [copIn_smul]

lemma copMap_act (g : V →ₗ[K] W) (f : X ⟶ₒ Y) (r : K) :
    S.copMap g (S.act r f) = S.act r (S.copMap g f) := by
  apply S.cop_ext'; simp [S.comm_apply]

def copIso (g : V ≃ₗ[K] W) (f : X ≅ₒ Y) : S.copower V X ≅ₒ S.copower W Y :=
  ⟨S.copMap g.toLinearMap f.hom, by
    let e := S.copMap g.toLinearMap f.hom
    let d := S.copMap g.symm.toLinearMap f.symm.hom
    have hl : d ∘ₒ e = (S.copower V X).id := by
      apply S.cop_ext'; simp [d,e,Iso.hom_apply]
    have hr : e ∘ₒ d = (S.copower W Y).id := by
      apply S.cop_ext'; simp [d,e,Iso.hom_apply]
    exact (Equiv.mk e d (DFunLike.congr_fun hl) (DFunLike.congr_fun hr)).bijective⟩

@[simp] lemma copIso_copIn_apply (g : V ≃ₗ[K] W) (f : X ≅ₒ Y) (v : V) (x : X) :
    S.copIso g f (S.copIn X v x) = S.copIn Y (g v) (f x) :=
  S.copMap_copIn_apply g.toLinearMap f.hom v x

@[simp] lemma copIso_symm_copIn_apply (g : V ≃ₗ[K] W) (f : X ≅ₒ Y) (w : W) (y : Y) :
    (S.copIso g f).symm (S.copIn Y w y) = S.copIn X (g.symm w) (f.symm y) := by
  apply (S.copIso g f).injective; simp

def copOut (X : C.Obj) (φ : V →ₗ[K] K) : S.copower V X ⟶ₒ X :=
  S.copDesc (fun v => S.map X (φ v))

lemma copOut_copIn (X : C.Obj) (φ : V →ₗ[K] K) (v : V) :
    S.copOut X φ ∘ₒ S.copIn X v = S.map X (φ v) :=
  S.copDesc_copIn _
    (fun v w => by rw [map_add, map_add])
    (fun r v => by rw [map_smul, smul_eq_mul, map_mul, act_end]) v

@[simp] lemma copOut_copIn_apply (φ : V →ₗ[K] K) (v : V) (x : X) :
    S.copOut X φ (S.copIn X v x) = S.map X (φ v) x :=
  DFunLike.congr_fun (S.copOut_copIn X φ v) x

lemma copOut_coord (X : C.Obj) (i) :
    S.copOut X ((finBasis K V).coord i) = S.copProj X i := by
  apply S.cop_ext
  intro v
  rw [copOut_copIn, copProj_copIn]

lemma copOut_joint {x y : S.copower V X}
    (h : ∀ φ, S.copOut X φ x = S.copOut X φ y) : x = y := by
  apply S.copProj_joint
  intro i
  rw [← copOut_coord, h]

lemma copOut_copMap (g : V →ₗ[K] W) (f : X ⟶ₒ Y) (φ : W →ₗ[K] K) :
    S.copOut Y φ ∘ₒ S.copMap g f = f ∘ₒ S.copOut X (φ.comp g) := by
  apply S.cop_ext'; simp [S.comm_apply]

lemma copIn_sum {ι : Type*} (X : C.Obj) (s : Finset ι) (v : ι → V) :
    S.copIn X (∑ i ∈ s, v i) = ∑ i ∈ s, S.copIn X (v i) :=
  map_sum (⟨⟨S.copIn X,S.copIn_zero X⟩,S.copIn_add X⟩ :
    V →+ (X ⟶ₒ S.copower V X)) v s

lemma cop_resolution {ι : Type*} (X : C.Obj) (s : Finset ι)
    (v : ι → V) (φ : ι → V →ₗ[K] K)
    (h : ∀ w, ∑ i ∈ s, φ i w • v i = w) :
    ∑ i ∈ s, S.copIn X (v i) ∘ₒ S.copOut X (φ i) = (S.copower V X).id := by
  apply S.cop_ext
  intro w
  rw [Hom.sum_comp, Hom.id_comp]
  simp_rw [Hom.assoc, copOut_copIn, ← act_eq, ← copIn_smul]
  rw [← copIn_sum, h]

lemma cop_basis_resolution {ι : Type*} [Fintype ι] (b : Basis ι K V) (X : C.Obj) :
    ∑ i, S.copIn X (b i) ∘ₒ S.copOut X (b.coord i) = (S.copower V X).id :=
  S.cop_resolution X .univ b b.coord b.sum_repr

lemma cop_basis_ext {ι : Type*} [Finite ι] (b : Basis ι K V)
    {f g : S.copower V X ⟶ₒ Y}
    (h : ∀ i, f ∘ₒ S.copIn X (b i) = g ∘ₒ S.copIn X (b i)) : f = g := by
  cases nonempty_fintype ι
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← S.cop_basis_resolution b, Hom.comp_sum, Hom.comp_sum]
  simp_rw [← Hom.assoc, h]

section
variable {ι : Type} [Finite ι]

/-- Basis identification of copower. -/
def copBasis (b : Basis ι K V) (X : C.Obj) :
    S.copower V X ≅ₒ C.copies ι X :=
  ⟨Hom.pi (fun i => S.copOut X (b.coord i)), by
    classical
    cases nonempty_fintype ι
    constructor
    · intro x y h
      rw [← id_apply x, ← id_apply y, ← S.cop_basis_resolution b,
        Hom.sum_apply, Hom.sum_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (S.copIn X (b i)) (congrFun h i)
    · intro y
      refine ⟨∑ i, S.copIn X (b i) (y i), ?_⟩
      funext j
      rw [Hom.pi_apply, map_sum]
      simp_rw [copOut_copIn_apply, Basis.coord_apply, Basis.repr_self_apply]
      rw [Fintype.sum_eq_single j]
      · simp
      · intro i h; simp [h]⟩

lemma copBasis_apply (b : Basis ι K V) (x : S.copower V X) (i) :
    S.copBasis b X x i = S.copOut X (b.coord i) x := rfl

lemma copBasis_copIn_apply (b : Basis ι K V) (v : V) (x : X) (i) :
    S.copBasis b X (S.copIn X v x) i = S.map X (b.repr v i) x := by
  rw [copBasis_apply, copOut_copIn_apply, Basis.coord_apply]

lemma copBasis_copIn [DecidableEq ι] (b : Basis ι K V) (X : C.Obj) (i) :
    (S.copBasis b X).hom ∘ₒ S.copIn X (b i) = single (fun _ => X) i := by
  ext x
  funext j
  rw [Hom.comp_apply, Iso.hom_apply, copBasis_copIn_apply, Basis.repr_self_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h,h.symm]

end

/-- Copower by the coefficient field recovers `X`. -/
def copUnit (X : C.Obj) : S.copower K X ≅ₒ X :=
  ⟨S.copOut X LinearMap.id, by
    let f := S.copOut X (LinearMap.id (R := K))
    let g := S.copIn X (1 : K)
    have h : g ∘ₒ f = (S.copower K X).id := by
      apply S.cop_ext
      intro v
      unfold f g
      rw [Hom.id_comp, Hom.assoc, copOut_copIn, ← act_eq, ← copIn_smul]
      simp
    constructor
    · intro x y e
      rw [← id_apply x, ← id_apply y, ← h]
      exact congrArg g e
    · intro x
      exact ⟨g x, by simp [g]⟩⟩

@[simp] lemma copUnit_copIn_apply (v : K) (x : X) :
    S.copUnit X (S.copIn X v x) = S.map X v x :=
  S.copOut_copIn_apply LinearMap.id v x

@[simp] lemma copUnit_symm_hom (X : C.Obj) :
    (S.copUnit X).symm.hom = S.copIn X (1 : K) := by
  ext
  apply (S.copUnit X).injective
  simp [Iso.hom_apply]

def copFun (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    AddFun C C where
  obj := S.copower V
  map := S.copMap LinearMap.id
  map_id := S.copMap_id
  map_comp f g := S.copMap_comp LinearMap.id g LinearMap.id f
  map_add := S.copMap_add' LinearMap.id

lemma copFun_linear (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    (S.copFun V).Linear S S := by
  intro X r
  change S.copMap _ _ = S.map (S.copower V X) r
  rw [← act_id, copMap_act, copMap_id, act_id]

lemma copIn_epi {U : (S.copower V X).Cut}
    (h : ∀ v, (S.copIn X v).range ≤ U) : U = ⊤ := by
  refine top_unique ?_
  intro x _
  rw [← id_apply x, ← S.cop_sum_id, Hom.sum_apply]
  exact sum_mem fun i _ => h _ (Hom.mem_range.mpr ⟨_,rfl⟩)

lemma copOut_mono {U : (S.copower V X).Cut}
    (h : ∀ φ, U ≤ (S.copOut X φ).ker) : U = ⊥ := by
  refine bot_unique ?_
  intro x hx
  rw [Cut.mem_bot]
  apply S.copOut_joint
  intro φ
  rw [map_zero]
  exact Hom.mem_ker.mp (h φ hx)

end OAI.NumberTheory.ShaFiniteness.Stage.Scalars
