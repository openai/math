module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trim
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Graded dual

Convention dual degree `j` evaluates degree `-j`, differential by unsigned
transpose. This convention means tensor-dual pairing has no sign.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG

section Build

variable (A : DG) (R M : Type) [CommRing R]
  [Module R A] [A.Linear R]
  [AddCommGroup M] [Module R M]

def dLinear : A →ₗ[R] A where
  __ := A.d
  map_smul' := A.d_smul

def partLinear (i : ℤ) : A →ₗ[R] A where
  __ := A.part i
  map_smul' := A.part_smul i

@[simp] theorem dLinear_apply (x) : A.dLinear R x = A.d x := rfl
@[simp] theorem partLinear_apply (i x) : A.partLinear R i x = A.part i x := rfl

def weakDual : Weak (A →ₗ[R] M) where
  d := ((A.dLinear R).lcomp R M).toAddMonoidHom
  part i := ((A.partLinear R (-i)).lcomp R M).toAddMonoidHom
  d_d φ := by ext x; simp
  part_d i φ := by ext x; simp
  part_part i j φ := by
    by_cases h : i = j
    · subst j; ext; simp
    · ext; simp [h,Ne.symm h]
  part_ext {φ ψ} h := by
    ext x
    induction x using DG.induction with
    | deg i x hx => simpa [hx.eq] using DFunLike.congr_fun (h (-i)) x
    | add x y hx hy => simp [hx,hy]

variable {S : Type} [CommRing S] [Module S M] [SMulCommClass R S M]

instance : (A.weakDual R M).Linear S := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

/-- Graded linear dual. -/
@[instance_reducible]
def dualOver : DG := (A.weakDual R M).trim

instance : Module S (A.dualOver R M) :=
  (inferInstance : Module S (A.weakDual R M).trim)

instance : (A.dualOver R M).Linear S :=
  (inferInstance : (A.weakDual R M).trim.Linear S)

end Build

/-- Graded additive dual. -/
abbrev dual (A : DG) (M : Type) [AddCommGroup M] : DG := A.dualOver ℤ M

variable {K R S M N : Type} [CommRing K] [CommRing R] [CommRing S]
  [AddCommGroup M] [AddCommGroup N]
  {A B : DG} {i j k : ℤ}
  [Module K A] [A.Linear K] [Module K B] [B.Linear K] [Module K M] [Module K N]

namespace dualOver

instance : FunLike (A.dualOver K M) A M where
  coe φ := φ.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance : LinearMapClass (A.dualOver K M) K A M where
  map_add φ := map_add φ.val
  map_smulₛₗ φ := map_smul φ.val

@[ext] theorem ext {φ ψ : A.dualOver K M} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext _ _ h

variable (φ ψ : A.dualOver K M)

@[simp] theorem zero_apply (x) : (0 : A.dualOver K M) x = 0 := rfl
@[simp] theorem add_apply (x) : (φ+ψ) x = φ x + ψ x := rfl
@[simp] theorem neg_apply (x) : (-φ) x = -φ x := rfl
@[simp] theorem sub_apply (x) : (φ-ψ) x = φ x - ψ x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (x) : (n • φ) x = n • φ x := rfl
@[simp] theorem smul_apply [Module R M] [SMulCommClass K R M] (r : R) (x) :
    (r • φ) x = r • φ x := rfl

def eval (x : A) : A.dualOver K M →ₗ[K] M where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem eval_apply (x) : eval x φ = φ x := rfl
@[simp] theorem tw_apply (i x) : tw i φ x = tw i (φ x) :=
  map_tw (eval x) _ _

theorem sum_apply {I : Type*} (s : Finset I) (f : I → A.dualOver K M) (x) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) _ _

@[simp] theorem d_apply (x) : (A.dualOver K M).d φ x = φ (A.d x) := rfl
@[simp] theorem part_apply (i x) : (A.dualOver K M).part i φ x = φ (A.part (-i) x) := rfl

theorem deg_iff : (A.dualOver K M).Deg i φ ↔ ∀ x, φ (A.part (-i) x) = φ x := DFunLike.ext_iff

theorem cycle_iff : (A.dualOver K M).Cycle φ ↔ ∀ x, φ (A.d x) = 0 := DFunLike.ext_iff

@[simp] theorem par_apply (n x) : (A.dualOver K M).par n φ x = φ (A.par n x) := by
  induction x using DG.induction with
  | deg i x hx =>
    have e (ψ : A.dualOver K M) : (A.dualOver K M).part (-i) ψ x = ψ x := by simp [hx.eq]
    rw [← e, part_par, tw_apply, e, mul_neg, tw_neg_apply, hx.par, map_tw]
  | add x y hx hy => simp [hx,hy]

@[simp] theorem odd_apply (x) : (A.dualOver K M).odd φ x = φ (A.odd x) :=
  par_apply φ 1 x

end dualOver

theorem Deg.dual_part {φ : A.dualOver K M} (h : (A.dualOver K M).Deg i φ) (x) :
    φ (A.part (-i) x) = φ x :=
  (dualOver.deg_iff φ).mp h x

theorem Deg.dual_zero {φ : A.dualOver K M} (h : (A.dualOver K M).Deg i φ)
    {x} (hx : A.Deg j x) (hne : j ≠ -i) :
    φ x = 0 := by rw [← h.dual_part, hx.eq_zero hne.symm, map_zero]

theorem Cycle.dual_d {φ : A.dualOver K M} (h : (A.dualOver K M).Cycle φ) (x) :
    φ (A.d x) = 0 :=
  (dualOver.cycle_iff φ).mp h x

section Constructors

/-- Function vanishes away from finitely many input degrees. -/
def DegFinite (A : DG) {P : Type} [Zero P] (φ : A → P) : Prop :=
  ∃ s : Finset ℤ, ∀ i ∉ s, ∀ x, A.Deg i x → φ x = 0

theorem DegFinite.of_part {F : Type} [FunLike F A M] [AddMonoidHomClass F A M] {φ : F}
    (i) (h : ∀ x, φ (A.part i x) = φ x) : A.DegFinite φ :=
  ⟨{i},fun j hj x hx => by
    simp at hj
    rw [← h, hx.eq_zero (Ne.symm hj), map_zero]⟩

theorem dualOver.degFinite (φ : A.dualOver K M) : A.DegFinite φ := by
  refine ⟨((A.dualOver K M).supp φ).image Neg.neg, fun i hi x hx => ?_⟩
  have h : -i ∉ (A.dualOver K M).supp φ :=
    fun hm => hi (Finset.mem_image.mpr ⟨_,hm,neg_neg _⟩)
  simpa [hx.eq] using DFunLike.congr_fun (part_not_mem Finset.Subset.rfl h) x

def dualOver.mk (φ : A →ₗ[K] M) (h : A.DegFinite φ) : A.dualOver K M :=
  ⟨φ,by
    obtain ⟨s,hs⟩ := h
    refine ⟨s.image Neg.neg, fun i hi => ?_⟩
    ext x
    exact hs (-i) (fun hm => hi (Finset.mem_image.mpr ⟨_,hm,neg_neg _⟩)) _ (deg_part ..)⟩

@[simp] theorem dualOver.mk_apply (φ : A →ₗ[K] M) (h x) : dualOver.mk φ h x = φ x := rfl

def dual.mk (φ : A →+ M) (h : A.DegFinite φ) : A.dual M :=
  dualOver.mk φ.toIntLinearMap h

@[simp] theorem dual.mk_apply (φ : A →+ M) (h x) : dual.mk φ h x = φ x := rfl

def dualOver.cut (i : ℤ) (φ : A →ₗ[K] M) : A.dualOver K M :=
  ⟨(A.weakDual K M).part i φ,(A.weakDual K M).small_part ..⟩

@[simp] theorem dualOver.cut_apply (i) (φ : A →ₗ[K] M) (x) :
    dualOver.cut i φ x = φ (A.part (-i) x) := rfl

@[simp] theorem dualOver.cut_deg (i) (φ : A →ₗ[K] M) :
    (A.dualOver K M).Deg i (dualOver.cut i φ) := by simp [dualOver.deg_iff]

def dual.cut (i : ℤ) (φ : A →+ M) : A.dual M :=
  dualOver.cut i φ.toIntLinearMap

@[simp] theorem dual.cut_apply (i) (φ : A →+ M) (x) :
    dual.cut i φ x = φ (A.part (-i) x) := rfl

@[simp] theorem dual.cut_deg (i) (φ : A →+ M) :
    (A.dual M).Deg i (dual.cut i φ) := by simp [dualOver.deg_iff]

end Constructors

section Functoriality

namespace dualOver

/-- Precomposition by homogeneous linear map, no differential condition. -/
def pre (M : Type) [AddCommGroup M] [Module K M] (f : A →ₗ[K] B) (h : OfDeg A B i f) :
    B.dualOver K M →ₗ[K] A.dualOver K M where
  toFun φ := mk (φ.val.comp f) (by
    obtain ⟨s,hs⟩ := degFinite φ
    exact ⟨s.image (· - i),fun j hj x hx =>
      hs (j+i) (fun hm => hj (Finset.mem_image.mpr ⟨_,hm,add_sub_cancel_right ..⟩)) _ (h hx)⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pre_apply (f : A →ₗ[K] B) (h : OfDeg A B i f) (φ x) :
    pre M f h φ x = φ (f x) := rfl

theorem pre_ofDeg (f : A →ₗ[K] B) (h : OfDeg A B i f) :
    OfDeg _ _ i (pre M f h) := by
  refine OfDeg.of_part fun j φ => ext fun x => ?_
  simp only [pre_apply, part_apply, h.part, show -(j-i)-i=-j by omega]

end dualOver

namespace Hom
/-- Dual map. -/
def dualMapOver (M : Type) [AddCommGroup M] [Module K M]
    (f : A.Hom B i) (hf : f.Linear K) :
    (B.dualOver K M).Hom (A.dualOver K M) i where
  toAddMonoidHom := (dualOver.pre M hf.map f.ofDeg).toAddMonoidHom
  map_deg := dualOver.pre_ofDeg hf.map f.ofDeg
  d_map φ := dualOver.ext fun x => by simp

@[simp] theorem dualMapOver_apply (f : A.Hom B i) (hf : f.Linear K) (φ x) :
    dualMapOver M f hf φ x = φ (f x) := rfl

theorem dualMapOver_linear [Module R M] [SMulCommClass K R M]
    (f : A.Hom B i) (hf : f.Linear K) :
    (dualMapOver M f hf).Linear R := fun _ _ => rfl

def dualMap (f : A.Hom B i) (M : Type) [AddCommGroup M] :
    (B.dual M).Hom (A.dual M) i :=
  dualMapOver M f (show f.Linear ℤ from fun _ _ => map_zsmul ..)

@[simp] theorem dualMap_apply (f : A.Hom B i) (φ : B.dual M) (x) :
    f.dualMap M φ x = φ (f x) := rfl

theorem dualMap_linear [Module R M] (f : A.Hom B i) :
    (f.dualMap M).Linear R := fun _ _ => rfl

end Hom

def dualCoeffOver (A : DG) [Module K A] [A.Linear K] (g : M →ₗ[K] N) :
    (A.dualOver K M).Hom (A.dualOver K N) where
  toFun φ := dualOver.mk (g.comp φ.val) (by
    obtain ⟨s,hs⟩ := dualOver.degFinite φ
    exact ⟨s,fun i hi x hx => (congrArg g (hs i hi x hx)).trans (map_zero g)⟩)
  map_zero' := dualOver.ext fun _ => map_zero g
  map_add' φ ψ := dualOver.ext fun _ => map_add g _ _
  map_deg := ofDeg_zero.mpr (Graded.of_part fun _ _ => rfl)
  d_map _ := rfl

@[simp] theorem dualCoeffOver_apply (g : M →ₗ[K] N) (φ x) :
    dualCoeffOver A g φ x = g (φ x) := rfl

theorem dualCoeffOver_semilinear [Module R M] [SMulCommClass K R M]
    [Module S N] [SMulCommClass K S N]
    (g : M →ₗ[K] N) {σ : R →+* S} (h : ∀ (r : R) x, g (r • x) = σ r • g x) :
    (dualCoeffOver A g).Semilinear σ :=
  fun r _ => dualOver.ext fun _ => h r _

theorem dualCoeffOver_linear (g : M →ₗ[K] N) : (dualCoeffOver A g).Linear K :=
  dualCoeffOver_semilinear g (map_smul g)

def dualCoeff (A : DG) (g : M →+ N) : (A.dual M).Hom (A.dual N) :=
  dualCoeffOver A g.toIntLinearMap

@[simp] theorem dualCoeff_apply (g : M →+ N) (φ x) :
    dualCoeff A g φ x = g (φ x) := rfl

theorem dualCoeff_semilinear [Module R M] [Module S N]
    (g : M →+ N) {σ : R →+* S} (h : ∀ (r : R) x, g (r • x) = σ r • g x) :
    (dualCoeff A g).Semilinear σ :=
  dualCoeffOver_semilinear _ h

end Functoriality

section Bounds

theorem Vanishes.dualOver (h : A.Vanishes (-i)) : (A.dualOver K M).Vanishes i :=
  vanishes_iff.mpr fun φ => DG.dualOver.ext fun x => by simp [h.part]

theorem GE.dualOver (h : A.GE i) : (A.dualOver K M).LE (-i) :=
  fun _ e => (h (neg_lt.mp e)).dualOver

theorem LE.dualOver (h : A.LE i) : (A.dualOver K M).GE (-i) :=
  fun _ e => (h (lt_neg.mp e)).dualOver

theorem Single.dualOver (h : A.Single i) : (A.dualOver K M).Single (-i) :=
  single_iff.mpr ⟨h.le.dualOver,h.ge.dualOver⟩

theorem BddBelow.dualOver (h : A.BddBelow) : (A.dualOver K M).BddAbove := by
  obtain ⟨_,h⟩ := h; exact ⟨_,h.dualOver⟩

theorem BddAbove.dualOver (h : A.BddAbove) : (A.dualOver K M).BddBelow := by
  obtain ⟨_,h⟩ := h; exact ⟨_,h.dualOver⟩

end Bounds

namespace dualOver

def ofSlice {i} (f : A.slice i →ₗ[K] M) : A.dualOver K M :=
  mk (f.comp (A.sliceProjLinear K i)) (DegFinite.of_part i (fun x => by
    exact congrArg f (Subtype.ext (deg_part A i x).eq)))

@[simp] theorem ofSlice_apply (f : A.slice i →ₗ[K] M) (x) :
    ofSlice f x = f (A.sliceProj i x) := rfl

theorem deg_ofSlice (f : A.slice i →ₗ[K] M) :
    (A.dualOver K M).Deg (-i) (ofSlice f) := by
  rw [deg_iff, neg_neg]
  exact fun x => congrArg f (Subtype.ext (deg_part A i x).eq)

/-- Dual of the degree slice gives a slice of the dual. Coefficient scalars `R`
may differ from base `K` (e.g. `K = ℤ`). -/
def sliceEquiv (R : Type) [CommRing R] [Module R M] [SMulCommClass K R M]
    (i j : ℤ) (e : -i = j) :
    (A.dualOver K M).slice i ≃ₗ[R] (A.slice j →ₗ[K] M) where
  toFun φ := φ.val.val.comp (A.sliceSubmodule K j).subtype
  invFun f := ⟨ofSlice f,(deg_ofSlice f).cast (by omega)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext (ext fun x => by
    subst j
    exact (mem_slice.mp φ.property).dual_part x)
  right_inv f := LinearMap.ext fun x =>
    congrArg f (Subtype.ext (mem_slice.mp x.property).eq)

variable (R) [Module R M] [SMulCommClass K R M]

@[simp] theorem sliceEquiv_apply (i j e) (φ : (A.dualOver K M).slice i) (x) :
    sliceEquiv R i j e φ x = φ.val x := rfl

@[simp] theorem sliceEquiv_symm_apply (i j e) (f : A.slice j →ₗ[K] M) :
    ((sliceEquiv R i j e).symm f : A.dualOver K M) = ofSlice f := rfl

end dualOver

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
