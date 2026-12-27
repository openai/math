module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# A two-step subquotient in coordinates

A pair K ⊆ L of index sets, with V = L minus K the middle block.
Column lifts are supported on L; row lifts vanish on K.
Stable matrices are block upper-triangular.

Shared small API between arithmetic and Pad sides of POend.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.P6.POend
open Matrix

/-- Coordinate subquotient. -/
structure Split (ι : Type*) where
  K : Finset ι
  L : Finset ι
  sub : K ⊆ L

namespace Split

variable {ι : Type*}

/-- The middle coordinates. -/
def V [DecidableEq ι] (s : Split ι) : Finset ι := s.L \ s.K


section Vec

variable {R S : Type*}

def On [Zero R] (A : Finset ι) (x : ι → R) : Prop :=
  ∀ ⦃i⦄, i ∉ A → x i = 0

def Off [Zero R] (A : Finset ι) (x : ι → R) : Prop :=
  ∀ ⦃i⦄, i ∈ A → x i = 0

lemma On.mono [Zero R] {A A' : Finset ι} {x : ι → R} (h : On A x) (sub : A ⊆ A') :
    On A' x := fun _ hi ↦ h fun hj ↦ hi (sub hj)

lemma Off.mono [Zero R] {A A' : Finset ι} {x : ι → R} (h : Off A x) (sub : A' ⊆ A) :
    Off A' x := fun _ hi ↦ h (sub hi)

variable [DecidableEq ι] (s : Split ι)

lemma is_middle {i : ι} : i ∈ s.V ↔ i ∈ s.L ∧ i ∉ s.K := Finset.mem_sdiff

lemma in_L (i : s.V) : (i:ι) ∈ s.L := (s.is_middle.mp i.2).1

lemma not_in_K (i : s.V) : (i:ι) ∉ s.K := (s.is_middle.mp i.2).2

def drop [Semiring R] : (ι → R) →ₗ[R] s.V → R where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def embed [Semiring R] : (s.V → R) →ₗ[R] ι → R where
  toFun x i := if h : i ∈ s.V then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; simp; split <;> simp
  map_smul' a x := by ext i; simp

variable [Semiring R]

lemma drop_apply (x : ι → R) (i : s.V) : s.drop x i = x i := rfl

lemma embed_apply (x : s.V → R) (i : ι) :
    s.embed x i = if h : i ∈ s.V then x ⟨i,h⟩ else 0 := rfl

lemma embed_apply_self (x : s.V → R) (i : s.V) : s.embed x i = x i := by
  rw [embed_apply, _root_.dite_eq_left i.2]

@[simp] lemma drop_embed (x : s.V → R) : s.drop (s.embed x) = x := by
  ext; rw [drop_apply, embed_apply_self]

lemma on_embed (x : s.V → R) : On s.V (s.embed x) :=
  fun i hi ↦ by rw [embed_apply, _root_.dite_eq_right hi]

lemma on_L_embed (x : s.V → R) : On s.L (s.embed x) :=
  (s.on_embed x).mono Finset.sdiff_subset

lemma off_K_embed (x : s.V → R) : Off s.K (s.embed x) :=
  fun _ h ↦ s.on_embed x (fun hh ↦ (s.is_middle.mp hh).2 h)

lemma on_K_iff (x : ι → R) : On s.K x ↔ On s.L x ∧ s.drop x = 0 := by
  constructor
  · exact fun h => ⟨h.mono s.sub, funext fun i ↦ h (s.not_in_K i)⟩
  · rintro ⟨h,e⟩ i hi
    by_cases hu : i ∈ s.L
    · exact congrFun e ⟨i,s.is_middle.mpr ⟨hu,hi⟩⟩
    · exact h hu

lemma embed_map [Semiring S] (x : s.V → R)
    (f : R → S) (hf : f 0 = 0) :
    s.embed (fun i ↦ f (x i)) = fun i ↦ f (s.embed x i) := by
  ext i; rw [embed_apply,embed_apply]; split <;> simp [hf]

end Vec


section Dot

variable [DecidableEq ι] [Fintype ι] (s : Split ι) {R : Type*} [Semiring R]

lemma drop_dot {x y : ι → R} (hx : Off s.K x) (hy : On s.L y) :
    x ⬝ᵥ y = s.drop x ⬝ᵥ s.drop y := by
  calc x ⬝ᵥ y = ∑ i ∈ s.V, x i * y i := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_cases h : i ∈ s.L
        · rw [hx (by_contra fun hh ↦ hi (s.is_middle.mpr ⟨h,hh⟩)), zero_mul]
        · rw [hy h, mul_zero]
    _ = _ := s.V.sum_subtype (fun _ ↦ Iff.rfl) _

lemma embed_dot (x : s.V → R) (y : ι → R) :
    s.embed x ⬝ᵥ y = x ⬝ᵥ s.drop y := by
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ s.V), s.V.sum_subtype (F := inferInstanceAs (Fintype s.V)) (fun _ ↦ Iff.rfl)]
  · simp only [drop_apply, embed_apply_self]
  · exact fun i _ hi ↦ by rw [s.on_embed x hi, zero_mul]

lemma dot_embed (x : ι → R) (y : s.V → R) :
    x ⬝ᵥ s.embed y = s.drop x ⬝ᵥ y := by
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ s.V), s.V.sum_subtype (F := inferInstanceAs (Fintype s.V)) (fun _ ↦ Iff.rfl)]
  · simp only [drop_apply, embed_apply_self]
  · exact fun i _ hi ↦ by rw [s.on_embed y hi, mul_zero]

end Dot

section Matrix

variable {R S : Type*}

/-- Preserving the coordinate subspace. -/
def Pres [Zero R] (A : Finset ι) (g : Matrix ι ι R) : Prop :=
  ∀ ⦃i j⦄, i ∉ A → j ∈ A → g i j = 0

/-- Stability of the chain. -/
structure Stable [Zero R] (s : Split ι) (g : Matrix ι ι R) : Prop where
  K : Pres s.K g
  L : Pres s.L g

def mid [DecidableEq ι] (s : Split ι) (g : Matrix ι ι R) : Matrix s.V s.V R :=
  g.submatrix Subtype.val Subtype.val

lemma mid_apply [DecidableEq ι] (s : Split ι) (g : Matrix ι ι R) (i j : s.V) :
    s.mid g i j = g i j := rfl

lemma mid_map [DecidableEq ι] (s : Split ι) (g : Matrix ι ι R) (f : R → S) :
    s.mid (g.map f) = (s.mid g).map f := rfl

variable {s : Split ι} {A : Finset ι} {g h : Matrix ι ι R}

lemma Pres.col [Zero R] (hg : Pres A g) {j} (hj : j ∈ A) : On A (g.col j) :=
  fun _ hi ↦ hg hi hj

lemma Pres.row [Zero R] (hg : Pres A g) {i} (hi : i ∉ A) : Off A (g.row i) :=
  fun _ hj ↦ hg hi hj

lemma Pres.map [Zero R] [Zero S] (hg : Pres A g) (f : R → S) (hf : f 0 = 0) :
    Pres A (g.map f) :=
  fun _ _ hi hj ↦ (congrArg f (hg hi hj)).trans hf

lemma Stable.map [Zero R] [Zero S] (hg : s.Stable g) (f : R → S) (hf : f 0 = 0) :
    s.Stable (g.map f) :=
  ⟨hg.K.map f hf, hg.L.map f hf⟩

lemma Stable.unmap [Zero R] [Zero S] (f : R → S) (hf : Function.Injective f) (h0 : f 0 = 0)
    (h : s.Stable (g.map f)) : s.Stable g :=
  ⟨fun _ _ hi hj ↦ hf ((h.K hi hj).trans h0.symm),
   fun _ _ hi hj ↦ hf ((h.L hi hj).trans h0.symm)⟩

variable [Semiring R]

lemma pres_one [DecidableEq ι] : Pres A (1 : Matrix ι ι R) := by
  intro i j hi hj
  exact one_apply_ne (fun e ↦ hi (e ▸ hj))

lemma stable_one [DecidableEq ι] : s.Stable (1 : Matrix ι ι R) :=
  ⟨pres_one,pres_one⟩

@[simp] lemma mid_one [DecidableEq ι] (s : Split ι) : s.mid (1 : Matrix ι ι R) = 1 := by
  ext
  simp [mid_apply, one_apply]

variable [Fintype ι]

lemma dot_off_on {x y : ι → R} (hx : Off A x) (hy : On A y) : x ⬝ᵥ y = 0 := by
  apply Finset.sum_eq_zero; intro i _
  by_cases h : i ∈ A
  · rw [hx h, zero_mul]
  · rw [hy h, mul_zero]

lemma Pres.mulVec (hg : Pres A g) {x} (hx : On A x) : On A (g *ᵥ x) :=
  fun _ hi ↦ dot_off_on (hg.row hi) hx

lemma Pres.vecMul (hg : Pres A g) {x} (hx : Off A x) : Off A (x ᵥ* g) :=
  fun _ hi ↦ dot_off_on hx (hg.col hi)

lemma Pres.mul (hg : Pres A g) (hh : Pres A h) : Pres A (g * h) :=
  fun _ _ hi hj ↦ dot_off_on (hg.row hi) (hh.col hj)

lemma Stable.mul (hg : s.Stable g) (hh : s.Stable h) : s.Stable (g * h) :=
  ⟨hg.K.mul hh.K,hg.L.mul hh.L⟩

lemma pres_of_mulVec (p : ∀ x, On A x → On A (g *ᵥ x)) : Pres A g := by
  classical
  intro i j hi hj
  have x := p (Pi.single j 1)
    (fun k hk ↦ Pi.single_eq_of_ne (fun e : k = j ↦ hk (e ▸ hj)) _) hi
  simpa using x

variable [DecidableEq ι]

lemma Stable.drop_mulVec (hg : s.Stable g) {x} (hx : On s.L x) :
    s.drop (g *ᵥ x) = s.mid g *ᵥ s.drop x :=
  funext fun i ↦ s.drop_dot (hg.K.row (s.not_in_K i)) hx

lemma Stable.drop_vecMul (hg : s.Stable g) {x} (hx : Off s.K x) :
    s.drop (x ᵥ* g) = s.drop x ᵥ* s.mid g :=
  funext fun i ↦ s.drop_dot hx (hg.L.col (s.in_L i))

lemma Stable.mid_mul (hg : s.Stable g) (hh : s.Stable h) :
    s.mid (g * h) = s.mid g * s.mid h :=
  Matrix.ext fun i j ↦ s.drop_dot (hg.K.row (s.not_in_K i)) (hh.L.col (s.in_L j))

lemma Stable.pow (hg : s.Stable g) (n : ℕ) : s.Stable (g ^ n) := by
  induction n <;> simp_all [pow_succ,Stable.mul,stable_one]

lemma Stable.mid_pow (hg : s.Stable g) (n : ℕ) :
    s.mid (g ^ n) = (s.mid g)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,(hg.pow n).mid_mul hg,ih]

/-- The middle representation. -/
def middle {G : Type*} [Monoid G] (s : Split ι) (ρ : G →* Matrix ι ι R)
    (h : ∀ g, s.Stable (ρ g)) : G →* Matrix s.V s.V R where
  toFun g := s.mid (ρ g)
  map_one' := by simp
  map_mul' g k := by simpa using (h g).mid_mul (h k)

end Matrix

end Split
end BSD.P6.POend
end

/-!
# Unimodular adapted bases
-/

namespace BSD.P6.POend
open Matrix Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


section PID
variable {R M N N' ι' : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']
  [Module.Finite R M] [Module.IsTorsionFree R N] [Module.IsTorsionFree R N']

private lemma complement_kernel (f : M →ₗ[R] N) :
    ∃ W : Submodule R M, IsCompl f.ker W := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let p := LinearMap.id - g ∘ₗ f.rangeRestrict
  have h : f.rangeRestrict ∘ₗ p = 0 := by
    simp [p, LinearMap.comp_sub, ← LinearMap.comp_assoc, hg]
  have hp (x : M) : p x ∈ f.ker :=
    congrArg Subtype.val (LinearMap.congr_fun h x)
  exact ⟨_,LinearMap.isCompl_of_proj (f := p.codRestrict _ hp) fun x ↦ by
    have hx : f.rangeRestrict x = 0 := Subtype.ext x.2
    apply Subtype.ext
    change p x = _
    simp [p,hx]⟩

variable [Module.IsTorsionFree R M] {κ : Type*}

private lemma extend_basis (b₀ : Basis κ R M) (f : M →ₗ[R] N)
    (b : Basis ι' R f.ker) :
    ∃ c : Basis κ R M, ∀ i, ∃ j, c j = b i := by
  obtain ⟨W,hW⟩ := complement_kernel f
  let a := Module.Free.chooseBasis R W
  let c := (b.prod a).map (f.ker.prodEquivOfIsCompl W hW)
  let e := c.indexEquiv b₀
  refine ⟨c.reindex e, fun i ↦ ⟨e (.inl i), ?_⟩⟩
  rw [Basis.reindex_apply,e.symm_apply_apply]
  simp [c,Basis.prod_apply]

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.IsTorsionFree R M] in
/-- If a basis contains the image of a basis for another module,
its coefficient functionals kill that image except possibly at indices in it. -/
private lemma vanish {P : Type*} [AddCommGroup P] [Module R P]
    (b : Basis ι' R P) (c : Basis κ R M) (e : P →ₗ[R] M)
    (h : ∀ i, ∃ j, c j = e (b i)) (j : κ) (hj : ∀ i, c j ≠ e (b i))
    (x) : c.coord j (e x) = 0 := by
  classical
  have z : (c.coord j).comp e = 0 := by
    apply b.ext
    intro i
    obtain ⟨k,hk⟩ := h i
    have ne : j ≠ k := by rintro rfl; exact hj i hk
    simp [← hk, ne]
  exact LinearMap.congr_fun z x

private lemma double_basis (b₀ : Basis κ R M)
    (f : M →ₗ[R] N) (g : M →ₗ[R] N') (fg : f.ker ≤ g.ker) :
    ∃ b : Basis κ R M,
      (∀ x ∈ f.ker, ∀ j, b j ∉ f.ker → b.coord j x = 0) ∧
      (∀ x ∈ g.ker, ∀ j, b j ∉ g.ker → b.coord j x = 0) := by
  let f' := f ∘ₗ g.ker.subtype
  let a := Module.Free.chooseBasis R f'.ker
  obtain ⟨c,hc⟩ := extend_basis (Module.Free.chooseBasis R _) f' a
  obtain ⟨b,hb⟩ := extend_basis b₀ g c
  refine ⟨b, ?_, ?_⟩
  · let e := g.ker.subtype ∘ₗ f'.ker.subtype
    intro x hx j hj
    let x' : f'.ker := ⟨⟨x,fg hx⟩, hx⟩
    apply vanish a b e _ j _ x'
    · intro i
      obtain ⟨p,hp⟩ := hc i
      obtain ⟨q,hq⟩ := hb p
      exact ⟨q, hq.trans (congrArg Subtype.val hp)⟩
    · intro i hi
      apply hj
      rw [hi]
      exact (a i).2
  · intro x hx j hj
    apply vanish c b g.ker.subtype hb j _ ⟨x,hx⟩
    intro i hi
    apply hj
    rw [hi]
    exact (c i).2

end PID


@[expose] public section

/-- An integral reversible basis change. `mat` has the new basis as columns
in the old coordinates. -/
structure Rotor (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mat : Matrix ι ι ℤ
  inv : Matrix ι ι ℤ
  mat_inv : mat * inv = 1
  inv_mat : inv * mat = 1

namespace Rotor

variable (b : Rotor ι) (R : Type*) [Ring R]

def write : Matrix ι ι R := (Int.castRingHom R).mapMatrix b.mat
def read : Matrix ι ι R := (Int.castRingHom R).mapMatrix b.inv

lemma write_apply (i j) : b.write R i j = ↑(b.mat i j) := rfl
lemma read_apply (i j) : b.read R i j = ↑(b.inv i j) := rfl

@[simp] lemma write_read : b.write R * b.read R = 1 := by
  rw [write, read, ← map_mul, mat_inv, map_one]

@[simp] lemma read_write : b.read R * b.write R = 1 := by
  rw [write, read, ← map_mul, inv_mat, map_one]

@[simp] lemma write_read_vec (x : ι → R) :
    b.write R *ᵥ b.read R *ᵥ x = x := by simp

@[simp] lemma read_write_vec (x : ι → R) :
    b.read R *ᵥ b.write R *ᵥ x = x := by simp

lemma isUnit_write : IsUnit (b.write R) :=
  ⟨⟨_, _, b.write_read R, b.read_write R⟩, rfl⟩

lemma isUnit_read : IsUnit (b.read R) :=
  ⟨⟨_, _, b.read_write R, b.write_read R⟩, rfl⟩

/-- Operator expressed in the new basis. -/
def spin : Matrix ι ι R →+* Matrix ι ι R where
  toFun g := b.read R * g * b.write R
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp [add_mul,mul_add]
  map_mul' _ _ := by
    simp only [mul_assoc]
    rw [← mul_assoc (b.write R), b.write_read, one_mul]

variable {R} {S : Type*} [Ring S]

lemma spin_apply (g) : b.spin R g = b.read R * g * b.write R := rfl

lemma write_spin_vec (g) (x : ι → R) :
    b.write R *ᵥ b.spin R g *ᵥ x = g *ᵥ b.write R *ᵥ x := by
  simp [spin_apply, ← mul_assoc]

lemma write_map (f : R →+* S) :
    f.mapMatrix (b.write R) = b.write S := by
  ext; simp [write]

lemma read_map (f : R →+* S) :
    f.mapMatrix (b.read R) = b.read S := by
  ext; simp [read]

lemma spin_map (f : R →+* S) (g) :
    f.mapMatrix (b.spin R g) = b.spin S (f.mapMatrix g) := by
  simp only [spin_apply,map_mul,write_map,read_map]

end Rotor

end

open Rotor

/-- A common denominator on finitely many rationals. -/
public lemma clear_finite {ι : Type*} [Finite ι] (x : ι → ℚ) :
    ∃ a : ℚ, a ≠ 0 ∧ ∃ y : ι → ℤ, ∀ i, a * x i = y i := by
  let := Fintype.ofFinite ι
  let n := ∏ i, (x i).den
  have h : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Rat.den_nz _
  refine ⟨n,by exact_mod_cast h,?_⟩
  have aux (i) : ∃ y : ℤ, (n:ℚ) * x i = y := by
    obtain ⟨k,hk⟩ : (x i).den ∣ n :=
      Finset.dvd_prod_of_mem (fun i ↦ (x i).den) (Finset.mem_univ i)
    exact ⟨k * (x i).num,
      by rw [hk,mul_comm (x i).den]; push_cast; rw [mul_assoc, Rat.den_mul_eq_num]⟩
  choose y hy using aux
  exact ⟨y,hy⟩

private noncomputable def ofBasis (b : Basis ι ℤ (ι → ℤ)) : Rotor ι where
  mat := LinearMap.toMatrix' b.equivFun.symm.toLinearMap
  inv := LinearMap.toMatrix' b.equivFun.toLinearMap
  mat_inv := by rw [← LinearMap.toMatrix'_comp,LinearEquiv.symm_comp,LinearMap.toMatrix'_id]
  inv_mat := by rw [← LinearMap.toMatrix'_comp,LinearEquiv.comp_symm,LinearMap.toMatrix'_id]

private def upZ {ι : Type*} : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun x i := x i
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

private noncomputable def outside (X : Submodule ℚ (ι → ℚ)) :
    (ι → ℤ) →ₗ[ℤ] (ι → ℚ) ⧸ X :=
  (X.mkQ.restrictScalars ℤ).comp upZ

omit [Fintype ι] [DecidableEq ι] in
private lemma outside_ker (X : Submodule ℚ (ι → ℚ)) (x : ι → ℤ) :
    x ∈ (outside X).ker ↔ upZ x ∈ X :=
  Submodule.Quotient.mk_eq_zero X

open scoped Classical in
private noncomputable def coords (b : Basis ι ℤ (ι → ℤ))
    (X : Submodule ℚ (ι → ℚ)) : Finset ι :=
  Finset.univ.filter fun j ↦ b j ∈ (outside X).ker

omit [DecidableEq ι] in
private lemma mem_coords (b : Basis ι ℤ (ι → ℤ)) (X : Submodule ℚ (ι → ℚ)) (j) :
    j ∈ coords b X ↔ b j ∈ (outside X).ker := by simp [coords]

private lemma adapted (b : Basis ι ℤ (ι → ℤ)) (X : Submodule ℚ (ι → ℚ))
    (hb : ∀ x ∈ (outside X).ker, ∀ j, b j ∉ (outside X).ker → b.coord j x = 0)
    (x : ι → ℚ) :
    (ofBasis b).write ℚ *ᵥ x ∈ X ↔ Split.On (coords b X) x := by
  obtain ⟨a,ha,y,hy⟩ := clear_finite x
  let u := (ofBasis b).mat *ᵥ y
  have huy : b.equivFun u = y := by
    simp only [u,ofBasis, LinearMap.toMatrix'_mulVec]
    exact b.equivFun.apply_symm_apply y
  have c (i) : b.repr u i = y i := by simpa using congrFun huy i
  have hwrite : a • ((ofBasis b).write ℚ *ᵥ x) = upZ u := by
    rw [← Matrix.mulVec_smul,show a • x = upZ y from funext hy]
    exact funext fun _ ↦ (RingHom.map_mulVec (Int.castRingHom ℚ) _ _ _).symm
  have hy' i : x i = 0 ↔ y i = 0 := by
    rw [← mul_eq_zero_iff_left ha, hy, Int.cast_eq_zero]
  rw [← X.smul_mem_iff ha,hwrite, ← outside_ker]
  constructor
  · intro hu i hi
    rw [hy', ← c]
    exact hb u hu i (mt (mem_coords _ _ _).mpr hi)
  · intro h
    rw [← b.sum_repr u]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j ∈ coords b X
    · exact Submodule.smul_mem _ _ ((mem_coords _ _ _).mp hj)
    · rw [c,(hy' j).mp (h hj),zero_smul]
      exact Submodule.zero_mem _

private lemma torsion (M : Type*) [AddCommGroup M] [Module ℚ M] : IsTorsionFree ℤ M := by
  have : IsTorsionFree ℚ M := ⟨fun r hr x y h ↦ by
    change r • x = r • y at h
    rw [← inv_smul_smul₀ hr.ne_zero x, h, inv_smul_smul₀ hr.ne_zero]⟩
  exact IsTorsionFree.trans ℚ

/-- There is a unimodular basis adapted to a chain. -/
public lemma adapted_basis (K L : Submodule ℚ (ι → ℚ)) (h : K ≤ L) :
    ∃ (s : Split ι) (b : Rotor ι),
      (∀ x : ι → ℚ, b.write ℚ *ᵥ x ∈ K ↔ Split.On s.K x) ∧
      (∀ x : ι → ℚ, b.write ℚ *ᵥ x ∈ L ↔ Split.On s.L x) := by
  have : IsTorsionFree ℤ ((ι→ℚ) ⧸ K) := torsion _
  have : IsTorsionFree ℤ ((ι→ℚ) ⧸ L) := torsion _
  have hker : (outside K).ker ≤ (outside L).ker :=
    fun x hx ↦ (outside_ker _ _).mpr (h ((outside_ker _ _).mp hx))
  obtain ⟨b,hk,hl⟩ := double_basis (Pi.basisFun ℤ ι) _ _ hker
  have hcoord : coords b K ⊆ coords b L :=
    fun x hx ↦ (mem_coords _ _ _).mpr (hker ((mem_coords _ _ _).mp hx))
  exact ⟨⟨_,_,hcoord⟩, _, adapted b K hk, adapted b L hl⟩

end BSD.P6.POend

end OAI.NumberTheory.BirchSwinnertonDyer
