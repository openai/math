module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Columns with idempotent labels

Generalization of `Columns` for noncentral scalars and labeled sectors.
Given a preadditive category and a unit S, we use actions c of a field
on S (not necessarily unital), and vector spaces V.

* `Inlet c V X` — a column S → X for each v ∈ V, semilinear.
* `Free` family of Inlets: arbitrary columns arise by applying a *single*
  postcomposition on X.
* `Spans`: such arrows are unique.
* Thus if both, X is the sum over labels of S-component ⊗ V. We give
  the row version and basis formulas.
* Taking kernels preserves these properties (split type situation).

The convention with component c(1) is convenient since we can give
realization formulas as-is for each label. We're not asserting c(1) ≠ 0.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

open CategoryTheory Limits Module

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Action by a field, possibly on a direct summand. -/
structure Timbre (K : Type*) [Field K] (S : C) where
  scalar : K →+ (S ⟶ S)
  mul (a b : K) : scalar a ≫ scalar b = scalar (a*b)

attribute [reassoc] Timbre.mul

variable {K : Type*} [Field K] {S : C}

/-- Columns semilinear at given action. -/
structure Inlet (c : Timbre K S) (V : Type*) [AddCommGroup V] [Module K V] (X : C) where
  col : V →+ (S ⟶ X)
  smul (a : K) (x : V) : c.scalar a ≫ col x = col (a • x)

namespace Inlet

attribute [reassoc] smul

variable {X Y Z : C}

section
variable {c : Timbre K S}
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : Inlet c V X)

@[reassoc]
lemma one (x : V) : c.scalar 1 ≫ F.col x = F.col x := by rw [smul, one_smul]

def comp (f : X ⟶ Y) : Inlet c V Y where
  col := (Preadditive.rightComp _ f).comp F.col
  smul a x := F.smul_assoc a x f

def pre (g : W →ₗ[K] V) : Inlet c W X where
  col := F.col.comp g.toAddMonoidHom
  smul a x := by
    change _ ≫ F.col (g x) = F.col (g _)
    rw [smul,map_smul g]

def covector (c : Timbre K S) (u : Dual K V) : Inlet c V S where
  col := c.scalar.comp u.toAddMonoidHom
  smul a x := by
    change _ ≫ c.scalar (u x) = c.scalar (u _)
    rw [c.mul,map_smul, smul_eq_mul]

variable {ι : Type*} [Fintype ι] (b : Basis ι K V)

theorem expand (x : V) :
    ∑ i, c.scalar (b.repr x i) ≫ F.col (b i) = F.col x := by
  simp only [smul, ← map_sum, b.sum_repr]

def basis (c : Timbre K S) (f : ι → (S ⟶ X)) : Inlet c V X where
  col := ∑ i, ((covector c (b.coord i)).comp (f i)).col
  smul a x := by
    simp only [AddMonoidHom.finsetSum_apply,Preadditive.comp_sum,smul]


theorem basis_col (c : Timbre K S) (f : ι → (S ⟶ X)) (x) :
    (basis b c f).col x = ∑ i, c.scalar (b.repr x i) ≫ f i :=
  AddMonoidHom.finsetSum_apply _ _ _

theorem basis_basis (c : Timbre K S) (f : ι → (S ⟶ X)) (i : ι) :
    (basis b c f).col (b i) = c.scalar 1 ≫ f i := by
  classical
  rw [basis_col, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h; simp [h.symm]

theorem from_basis {F G : Inlet c V X}
    (h : ∀ i, F.col (b i) = G.col (b i)) (x) : F.col x = G.col x := by
  rw [← F.expand b, ← G.expand b]
  simp only [h]

end

variable {I : Type*} {c : I → Timbre K S}
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

def Free (F : ∀ i, Inlet (c i) (V i) X) : Prop :=
  ∀ ⦃Y⦄ (G : ∀ i, Inlet (c i) (V i) Y),
    ∃ f, ∀ i x, (F i).col x ≫ f = (G i).col x

def Spans (F : ∀ i, Inlet (c i) (V i) X) : Prop :=
  ∀ ⦃Y⦄ ⦃f g : X ⟶ Y⦄, (∀ i x, (F i).col x ≫ f = (F i).col x ≫ g) → f = g

section
variable {F : ∀ i, Inlet (c i) (V i) X}

lemma Free.exists_row (h : Free F) (u : ∀ i, Dual K (V i)) :
    ∃ f : X ⟶ S, ∀ i x, (F i).col x ≫ f = (c i).scalar (u i x) :=
  h (fun i => covector (c i) (u i))

/-- Row at one label. -/
def Free.row (h : Free F) (i) (u : Dual K (V i)) : X ⟶ S := by
  classical
  exact (h.exists_row (Pi.single i u)).choose

@[reassoc]
lemma Free.col_row (h : Free F) (i) (u : Dual K (V i)) (x) :
    (F i).col x ≫ h.row i u = (c i).scalar (u x) := by
  classical
  rw [row,(h.exists_row _).choose_spec,Pi.single_eq_same]

@[reassoc]
lemma Free.col_row_ne (h : Free F) {i j} (ne : i ≠ j) (u : Dual K (V j)) (x) :
    (F i).col x ≫ h.row j u = 0 := by
  classical
  rw [row,(h.exists_row _).choose_spec,Pi.single_eq_of_ne ne]
  exact map_zero _

theorem Spans.total [Fintype I] (s : Spans F) (h : Free F)
    {N : I → Type*} [∀ i, Fintype (N i)]
    (b : ∀ i, Basis (N i) K (V i)) :
    ∑ i, ∑ n, h.row i ((b i).coord n) ≫ (F i).col (b i n) = 𝟙 X := by
  apply s
  intro i x
  simp only [Preadditive.comp_sum, Category.comp_id]

  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [Free.col_row_assoc]
    exact (F i).expand _ x
  · intro j _ ne
    simp only [h.col_row_ne_assoc ne.symm, zero_comp, Finset.sum_const_zero]

end

/-! ## Full coordinates from a common ordinary frame -/

section
variable [Fintype I] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ∀ i, Inlet (c i) (V i) X)
    (b : ∀ i, Basis ι K (V i))
    (f : ι → (S ⟶ X)) (g : ι → (X ⟶ S))
    (hf : ∀ i n, (F i).col (b i n) = (c i).scalar 1 ≫ f n)

include b f g hf

theorem free_frame
    (e : ∀ m n, f m ≫ g n = if m = n then 𝟙 S else 0)
    (orth : ∀ i j, i ≠ j → (c i).scalar 1 ≫ (c j).scalar 1 = 0) :
    Free F := by
  intro Y G
  let h := ∑ n, g n ≫ ∑ j, (G j).col (b j n)
  have fm (m) : f m ≫ h = ∑ j, (G j).col (b j m) := by
    unfold h
    rw [Preadditive.comp_sum]
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
    · rw [← Category.assoc,e,_root_.ite_eq_left rfl,Category.id_comp]
    · intro n _ h
      rw [← Category.assoc,e,_root_.ite_eq_right (Ne.symm h),zero_comp]
  refine ⟨h,fun i => from_basis (F := (F i).comp h) (b i) ?_⟩
  intro n
  change (F i).col _ ≫ h = _
  rw [hf,Category.assoc,fm,Preadditive.comp_sum,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]

  · exact (G i).one _
  · intro j _ ne
    rw [← (G j).one,← Category.assoc,orth _ _ ne.symm,zero_comp]

omit [DecidableEq ι] in
theorem spans_frame
    (tot : ∑ n, g n ≫ f n = 𝟙 X)
    (one : ∑ i, (c i).scalar 1 = 𝟙 S) :
    Spans F := by
  intro Y p q h
  have e (n) : f n = ∑ i, (F i).col (b i n) := by
    simp only [hf, ← Preadditive.sum_comp, one, Category.id_comp]
  rw [← Category.id_comp p,← Category.id_comp q,← tot]
  simp only [e,Preadditive.sum_comp,Category.assoc,h]

end

/-! ## Kernel restriction -/

section

private lemma section_linear {B D : Type*} [AddCommGroup B] [Module K B]
    [AddCommGroup D] [Module K D] (v : B →ₗ[K] D) :
    ∃ t : D →ₗ[K] B, ∀ x, v (t (v x)) = v x := by
  let b := Module.Free.chooseBasis K v.range
  choose y hy using fun i => (b i).property
  have e : v.comp (b.constr K y) = v.range.subtype :=
    b.ext fun i => by rw [LinearMap.comp_apply, b.constr_basis]; exact hy i
  obtain ⟨t,h⟩ := (b.constr K y).exists_extend
  rw [← h] at e
  exact ⟨t,fun x => DFunLike.congr_fun e (v.rangeRestrict x)⟩

variable {B D : I → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
    {F : ∀ i, Inlet (c i) (V i) X}
    {G : ∀ i, Inlet (c i) (B i) Y}
    {H : ∀ i, Inlet (c i) (D i) Z}
    (k : X ⟶ Y)
    (u : ∀ i, V i →ₗ[K] B i)
    (hk : ∀ i x, (F i).col x ≫ k = (G i).col (u i x))

include hk

theorem Free.restrict (g : Free G)
    (inj : ∀ i, Function.Injective (u i)) : Free F := by
  intro T P
  choose t ht using fun i => (u i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inj i))
  obtain ⟨f,h⟩ := g (fun i => (P i).pre (t i))
  refine ⟨k ≫ f,fun i x => ?_⟩
  rw [← Category.assoc,hk,h]
  exact congrArg (P i).col (DFunLike.congr_fun (ht i) x)

theorem Spans.restrict (g : Spans G) (h : Free H)
    (r : Y ⟶ X) (hr : k ≫ r = 𝟙 _)
    (d : Y ⟶ Z) (zero : k ≫ d = 0)
    (w : ∀ i, B i →ₗ[K] D i)
    (hd : ∀ i x, (G i).col x ≫ d = (H i).col (w i x))
    (ker : ∀ i x, w i x = 0 → ∃ y, u i y = x) :
    Spans F := by
  intro T f f' he
  let m := r ≫ f - r ≫ f'
  have em (i x) : (G i).col (u i x) ≫ m = 0 := by
    unfold m
    rw [← hk,Preadditive.comp_sub,Category.assoc,Category.assoc,← Category.assoc k,
      ← Category.assoc k,hr,Category.id_comp,Category.id_comp,he,sub_self]
  choose t ht using fun i => section_linear (w i)
  obtain ⟨n,hn⟩ := h (fun i => ((G i).pre (t i)).comp m)

  have fact : d ≫ n = m := by
    apply g
    intro i x
    rw [← Category.assoc,hd,hn]
    change (G i).col (t i (w i x)) ≫ m = _
    rw [← sub_eq_zero,← Preadditive.sub_comp,← map_sub]
    obtain ⟨y,eq⟩ := ker i (t i (w i x) - x) (by rw [map_sub, ht, sub_self])
    rw [← eq,em]
  have z : k ≫ m = 0 := by rw [← fact,← Category.assoc,zero,zero_comp]
  unfold m at z
  rwa [Preadditive.comp_sub,← Category.assoc,← Category.assoc,hr,
    Category.id_comp,Category.id_comp,sub_eq_zero] at z

end

/-! ## One label -/

section

variable {U : Type*} [AddCommGroup U] [Module K U] {t : Timbre K S}
    {F : Inlet t U X}

structure Full (F : Inlet t U X) : Prop where
  free : Free (fun _ : Unit => F)
  spans : Spans (fun _ : Unit => F)

def Full.row (h : Full F) (u : Dual K U) : X ⟶ S := h.free.row () u

@[reassoc]
theorem Full.col_row (h : Full F) (x u) :
    F.col x ≫ h.row u = t.scalar (u x) := h.free.col_row () u x

theorem Full.total (h : Full F) {N : Type*} [Fintype N] (b : Basis N K U) :
    ∑ n, h.row (b.coord n) ≫ F.col (b n) = 𝟙 X := by
  have a := h.spans.total h.free (fun _ => b)
  rwa [Fintype.sum_unique] at a

theorem Full.ext (h : Full F) {f g : X ⟶ Y}
    (e : ∀ x, F.col x ≫ f = F.col x ≫ g) : f = g :=
  h.spans fun _ => e

end

end Inlet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
