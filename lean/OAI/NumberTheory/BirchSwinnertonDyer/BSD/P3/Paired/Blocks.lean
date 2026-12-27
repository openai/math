module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Differential blocks on paired terms

For a family `R` indexed additively by degrees (typically integers or integers mod 2),
put `R i` in degrees `i` and `i+1`, so the degree `j` term is the sum (in order)
of `R (j-1)` and `R j`. A degree+1 operator is specified by four blocks
in each lane. This file sets up the notation for blocks themselves, the resulting
explicit 2×2 matrices, and the conditions of being a differential and a diagonal
intertwiner.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

noncomputable section

namespace BSD.P3.Paired

variable {C : Type*} [Category C] [Preadditive C]
  {I : Type*} [AddCommGroup I] [One I] {R S T : I → C}
  {D : Type*} [Category D] [Preadditive D]

/-- Blocks of a would-be paired differential; each block subscripted by
source lane. The degree `i+1` matrix is `[[a i, p (i+1)], [b i, c (i+1)]]`. -/
@[ext]
structure Blocks (R : I → C) where
  a : ∀ i, R i ⟶ R (i + 1)
  b : ∀ i, R i ⟶ R (i + 1 + 1)
  c : ∀ i, R i ⟶ R (i + 1)
  /-- Pivot. -/
  p : ∀ i, R i ⟶ R i

structure IsDiff (x : Blocks R) : Prop where
  aa : ∀ i, x.a i ≫ x.a (i + 1) + x.b i ≫ x.p (i + 1 + 1) = 0
  ab : ∀ i, x.a i ≫ x.b (i + 1) + x.b i ≫ x.c (i + 1 + 1) = 0
  pa : ∀ i, x.p i ≫ x.a i + x.c i ≫ x.p (i + 1) = 0
  pb : ∀ i, x.p i ≫ x.b i + x.c i ≫ x.c (i + 1) = 0

/-- The given lane maps intertwine all four blocks. -/
structure Inter (x : Blocks R) (y : Blocks S) (f : ∀ i, R i ⟶ S i) : Prop where
  a : ∀ i, f i ≫ y.a i = x.a i ≫ f (i + 1)
  b : ∀ i, f i ≫ y.b i = x.b i ≫ f (i + 1 + 1)
  c : ∀ i, f i ≫ y.c i = x.c i ≫ f (i + 1)
  p : ∀ i, f i ≫ y.p i = x.p i ≫ f i

attribute [reassoc] Inter.a Inter.b Inter.c Inter.p

namespace Blocks

/-! ### Linear structure -/

variable {K : Type*} [Semiring K] [Linear K C]

instance : Zero (Blocks R) := ⟨⟨0, 0, 0, 0⟩⟩

instance : Add (Blocks R) := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.p + y.p⟩⟩

instance : Neg (Blocks R) := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c, -x.p⟩⟩

instance : Sub (Blocks R) := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.p - y.p⟩⟩

instance : SMul K (Blocks R) := ⟨fun t x ↦ ⟨t • x.a, t • x.b, t • x.c, t • x.p⟩⟩

instance : AddCommGroup (Blocks R) :=
  Function.Injective.addCommGroup (fun x ↦ (x.a, x.b, x.c, x.p))
    (by rintro ⟨⟩ ⟨⟩; simp)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

section
variable (i : I)

@[simp] lemma zero_a : (0 : Blocks R).a i = 0 := rfl
@[simp] lemma zero_b : (0 : Blocks R).b i = 0 := rfl
@[simp] lemma zero_c : (0 : Blocks R).c i = 0 := rfl
@[simp] lemma zero_p : (0 : Blocks R).p i = 0 := rfl
end

section
variable (x y : Blocks R) (i : I)

@[simp] lemma add_a : (x + y).a i = x.a i + y.a i := rfl
@[simp] lemma add_b : (x + y).b i = x.b i + y.b i := rfl
@[simp] lemma add_c : (x + y).c i = x.c i + y.c i := rfl
@[simp] lemma add_p : (x + y).p i = x.p i + y.p i := rfl
end

section
variable (x : Blocks R) (i : I)

@[simp] lemma neg_a : (-x).a i = -x.a i := rfl
@[simp] lemma neg_b : (-x).b i = -x.b i := rfl
@[simp] lemma neg_c : (-x).c i = -x.c i := rfl
@[simp] lemma neg_p : (-x).p i = -x.p i := rfl
end

section
variable (x y : Blocks R) (i : I)

@[simp] lemma sub_a : (x - y).a i = x.a i - y.a i := rfl
@[simp] lemma sub_b : (x - y).b i = x.b i - y.b i := rfl
@[simp] lemma sub_c : (x - y).c i = x.c i - y.c i := rfl
@[simp] lemma sub_p : (x - y).p i = x.p i - y.p i := rfl
end

section
variable (t : K) (x : Blocks R) (i : I)

@[simp] lemma smul_a : (t • x).a i = t • x.a i := rfl
@[simp] lemma smul_b : (t • x).b i = t • x.b i := rfl
@[simp] lemma smul_c : (t • x).c i = t • x.c i := rfl
@[simp] lemma smul_p : (t • x).p i = t • x.p i := rfl
end

instance : Module K (Blocks R) where
  one_smul := by intros; ext; all_goals simp
  mul_smul := by intros; ext; all_goals simp [mul_smul]
  smul_zero := by intros; ext; all_goals simp
  smul_add := by intros; ext; all_goals simp
  add_smul := by intros; ext; all_goals simp [add_smul]
  zero_smul := by intros; ext; all_goals simp

/-! ### Operators on explicit sums -/

/-- Degree `i+1` matrix, no casts. -/
def block (x : Blocks R) (i : I)
    (s : BinSum (R i) (R (i + 1))) (t : BinSum (R (i + 1)) (R (i + 1 + 1))) :
    s.pt ⟶ t.pt :=
  s.mat t (x.a i) (x.p (i + 1)) (x.b i) (x.c (i + 1))

/-- Degree `j` matrix, with lane indices freely chosen. When proving a lemma,
generalize first to `block'` with variable indices and use substitution to reduce
to the case of `block`. -/
def block' (x : Blocks R) {i j j' k : I}
    (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k)) : s.pt ⟶ t.pt :=
  s.mat t
    (x.a i ≫ eqToHom (congrArg R (h.trans e)))
    (x.p j ≫ eqToHom (congrArg R e))
    (x.b i ≫ eqToHom (congrArg R (by rw [h, h'])))
    (x.c j ≫ eqToHom (congrArg R h'))

@[simp]
lemma block'_rfl (x : Blocks R) (i : I)
    (s : BinSum (R i) (R (i + 1))) (t : BinSum (R (i + 1)) (R (i + 1 + 1))) :
    x.block' rfl rfl rfl s t = x.block i s t := by simp [block', block]

end Blocks

/-- Choice of binary biproducts for paired terms. -/
abbrev Sums (R : I → C) : Type _ := ∀ j, BinSum (R (j - 1)) (R j)

@[instance_reducible]
def std (R : I → C) [HasBinaryBiproducts C] : Sums R := fun _ ↦ BinSum.std _ _

namespace Blocks

/-- Degree `j` operator. -/
def d (x : Blocks R) (s : Sums R) (j : I) : (s j).pt ⟶ (s (j + 1)).pt :=
  x.block' (sub_add_cancel j 1) (add_sub_cancel_right j 1).symm rfl _ _

variable {K : Type*} [Semiring K] [Linear K C] (r : K) (x y : Blocks R)

section
variable (i : I) (s : BinSum (R i) (R (i + 1)))
    (t : BinSum (R (i + 1)) (R (i + 1 + 1)))

lemma zero_block :
    (0 : Blocks R).block i s t = 0 := by
  simp [block]

lemma add_block :
    (x + y).block i s t = x.block i s t + y.block i s t := by
  simp [block, BinSum.mat_add]

lemma neg_block :
    (-x).block i s t = -x.block i s t := by
  simp [block, BinSum.mat_neg]

lemma sub_block :
    (x - y).block i s t = x.block i s t - y.block i s t := by
  simp [block, BinSum.mat_sub]

lemma smul_block :
    (r • x).block i s t = r • x.block i s t := by
  simp [block, BinSum.mat_smul]

end

section
variable {i j j' k : I} (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k))

lemma zero_block' :
    (0 : Blocks R).block' h e h' s t = 0 := by
  subst j' k j
  simp only [block'_rfl, zero_block]

lemma add_block' :
    (x + y).block' h e h' s t = x.block' h e h' s t + y.block' h e h' s t := by
  subst j' k j
  simp only [block'_rfl, add_block]

lemma neg_block' :
    (-x).block' h e h' s t = -x.block' h e h' s t := by
  subst j' k j
  simp only [block'_rfl, neg_block]

lemma sub_block' :
    (x - y).block' h e h' s t = x.block' h e h' s t - y.block' h e h' s t := by
  subst j' k j
  simp only [block'_rfl, sub_block]

lemma smul_block' :
    (r • x).block' h e h' s t = r • x.block' h e h' s t := by
  subst j' k j
  simp only [block'_rfl, smul_block]

end

section
variable (s : Sums R) (j : I)

lemma zero_d :
    (0 : Blocks R).d s j = 0 := by
  simp only [d, zero_block']

lemma add_d :
    (x + y).d s j = x.d s j + y.d s j := by
  simp only [d, add_block']

lemma neg_d :
    (-x).d s j = -x.d s j := by
  simp only [d, neg_block']

lemma sub_d :
    (x - y).d s j = x.d s j - y.d s j := by
  simp only [d, sub_block']

lemma smul_d :
    (r • x).d s j = r • x.d s j := by
  simp only [d, smul_block']

end

lemma block'_sq_iff {i j j' k k' l : I}
    (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (e' : k = k') (h'' : k + 1 = l)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k)) (u : BinSum (R k') (R l)) :
    x.block' h e h' s t ≫ x.block' (by rw [← e, h']) e' h'' t u = 0 ↔
      x.a i ≫ x.a (i + 1) + x.b i ≫ x.p (i + 1 + 1) = 0 ∧
      x.p j ≫ x.a j + x.c j ≫ x.p (j + 1) = 0 ∧
      x.a i ≫ x.b (i + 1) + x.b i ≫ x.c (i + 1 + 1) = 0 ∧
      x.p j ≫ x.b j + x.c j ≫ x.c (j + 1) = 0 := by
  subst k' j' l k j
  rw [block'_rfl, block'_rfl, block, block, BinSum.mat_mat,
    ← s.mat_zero u, BinSum.mat_inj]

end Blocks

namespace IsDiff

variable {x : Blocks R}

@[reassoc]
lemma block'_sq (hx : IsDiff x) {i j j' k k' l : I}
    (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (e' : k = k') (h'' : k + 1 = l)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k)) (u : BinSum (R k') (R l)) :
    x.block' h e h' s t ≫ x.block' (by rw [← e, h']) e' h'' t u = 0 :=
  (x.block'_sq_iff ..).mpr ⟨hx.aa _, hx.pa _, hx.ab _, hx.pb _⟩

@[reassoc]
lemma block_sq (hx : IsDiff x) (i : I) (s : BinSum (R i) (R (i + 1)))
    (t : BinSum (R (i + 1)) (R (i + 1 + 1)))
    (u : BinSum (R (i + 1 + 1)) (R (i + 1 + 1 + 1))) :
    x.block i s t ≫ x.block (i + 1) t u = 0 := by
  simpa using hx.block'_sq rfl rfl rfl rfl rfl s t u

@[reassoc]
lemma d_sq (hx : IsDiff x) (s : Sums R) (j : I) :
    x.d s j ≫ x.d s (j + 1) = 0 :=
  hx.block'_sq ..

end IsDiff

lemma isDiff_iff (x : Blocks R) (s : Sums R) :
    IsDiff x ↔ ∀ j, x.d s j ≫ x.d s (j + 1) = 0 := by
  refine ⟨fun h ↦ h.d_sq s, fun h ↦ ?_⟩
  simp only [Blocks.d, Blocks.block'_sq_iff] at h
  constructor <;> intro i
  · rw [← add_sub_cancel_right i 1]; exact (h (i + 1)).1
  · rw [← add_sub_cancel_right i 1]; exact (h (i + 1)).2.2.1
  · exact (h i).2.1
  · exact (h i).2.2.2

namespace Blocks

lemma block'_inter_iff (x : Blocks R) (y : Blocks S) (f : ∀ i, R i ⟶ S i)
    {i j j' k : I} (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k))
    (s' : BinSum (S i) (S j)) (t' : BinSum (S j') (S k)) :
    s.map s' (f i) (f j) ≫ y.block' h e h' s' t' =
      x.block' h e h' s t ≫ t.map t' (f j') (f k) ↔
      f i ≫ y.a i = x.a i ≫ f (i + 1) ∧
      f j ≫ y.p j = x.p j ≫ f j ∧
      f i ≫ y.b i = x.b i ≫ f (i + 1 + 1) ∧
      f j ≫ y.c j = x.c j ≫ f (j + 1) := by
  subst j' k j
  rw [block'_rfl, block'_rfl, block, block, BinSum.map_mat, BinSum.mat_map, BinSum.mat_inj]

end Blocks

namespace Inter

variable {x : Blocks R} {y : Blocks S} {z : Blocks T} {f : ∀ i, R i ⟶ S i}

@[reassoc]
lemma block' (hf : Inter x y f)
    {i j j' k : I} (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k))
    (s' : BinSum (S i) (S j)) (t' : BinSum (S j') (S k)) :
    s.map s' (f i) (f j) ≫ y.block' h e h' s' t' =
      x.block' h e h' s t ≫ t.map t' (f j') (f k) :=
  (x.block'_inter_iff ..).mpr ⟨hf.a _, hf.p _, hf.b _, hf.c _⟩

@[reassoc]
lemma block (hf : Inter x y f)
    (i : I) (s : BinSum (R i) (R (i + 1)))
    (t : BinSum (R (i + 1)) (R (i + 1 + 1)))
    (s' : BinSum (S i) (S (i + 1))) (t' : BinSum (S (i + 1)) (S (i + 1 + 1))) :
    s.map s' (f i) (f (i + 1)) ≫ y.block i s' t' =
      x.block i s t ≫ t.map t' (f (i + 1)) (f (i + 1 + 1)) := by
  simpa using hf.block' rfl rfl rfl s t s' t'

@[reassoc]
lemma d (hf : Inter x y f) (s : Sums R) (t : Sums S) (j : I) :
    (s j).map (t j) (f (j - 1)) (f j) ≫ y.d t j =
      x.d s j ≫ (s (j + 1)).map (t (j + 1)) (f (j + 1 - 1)) (f (j + 1)) :=
  hf.block' ..

omit [Preadditive C] in
lemma id (x : Blocks R) : Inter x x (fun _ ↦ 𝟙 _) := by
  constructor <;> simp

omit [Preadditive C] in
lemma comp {g : ∀ i, S i ⟶ T i} (hf : Inter x y f) (hg : Inter y z g) :
    Inter x z (fun i ↦ f i ≫ g i) := by
  constructor
  · simp [hg.a, hf.a_assoc]
  · simp [hg.b, hf.b_assoc]
  · simp [hg.c, hf.c_assoc]
  · simp [hg.p, hf.p_assoc]

lemma zero (x : Blocks R) (y : Blocks S) : Inter x y 0 := by
  constructor <;> simp

variable {f' : ∀ i, R i ⟶ S i} (hf : Inter x y f)
include hf

omit [Preadditive C] in
lemma inv [∀ i, IsIso (f i)] : Inter y x (fun i ↦ inv (f i)) := by
  constructor <;> intro i <;> rw [← cancel_epi (f i), IsIso.hom_inv_id_assoc]
  · simp [hf.a_assoc]
  · simp [hf.b_assoc]
  · simp [hf.c_assoc]
  · simp [hf.p_assoc]

lemma add (hf' : Inter x y f') : Inter x y (f + f') := by
  constructor
  · simp [hf.a, hf'.a]
  · simp [hf.b, hf'.b]
  · simp [hf.c, hf'.c]
  · simp [hf.p, hf'.p]

lemma neg : Inter x y (-f) := by
  constructor
  · simp [hf.a]
  · simp [hf.b]
  · simp [hf.c]
  · simp [hf.p]

lemma sub (hf' : Inter x y f') : Inter x y (f - f') := by
  rw [sub_eq_add_neg]
  exact hf.add hf'.neg

lemma smul {K : Type*} [Semiring K] [Linear K C] (r : K) : Inter x y (r • f) := by
  constructor
  · simp [hf.a]
  · simp [hf.b]
  · simp [hf.c]
  · simp [hf.p]

end Inter

lemma inter_iff (x : Blocks R) (y : Blocks S) (f : ∀ i, R i ⟶ S i)
    (s : Sums R) (t : Sums S) :
    Inter x y f ↔ ∀ j, (s j).map (t j) (f (j - 1)) (f j) ≫ y.d t j =
      x.d s j ≫ (s (j + 1)).map (t (j + 1)) (f (j + 1 - 1)) (f (j + 1)) := by
  refine ⟨fun h ↦ h.d s t, fun h ↦ ?_⟩
  simp only [Blocks.d, Blocks.block'_inter_iff] at h
  constructor <;> intro i
  · rw [← add_sub_cancel_right i 1]; exact (h (i + 1)).1
  · rw [← add_sub_cancel_right i 1]; exact (h (i + 1)).2.2.1
  · exact (h i).2.2.2
  · exact (h i).2.1

/-! ### Mapping blocks by an additive functor -/

variable (F : C ⥤ D)

namespace Blocks

@[simps]
def map (x : Blocks R) : Blocks (fun i ↦ F.obj (R i)) where
  a i := F.map (x.a i)
  b i := F.map (x.b i)
  c i := F.map (x.c i)
  p i := F.map (x.p i)

variable [F.Additive]

@[simp] lemma map_zero : (0 : Blocks R).map F = 0 := by ext <;> simp

variable (x y : Blocks R)

@[simp] lemma map_add : (x + y).map F = x.map F + y.map F := by ext <;> simp

@[simp] lemma map_neg : (-x).map F = -x.map F := by ext <;> simp

@[simp] lemma map_sub : (x - y).map F = x.map F - y.map F := by ext <;> simp

omit [F.Additive] in
@[simp]
lemma map_smul {K : Type*} [Semiring K] [Linear K C] [Linear K D]
    [Functor.Linear K F] (r : K) : (r • x).map F = r • x.map F := by ext <;> simp

lemma map_block (i : I) (s : BinSum (R i) (R (i + 1)))
    (t : BinSum (R (i + 1)) (R (i + 1 + 1))) :
    F.map (x.block i s t) = (x.map F).block i (s.image F) (t.image F) := by
  simp [block, BinSum.image_mat]

lemma map_block' {i j j' k : I} (h : i + 1 = j) (e : j = j') (h' : j + 1 = k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k)) :
    F.map (x.block' h e h' s t) = (x.map F).block' h e h' (s.image F) (t.image F) := by
  subst j' k j
  simp only [block'_rfl, map_block]

lemma map_d (s : Sums R) (j : I) :
    F.map (x.d s j) = (x.map F).d (fun i ↦ (s i).image F) j :=
  map_block' ..

end Blocks

variable {x : Blocks R} {y : Blocks S} {f : ∀ i, R i ⟶ S i}

lemma IsDiff.map [F.Additive] (hx : IsDiff x) : IsDiff (x.map F) := by
  constructor <;> intro i
  · simpa using congrArg F.map (hx.aa i)
  · simpa using congrArg F.map (hx.ab i)
  · simpa using congrArg F.map (hx.pa i)
  · simpa using congrArg F.map (hx.pb i)

lemma isDiff_map_iff [F.Additive] [F.Faithful] :
    IsDiff (x.map F) ↔ IsDiff x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx.map F⟩
  constructor <;> intro i <;> apply F.map_injective
  · simpa using h.aa i
  · simpa using h.ab i
  · simpa using h.pa i
  · simpa using h.pb i

omit [Preadditive C] [Preadditive D]

lemma Inter.map (hf : Inter x y f) : Inter (x.map F) (y.map F) (fun i ↦ F.map (f i)) := by
  constructor <;> intro i
  · simpa using congrArg F.map (hf.a i)
  · simpa using congrArg F.map (hf.b i)
  · simpa using congrArg F.map (hf.c i)
  · simpa using congrArg F.map (hf.p i)

lemma inter_map_iff [F.Faithful] :
    Inter (x.map F) (y.map F) (fun i ↦ F.map (f i)) ↔ Inter x y f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.map F⟩
  constructor <;> intro i <;> apply F.map_injective
  · simpa using h.a i
  · simpa using h.b i
  · simpa using h.c i
  · simpa using h.p i

end BSD.P3.Paired

end
end OAI.NumberTheory.BirchSwinnertonDyer
