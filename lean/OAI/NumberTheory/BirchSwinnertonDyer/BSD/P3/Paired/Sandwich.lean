module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair

/-!
# Compressing and expanding paired complexes

The basic differential just pairs lane copies by identity. Perturbations,
such as those given by paths in a relay, may need transporting:

* *compression*, project onto smaller lanes when the differential respects
  a lane-wise projector;
* *expansion*, conversely extending to larger lanes by adding basic pairs.

These give retracts of paired complexes; under an additional condition in
the compression case (the pivot perturbation is supported on the smaller
part), they give homotopy equivalences of assembled complexes (see
`Homotopy.lean`).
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

namespace IsDiff

/-- Test square zero after any jointly monic family of intertwiners to paired
complexes. -/
lemma of_jointly_mono (x : Blocks R)
    (detect : ∀ {i : I} {A : C} (u : A ⟶ R i),
      (∀ {S : I → C} (y : Blocks S) (f : ∀ j, R j ⟶ S j),
        IsDiff y → Inter x y f → u ≫ f i = 0) → u = 0) :
    IsDiff x := by
  constructor <;> intro i <;> apply detect <;> intro S y f hy hf <;> rw [Preadditive.add_comp]
  · simpa [hf.a_assoc, hf.a, hf.b_assoc, hf.p] using f i ≫= hy.aa i
  · simpa [hf.a_assoc, hf.b, hf.b_assoc, hf.c] using f i ≫= hy.ab i
  · simpa [hf.p_assoc, hf.a, hf.c_assoc, hf.p] using f i ≫= hy.pa i
  · simpa [hf.p_assoc, hf.b, hf.c_assoc, hf.c] using f i ≫= hy.pb i

lemma of_jointly_epi (x : Blocks R)
    (detect : ∀ {i : I} {A : C} (u : R i ⟶ A),
      (∀ {S : I → C} (y : Blocks S) (f : ∀ j, S j ⟶ R j),
        IsDiff y → Inter y x f → f i ≫ u = 0) → u = 0) :
    IsDiff x := by
  constructor <;> intro i <;> apply detect <;> intro S y f hy hf
  · simpa [hf.a_assoc, hf.a, hf.b_assoc, hf.p] using hy.aa i =≫ f (i + 1 + 1)
  · simpa [hf.a_assoc, hf.b, hf.b_assoc, hf.c] using hy.ab i =≫ f (i + 1 + 1 + 1)
  · simpa [hf.p_assoc, hf.a, hf.c_assoc, hf.p] using hy.pa i =≫ f (i + 1)
  · simpa [hf.p_assoc, hf.b, hf.c_assoc, hf.c] using hy.pb i =≫ f (i + 1 + 1)

variable {x : Blocks R} {y : Blocks S}

lemma of_mono (hy : IsDiff y) {f : ∀ i, R i ⟶ S i} [∀ i, Mono (f i)]
    (hf : Inter x y f) : IsDiff x := by
  apply of_jointly_mono
  intro i A u h
  rw [← cancel_mono (f i), h y f hy hf, zero_comp]

lemma of_epi (hy : IsDiff y) {f : ∀ i, S i ⟶ R i} [∀ i, Epi (f i)]
    (hf : Inter y x f) : IsDiff x := by
  apply of_jointly_epi
  intro i A u h
  rw [← cancel_epi (f i), h y f hy hf, comp_zero]

end IsDiff

namespace Blocks

@[simps]
def basic (R : I → C) : Blocks R where
  a _ := 0
  b _ := 0
  c _ := 0
  p _ := 𝟙 _

lemma basic_isDiff (R : I → C) : IsDiff (basic R) := by constructor <;> simp

lemma basic_inter (f : ∀ i, R i ⟶ S i) : Inter (basic R) (basic S) f := by
  constructor <;> simp

@[simp] lemma map_basic (F : C ⥤ D) [F.Additive] (R : I → C) :
    (basic R).map F = basic _ := by ext <;> simp

/-- Pre- and post-compose all blocks with lane maps. -/
@[simps]
def sandwich (x : Blocks R) (s : ∀ i, S i ⟶ R i) (p : ∀ i, R i ⟶ S i) : Blocks S where
  a i := s i ≫ x.a i ≫ p _
  b i := s i ≫ x.b i ≫ p _
  c i := s i ≫ x.c i ≫ p _
  p i := s i ≫ x.p i ≫ p _

variable (x y : Blocks R) (s : ∀ i, S i ⟶ R i) (p : ∀ i, R i ⟶ S i)

omit [Preadditive C] in
@[simp] lemma sandwich_id :
    x.sandwich (fun _ ↦ 𝟙 _) (fun _ ↦ 𝟙 _) = x := by ext <;> simp

omit [Preadditive C] in
lemma sandwich_sandwich (s' : ∀ i, T i ⟶ S i) (p' : ∀ i, S i ⟶ T i) :
    (x.sandwich s p).sandwich s' p' =
      x.sandwich (fun i ↦ s' i ≫ s i) (fun i ↦ p i ≫ p' i) := by ext <;> simp

@[simp] lemma zero_sandwich : (0 : Blocks R).sandwich s p = 0 := by ext <;> simp

lemma add_sandwich :
    (x + y).sandwich s p = x.sandwich s p + y.sandwich s p := by ext <;> simp

lemma sub_sandwich :
    (x - y).sandwich s p = x.sandwich s p - y.sandwich s p := by ext <;> simp

lemma basic_sandwich (h : ∀ i, s i ≫ p i = 𝟙 _) :
    (basic R).sandwich s p = basic S := by ext <;> simp [h]

omit [Preadditive C] [Preadditive D] in
lemma sandwich_map (F : C ⥤ D) :
    (x.sandwich s p).map F = (x.map F).sandwich (fun i ↦ F.map (s i)) (fun i ↦ F.map (p i)) := by
  ext <;> simp

end Blocks

namespace Inter

variable {x x' : Blocks R} {y y' : Blocks S} {f : ∀ i, R i ⟶ S i}

lemma add_blocks (h : Inter x y f) (h' : Inter x' y' f) :
    Inter (x + x') (y + y') f := by
  constructor
  · simp [h.a, h'.a]
  · simp [h.b, h'.b]
  · simp [h.c, h'.c]
  · simp [h.p, h'.p]

lemma sub_blocks (h : Inter x y f) (h' : Inter x' y' f) :
    Inter (x - x') (y - y') f := by
  constructor
  · simp [h.a, h'.a]
  · simp [h.b, h'.b]
  · simp [h.c, h'.c]
  · simp [h.p, h'.p]

omit [Preadditive C] in
lemma sandwich {R' S' : I → C} (h : Inter x y f)
    {s : ∀ i, R' i ⟶ R i} {p : ∀ i, R i ⟶ R' i}
    {s' : ∀ i, S' i ⟶ S i} {p' : ∀ i, S i ⟶ S' i}
    {g : ∀ i, R' i ⟶ S' i}
    (hs : ∀ i, g i ≫ s' i = s i ≫ f i)
    (hp : ∀ i, f i ≫ p' i = p i ≫ g i) :
    Inter (x.sandwich s p) (y.sandwich s' p') g := by
  constructor <;> intro i <;> simp only [Blocks.sandwich] <;>
    rw [← Category.assoc, hs, Category.assoc]
  · simp [h.a_assoc, hp]
  · simp [h.b_assoc, hp]
  · simp [h.c_assoc, hp]
  · simp [h.p_assoc, hp]

end Inter

/-! ### Compression -/

namespace Blocks

variable (ρ : ∀ i, Retract (S i) (R i)) {x : Blocks R}
  (h : Inter x x (fun i ↦ (ρ i).r ≫ (ρ i).i))

def compress (x : Blocks R) : Blocks S :=
  x.sandwich (fun i ↦ (ρ i).i) (fun i ↦ (ρ i).r)

lemma compress_sub_basic (x : Blocks R) :
    x.compress ρ - basic S = (x - basic R).compress ρ := by
  simp [compress, sub_sandwich, basic_sandwich _ _ (fun i ↦ (ρ i).retract)]

include h

omit [Preadditive C] in
lemma compress_i : Inter (x.compress ρ) x (fun i ↦ (ρ i).i) := by
  nth_rw 2 [← sandwich_id x]
  exact h.sandwich (by simp) (by simp)

omit [Preadditive C] in
lemma compress_r : Inter x (x.compress ρ) (fun i ↦ (ρ i).r) := by
  nth_rw 1 [← sandwich_id x]
  exact h.sandwich (by simp) (by simp)

lemma compress_isDiff (hx : IsDiff x) : IsDiff (x.compress ρ) :=
  hx.of_mono (compress_i ρ h)

end Blocks

namespace Pair

variable (X : Pair C I) (ρ : ∀ i, Retract (S i) (X.R i))
  (h : Inter X.blocks X.blocks (fun i ↦ (ρ i).r ≫ (ρ i).i))

/-- Restrict a paired complex to retracts provided the projectors intertwine. -/
@[instance_reducible, simps R blocks]
def compress (h : Inter X.blocks X.blocks (fun i ↦ (ρ i).r ≫ (ρ i).i)) : Pair C I where
  R := S
  blocks := X.blocks.compress ρ
  isDiff := Blocks.compress_isDiff ρ h X.isDiff

@[simps]
def compressRetract : Retract (X.compress ρ h) X where
  i := ⟨_, Blocks.compress_i ρ h⟩
  r := ⟨_, Blocks.compress_r ρ h⟩
  retract := hom_ext fun i ↦ (ρ i).retract

end Pair

/-! ### Expansion -/

namespace Blocks

variable (ρ : ∀ i, Retract (R i) (S i)) (x : Blocks R)

def expand : Blocks S :=
  basic S + (x - basic R).sandwich (fun i ↦ (ρ i).r) (fun i ↦ (ρ i).i)

lemma expand_i : Inter x (x.expand ρ) (fun i ↦ (ρ i).i) := by
  have hx : x = basic R + (x - basic R).sandwich (fun _ ↦ 𝟙 _) (fun _ ↦ 𝟙 _) := by
    simp
  nth_rw 1 [hx]
  exact (basic_inter _).add_blocks ((Inter.id _).sandwich (by simp) (by simp))

lemma expand_r : Inter (x.expand ρ) x (fun i ↦ (ρ i).r) := by
  have hx : x = basic R + (x - basic R).sandwich (fun _ ↦ 𝟙 _) (fun _ ↦ 𝟙 _) := by
    simp
  nth_rw 2 [hx]
  exact (basic_inter _).add_blocks ((Inter.id _).sandwich (by simp) (by simp))

lemma expand_complement :
    Inter (x.expand ρ) (basic S) (fun i ↦ 𝟙 _ - (ρ i).r ≫ (ρ i).i) := by
  constructor <;> simp [expand]
  intro; abel

lemma expand_isDiff (hx : IsDiff x) : IsDiff (x.expand ρ) := by
  apply IsDiff.of_jointly_mono
  intro i A u h
  have hu : u ≫ (ρ i).r = 0 := h _ _ hx (x.expand_r ρ)
  have hv : u ≫ (𝟙 _ - (ρ i).r ≫ (ρ i).i) = 0 :=
    h _ _ (basic_isDiff S) (x.expand_complement ρ)
  simpa [← Category.assoc, hu] using hv

@[simp]
lemma compress_expand : (x.expand ρ).compress ρ = x := by
  simp [expand, compress, add_sandwich,
    basic_sandwich _ _ (fun i ↦ (ρ i).retract), sandwich_sandwich]

end Blocks

namespace Pair

variable (X : Pair C I) (ρ : ∀ i, Retract (X.R i) (S i))

/-- Enlarge a paired complex by adding basic pairs. -/
@[instance_reducible, simps R blocks]
def expand (ρ : ∀ i, Retract (X.R i) (S i)) : Pair C I where
  R := S
  blocks := X.blocks.expand ρ
  isDiff := X.blocks.expand_isDiff ρ X.isDiff

@[simps]
def expandRetract : Retract X (X.expand ρ) where
  i := ⟨_, X.blocks.expand_i ρ⟩
  r := ⟨_, X.blocks.expand_r ρ⟩
  retract := hom_ext fun i ↦ (ρ i).retract

end Pair

end BSD.P3.Paired

end
end OAI.NumberTheory.BirchSwinnertonDyer
