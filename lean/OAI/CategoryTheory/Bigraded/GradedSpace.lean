module

public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Prod

/-!
The eigenspaces of a grading operator encode the bidegrees of a complex vector space, with weight `2 ^ h * 3 ^ q` in degree `(h, q)`.
-/

/-!
## Bidegrees

The h (cohomological) degree is first. The delta degree, used for the lower bounds, is the
sum (not twice the sum).
-/

namespace OAI.CategoryTheory.Bigraded

@[expose] public section
noncomputable section

abbrev Bidegree := ℤ × ℤ

def cohomologicalShift : Bidegree := (1,0)

/-- A character used to encode the grading by a single operator. -/
def weight (i : Bidegree) : ℂ := 2 ^ i.1 * 3 ^ i.2

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]

@[simp] theorem weight_add (i j : Bidegree) : weight (i+j) = weight i * weight j := by
  change 2 ^ (i.1+j.1) * 3 ^ (i.2+j.2) = (2 ^ i.1 * 3 ^ i.2 : ℂ) * (2 ^ j.1 * 3 ^ j.2)
  rw [zpow_add₀ (a:=2) (by norm_num), zpow_add₀ (a:=3) (by norm_num)]
  ring

private theorem weight_injective_nat {a b c d : ℕ}
    (h : weight (↑a,↑b) = weight (↑c,↑d)) :
    (↑a,↑b) = ((↑c,↑d) : Bidegree) := by
  simp only [weight, zpow_natCast] at h
  have hh : 2^a * 3^b = 2^c * 3^d := by exact_mod_cast h
  have hh' := congrArg Nat.factorization hh
  simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
    (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
    Nat.Prime.factorization_pow (by decide : Nat.Prime 3)] at hh'
  have hac : a = c := by
    simpa using Finsupp.ext_iff.mp hh' 2
  have hbd : b = d := by
    simpa using Finsupp.ext_iff.mp hh' 3
  rw [hac, hbd]

theorem weight_injective : Function.Injective weight := by
  intro i j h
  let k : Bidegree := (-min i.1 j.1, -min i.2 j.2)
  suffices i + k = j + k from add_right_cancel this
  have h' : weight (i+k) = weight (j+k) := by rw [weight_add, h, ← weight_add]
  have hi : i+k = ((↑((i.1+k.1).toNat),↑((i.2+k.2).toNat)) : Bidegree) :=
    Prod.ext
      (Int.toNat_of_nonneg (show i.1+-min i.1 j.1 ≥ 0 by omega)).symm
      (Int.toNat_of_nonneg (show i.2+-min i.2 j.2 ≥ 0 by omega)).symm
  have hj : j+k = ((↑((j.1+k.1).toNat),↑((j.2+k.2).toNat)) : Bidegree) :=
    Prod.ext
      (Int.toNat_of_nonneg (show j.1+-min i.1 j.1 ≥ 0 by omega)).symm
      (Int.toNat_of_nonneg (show j.2+-min i.2 j.2 ≥ 0 by omega)).symm
  rw [hi, hj] at h' ⊢
  exact weight_injective_nat h'

end

end

end OAI.CategoryTheory.Bigraded

namespace OAI.CategoryTheory.Bigraded

@[expose] public section
noncomputable section

universe u v w u'

def SpannedByWeightVectors {V : Type u} [AddCommGroup V] [Module ℂ V]
    (D : V →ₗ[ℂ] V) : Prop :=
  ∀ s : Submodule ℂ V,
    (∀ (i : Bidegree) (x : V), D x = weight i • x → x ∈ s) →
    ∀ x : V, x ∈ s

structure GradedSpace where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [moduleStruct : Module ℂ carrier]
  grading : carrier →ₗ[ℂ] carrier
  spanned : SpannedByWeightVectors grading

instance : CoeSort GradedSpace.{u} (Type u) := ⟨GradedSpace.carrier⟩
instance (V : GradedSpace) : AddCommGroup V := V.addCommGroup
instance (V : GradedSpace) : Module ℂ V := V.moduleStruct

namespace GradedSpace
variable {U : GradedSpace.{u}} {V : GradedSpace.{v}} {W : GradedSpace.{w}} {U' : GradedSpace.{u'}}
variable {i j k : Bidegree}

/-- x is homogeneous in degree i. -/
def HasDegree (V : GradedSpace) (i : Bidegree) (x : V) : Prop :=
  V.grading x = weight i • x

variable {x y : V}

@[simp] theorem hasDegree_zero (V : GradedSpace) (i : Bidegree) : V.HasDegree i 0 := by simp [HasDegree]

theorem HasDegree.add (hx : V.HasDegree i x) (hy : V.HasDegree i y) : V.HasDegree i (x+y) := by
  rw [HasDegree, map_add, hx, hy, smul_add]

theorem HasDegree.sub (hx : V.HasDegree i x) (hy : V.HasDegree i y) : V.HasDegree i (x-y) := by
  rw [HasDegree, map_sub, hx, hy, smul_sub]

theorem HasDegree.smul (c : ℂ) (hx : V.HasDegree i x) : V.HasDegree i (c • x) := by
  rw [HasDegree, map_smul, hx, smul_comm]

def component (V : GradedSpace) (i : Bidegree) : Submodule ℂ V where
  carrier := { x | V.HasDegree i x }
  add_mem' := HasDegree.add
  zero_mem' := hasDegree_zero V i
  smul_mem' c _ := HasDegree.smul c

theorem hasDegree_sum {α : Type*} {s : Finset α} {f : α → V}
    (h : ∀ a ∈ s, V.HasDegree i (f a)) :
    V.HasDegree i (∑ a ∈ s, f a) :=
  (V.component i).sum_mem h

/-- An additive property containing all homogeneous elements holds everywhere. -/
@[elab_as_elim]
theorem homogeneous_induction (P : V → Prop)
    (h : ∀ i x, V.HasDegree i x → P x)
    (add : ∀ {x y}, P x → P y → P (x+y))
    (x : V) : P x := by

  let s : Submodule ℂ V := {
    carrier := { y | ∀ c : ℂ, P (c • y) }
    add_mem' := fun {y z} py pz c => smul_add c y z ▸ add (py c) (pz c)
    zero_mem' := fun c => by simpa only [smul_zero] using h 0 _ (V.hasDegree_zero 0)
    smul_mem' := fun c y py c' => (smul_smul c' c y).symm ▸ py (c' * c) }
  have hx : x ∈ s := V.spanned s (fun i y hy c => h _ _ (HasDegree.smul c hy)) x
  simpa using hx 1

theorem exists_homogeneous_sum (x : V) :
    ∃ (s : Finset Bidegree) (f : Bidegree → V),
      (∀ i, V.HasDegree i (f i)) ∧ (∀ i ∉ s, f i = 0) ∧
      (∀ t, s ⊆ t → x = ∑ i ∈ t, f i) := by

  refine homogeneous_induction _ ?_ ?_ x
  · intro i y hy
    let f : Bidegree → V := fun j ↦ if j = i then y else 0
    refine ⟨{i}, f, fun j ↦ ?_, by simp [f]; aesop, fun t ht ↦ ?_⟩
    · by_cases e : j = i
      · subst j
        simpa only [f, ite_eq_left] using hy
      · simp [f, e]
    · have hi : i ∈ t := ht (by simp)
      simp [f, hi]
  · intro y z hy hz
    obtain ⟨s₁, f₁, d₁, w₁, h₁⟩ := hy
    obtain ⟨s₂, f₂, d₂, w₂, h₂⟩ := hz
    refine ⟨s₁ ∪ s₂, fun i ↦ f₁ i + f₂ i, fun i ↦ (d₁ i).add (d₂ i), ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_union, not_or] at hi
      simp [w₁ i hi.1, w₂ i hi.2]
    · intro t ht
      rw [Finset.union_subset_iff] at ht
      rw [h₁ t ht.1, h₂ t ht.2, Finset.sum_add_distrib]

/-- Degreewise independence of a finite family, in a form useful for homogeneous maps of nonzero
degree (different injective indexing). -/
theorem eq_zero_of_sum_eq_zero {α : Type*} {idx : α → Bidegree} (hinj : Function.Injective idx)
    {s : Finset α} (f : α → V) (hf : ∀ a, V.HasDegree (idx a) (f a))
    (hz : ∑ a ∈ s, f a = 0) :
    ∀ a ∈ s, f a = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>

    let T : V →ₗ[ℂ] V := V.grading - weight (idx a) • LinearMap.id
    let g b := (weight (idx b) - weight (idx a)) • f b
    have tf b : T (f b) = g b := by
      change V.grading (f b) - (weight (idx a)) • (f b) =
        (weight (idx b) - weight (idx a)) • f b
      rw [hf b, sub_smul]
    have e := congrArg T hz
    rw [map_zero, map_sum] at e
    simp_rw [tf] at e
    rw [Finset.sum_insert ha, show g a = 0 by simp [g], zero_add] at e
    have hg := ih g (fun b ↦ (hf b).smul _) e

    have rest : ∀ b ∈ s, f b = 0 := by
      intro b hb
      exact (smul_eq_zero.mp (hg b hb)).resolve_left fun heq =>
        ha ((hinj (weight_injective (sub_eq_zero.mp heq))) ▸ hb)
    intro b hb
    rw [Finset.mem_insert] at hb
    rcases hb with rfl | hb
    · rwa [Finset.sum_insert ha, Finset.sum_eq_zero rest, add_zero] at hz
    · exact rest b hb

/-- Linear maps, all degrees. -/
abbrev LinearHom (V W : GradedSpace) := V →ₗ[ℂ] W

/-- A linear map homogeneous in degree d. -/
def IsHomogeneous (d : Bidegree) (T : V.LinearHom W) : Prop :=
  ∀ ⦃i x⦄, V.HasDegree i x → W.HasDegree (d+i) (T x)

theorem IsHomogeneous.hasDegree_apply {d : Bidegree} {T : V.LinearHom W} (h : IsHomogeneous d T)
    (hx : V.HasDegree i x) : W.HasDegree (d+i) (T x) := h hx

theorem IsHomogeneous.hasDegree_apply_of_zero {T : V.LinearHom W} (h : IsHomogeneous 0 T)
    (hx : V.HasDegree i x) : W.HasDegree i (T x) :=
  (zero_add i : 0+i = i) ▸ h hx

theorem IsHomogeneous.grading_apply {T : V.LinearHom W} (h : IsHomogeneous i T)
    (x : V) : W.grading (T x) = weight i • T (V.grading x) := by
  refine homogeneous_induction _ ?_ ?_ x
  · intro j y hy
    rw [h.hasDegree_apply hy, hy, map_smul, weight_add, mul_smul]
  · intro y z hy hz
    simp_rw [map_add, smul_add, hy, hz]

/-- Pull a homogeneous vector back along an arbitrary homogeneous map once we have proved,
working on totals, that it is in the image. -/
theorem IsHomogeneous.exists_homogeneous_preimage {T : V.LinearHom W} (h : IsHomogeneous i T) {z : W}
    (hz : W.HasDegree (i+j) z) (hex : ∃ x, T x = z) :
    ∃ x, V.HasDegree j x ∧ T x = z := by
  obtain ⟨x, rfl⟩ := hex
  obtain ⟨s, f, hf, _, eq⟩ := exists_homogeneous_sum x
  let g k := T (f k) - (if k = j then T x else 0)
  have hg : ∀ k, W.HasDegree (i+k) (g k) := by
    intro k
    by_cases e : k = j
    · subst k
      simpa [g] using (h.hasDegree_apply (hf j)).sub hz
    · simpa [g, e] using (h.hasDegree_apply (hf k))
  let s' := insert j s
  have eq' := congrArg T (eq s' (Finset.subset_insert j s))
  rw [map_sum] at eq'
  have hj : j ∈ s' := Finset.mem_insert_self j _
  have hh : ∑ k ∈ s', g k = 0 := by
    simp only [g, Finset.sum_sub_distrib, ← eq', Finset.sum_ite_eq',
      ite_eq_left hj, sub_self]

  have e := eq_zero_of_sum_eq_zero (idx := (i + ·)) (fun _ _ he => add_left_cancel he)
    _ hg hh _ hj
  rw [show g j = T (f j) - T x by simp [g], sub_eq_zero] at e
  exact ⟨_, hf j, e⟩

theorem IsHomogeneous.exists_preimage_of_degree_zero {T : V.LinearHom W} (h : IsHomogeneous 0 T) {z : W}
    (hz : W.HasDegree j z) (hex : ∃ x, T x = z) :
    ∃ x, V.HasDegree j x ∧ T x = z :=
  h.exists_homogeneous_preimage (by rw [zero_add]; exact hz) hex

theorem IsHomogeneous.ker_induction {T : V.LinearHom W} (h : IsHomogeneous i T) (P : V → Prop)
    (gen : ∀ j x, V.HasDegree j x → T x = 0 → P x)
    (add : ∀ {x y}, T x = 0 → T y = 0 → P x → P y → P (x+y))
    (x : V) (hx : T x = 0) : P x := by
  obtain ⟨s, f, hf, _, eq⟩ := exists_homogeneous_sum x
  have e := eq s le_rfl
  rw [e, map_sum] at hx
  have he := eq_zero_of_sum_eq_zero (idx := (i + ·)) (fun _ _ h' => add_left_cancel h')
    (fun k => T (f k)) (fun k => h (hf k)) hx
  rw [e]

  clear hx eq e x
  -- Clear support condition (otherwise induction hypothesis too weak).
  clear * - V W i T P gen add s f hf he
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact gen 0 0 (hasDegree_zero V 0) (map_zero T)
  | @insert a s ha ih =>
    have h₁ := he a (Finset.mem_insert_self a s)
    have h₂ : ∀ b ∈ s, T (f b) = 0 := fun b hb => he b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha]
    exact add h₁ (by rw [map_sum]; exact Finset.sum_eq_zero h₂)
      (gen a _ (hf a) h₁) (ih h₂)

end GradedSpace

end

end

end OAI.CategoryTheory.Bigraded

/-! ## Bilinear operations -/

namespace OAI.CategoryTheory.Bigraded

@[expose] public section
noncomputable section

section Plain
variable {X : Type*} [AddCommGroup X] [Module ℂ X]
  {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
  {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
  {X' : Type*} [AddCommGroup X'] [Module ℂ X']

structure IsBilinear (f : X → Y → Z) : Prop where
  add₁ (x x' : X) (y : Y) : f (x+x') y = f x y + f x' y
  smul₁ (c : ℂ) (x : X) (y : Y) : f (c • x) y = c • f x y
  add₂ (x : X) (y y' : Y) : f x (y+y') = f x y + f x y'
  smul₂ (x : X) (c : ℂ) (y : Y) : f x (c • y) = c • f x y

namespace IsBilinear
variable {f : X → Y → Z} (b : IsBilinear f)

def fixLeft (x : X) : Y →ₗ[ℂ] Z where
  toFun := f x
  map_add' := b.add₂ x
  map_smul' := b.smul₂ x

def fixRight (y : Y) : X →ₗ[ℂ] Z where
  toFun x := f x y
  map_add' x x' := b.add₁ x x' y
  map_smul' c x := b.smul₁ c x y

include b

theorem flip : IsBilinear (fun y x => f x y) where
  add₁ _ _ _ := b.add₂ ..
  add₂ _ _ _ := b.add₁ ..
  smul₁ _ _ _ := b.smul₂ ..
  smul₂ _ _ _ := b.smul₁ ..

theorem zero₁ (y : Y) : f 0 y = 0 := map_zero (b.fixRight y)
theorem zero₂ (x : X) : f x 0 = 0 := map_zero (b.fixLeft x)
theorem neg₁ (x : X) (y : Y) : f (-x) y = -f x y := map_neg (b.fixRight y) x

theorem sub₁ (x x' : X) (y : Y) : f (x-x') y = f x y - f x' y := map_sub (b.fixRight y) x x'
theorem sub₂ (x : X) (y y' : Y) : f x (y-y') = f x y - f x y' := map_sub (b.fixLeft x) y y'

theorem sum₁ {ι : Type*} (s : Finset ι) (x : ι → X) (y : Y) :
    f (∑ i ∈ s, x i) y = ∑ i ∈ s, f (x i) y :=
  map_sum (b.fixRight y) _ _

theorem precomp_left (T : X' →ₗ[ℂ] X) : IsBilinear (fun x y => f (T x) y) where
  add₁ x x' y := by rw [map_add, b.add₁]
  smul₁ c x y := by rw [map_smul, b.smul₁]
  add₂ x y y' := b.add₂ (T x) y y'
  smul₂ x c y := b.smul₂ (T x) c y

def curry : X →ₗ[ℂ] Y →ₗ[ℂ] Z :=
  LinearMap.mk₂ ℂ f b.add₁ b.smul₁ b.add₂ (fun c x => b.smul₂ x c)

end IsBilinear
end Plain

namespace GradedSpace
variable {U V W U' : GradedSpace}

/-- A homogeneous binary operation of degree zero. -/
structure IsGradedBilinear (f : U → V → W) : Prop extends IsBilinear f where
  hasDegree : ∀ ⦃i j x y⦄, U.HasDegree i x → V.HasDegree j y → W.HasDegree (i+j) (f x y)

namespace IsGradedBilinear
variable {i : Bidegree} {f : U → V → W} (b : IsGradedBilinear f)

theorem isHomogeneous_fixLeft {x} (h : U.HasDegree i x) : IsHomogeneous i (b.toIsBilinear.fixLeft x) :=
  fun _ _ hh => b.hasDegree h hh

theorem isHomogeneous_fixRight {y} (h : V.HasDegree i y) : IsHomogeneous i (b.toIsBilinear.fixRight y) :=
  fun j _ hh => (add_comm j i) ▸ b.hasDegree hh h

include b

theorem flip : IsGradedBilinear (fun y x => f x y) where
  toIsBilinear := b.toIsBilinear.flip
  hasDegree {_ _ _ _} h₁ h₂ := by rw [add_comm]; exact b.hasDegree h₂ h₁

theorem precomp_left {T : U'.LinearHom U} (hT : IsHomogeneous 0 T) :
    IsGradedBilinear (fun x y => f (T x) y) where
  toIsBilinear := b.toIsBilinear.precomp_left T
  hasDegree {_ _ _ _} h₁ h₂ := b.hasDegree (hT.hasDegree_apply_of_zero h₁) h₂

theorem precomp_right {T : U'.LinearHom V} (hT : IsHomogeneous 0 T) :
    IsGradedBilinear (fun x y => f x (T y)) :=
  (b.flip.precomp_left hT).flip

end IsGradedBilinear

end GradedSpace

end

end

end OAI.CategoryTheory.Bigraded

/-! ## Exactness, on total spaces -/

namespace OAI.CategoryTheory.Bigraded.GradedSpace

@[expose] public section
noncomputable section

variable {U V W U' V' W' J : GradedSpace}
  {f : U.LinearHom V} {g : V.LinearHom W} {w : W.LinearHom U}
  {f' : U'.LinearHom V'} {g' : V'.LinearHom W'} {w' : W'.LinearHom U'}
  {a : U.LinearHom U'} {b : V.LinearHom V'} {c : W.LinearHom W'}

/-- Exact on total spaces. -/
def Exact (f : U.LinearHom V) (g : V.LinearHom W) : Prop :=
  ∀ x, g x = 0 ↔ ∃ y, f y = x

theorem Exact.comp_eq_zero (h : Exact f g) (x : U) : g (f x) = 0 :=
  (h (f x)).mpr ⟨x, rfl⟩

theorem Exact.lift (h : Exact f g) {x : V} (hx : g x = 0) :
    ∃ y, f y = x := (h x).mp hx

theorem Exact.mk (gf : ∀ x, g (f x) = 0)
    (lift : ∀ x, g x = 0 → ∃ y, f y = x) : Exact f g :=
  fun x => ⟨lift x, by rintro ⟨y, rfl⟩; exact gf y⟩

/-- Long exact cycle, without specifying degrees. -/
structure ExactCycle (f : U.LinearHom V) (g : V.LinearHom W) (w : W.LinearHom U) : Prop where
  exact₁₂ : Exact f g
  exact₂₃ : Exact g w
  exact₃₁ : Exact w f

theorem ExactCycle.rotate (h : ExactCycle f g w) : ExactCycle g w f := ⟨h.exact₂₃, h.exact₃₁, h.exact₁₂⟩

structure CycleDiagram (f : U.LinearHom V) (g : V.LinearHom W) (w : W.LinearHom U)
    (f' : U'.LinearHom V') (g' : V'.LinearHom W') (w' : W'.LinearHom U')
    (a : U.LinearHom U') (b : V.LinearHom V') (c : W.LinearHom W') : Prop where
  comm₁ (x : U) : b (f x) = f' (a x)
  comm₂ (x : V) : c (g x) = g' (b x)
  comm₃ (x : W) : a (w x) = w' (c x)

theorem CycleDiagram.injective (d : CycleDiagram f g w f' g' w' a b c)
    (h : ExactCycle f g w) (h' : ExactCycle f' g' w')
    (ha : Function.Bijective a)
    (hb : Function.Injective b) :
    Function.Injective c := by
  have main (x : W) (hx : c x = 0) : x = 0 := by
    have wx : w x = 0 := ha.1 (by rw [d.comm₃, hx, map_zero, map_zero])
    obtain ⟨y, rfl⟩ := h.exact₂₃.lift wx
    rw [d.comm₂] at hx
    obtain ⟨z', hz'⟩ := h'.exact₁₂.lift hx
    obtain ⟨z, rfl⟩ := ha.2 z'
    have hzy : f z = y := hb ((d.comm₁ z).trans hz')
    rw [← hzy, h.exact₁₂.comp_eq_zero]
  intro x y e
  exact sub_eq_zero.mp (main (x-y) (by rw [map_sub, e, sub_self]))

theorem CycleDiagram.surjective (d : CycleDiagram f g w f' g' w' a b c)
    (h : ExactCycle f g w) (h' : ExactCycle f' g' w')
    (ha : Function.Surjective a)
    (hb : Function.Bijective b) :
    Function.Surjective c := by
  intro x
  obtain ⟨y, hy⟩ := ha (w' x)
  have fy : f y = 0 := hb.1 (by rw [d.comm₁, hy, h'.exact₃₁.comp_eq_zero, map_zero])
  obtain ⟨z, rfl⟩ := h.exact₃₁.lift fy
  rw [d.comm₃] at hy
  obtain ⟨r', hr⟩ := h'.exact₂₃.lift (x := c z - x) (by rw [map_sub, hy, sub_self])
  obtain ⟨r, rfl⟩ := hb.2 r'
  exact ⟨z - g r, by rw [map_sub, d.comm₂, hr, sub_sub_cancel]⟩

theorem CycleDiagram.bijective (d : CycleDiagram f g w f' g' w' a b c)
    (h : ExactCycle f g w) (h' : ExactCycle f' g' w')
    (ha : Function.Bijective a) (hb : Function.Bijective b) :
    Function.Bijective c :=
  ⟨d.injective h h' ha hb.1, d.surjective h h' ha.2 hb⟩

/-- Transport exactness on totals. -/
theorem Exact.transfer (h : Exact f g)
    (a : U.LinearHom U') (b : V.LinearHom V') (c : W.LinearHom W')
    (d : ∀ x, b (f x) = f' (a x)) (e : ∀ y, c (g y) = g' (b y))
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hc : Function.Injective c) : Exact f' g' := by
  refine .mk (fun x => ?_) (fun y hy => ?_)
  · obtain ⟨x, rfl⟩ := ha x
    rw [← d, ← e, h.comp_eq_zero, map_zero]
  · obtain ⟨y, rfl⟩ := hb y
    obtain ⟨x, rfl⟩ := h.lift (hc (by rw [e, hy, map_zero]))
    exact ⟨a x, (d x).symm⟩

end

end

end OAI.CategoryTheory.Bigraded.GradedSpace
