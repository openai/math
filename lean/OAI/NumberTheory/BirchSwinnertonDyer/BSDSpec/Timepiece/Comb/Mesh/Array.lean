module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StableRank
public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.DirectSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy

/-!
# Finite arrays

Rank inequalities, repetition and pinching on matrices.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

lemma triangle [Length C] {W : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    (h : (a ≫ b) ≫ c = 0) : rk (a ≫ b) + rk (b ≫ c) ≤ rk b := by
  apply le_trans _ (size_inf_add_rk_comp b c).le
  exact add_le_add (size_mono (le_inf (imageSubobject_comp_le _ _)
    (Subobject.image_le_kernel_iff.mpr h))) le_rfl

abbrev Rows (I : Type) [Finite I] (X : C) := ⨁ fun _ : I => X

variable {I J K : Type} [Finite I] [Finite J] [Finite K]

abbrev block (x : Matrix J I (End X)) : Rows I X ⟶ Rows J X :=
  biproduct.matrix fun i j => (x j i).asHom

lemma block_rank [Length C] (x : Matrix J I (End X)) : rk (block x) = matrixRank len x := rfl

lemma block_rel (x : Matrix J I (End X)) (y : Matrix J I (End Y))
    (u v : X ⟶ Y) (h : ∀ i j, u ≫ (y j i).asHom = (x j i).asHom ≫ v) :
    biproduct.map (fun _ => u) ≫ block y = block x ≫ biproduct.map (fun _ => v) := by
  ext
  simp [h]

lemma triangle_block [Length C] (x : Matrix J I (End X)) (y : Matrix J I (End Y))
    (z : Matrix J I (End Z)) (a : X ⟶ Y) (b : Y ⟶ Z) [Mono a] [Epi b]
    (h : a ≫ b = 0)
    (ha : ∀ i j, a ≫ (y j i).asHom = (x j i).asHom ≫ a)
    (hb : ∀ i j, b ≫ (z j i).asHom = (y j i).asHom ≫ b) :
    matrixRank len x + matrixRank len z ≤ matrixRank len y := by
  have ht := triangle (biproduct.map (fun _ => a)) (block y) (biproduct.map (fun _ => b))
  rw [block_rel x y _ _ ha, ← block_rel y z _ _ hb, rk_comp_mono, rk_epi_comp] at ht
  apply ht
  rw [Category.assoc]
  have : (biproduct.map (fun _ : J => a)) ≫ biproduct.map (fun _ => b) = 0 := by
    ext
    simp [h]
  rw [this, Limits.comp_zero]

lemma pinch_rank [Length C] (x y : Matrix J I (End X)) (p : I → End X) (q : J → End X)
    (hy : ∀ j i, y j i = x j i * p i + (1-q j) * x j i)
    (h : ∀ j i, (1-q j) * (x j i * p i) = 0) :
    matrixRank len y ≤ matrixRank len x := by
  let a := biproduct.map fun i => (p i).asHom
  let c := biproduct.map fun j => (1-q j).asHom
  have h0 : (a ≫ block x) ≫ c = 0 := by
    ext j i
    simp [a, c]
    rw [← Category.assoc]
    exact h j i
  have decomp : block y = (a ≫ block x) + (block x ≫ c) := by
    ext j i
    simp [a, c, hy]
  rw [← block_rank, ← block_rank, decomp]
  exact (rk_add_le ..).trans (triangle _ _ _ h0)

section
variable (K)

lemma rows_len [Length C] : len (Rows K X) = Nat.card K * len X := by
  let := Fintype.ofFinite K
  rw [len_biproduct]
  simp [Nat.card_eq_fintype_card]

def echo : End X →+* End (Rows K X) where
  toFun x := End.of (biproduct.map fun _ => x.asHom)
  map_zero' := by
    change biproduct.map (f := fun _ : K => X) (g := fun _ => X) (fun _ => 0) = 0
    ext; simp
  map_add' x y := by
    change biproduct.map (f := fun _ : K => X) (g := fun _ => X) (fun _ => x.asHom + y.asHom) =
      biproduct.map (f := fun _ : K => X) (g := fun _ => X) (fun _ => x.asHom) +
      biproduct.map (f := fun _ : K => X) (g := fun _ => X) (fun _ => y.asHom)
    ext; simp
  map_one' := by
    change biproduct.map (fun _ => 𝟙 X) = 𝟙 _
    ext; simp
  map_mul' x y := by
    change biproduct.map (fun _ => y.asHom ≫ x.asHom) =
      biproduct.map (fun _ => _) ≫ biproduct.map (fun _ => _)
    ext; simp

lemma echo_rank [Length C] (x : End X) :
    rk (echo K x).asHom = Nat.card K * rk x.asHom := by
  let := Fintype.ofFinite K
  change rk (biproduct.map (fun _ => _)) = _
  rw [rk_biproduct_map]
  simp [Nat.card_eq_fintype_card]

private def switch :
    Rows I (Rows K X) ⟶ Rows K (Rows I X) :=
  biproduct.lift fun k => biproduct.map fun _ => biproduct.π _ k

private instance : IsIso (switch (I := I) (X := X) K) := by
  refine ⟨switch I, ?_, ?_⟩ <;> ext <;> simp [switch]

lemma echo_matrixRank [Length C] (x : Matrix J I (End X)) :
    matrixRank len (x.map (echo K)) = Nat.card K * matrixRank len x := by
  let := Fintype.ofFinite K
  have h : block (x.map (echo K)) ≫ switch K =
      switch K ≫ biproduct.map (fun _ => block x) := by
    apply biproduct.hom_ext; intro k
    simp only [switch, Category.assoc, biproduct.lift_π, biproduct.map_π, biproduct.lift_π_assoc]
    refine (block_rel _ _ _ _ ?_).symm
    intro i j
    exact (biproduct.map_π (fun _ => (x j i).asHom) k).symm
  rw [← block_rank, ← rk_comp_mono _ (switch K), h, rk_epi_comp, rk_biproduct_map]
  simp [block_rank, Nat.card_eq_fintype_card]

lemma echo_apply (x : End X) :
    (echo K x).asHom = biproduct.map (fun _ => x.asHom) := by rfl

end

section
variable {R : Type*} [Ring R]

lemma act_kernel (f : X ⟶ Y) (a : R →+* End X) (b : R →+* End Y)
    (h : ∀ r, f ≫ (b r).asHom = (a r).asHom ≫ f) :
    ∃ c : R →+* End (kernel f),
      ∀ r, kernel.ι f ≫ (a r).asHom = (c r).asHom ≫ kernel.ι f := by
  let m r := kernel.map f f _ _ (h r)
  have hm r : m r ≫ kernel.ι f = kernel.ι f ≫ (a r).asHom := by simp [m]
  refine ⟨{
    toFun := fun r => End.of (m r)
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_
  }, fun r => (hm r).symm⟩
  · change m 1 = 𝟙 _
    rw [← cancel_mono (kernel.ι f), hm, map_one]; simp
  · intro r s
    change m (r*s) = m s ≫ m r
    rw [← cancel_mono (kernel.ι f), hm, Category.assoc, hm, ← Category.assoc (m s), hm,
      Category.assoc, map_mul]; rfl
  · change m 0 = 0
    rw [← cancel_mono (kernel.ι f), hm, map_zero, Limits.zero_comp]
    exact Limits.comp_zero ..
  · intro r s
    change m (r+s) = m r + m s
    rw [← cancel_mono (kernel.ι f), hm, Preadditive.add_comp, hm, hm,
      ← Preadditive.comp_add, map_add]

lemma act_cokernel (f : X ⟶ Y) (a : R →+* End X) (b : R →+* End Y)
    (h : ∀ r, f ≫ (b r).asHom = (a r).asHom ≫ f) :
    ∃ c : R →+* End (cokernel f),
      ∀ r, cokernel.π f ≫ (c r).asHom = (b r).asHom ≫ cokernel.π f := by
  let m r := cokernel.map f f _ _ (h r)
  have hm r : cokernel.π f ≫ m r = (b r).asHom ≫ cokernel.π f := by simp [m]
  refine ⟨{
    toFun := fun r => End.of (m r)
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_
  }, hm⟩
  · change m 1 = 𝟙 _
    rw [← cancel_epi (cokernel.π f), hm, map_one]; simp
  · intro r s
    change m (r*s) = m s ≫ m r
    rw [← cancel_epi (cokernel.π f), hm, ← Category.assoc, hm, Category.assoc, hm,
      ← Category.assoc, map_mul]
    rfl
  · change m 0 = 0
    rw [← cancel_epi (cokernel.π f), hm, map_zero, Limits.comp_zero]
    exact Limits.zero_comp ..
  · intro r s
    change m (r+s) = m r + m s
    rw [← cancel_epi (cokernel.π f), hm, Preadditive.comp_add, hm, hm,
      ← Preadditive.add_comp, map_add]

end

end BSDSpec.Timepiece.Comb.Mesh

/-!
# Joint rectangular tests
-/

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

variable {I J K L T : Type} [Finite I] [Finite J] [Finite K] [Finite L] [Finite T]
variable (m : T → I)

/-- Impose x column-wise, y on the selected rows. -/
@[expose] def joint (x : Matrix J I (End X)) (y : Matrix L K (End X)) :
    Matrix ((J × K) ⊕ (T × L)) (I × K) (End X) :=
  Matrix.of fun r c => match r with
  | .inl (j, k) => if k = c.2 then x j c.1 else 0
  | .inr (i, l) => if m i = c.1 then y l c.2 else 0

section
variable [Length C]

@[expose] def nullity (x : Matrix J I (End X)) :=
  Nat.card I * len X - matrixRank len x

@[expose] def clamp {R : Type*} [Ring R] (x : Matrix J I R) : Matrix (J ⊕ T) I R :=
  Matrix.of fun r i => match r with
  | .inl j => x j i
  | .inr t => if i = m t then 1 else 0

/-- Length of solution space visible on the selected coordinates. -/
@[expose] def visible (x : Matrix J I (End X)) :=
  nullity x - nullity (clamp m x)

/-- Independence of early PP tests and late kernels. -/
@[expose] def Independent (A B : Subring (End X)) : Prop :=
  ∀ {I J K L T : Type} [Finite I] [Finite J] [Finite K] [Finite L] [Finite T] (m : T → I)
    (x : Matrix J I (End X)) (y : Matrix L K (End X)),
    (∀ j i, x j i ∈ A) → (∀ l k, y l k ∈ B) →
    (Nat.card K * nullity x - nullity (joint m x y)) * len X =
      visible m x * matrixRank len y

lemma nullity_len (x : Matrix J I (End X)) :
    nullity x = len (kernel (block x)) := by
  rw [len_kernel, rows_len, block_rank]; rfl

end

private def curry (I K : Type) [Finite I] [Finite K] (X : C) :
    Rows (I × K) X ≅ Rows I (Rows K X) where
  hom := biproduct.desc fun p => biproduct.ι (fun _ => X) p.2 ≫ biproduct.ι (fun _ => Rows K X) p.1
  inv := biproduct.desc fun i => biproduct.desc fun k => biproduct.ι (fun _ => X) (i,k)
  hom_inv_id := by apply biproduct.hom_ext'; intro p; simp
  inv_hom_id := by
    apply biproduct.hom_ext'; intro i
    apply biproduct.hom_ext'; intro k
    simp

private lemma joint_left (x : Matrix J I (End X)) (y : Matrix L K (End X)) (j k) :
    block (joint m x y) ≫ biproduct.π _ (.inl (j,k)) =
      (curry I K X).hom ≫ block (x.map (echo K)) ≫ biproduct.π _ j ≫ biproduct.π _ k := by
  apply biproduct.hom_ext'
  rintro ⟨i,a⟩
  simp [block, curry, joint, echo_apply]
  rw [biproduct.ι_π_assoc]
  split
  · subst_vars; simp
  · rename_i h
    simp [Ne.symm h]

private lemma joint_right (x : Matrix J I (End X)) (y : Matrix L K (End X)) (i l) :
    block (joint m x y) ≫ biproduct.π _ (.inr (i,l)) =
      (curry I K X).hom ≫ biproduct.π _ (m i) ≫ block y ≫ biproduct.π _ l := by
  apply biproduct.hom_ext'
  rintro ⟨j,k⟩
  simp [block, curry, joint]
  rw [biproduct.ι_π_assoc]
  split
  · subst_vars; simp
  · rename_i h
    simp [Ne.symm h]

private lemma joint_zero (x : Matrix J I (End X)) (y : Matrix L K (End X))
    (u : Z ⟶ Rows (I × K) X) :
    u ≫ block (joint m x y) = 0 ↔
    (u ≫ (curry I K X).hom) ≫ block (x.map (echo K)) = 0 ∧
    ∀ i, ((u ≫ (curry I K X).hom) ≫ biproduct.π _ (m i)) ≫ block y = 0 := by
  constructor
  · intro h
    constructor
    · ext j k
      simp only [Category.assoc, ← joint_left m x y, Limits.zero_comp]
      rw [← Category.assoc, h, Limits.zero_comp]
    · intro i; ext l
      simp only [Category.assoc, ← joint_right m x y, Limits.zero_comp]
      rw [← Category.assoc, h, Limits.zero_comp]
  · rintro ⟨a,b⟩
    apply biproduct.hom_ext
    rintro (⟨j,k⟩ | ⟨i,l⟩)
    · rw [Category.assoc, joint_left, ← Category.assoc, ← Category.assoc, a]
      simp only [Limits.zero_comp]
    · rw [Category.assoc, joint_right, ← Category.assoc, ← Category.assoc, ← Category.assoc, b]
      simp only [Limits.zero_comp]

lemma le_len_kernel [Length C] {u : Z ⟶ X} [Mono u] {f : X ⟶ Y} (h : u ≫ f = 0) :
    len Z ≤ len (kernel f) := by
  have : Mono (kernel.lift f u h) := mono_of_mono_fac (kernel.lift_ι ..)
  exact len_le_of_mono (kernel.lift f u h)

variable [Length C]

private lemma nullity_joint_aux {A B : C}
    (a : X ⟶ Y) (b : A ⟶ B) (e : X ≅ A) (c : A ⟶ Z)
    (h : ∀ {W : C} (u : W ⟶ X),
      u ≫ a = 0 ↔ ((u ≫ e.hom) ≫ b = 0 ∧ (u ≫ e.hom) ≫ c = 0)) :
    len (kernel b) - len (kernel a) = rk (kernel.ι b ≫ c) := by
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, ← len_kernel]
  apply le_antisymm
  · apply le_len_kernel (u := kernel.ι _ ≫ kernel.ι _ ≫ e.inv)
    rw [h]
    simp
  · obtain ⟨h₁,h₂⟩ := (h _).mp (kernel.condition a)
    have : Mono (kernel.lift _ _ h₁) := mono_of_mono_fac (kernel.lift_ι ..)
    apply le_len_kernel (u := kernel.lift _ _ h₁)
    rw [kernel.lift_ι_assoc, h₂]

private def peek : Rows I X ⟶ Rows T X :=
  biproduct.lift fun t => biproduct.π _ (m t)

private lemma visible_eq (x : Matrix J I (End X)) :
    visible m x = rk (kernel.ι (block x) ≫ peek m) := by
  rw [visible, nullity_len, nullity_len]
  refine nullity_joint_aux _ _ (.refl _) _ ?_
  have l j : block (clamp m x) ≫ biproduct.π _ (.inl j) =
      block x ≫ biproduct.π _ j := by ext; simp [clamp]
  have r t : block (clamp m x) ≫ biproduct.π _ (.inr t) =
      peek m ≫ biproduct.π _ t := by
    ext
    simp [clamp, peek, biproduct.ι_π]
  intro W u
  rw [Iso.refl_hom, Category.comp_id]
  constructor
  · intro h
    constructor
    · ext; rw [Category.assoc, ← l, ← Category.assoc, h]; simp
    · ext; rw [Category.assoc, ← r, ← Category.assoc, h]; simp
  · rintro ⟨h,g⟩
    apply biproduct.hom_ext
    rintro (j|t)
    · rw [Category.assoc, l, ← Category.assoc, h]; simp
    · rw [Category.assoc, r, ← Category.assoc, g]; simp

omit [Length C] in
private lemma comp_π (f : X ⟶ Y) (u : Z ⟶ X) :
    u ≫ cokernel.π (kernel.ι f) = 0 ↔ u ≫ f = 0 := by
  constructor
  · intro h
    rw [← Abelian.coimage.fac f, ← Category.assoc]
    rw [show u ≫ Abelian.coimage.π f = 0 from h, Limits.zero_comp]
  · intro h
    rw [← kernel.lift_ι _ _ h, Category.assoc, cokernel.condition, Limits.comp_zero]

private lemma see_quotient (f : X ⟶ Y)
    (x : Matrix J I (End X)) (a : Matrix J I (End (kernel f)))
    (b : Matrix J I (End (cokernel (kernel.ι f))))
    (h : ∀ j i, kernel.ι f ≫ (x j i).asHom = (a j i).asHom ≫ kernel.ι f)
    (g : ∀ j i, cokernel.π (kernel.ι f) ≫ (b j i).asHom =
      (x j i).asHom ≫ cokernel.π (kernel.ι f))
    (n : nullity x = nullity a + nullity b) :
    rk (kernel.ι (block x) ≫ biproduct.map (fun _ => cokernel.π (kernel.ι f)) ≫ peek m) =
      visible m b := by
  let s := kernel.map _ _ _ _ (block_rel _ _ _ _ (fun i j => g j i)).symm
  have fac : s ≫ kernel.ι (block b) =
      kernel.ι (block x) ≫ biproduct.map (fun _ => cokernel.π (kernel.ι f)) := by simp [s]
  suffices len (kernel s) ≤ nullity a by
    have : Epi s := by
      rw [← rk_eq_len_target_iff]
      refine le_antisymm (rk_le_len_target _) ?_
      rw [len_kernel, ← nullity_len, n, add_sub_assoc, add_le_iff_nonpos_right,
        nullity_len b, sub_nonpos] at this
      exact this
    rw [visible_eq, ← Category.assoc, ← fac, Category.assoc, rk_epi_comp]
  let w := kernel.ι s ≫ kernel.ι (block x)
  have hw (i) : (w ≫ biproduct.π _ i) ≫ f = 0 := by
    rw [← comp_π, Category.assoc, ← biproduct.map_π (fun _ => cokernel.π (kernel.ι f))]
    dsimp only [w]
    rw [Category.assoc, ← Category.assoc (kernel.ι (block x)), ← fac]
    simp
  let t := biproduct.lift fun i => kernel.lift _ _ (hw i)
  have ht : t ≫ biproduct.map (fun _ => kernel.ι f) = w := by ext; simp [t]
  have : Mono t := mono_of_mono_fac ht
  rw [nullity_len]
  apply le_len_kernel (u := t)
  rw [← cancel_mono (biproduct.map fun _ => kernel.ι f), Category.assoc,
    ← block_rel _ _ _ _ (fun i j => h j i), ← Category.assoc, ht]
  simp [w]

lemma nullity_echo (x : Matrix J I (End X)) (K : Type) [Finite K] :
    nullity (x.map (echo K)) = Nat.card K * nullity x := by
  rw [nullity, nullity, rows_len, echo_matrixRank]
  ring

lemma nullity_joint (x : Matrix J I (End X)) (y : Matrix L K (End X))
    (a : Matrix J I (End (kernel (block y))))
    (b : Matrix J I (End (cokernel (kernel.ι (block y)))))
    (h : ∀ j i, kernel.ι (block y) ≫ (echo K (x j i)).asHom =
      (a j i).asHom ≫ kernel.ι (block y))
    (g : ∀ j i, cokernel.π (kernel.ι (block y)) ≫ (b j i).asHom =
      (echo K (x j i)).asHom ≫ cokernel.π (kernel.ι (block y)))
    (n : Nat.card K * nullity x = nullity a + nullity b) :
    Nat.card K * nullity x - nullity (joint m x y) = visible m b := by
  rw [← nullity_echo] at n ⊢
  rw [← see_quotient m _ _ _ _ h g n, nullity_len, nullity_len]
  apply nullity_joint_aux _ _ (curry I K X)
  intro W u
  rw [joint_zero]
  apply and_congr_right'
  constructor
  · intro z
    apply biproduct.hom_ext; intro t
    rw [Limits.zero_comp]
    simp only [peek, Category.assoc, biproduct.lift_π, biproduct.map_π]
    rw [← Category.assoc, ← Category.assoc, comp_π]
    apply z
  · intro z t
    replace z := z =≫ biproduct.π _ t
    rw [Limits.zero_comp] at z
    rw [← comp_π]
    simpa [peek] using z

end BSDSpec.Timepiece.Comb.Mesh

/-!
# Optimization challenges
-/

namespace BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
  {R : Type w} [Ring R]

inductive Challenge (R : Type w)
  | low {I J : Type} [Finite I] [Finite J] (m : Matrix J I R)
  | high (x : R)

@[expose] def Challenge.In (A : Subring R) : Challenge R → Prop
  | @Challenge.low _ _ _ _ _ m => ∀ j i, m j i ∈ A
  | .high x => x ∈ A

@[expose] def raw (q : Challenge R) (ρ : R →+* End X) : ℝ :=
  match q with
  | @Challenge.low _ _ _ _ _ m => -matrixRank len (m.map ρ)
  | .high x => stableRank (ρ x)

@[expose] def score (q : Challenge R) (ρ : R →+* End X) : ℝ :=
  raw q ρ / len X

/-- Improvement with independence for early PP spaces and late kernels. -/
@[expose] def Optimized (ρ : R →+* End X) (A B : Subring R) (q : Challenge R) : Prop :=
  ∃ (D : Type (max u v w 1)) (_ : SmallCategory D) (_ : Abelian D)
    (_ : Length D) (_ : Length.Complete D) (Y : D) (ρ' : R →+* End Y),
    0 < len Y ∧ score q ρ ≤ score q ρ' ∧
    (∀ x ∈ A, IsUnit (ρ x) → IsUnit (ρ' x)) ∧
    Independent (A.map ρ') (B.map ρ')

end BSDSpec.Timepiece.Comb.Mesh

end OAI.NumberTheory.BirchSwinnertonDyer
