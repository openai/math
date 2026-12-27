module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor complex

Uses the ordinary tensor product of the underlying modules; no boundedness
assumption. The universal property for balanced pairings does not require
scalars on the target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function
open scoped TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]
  {A B C D : DG} {i j k : ℤ} [Module R A] [Module R B]

namespace TensorAux

open TensorProduct

@[elab_as_elim]
theorem induction {P : A ⊗[R] B → Prop} (z)
    (deg : ∀ i j x y, A.Deg i x → B.Deg j y → P (x ⊗ₜ[R] y))
    (add : ∀ z z', P z → P z' → P (z+z')) : P z := by
  induction z with
  | tmul x y =>
    induction x using DG.induction with
    | deg i x hx =>
      induction y using DG.induction with
      | deg j y hy => exact deg _ _ _ _ hx hy
      | add _ _ h h' => rw [tmul_add]; exact add _ _ h h'
    | add _ _ h h' => rw [add_tmul]; exact add _ _ h h'
  | add _ _ h h' => exact add _ _ h h'

variable (R A B)

def partAux (k : ℤ) : A →+ B →+ A ⊗[R] B :=
  liftSlice fun i => biHom (fun x y => (x : A) ⊗ₜ[R] B.part (k-i) y)
    (fun _ _ _ => add_tmul ..) (by simp [tmul_add])

theorem partAux_eq (k) {x} (hx : A.Deg i x) (y) :
    partAux R A B k x y = x ⊗ₜ[R] B.part (k-i) y := by
  rw [partAux,hx.liftSlice]; rfl

variable [A.Linear R] [B.Linear R]

def p (k : ℤ) : A ⊗[R] B →+ A ⊗[R] B :=
  liftAddHom (partAux R A B k) (by
    intro r x y
    induction x using DG.induction with
    | deg i x hx => rw [partAux_eq _ _ _ _ (hx.smul r),partAux_eq _ _ _ _ hx,smul_tmul,part_smul]
    | add _ _ h h' => simp [smul_add,h,h'])

def δ : A ⊗[R] B →+ A ⊗[R] B :=
  liftAddHom (biHom (fun x y => A.d x ⊗ₜ[R] y + A.odd x ⊗ₜ[R] B.d y)
    (by intros; simp [add_tmul]; rw [add_add_add_comm])
    (by intros; simp [tmul_add]; rw [add_add_add_comm]))
    (by simp [smul_tmul])

@[simp] theorem δ_tmul (x y) :
    δ R A B (x ⊗ₜ[R] y) = A.d x ⊗ₜ[R] y + A.odd x ⊗ₜ[R] B.d y := by
  rw [δ,liftAddHom_tmul]; rfl

variable {R A B}

theorem p_left (k) {x} (hx : A.Deg i x) (y) :
    p R A B k (x ⊗ₜ[R] y) = x ⊗ₜ[R] B.part (k-i) y := by
  rw [p,liftAddHom_tmul,partAux_eq _ _ _ _ hx]

theorem p_eq (k) {x y} (hx : A.Deg i x) (hy : B.Deg j y) :
    p R A B k (x ⊗ₜ[R] y) = if k = i+j then x ⊗ₜ[R] y else 0 := by
  simp only [p_left _ hx,hy.part,show k-i=j ↔ k=i+j by omega]
  split <;> simp

theorem summable (x : A ⊗[R] B) :
    ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∑ i ∈ t, p R A B i x = x := by
  induction x using induction with
  | deg i j x y hx hy =>
    refine ⟨{i+j},fun t e => ?_⟩
    simp [p_eq _ hx hy,Finset.singleton_subset_iff.mp e]
  | add x y h h' =>
    obtain ⟨s,h⟩ := h
    obtain ⟨t,h'⟩ := h'
    refine ⟨s ∪ t,fun u e => ?_⟩
    rw [Finset.union_subset_iff] at e
    simp [Finset.sum_add_distrib,h u e.1,h' u e.2]

end TensorAux

variable [A.Linear R] [B.Linear R]

variable (R A B) in
open TensorAux in
@[instance_reducible]
def tensor : DG where
  carrier := A ⊗[R] B
  d := δ R A B
  part := p R A B
  d_d x := by
    induction x using TensorAux.induction with
    | deg => simp [TensorProduct.neg_tmul]
    | add _ _ h h' => simp [h,h']
  part_d k x := by
    induction x using TensorAux.induction with
    | deg i j x y hx _ =>
      rw [δ_tmul,map_add,p_left _ hx.d,p_left _ (deg_odd.mpr hx),p_left _ hx,
        δ_tmul,part_d,show k-(i+1) = k-1-i by omega,show k-i-1 = k-1-i by omega]
    | add _ _ h h' => simp [h,h']
  part_part k l x := by
    induction x using TensorAux.induction with
    | deg i j x y hx _ =>
      by_cases h : k = l <;> simp [p_left _ hx,h]
    | add _ _ h h' =>
      by_cases e : k = l
      · subst l; simp [h,h']
      · simp [h,h',e]
  sum_part x := by
    obtain ⟨s,h⟩ := TensorAux.summable x
    exact ⟨s,h _ (Finset.Subset.refl _)⟩

variable (R A B) in
/-- Universal balanced pairing. Its value is `x ⊗ₜ[R] y`. -/
def tmul : A.Pair B (tensor R A B) :=
  .mk' (fun x y => x ⊗ₜ[R] y) (fun _ _ _ => TensorProduct.add_tmul ..)
    (fun _ _ _ => TensorProduct.tmul_add ..)
    (fun _ _ _ _ hx hy => (TensorAux.p_eq _ hx hy).trans (_root_.ite_eq_left rfl))
    (TensorAux.δ_tmul R A B)

variable (R A B) in
theorem tmul_apply (x y) : tmul R A B x y = x ⊗ₜ[R] y := rfl

namespace tensor

@[elab_as_elim]
theorem degree_induction {P : tensor R A B → Prop} (z)
    (deg : ∀ i j x y, A.Deg i x → B.Deg j y → P (tmul R A B x y))
    (add : ∀ z z', P z → P z' → P (z+z')) : P z :=
  TensorAux.induction z deg add

@[elab_as_elim]
theorem induction {P : tensor R A B → Prop} (z)
    (tmul : ∀ x y, P (tmul R A B x y))
    (add : ∀ z z', P z → P z' → P (z+z')) : P z :=
  degree_induction z (fun _ _ _ _ _ _ => tmul _ _) add

@[elab_as_elim]
theorem deg_induction {P : tensor R A B → Prop} {z} (hz : (tensor R A B).Deg k z)
    (deg : ∀ i j, i+j = k → ∀ x y, A.Deg i x → B.Deg j y → P (tmul R A B x y))
    (add : ∀ z z', (tensor R A B).Deg k z → (tensor R A B).Deg k z' → P z → P z' → P (z+z')) :
    P z := by
  rw [← hz.eq]
  clear hz
  induction z using degree_induction with
  | deg i j x y hx hy =>
    rw [((tmul R A B).deg hx hy).part]
    split
    · exact deg i j (by omega) x y hx hy
    · simpa using deg k 0 (add_zero _) 0 0 (deg_zero ..) (deg_zero ..)
  | add x y h h' => rw [map_add]; exact add _ _ (deg_part ..) (deg_part ..) h h'

theorem vanishes (h : ∀ i j, i+j = k → A.Vanishes i ∨ B.Vanishes j) :
    (tensor R A B).Vanishes k := by
  intro z hz
  refine deg_induction hz ?_ ?_
  · intro i j e x y hx hy
    rcases h i j e with a|b
    · simp [a hx]
    · simp [b hy]
  · intros; simp [*]

end tensor

variable (R) in
theorem GE.tensor (a : A.GE i) (b : B.GE j) : (tensor R A B).GE (i+j) := by
  intro k _; apply tensor.vanishes
  intro m n _
  by_cases e : m < i
  · exact .inl (a e)
  · exact .inr (b (by omega))

variable (R) in
theorem LE.tensor (a : A.LE i) (b : B.LE j) : (tensor R A B).LE (i+j) := by
  intro k _; apply tensor.vanishes
  intro m n _
  by_cases e : i < m
  · exact .inl (a e)
  · exact .inr (b (by omega))

section

variable [Module S A] [SMulCommClass R S A]

instance (priority := 900) : Module S (tensor R A B) :=
  (inferInstance : Module S (A ⊗[R] B))

variable (R A B) in
theorem smul_tmul (s : S) (x y) : tmul R A B (s • x) y = s • tmul R A B x y :=
  (TensorProduct.smul_tmul' ..).symm

instance (priority := 900) [A.Linear S] : (tensor R A B).Linear S where
  d_smul s z := by
    induction z using tensor.induction with
    | tmul => rw [← smul_tmul, Pair.d_apply]; simp [smul_tmul,smul_add]
    | add _ _ h h' => simp [smul_add,h,h']
  part_smul i s z := by
    induction z using tensor.degree_induction with
    | deg _ _ _ _ hx hy =>
      rw [← smul_tmul, (tmul R A B).part_left (hx.smul s), (tmul R A B).part_left hx, smul_tmul]
    | add _ _ h h' => simp [smul_add,h,h']

end

-- Shortcut instances to reduce TC cost on iterated tensor products.
instance : Module R (tensor R A B) := inferInstance
instance : (tensor R A B).Linear R := inferInstance

variable (R A B) in
theorem tmul_bilinear : (tmul R A B).Bilinear R :=
  ⟨smul_tmul R A B,fun _ _ _ => TensorProduct.tmul_smul ..⟩

namespace tensor

/-- Build a homogeneous map out of a tensor product. -/
def lift (p : A →+ B →+ C) (balance : ∀ (r : R) x y, p (r • x) y = p x (r • y))
    (degree : ∀ ⦃i j x y⦄, A.Deg i x → B.Deg j y → C.Deg (i+j+k) (p x y))
    (d : ∀ x y, C.d (p x y) = tw k (p (A.d x) y + p (A.odd x) (B.d y))) :
    (tensor R A B).Hom C k := by
  let f : tensor R A B →+ C := TensorProduct.liftAddHom p balance
  have e (x y) : f (tmul R A B x y) = p x y := TensorProduct.liftAddHom_tmul ..
  exact {
    toAddMonoidHom := f
    map_deg := by
      intro n z hz
      refine deg_induction hz ?_ ?_
      · rintro i j rfl x y hx hy
        rw [e]; exact degree hx hy
      · intro x y _ _ h h'
        rw [map_add]; exact h.add h'
    d_map z := by
      induction z using induction with
      | tmul => rw [e,d,Pair.d_apply,map_add,e,e]
      | add _ _ h h' => simp [h,h']
  }

@[simp] theorem lift_tmul (p : A →+ B →+ C) (balance degree d x y) :
    lift (k:=k) p balance degree d (tmul R A B x y) = p x y :=
  TensorProduct.liftAddHom_tmul (hf:=balance) ..

theorem hom_ext {u v : (tensor R A B).Hom C k}
    (h : ∀ x y, u (tmul R A B x y) = v (tmul R A B x y)) : u = v := by
  apply Hom.ext
  intro z
  induction z using induction with
  | tmul => exact h _ _
  | add _ _ h h' => simp [h,h']

theorem semilinear {T : Type} [CommRing T] [Module S A] [SMulCommClass R S A]
    [Module T C] {σ : S →+* T} {f : (tensor R A B).Hom C k}
    (h : ∀ (s : S) x y, f (tmul R A B (s • x) y) = σ s • f (tmul R A B x y)) :
    f.Semilinear σ := by
  intro s z
  induction z using induction with
  | tmul => rw [← smul_tmul,h]
  | add _ _ h h' => simp [smul_add,h,h']

end tensor

namespace Pair

variable {p : A.Pair B C}

def liftTensor (p : A.Pair B C) (h : p.Balanced R) : (tensor R A B).Hom C :=
  tensor.lift p.toAddMonoidHom h
    (fun _ _ _ _ hx hy => (p.deg hx hy).cast (by omega))
    p.d_apply

@[simp] theorem liftTensor_tmul (p : A.Pair B C) (h : p.Balanced R) (x y) :
    p.liftTensor h (tmul R A B x y) = p x y := by
  rw [liftTensor,tensor.lift_tmul]; rfl

theorem Bilinear.linear_liftTensor [Module R C] (h : p.Bilinear R) :
    (p.liftTensor h.balanced).Linear R := by
  apply tensor.semilinear
  simp [h.smul_left]

end Pair

section Map

variable [Module S C] [Module S D] [C.Linear S] [D.Linear S]

namespace tensor

/-- Tensor of two maps, with Koszul sign. -/
def map (f : A.Hom C i) (g : B.Hom D j) (σ : R →+* S)
    (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    (tensor R A B).Hom (tensor S C D) (i+j) :=
  lift (biHom (fun x y => tmul S C D (f (A.par j x)) (g y)) (by simp) (by simp))
    (by simp [hf.map_smul,hg.map_smul,(tmul_bilinear ..).smul_left,(tmul_bilinear ..).smul_right])
    (fun _ _ _ _ hx hy =>
      ((tmul S C D).deg (f.deg (deg_par.mpr hx)) (g.deg hy)).cast (by omega))
    (by simp [tw_add_apply,odd_par]; intros; rw [tw_comm])

variable (f : A.Hom C i) (g : B.Hom D j) (σ : R →+* S)
  (hf : f.Semilinear σ) (hg : g.Semilinear σ)

@[simp] theorem map_tmul (x y) :
    map f g σ hf hg (tmul R A B x y) = tmul S C D (f (A.par j x)) (g y) := by
  rw [map,lift_tmul]; rfl

theorem map_semilinear : (map f g σ hf hg).Semilinear σ := by
  apply semilinear
  intro r x y; rw [map_tmul]
  simp [hf.map_smul,smul_tmul]

theorem map_surjective (sf : Surjective f) (sg : Surjective g) : Surjective (map f g σ hf hg) := by
  intro z
  induction z using induction with
  | tmul x y =>
    obtain ⟨x,rfl⟩ := sf x
    obtain ⟨y,rfl⟩ := sg y
    exact ⟨tmul R A B (A.par j x) y,by simp⟩
  | add _ _ h h' =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := h'
    exact ⟨x+y,map_add ..⟩

end tensor
end Map

namespace tensor

variable [Module R C] [Module R D] [C.Linear R] [D.Linear R]

variable (R) in
def mapL (f : A.Hom C i) (g : B.Hom D j) (hf : f.Linear R) (hg : g.Linear R) :
    (tensor R A B).Hom (tensor R C D) (i+j) :=
  map f g (RingHom.id R) hf hg

variable (R B) in
def mapLeft (f : A.Hom C i) (hf : f.Linear R) :
    (tensor R A B).Hom (tensor R C B) i :=
  (mapL R f B.id hf (B.id_linear R)).cast (add_zero _)

variable (R A) in
def mapRight (g : B.Hom D j) (hg : g.Linear R) :
    (tensor R A B).Hom (tensor R A D) j :=
  (mapL R A.id g (A.id_linear R) hg).cast (zero_add _)

variable (R) (f : A.Hom C i) (g : B.Hom D j) (hf : f.Linear R) (hg : g.Linear R)

@[simp] theorem mapL_tmul (x y) :
    mapL R f g hf hg (tmul R A B x y) = tmul R C D (f (A.par j x)) (g y) :=
  map_tmul ..

@[simp] theorem mapLeft_tmul (x y) :
    mapLeft R B f hf (tmul R A B x y) = tmul R C B (f x) y := by
  simp [mapLeft]

@[simp] theorem mapRight_tmul (x y) :
    mapRight R A g hg (tmul R A B x y) = tmul R A D (A.par j x) (g y) := by
  simp [mapRight]

theorem mapL_linear : (mapL R f g hf hg).Linear R :=
  map_semilinear _ _ _ _ _

variable (B) in
theorem mapLeft_linear : (mapLeft R B f hf).Linear R :=
  mapL_linear R _ _ hf (B.id_linear R)

variable (A) in
theorem mapRight_linear : (mapRight R A g hg).Linear R :=
  mapL_linear R _ _ (A.id_linear R) hg

theorem mapL_apply (z) :
    mapL R f g hf hg z = mapLeft R D f hf (mapRight R A g hg z) := by
  induction z using induction with
  | tmul => simp
  | add _ _ h h' => simp [h,h']

theorem map_comm (z) :
    mapRight R C g hg (mapLeft R B f hf z) =
      tw (j*i) (mapLeft R D f hf (mapRight R A g hg z)) := by
  induction z using induction with
  | tmul => simp
  | add _ _ h h' => simp [h,h']

end tensor

namespace tensor

variable (R A B)

def swap : (tensor R A B).Hom (tensor R B A) :=
  (tmul R B A).flip.liftTensor (tmul_bilinear R B A).flip.balanced

theorem swap_linear : (swap R A B).Linear R :=
  (tmul_bilinear R B A).flip.linear_liftTensor

@[simp] theorem swap_tmul (x y) :
    swap R A B (tmul R A B x y) = (tmul R B A).flip x y := by simp [swap]

theorem swap_tmul_left {x} (hx : A.Deg i x) (y) :
    swap R A B (tmul R A B x y) = tmul R B A (B.par i y) x := by
  rw [swap_tmul,Pair.flip_left _ hx]

theorem swap_tmul_right {y} (hy : B.Deg j y) (x) :
    swap R A B (tmul R A B x y) = tmul R B A y (A.par j x) := by
  rw [swap_tmul,Pair.flip_right _ hy]

@[simp] theorem swap_swap (z) : swap R B A (swap R A B z) = z := by
  induction z using degree_induction with
  | deg i j x y hx _ => rw [swap_tmul_left _ _ _ hx,swap_tmul_right _ _ _ hx,par_par]
  | add _ _ h h' => simp [h,h']

theorem bijective_swap : Bijective (swap R A B) :=
  bijective_iff_has_inverse.mpr ⟨_, swap_swap R A B, swap_swap R B A⟩

end tensor

namespace tensor

section

variable [Module S C] [Module S D] [C.Linear S] [D.Linear S]
  (f : A.Hom C) (g : B.Hom D) (σ : R →+* S)
  (hf : f.Semilinear σ) (hg : g.Semilinear σ)

def map₀ : (tensor R A B).Hom (tensor S C D) :=
  (map f g σ hf hg).cast (add_zero _)

@[simp] theorem map₀_tmul (x y) :
    map₀ f g σ hf hg (tmul R A B x y) = tmul S C D (f x) (g y) :=
  map_tmul f g σ hf hg x y

theorem map₀_semilinear : (map₀ f g σ hf hg).Semilinear σ :=
  map_semilinear f g σ hf hg

end

variable [Module R C] [Module R D] [C.Linear R] [D.Linear R]
variable (R) (f : A.Hom C) (g : B.Hom D) (hf : f.Linear R) (hg : g.Linear R)

def mapL₀ : (tensor R A B).Hom (tensor R C D) :=
  map₀ f g (RingHom.id R) hf hg

@[simp] theorem mapL₀_tmul (x y) :
    mapL₀ R f g hf hg (tmul R A B x y) = tmul R C D (f x) (g y) :=
  map₀_tmul ..

theorem mapL₀_linear : (mapL₀ R f g hf hg).Linear R :=
  map₀_semilinear _ _ _ _ _

end tensor

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
