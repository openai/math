module

public import OAI.NumberTheory.Langlands.ExteriorMap
public import OAI.NumberTheory.Langlands.ExteriorRank
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Wedge product
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Exterior
open exteriorPower

variable {R M N P : Type} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {m n : ℕ}

/-- Multiplication on exterior powers. -/
def mul : ⋀[R]^m M →ₗ[R] ⋀[R]^n M →ₗ[R] ⋀[R]^(m+n) M :=
  LinearMap.mk₂ R (fun x y => ⟨x.1 * y.1, by
    unfold ExteriorAlgebra.exteriorPower; rw [pow_add]
    exact Submodule.mul_mem_mul x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul ..))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc ..))
    (fun _ _ _ => Subtype.ext (mul_add ..))
    (fun _ _ _ => Subtype.ext (mul_smul_comm ..))

@[simp]
lemma mul_val (x : ⋀[R]^m M) (y : ⋀[R]^n M) :
    (mul x y).val = x.val * y.val := rfl

@[simp]
lemma mul_ιMulti (v : Fin m → M) (w : Fin n → M) :
    mul (ιMulti R m v) (ιMulti R n w) = ιMulti R (m+n) (Fin.append v w) :=
  Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti ..)

lemma map_mul {S Q : Type} [CommRing S] {σ : R →+* S} [AddCommGroup Q] [Module S Q]
    (f : M →ₛₗ[σ] Q) (x : ⋀[R]^m M) (y : ⋀[R]^n M) :
    map (m+n) f (mul x y) = mul (map m f x) (map n f y) := by
  induction x using induction with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | smul _ _ hx => simp [hx]
  | pure v =>
    induction y using induction with
    | zero => simp
    | add _ _ hx hy => simp [hx, hy]
    | smul _ _ hx => simp [hx]
    | pure w =>
      simp only [mul_ιMulti, map_ιMulti]
      congr 1
      funext i
      refine Fin.addCases ?_ ?_ i <;> simp

@[simp]
lemma map_val (f : M →ₗ[R] N) (x : ⋀[R]^m M) :
    (map m f x).val = ExteriorAlgebra.map f x.val := by
  induction x using induction with
  | zero => simp
  | add _ _ hx hy => simp [hx, hy]
  | smul _ _ hx => simp [hx]
  | pure v => simp

open scoped TensorProduct

/-- Wedge after linear maps. -/
def mulMap (m n : ℕ) (i : M →ₗ[R] N) (j : P →ₗ[R] N) :
    (↥(⋀[R]^m M) ⊗[R] ↥(⋀[R]^n P)) →ₗ[R] ⋀[R]^(m+n) N :=
  TensorProduct.lift (mul.compl₁₂ (map m i) (map n j))

@[simp]
lemma mulMap_tmul (i : M →ₗ[R] N) (j : P →ₗ[R] N)
    (x : ⋀[R]^m M) (y : ⋀[R]^n P) :
    mulMap m n i j (x ⊗ₜ y) = mul (map m i x) (map n j y) := rfl

end OAI.NumberTheory.Langlands.Exterior
end
end

/-!
# Spanning the top power with two summands

The proof uses binomial expansion in the semiring of submodules
of the exterior algebra.
-/

public section
namespace OAI.NumberTheory.Langlands.Exterior

open ExteriorAlgebra
open scoped TensorProduct

variable {R M N P : Type} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {m n : ℕ}

private lemma expand {A : Type} [Ring A] [Algebra R A] {B C : Submodule R A}
    (hc : Commute B C) (hB : ∀ r, m < r → B^r = 0) (hC : ∀ r, n < r → C^r = 0) :
    (B+C)^(m+n) = B^m * C^n := by
  rw [hc.add_pow, Finset.sum_eq_single m]
  · have pos := Nat.choose_pos (show m ≤ m+n by omega)
    rw [show m+n-m = n by omega]
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have cast (a : ℕ) : (a.succ : Submodule R A) = 1 := by
      induction a with
      | zero => simp
      | succ _ ih =>
        rw [Nat.cast_succ, ih]
        rw [Submodule.add_eq_sup, sup_idem]
    rw [e, cast, mul_one]
  · intro r _ hr
    rcases lt_or_gt_of_ne hr with h|h
    · rw [hC _ (by omega), mul_zero, zero_mul]
    · rw [hB r h, zero_mul, zero_mul]
  · simp

private lemma prod_le_swap (i : M →ₗ[R] N) (j : P →ₗ[R] N) :
    (ι R ∘ₗ i).range * (ι R ∘ₗ j).range ≤ (ι R ∘ₗ j).range * (ι R ∘ₗ i).range := by
  rw [Submodule.mul_le]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap (i x) (j y))]
  exact neg_mem (Submodule.mul_mem_mul ⟨y,rfl⟩ ⟨x,rfl⟩)

lemma image_pow (i : M →ₗ[R] N) (m : ℕ) :
    (ι R ∘ₗ i).range ^ m =
      (⋀[R]^m M).map (ExteriorAlgebra.map i).toLinearMap := by
  unfold exteriorPower
  rw [Submodule.map_pow, ← LinearMap.range_comp]
  have e : ι R ∘ₗ i = (ExteriorAlgebra.map i).toLinearMap ∘ₗ ι R := by
    ext x; simp
  rw [e]

lemma image_pow_zero (hi : HasRank R M m) (i : M →ₗ[R] N) (n : ℕ) (hn : m < n) :
    (ι R ∘ₗ i).range ^ n = 0 := by
  rw [image_pow]
  have := hi.exterior_subsingleton hn
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  have e : (⟨x,hx⟩ : ⋀[R]^n M) = 0 := Subsingleton.elim ..
  rw [show x = 0 from congrArg Subtype.val e, map_zero]
  exact zero_mem _

lemma mulMap_surjective (hM : HasRank R M m) (hP : HasRank R P n)
    {i : M →ₗ[R] N} {j : P →ₗ[R] N} (hij : i.range ⊔ j.range = ⊤) :
    Function.Surjective (mulMap m n i j) := by
  have e : ⋀[R]^(m+n) N ≤
      (mulMap m n i j).range.map (⋀[R]^(m+n) N).subtype := by
    have h : (ι R ∘ₗ i).range + (ι R ∘ₗ j).range = (ι R).range := by
      rw [LinearMap.range_comp, LinearMap.range_comp,
        Submodule.add_eq_sup, ← Submodule.map_sup, hij, Submodule.map_top]
    have hc : Commute (ι R ∘ₗ i).range (ι R ∘ₗ j).range :=
      le_antisymm (prod_le_swap i j) (prod_le_swap j i)
    conv_lhs =>
      unfold exteriorPower
      rw [← h, expand hc (image_pow_zero hM i) (image_pow_zero hP j),
        image_pow, image_pow]
    rw [Submodule.mul_le]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    let a : ⋀[R]^m M := ⟨x,hx⟩
    let b : ⋀[R]^n P := ⟨y,hy⟩
    exact ⟨_, ⟨a ⊗ₜ b,rfl⟩, by
      rw [Submodule.subtype_apply, mulMap_tmul, mul_val, map_val, map_val]; rfl⟩
  intro z
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := e z.2
  exact ⟨x,Subtype.ext hx⟩

end OAI.NumberTheory.Langlands.Exterior
end

/-!
# Canonical determinant multiplicativity for short exact sequences

`Exterior.SES m n i q`: exact sequence of projective modules of
outer ranks `m`, `n`. `SES.det` goes left tensor right → middle.
`SES.det_tmul` on wedges via arbitrary exterior lift.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Exterior

open Function
open scoped TensorProduct

variable {R M N P : Type} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {m n : ℕ}

section Annihilator

open ExteriorAlgebra

private lemma annihilate_replace (i : M →ₗ[R] N) (z : ExteriorAlgebra R N)
    (hz : ∀ a, z * ι R (i a) = 0)
    {v v' : Fin n → N} (h : ∀ j, v j - v' j ∈ i.range) :
    z * ιMulti R n v = z * ιMulti R n v' := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,ha⟩ := h 0
    have e : z * ι R (v 0) = z * ι R (v' 0) := by
      rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← ha, hz]
    rw [ιMulti_succ_apply, ιMulti_succ_apply, ← mul_assoc, e, ← mul_assoc z]
    apply ih _ _ (fun j => h j.succ)
    intro b
    rw [mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ (i b)), mul_neg,
      ← mul_assoc, hz, zero_mul, neg_zero]
lemma top_annihilate (hM : HasRank R M m) (i : M →ₗ[R] N)
    (x : ⋀[R]^m M) (a : M) :
    (map m i x).val * ι R (i a) = 0 := by
  change _ ∈ (0 : Submodule R (ExteriorAlgebra R N))
  rw [← image_pow_zero hM i (m+1) (Nat.lt_succ_self _), pow_succ, image_pow, map_val]
  exact Submodule.mul_mem_mul ⟨_,x.2,rfl⟩ ⟨a,rfl⟩

lemma mul_replace (hM : HasRank R M m) (i : M →ₗ[R] N)
    (x : ⋀[R]^m M) {v v' : Fin n → N} (h : ∀ j, v j - v' j ∈ i.range) :
    mul (map m i x) (exteriorPower.ιMulti R n v) =
      mul (map m i x) (exteriorPower.ιMulti R n v') :=
  Subtype.ext (annihilate_replace i _ (top_annihilate hM i x) h)

end Annihilator

/-- Short exact sequence of vector bundles of constant ranks. -/
structure SES (m n : ℕ) (i : M →ₗ[R] N) (q : N →ₗ[R] P) : Prop where
  left : HasRank R M m
  right : HasRank R P n
  exact : Exact i q
  inj : Injective i
  surj : Surjective q

namespace SES

variable {i : M →ₗ[R] N} {q : N →ₗ[R] P}

lemma middle (h : SES m n i q) : HasRank R N (m+n) :=
  h.left.of_exact h.right h.exact h.inj h.surj

open exteriorPower (ιMulti)
private lemma exists_det (h : SES m n i q) :
    ∃ d : (↥(⋀[R]^m M) ⊗[R] ↥(⋀[R]^n P)) ≃ₗ[R] ⋀[R]^(m+n) N,
      ∀ x y, d (x ⊗ₜ map n q y) = mul (map m i x) y := by
  have := h.right.projective
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id h.surj
  have mem (x : N) : s (q x) - x ∈ i.range :=
    (h.exact _).mp (by rw [map_sub, show q (s (q x)) = q x from DFunLike.congr_fun hs _, sub_self])
  have span : i.range ⊔ s.range = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [show x = -(s (q x) - x) + s (q x) by simp]
    exact Submodule.add_mem_sup (neg_mem (mem x)) ⟨_,rfl⟩
  have sur := mulMap_surjective h.left h.right span
  have inj := (h.left.det.tensor h.right.det).injective_of_surjective h.middle.det sur
  refine ⟨LinearEquiv.ofBijective _ ⟨inj,sur⟩, fun x y => ?_⟩
  change mulMap _ _ i s _ = _
  rw [mulMap_tmul]
  induction y using induction with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | smul _ _ ha => simp [ha]
  | pure v =>
    rw [map_ιMulti, map_ιMulti]
    exact mul_replace h.left i x (fun j => mem (v j))
/-- Canonical determinant isomorphism. -/
@[no_expose] def det (h : SES m n i q) :
    (↥(⋀[R]^m M) ⊗[R] ↥(⋀[R]^n P)) ≃ₗ[R] ⋀[R]^(m+n) N :=
  h.exists_det.choose

@[simp]
lemma det_tmul (h : SES m n i q) (x : ⋀[R]^m M) (y : ⋀[R]^n N) :
    h.det (x ⊗ₜ map n q y) = mul (map m i x) y :=
  h.exists_det.choose_spec x y

lemma det_ιMulti (h : SES m n i q) (v : Fin m → M) (w : Fin n → N) :
    h.det (ιMulti R m v ⊗ₜ ιMulti R n (q ∘ w)) =
      ιMulti R _ (Fin.append (i ∘ v) w) := by
  rw [← map_ιMulti, det_tmul, map_ιMulti, mul_ιMulti]
lemma naturality (h : SES m n i q) {S M' N' P' : Type} [CommRing S]
    [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
    [AddCommGroup P'] [Module S P']
    {i' : M' →ₗ[S] N'} {q' : N' →ₗ[S] P'} (h' : SES m n i' q')
    {σ : R →+* S} (a : M →ₛₗ[σ] M') (b : N →ₛₗ[σ] N') (c : P →ₛₗ[σ] P')
    (hi : ∀ x, i' (a x) = b (i x)) (hq : ∀ y, q' (b y) = c (q y))
    (x : ⋀[R]^m M) (z : ⋀[R]^n P) :
    h'.det (map m a x ⊗ₜ map n c z) = map (m+n) b (h.det (x ⊗ₜ z)) := by
  obtain ⟨y,rfl⟩ : ∃ y, map n q y = z :=
    by rw [map_linear]; exact exteriorPower.map_surjective h.surj z
  have e : map m i' (map m a x) = map m b (map m i x) := by
    rw [← LinearMap.comp_apply, ← map_comp, ← LinearMap.comp_apply (map m b), ← map_comp,
      show i'.comp a = b.comp i by exact LinearMap.ext hi]
  have e' : map n q' (map n b y) = map n c (map n q y) := by
    rw [← LinearMap.comp_apply, ← map_comp, ← LinearMap.comp_apply (map n c), ← map_comp,
      show q'.comp b = c.comp q by exact LinearMap.ext hq]
  rw [← e', det_tmul, det_tmul, map_mul, e]

end SES
end OAI.NumberTheory.Langlands.Exterior
end
end
