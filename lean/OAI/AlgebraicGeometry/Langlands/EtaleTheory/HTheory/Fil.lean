module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BaseChange

/-!
# Coefficient extension with filtration

`extendSL`: extend a semilinear map to a linear map.
`filScalar`, `filTensor`: tensor filtrations generated additively by pure
tensors. Intended when the filtration of the second factor is nonnegatively
indexed, with everything in Fil⁰. No finiteness assumptions.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open scoped TensorProduct

variable {K B : Type} [Field K] [Field B] [Algebra K B]
variable {M N : Type*}
  [AddCommGroup M] [Module K M]
  [AddCommGroup N]

def extendSL [Module B N] (f : M →ₛₗ[algebraMap K B] N) : B ⊗[K] M →ₗ[B] N :=
  let g : B →ₛₗ[algebraMap K B] M →ₛₗ[algebraMap K B] N :=
    { toFun := fun b => b • f
      map_add' := by intros; apply add_smul
      map_smul' := by
        intro k b
        exact (congrArg (· • f) (Algebra.smul_def k b)).trans (mul_smul _ _ _) }
  { TensorProduct.lift g with
    map_smul' := by
      intro b z
      change TensorProduct.lift g (b • z) = b • TensorProduct.lift g z
      induction z with
      | add _ _ h h' => rw [smul_add, map_add, map_add, h, h', smul_add]
      | tmul b' x =>
        rw [TensorProduct.smul_tmul', smul_eq_mul,
          TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        exact mul_smul b b' (f x) }

@[simp]
lemma extendSL_tmul [Module B N] (f : M →ₛₗ[algebraMap K B] N) (b : B) (x : M) :
    extendSL f (b ⊗ₜ x) = b • f x := rfl

def filScalar (K : Type) [Field K] [Algebra K B]
    (U : ℤ → AddSubgroup B) (M : Type*) [AddCommGroup M] [Module K M] (r : ℤ) :
    AddSubgroup (B ⊗[K] M) :=
  AddSubgroup.closure {z | ∃ b ∈ U r, ∃ x, z = b ⊗ₜ x}

def filTensor (U : ℤ → AddSubgroup B) (F : ℕ → Submodule K M) (r : ℤ) :
    AddSubgroup (B ⊗[K] M) :=
  AddSubgroup.closure {z | ∃ a : ℕ, ∃ b ∈ U (r - a), ∃ x ∈ F a, z = b ⊗ₜ x}

private lemma closure_induction {G : Type*} [AddCommGroup G] (s : Set G)
    (neg : ∀ x ∈ s, -x ∈ s) (p : G → Prop)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (gen : ∀ x ∈ s, p x) {z} (hz : z ∈ AddSubgroup.closure s) : p z := by
  refine And.left (AddSubgroup.closure_induction (p := fun x _ => p x ∧ p (-x)) ?_ ?_ ?_ ?_ hz)
  · exact fun x hx => ⟨gen x hx, gen _ (neg x hx)⟩
  · rw [neg_zero]; exact ⟨zero, zero⟩
  · intro x y _ _ h h'
    rw [neg_add]
    exact ⟨add _ _ h.1 h'.1, add _ _ h.2 h'.2⟩
  · intro x _ h; rw [neg_neg]; exact h.symm

variable {U : ℤ → AddSubgroup B} {r : ℤ} {b : B} {z : B ⊗[K] M}

lemma tmul_filScalar (hb : b ∈ U r) (x : M) : b ⊗ₜ x ∈ filScalar K U M r :=
  AddSubgroup.subset_closure ⟨b, hb, x, rfl⟩

@[elab_as_elim]
lemma filScalar_induction {motive : B ⊗[K] M → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (tmul : ∀ b ∈ U r, ∀ x, motive (b ⊗ₜ x))
    (hz : z ∈ filScalar K U M r) : motive z := by
  refine closure_induction _ ?_ motive zero add ?_ hz
  · rintro _ ⟨b, hb, x, rfl⟩
    exact ⟨-b, neg_mem hb, x, by rw [TensorProduct.neg_tmul]⟩
  · rintro _ ⟨b, hb, x, rfl⟩; exact tmul b hb x

variable {F : ℕ → Submodule K M}

lemma tmul_filTensor {a : ℕ} {x : M} (hb : b ∈ U (r - a)) (hx : x ∈ F a) :
    b ⊗ₜ x ∈ filTensor U F r :=
  AddSubgroup.subset_closure ⟨a, b, hb, x, hx, rfl⟩

@[elab_as_elim]
lemma filTensor_induction {motive : B ⊗[K] M → Prop}
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (tmul : ∀ a : ℕ, ∀ b ∈ U (r - a), ∀ x ∈ F a, motive (b ⊗ₜ x))
    (hz : z ∈ filTensor U F r) : motive z := by
  refine closure_induction _ ?_ motive zero add ?_ hz
  · rintro _ ⟨a, b, hb, x, hx, rfl⟩
    exact ⟨a, -b, neg_mem hb, x, hx, by rw [TensorProduct.neg_tmul]⟩
  · rintro _ ⟨a, b, hb, x, hx, rfl⟩; exact tmul a b hb x hx

lemma baseChange_filScalar [Module K N] (f : M →ₗ[K] N)
    (hz : z ∈ filScalar K U M r) : f.baseChange B z ∈ filScalar K U N r := by
  refine filScalar_induction ?_ ?_ ?_ hz
  · rw [map_zero]; apply zero_mem
  · intro x y h h'
    rw [map_add]
    exact add_mem h h'
  · intro b hb x
    rw [LinearMap.baseChange_tmul]
    exact tmul_filScalar hb _

lemma baseChange_filTensor [Module K N] {G : ℕ → Submodule K N} (f : M →ₗ[K] N)
    (hf : ∀ a, ∀ x ∈ F a, f x ∈ G a)
    (hz : z ∈ filTensor U F r) : f.baseChange B z ∈ filTensor U G r := by
  refine filTensor_induction ?_ ?_ ?_ hz
  · rw [map_zero]; apply zero_mem
  · intro x y h h'
    rw [map_add]
    exact add_mem h h'
  · intro a b hb x hx
    rw [LinearMap.baseChange_tmul]
    exact tmul_filTensor hb (hf a x hx)

/-- Filtration on coefficient ring. No topology needed. -/
structure CoeffFil (U : ℤ → AddSubgroup B) : Prop where
  anti : Antitone U
  one : 1 ∈ U 0
  mul {r s : ℤ} {x y : B} : x ∈ U r → y ∈ U s → x*y ∈ U (r + s)

namespace CoeffFil

variable (h : CoeffFil U)
include h

lemma pow (hb : b ∈ U r) (d : ℕ) : b^d ∈ U (r*d) := by
  induction d with
  | zero => simpa using h.one
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact h.mul ih hb

variable {s : ℤ}

lemma smul (hb : b ∈ U r) (hz : z ∈ filScalar K U M s) :
    b • z ∈ filScalar K U M (r + s) := by
  refine filScalar_induction ?_ ?_ ?_ hz
  · rw [smul_zero]; apply zero_mem
  · intro x y h h'
    rw [smul_add]; exact add_mem h h'
  · intro b' hb' x
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    exact tmul_filScalar (h.mul hb hb') _

lemma bilin [Module K N] {P : Type*} [AddCommGroup P] [Module K P]
    (f : M →ₗ[K] N →ₗ[K] P) {w}
    (hz : z ∈ filScalar K U M r) (hw : w ∈ filScalar K U N s) :
    baseChange₂ B f z w ∈ filScalar K U P (r + s) := by
  refine filScalar_induction ?_ ?_ ?_ hz
  · rw [map_zero]; exact zero_mem _
  · intro x y h h'
    rw [map_add]; exact add_mem h h'
  intro b hb x
  refine filScalar_induction ?_ ?_ ?_ hw
  · rw [map_zero]; exact zero_mem _
  · intro x y h h'
    rw [map_add]; exact add_mem h h'
  · intro b' hb' y
    rw [baseChange₂_tmul]
    exact tmul_filScalar (h.mul hb hb') _

lemma form (φ : B ⊗[K] M →ₗ[B] B)
    (hφ : ∀ x : M, φ (1 ⊗ₜ x) ∈ U 0) (hz : z ∈ filScalar K U M r) :
    φ z ∈ U r := by
  refine filScalar_induction ?_ ?_ ?_ hz
  · rw [map_zero]; exact zero_mem _
  · intro x y h h'
    rw [map_add]; exact add_mem h h'
  · intro b hb x
    rw [show b ⊗ₜ[K] x = b • (1 ⊗ₜ x) from by rw [TensorProduct.smul_tmul',
      smul_eq_mul, mul_one], map_smul]
    simpa using h.mul hb (hφ x)

lemma extend {R : Type} [Field R] [Algebra R B] [Module R N] (f : M →ₛₗ[algebraMap K B] B ⊗[R] N)
    (hf : ∀ a, ∀ x ∈ F a, f x ∈ filScalar R U N a)
    (hz : z ∈ filTensor U F r) :
    extendSL f z ∈ filScalar R U N r := by
  refine filTensor_induction ?_ ?_ ?_ hz
  · rw [map_zero]; exact zero_mem _
  · intro x y h h'
    rw [map_add]; exact add_mem h h'
  · intro a b hb x hx
    rw [extendSL_tmul]
    simpa using h.smul hb (hf a x hx)

end CoeffFil
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
