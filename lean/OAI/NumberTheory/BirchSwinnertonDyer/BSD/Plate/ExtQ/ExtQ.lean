module
public import Mathlib.Algebra.Module.Rat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC.BC
public import Mathlib.Algebra.Algebra.Rat

/-!
# Scalar extension calculus for rational vector spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Module Function

namespace ExtQ

variable (k : Type) [Field k] [CharZero k]
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
  {X : Type} [AddCommGroup X] [Module ℚ X]
  {Y : Type} [AddCommGroup Y] [Module ℚ Y]
  {Z : Type} [AddCommGroup Z] [Module ℚ Z]

/-- Rational inclusion. -/
def emb : V →ₗ[ℚ] k ⊗[ℚ] V := mk ℚ k V 1

theorem emb_injective : Injective (emb (V := V) k) := BC.one_tmul_injective ℚ k

theorem emb_mem {p : Submodule ℚ V} {x : V} : emb k x ∈ p.baseChange k ↔ x ∈ p :=
  BC.one_tmul_mem k

@[simp] theorem baseChange_emb (f : V →ₗ[ℚ] W) (x : V) :
    f.baseChange k (emb k x) = emb k (f x) :=
  LinearMap.baseChange_tmul _ _ _

theorem tmul_eq_smul_emb (a : k) (x : V) : a ⊗ₜ[ℚ] x = a • emb k x := by
  change _ = a • (1 ⊗ₜ x)
  rw [smul_tmul', smul_eq_mul, mul_one]

abbrev aug : k ⊗[ℚ] ℚ ≃ₗ[k] k := BC.line ℚ k

@[simp] theorem aug_emb (x : ℚ) : aug k (emb k x) = x := by
  rw [show emb k x = 1 ⊗ₜ x from rfl, BC.line_tmul]
  simp

@[simp] theorem row_emb (f : V →ₗ[ℚ] ℚ) (x : V) : BC.row f (emb k x) = f x := by
  simp [BC.row]

variable {k} in
@[elab_as_elim]
theorem induction_emb {motive : k ⊗[ℚ] V → Prop} (x : k ⊗[ℚ] V)
    (emb : ∀ x : V, motive (emb k x))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (a : k) x, motive x → motive (a • x)) : motive x := by
  induction x with
  | tmul => rw [tmul_eq_smul_emb]; exact smul _ _ (emb _)
  | add x y hx hy => exact add _ _ hx hy

variable (V W) in
/-- Tensor compatibility. -/
def cross : (k ⊗[ℚ] V) ⊗[k] (k ⊗[ℚ] W) ≃ₗ[k] k ⊗[ℚ] (V ⊗[ℚ] W) :=
  (AlgebraTensorModule.distribBaseChange ℚ k V W).symm

/-- Extend a bilinear map to larger scalars. -/
def ext₂ (f : V →ₗ[ℚ] W →ₗ[ℚ] X) :
    k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W →ₗ[k] k ⊗[ℚ] X :=
  curry ((lift f).baseChange k ∘ₗ (cross k V W).toLinearMap)

@[simp] theorem ext₂_tmul (f : V →ₗ[ℚ] W →ₗ[ℚ] X) (a b : k) (x : V) (y : W) :
    ext₂ k f (a ⊗ₜ x) (b ⊗ₜ y) = (a*b) ⊗ₜ f x y := by
  simp [ext₂, cross, AlgebraTensorModule.distribBaseChange_symm_tmul]

@[simp] theorem ext₂_emb (f : V →ₗ[ℚ] W →ₗ[ℚ] X) (x : V) (y : W) :
    ext₂ k f (emb k x) (emb k y) = emb k (f x y) := by simp [emb]

/-- Pairing into the extended tensor product. -/
def pair : k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W →ₗ[k] k ⊗[ℚ] (V ⊗[ℚ] W) :=
  ext₂ k (mk ..)

@[simp] theorem pair_tmul (a b : k) (x : V) (y : W) :
    pair k (a ⊗ₜ x) (b ⊗ₜ y) = (a*b) ⊗ₜ (x ⊗ₜ y) :=
  ext₂_tmul k _ _ _ _ _

@[simp] theorem pair_emb (x : V) (y : W) :
    pair k (emb k x) (emb k y) = emb k (x ⊗ₜ y) :=
  ext₂_emb k _ _ _

variable {k}

@[simp] theorem cross_tmul (x : k ⊗[ℚ] V) (y : k ⊗[ℚ] W) :
    cross k V W (x ⊗ₜ y) = pair k x y := by
  have : lift (mk ℚ V W) = LinearMap.id := by ext; simp
  simp [pair, ext₂, this]


@[simp] theorem cross_symm_pair (x : k ⊗[ℚ] V) (y : k ⊗[ℚ] W) :
    (cross k V W).symm (pair k x y) = x ⊗ₜ y := by simp [←cross_tmul]

@[elab_as_elim]
theorem induction_pair {motive : k ⊗[ℚ] (V ⊗[ℚ] W) → Prop} (x : k ⊗[ℚ] (V ⊗[ℚ] W))
    (pair : ∀ x y, motive (pair k x y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  obtain ⟨x,rfl⟩ := (cross k V W).surjective x
  induction x with
  | tmul => rw [cross_tmul]; exact pair _ _
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

theorem lift_pair (f : V →ₗ[ℚ] W →ₗ[ℚ] X) (x : k ⊗[ℚ] V) (y : k ⊗[ℚ] W) :
    (lift f).baseChange k (pair k x y) = ext₂ k f x y := by simp [ext₂]

theorem map_pair (f : V →ₗ[ℚ] X) (g : W →ₗ[ℚ] Y) (x : k ⊗[ℚ] V) (y : k ⊗[ℚ] W) :
    (map f g).baseChange k (pair k x y) = pair k (f.baseChange k x) (g.baseChange k y) := by
  induction x using induction_emb <;> simp [*]
  induction y using induction_emb <;> simp [*]

theorem ext₂_nat (f : V →ₗ[ℚ] W →ₗ[ℚ] X) {U : Type} [AddCommGroup U] [Module ℚ U]
    (g : Y →ₗ[ℚ] Z →ₗ[ℚ] U)
    (a : V →ₗ[ℚ] Y) (b : W →ₗ[ℚ] Z) (c : X →ₗ[ℚ] U)
    (h : ∀ x y, c (f x y) = g (a x) (b y)) (x : k ⊗[ℚ] V) (y : k ⊗[ℚ] W) :
    c.baseChange k (ext₂ k f x y) = ext₂ k g (a.baseChange k x) (b.baseChange k y) := by
  induction x using induction_emb <;> simp [*]
  induction y using induction_emb <;> simp [*]

/-! ## Further scalar extension -/

variable (k) (K : Type) [Field K] [CharZero K]

/-- Iterating. -/
def tower [Algebra k K] : K ⊗[k] (k ⊗[ℚ] V) ≃ₗ[K] K ⊗[ℚ] V :=
  AlgebraTensorModule.cancelBaseChange ℚ k K K V

@[simp] theorem tower_symm_emb [Algebra k K] (x : V) :
    (tower k K).symm (emb K x) = 1 ⊗ₜ emb k x :=
  AlgebraTensorModule.cancelBaseChange_symm_tmul ..

variable {k K} (σ : k →+* K)

/-- Apply `σ` to coordinates. -/
def changeV : k ⊗[ℚ] V →ₛₗ[σ] K ⊗[ℚ] V := by
  letI := σ.toAlgebra
  refine {
    toFun := fun x => tower k K (1 ⊗ₜ x)
    map_add' := by simp [tmul_add]
    map_smul' := fun a x => ?_ }
  rw [←map_smul, tmul_smul, smul_tmul', Algebra.smul_def, smul_tmul']
  rfl

theorem changeV_eq (x : k ⊗[ℚ] V) :
    letI := σ.toAlgebra
    changeV σ x = tower k K (1 ⊗ₜ x) := rfl

theorem changeV_algebraMap [Algebra k K] (x : k ⊗[ℚ] V) :
    changeV (algebraMap k K) x = tower k K (1 ⊗ₜ x) := by
  rw [changeV_eq, toAlgebra_algebraMap]

theorem changeV_injective : Injective (changeV (V := V) σ) := by
  let := σ.toAlgebra
  exact (tower k K).injective.comp (BC.one_tmul_injective k K)

@[simp] theorem changeV_emb (x : V) : changeV σ (emb k x) = emb K x := by
  let := σ.toAlgebra
  apply (tower k K).symm.injective
  rw [changeV_eq, LinearEquiv.symm_apply_apply, tower_symm_emb]

@[simp] theorem changeV_tmul (a : k) (x : V) :
    changeV σ (a ⊗ₜ x) = σ a ⊗ₜ x := by simp [tmul_eq_smul_emb]

@[elab_as_elim]
theorem induction_changeV {motive : K ⊗[ℚ] V → Prop} (x : K ⊗[ℚ] V)
    (changeV : ∀ x, motive (changeV σ x))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (a : K) x, motive x → motive (a • x)) : motive x :=
  induction_emb x (fun x => by simpa using changeV (emb k x)) add smul

theorem changeV_baseChange (f : V →ₗ[ℚ] W) (x : k ⊗[ℚ] V) :
    changeV σ (f.baseChange k x) = f.baseChange K (changeV σ x) := by
  induction x <;> simp [*]

theorem changeV_ext₂ (f : V →ₗ[ℚ] W →ₗ[ℚ] X)
    (x : k ⊗[ℚ] V) (y : k ⊗[ℚ] W) :
    changeV σ (ext₂ k f x y) = ext₂ K f (changeV σ x) (changeV σ y) := by
  induction x <;> simp [*]
  induction y <;> simp [*]

theorem changeV_pair (x : k ⊗[ℚ] V) (y : k ⊗[ℚ] W) :
    changeV σ (pair k x y) = pair K (changeV σ x) (changeV σ y) :=
  changeV_ext₂ σ _ x y

@[simp] theorem aug_changeV (x : k ⊗[ℚ] ℚ) : aug K (changeV σ x) = σ (aug k x) := by
  induction x using induction_emb <;> simp [*]

@[simp] theorem row_changeV (f : V →ₗ[ℚ] ℚ) (x : k ⊗[ℚ] V) :
    BC.row f (changeV σ x) = σ (BC.row f x) := by
  induction x using induction_emb <;> simp [*]

theorem changeV_comp {L : Type} [Field L] [CharZero L] (τ : K →+* L) (x : k ⊗[ℚ] V) :
    changeV τ (changeV σ x) = changeV (τ.comp σ) x := by
  induction x <;> simp [*]

@[simp] theorem changeV_id (x : k ⊗[ℚ] V) : changeV (RingHom.id k) x = x := by
  induction x <;> simp [*]

/-- Transport linear maps by further scalar extension. -/
def changeL (f : k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W) :
    K ⊗[ℚ] V →ₗ[K] K ⊗[ℚ] W :=
  letI := σ.toAlgebra
  (tower k K).toLinearMap ∘ₗ f.baseChange K ∘ₗ (tower k K).symm.toLinearMap

theorem changeL_algebraMap [Algebra k K] (f : k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W) :
    changeL (algebraMap k K) f =
      (tower k K).toLinearMap ∘ₗ f.baseChange K ∘ₗ (tower k K).symm.toLinearMap := by
  exact congrArg
    (fun _ : Algebra k K => (tower k K).toLinearMap ∘ₗ f.baseChange K ∘ₗ (tower k K).symm.toLinearMap)
    toAlgebra_algebraMap

@[simp] theorem changeL_changeV (f : k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W) (x : k ⊗[ℚ] V) :
    changeL σ f (changeV σ x) = changeV σ (f x) := by
  simp [changeL, changeV_eq]

theorem changeV_ext {M : Type} [AddCommGroup M] [Module K M]
    {f g : K ⊗[ℚ] V →ₗ[K] M}
    (h : ∀ x, f (changeV σ x) = g (changeV σ x)) : f = g := by
  apply BC.hom_ext
  intro x
  change f (emb K x) = g (emb K x)
  simpa using h (emb k x)

variable (f : k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W)

theorem changeL_injective : Injective (changeL (V := V) (W := W) σ) :=
  fun _ _ h => LinearMap.ext fun x => changeV_injective σ <|
    by rw [←changeL_changeV, ←changeL_changeV, h]

theorem changeL_baseChange (f : V →ₗ[ℚ] W) :
    changeL σ (f.baseChange k) = f.baseChange K := by
  apply changeV_ext σ
  simp [changeV_baseChange]

theorem changeL_emb (x : V) :
    changeL σ f (emb K x) = changeV σ (f (emb k x)) := by
  rw [←changeL_changeV, changeV_emb]

@[simp] theorem changeL_comp (g : k ⊗[ℚ] X →ₗ[k] k ⊗[ℚ] V) :
    changeL σ (f ∘ₗ g) = changeL σ f ∘ₗ changeL σ g := by
  apply changeV_ext σ; simp

@[simp] theorem changeL_add (g : k ⊗[ℚ] V →ₗ[k] k ⊗[ℚ] W) :
    changeL σ (f+g) = changeL σ f + changeL σ g := by
  apply changeV_ext σ; simp

@[simp] theorem changeL_smul (a : k) : changeL σ (a • f) = σ a • changeL σ f := by
  apply changeV_ext σ; simp

@[simp] theorem changeL_zero : changeL (V := V) (W := W) σ 0 = 0 := by
  apply changeV_ext σ; simp

@[simp] theorem changeL_id :
    changeL (V := V) σ LinearMap.id = LinearMap.id := by
  apply changeV_ext σ; simp

@[simp] theorem changeL_one :
    changeL σ (1 : End k (k ⊗[ℚ] V)) = 1 := changeL_id σ

@[simp] theorem changeL_mul (f g : End k (k ⊗[ℚ] V)) :
    changeL σ (f*g) = changeL σ f * changeL σ g := changeL_comp σ f g

/-- Transport subspaces by further scalar extension. -/
def changeS (p : Submodule k (k ⊗[ℚ] V)) : Submodule K (K ⊗[ℚ] V) :=
  letI := σ.toAlgebra
  (p.baseChange K).map (tower k K).toLinearMap

theorem changeS_algebraMap [Algebra k K] (p : Submodule k (k ⊗[ℚ] V)) :
    changeS (algebraMap k K) p = (p.baseChange K).map (tower k K).toLinearMap :=
  congrArg (fun _ : Algebra k K => (p.baseChange K).map (tower k K).toLinearMap)
    toAlgebra_algebraMap

variable (p : Submodule k (k ⊗[ℚ] V))

@[simp] theorem changeV_mem (x : k ⊗[ℚ] V) :
    changeV σ x ∈ changeS σ p ↔ x ∈ p := by
  let := σ.toAlgebra
  simp [changeV_eq, changeS, Submodule.map_equiv_eq_comap_symm, BC.one_tmul_mem]

theorem changeS_le {q : Submodule K (K ⊗[ℚ] V)} :
    changeS σ p ≤ q ↔ ∀ x ∈ p, changeV σ x ∈ q := by
  let := σ.toAlgebra
  rw [changeS, Submodule.map_le_iff_le_comap, BC.bc_le]
  rfl

theorem changeS_le_changeS (q : Submodule k (k ⊗[ℚ] V)) :
    changeS σ p ≤ changeS σ q ↔ p ≤ q := by
  rw [changeS_le]
  simp only [changeV_mem]
  exact ⟨fun h x => h x, fun h _ hx => h hx⟩

theorem changeS_map : changeS σ (p.map f) = (changeS σ p).map (changeL σ f) := by
  apply le_antisymm
  · rw [changeS_le]; rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, (changeV_mem ..).mpr hx, changeL_changeV ..⟩
  · rw [Submodule.map_le_iff_le_comap, changeS_le]
    intro x hx
    rw [Submodule.mem_comap, changeL_changeV, changeV_mem]
    exact ⟨_,hx,rfl⟩

theorem changeS_comap (q : Submodule k (k ⊗[ℚ] W)) :
    changeS σ (q.comap f) = (changeS σ q).comap (changeL σ f) := by
  let := σ.toAlgebra
  ext
  simp [changeS, Submodule.map_equiv_eq_comap_symm, changeL, BC.bc_comap]

@[simp] theorem changeS_bot : changeS (V := V) σ ⊥ = ⊥ := by simp [changeS]

@[simp] theorem changeS_top : changeS (V := V) σ ⊤ = ⊤ := by
  simp [changeS]

theorem changeS_ker : changeS σ (LinearMap.ker f) = LinearMap.ker (changeL σ f) := by
  rw [LinearMap.ker, changeS_comap, changeS_bot]
  rfl

theorem changeS_range : changeS σ (LinearMap.range f) = LinearMap.range (changeL σ f) := by
  rw [LinearMap.range_eq_map, changeS_map, changeS_top, LinearMap.range_eq_map]

theorem changeS_baseChange (p : Submodule ℚ V) :
    changeS σ (p.baseChange k) = p.baseChange K := by
  rw [←BC.range_bc_subtype, changeS_range, changeL_baseChange, BC.range_bc_subtype]

theorem changeS_inf (q : Submodule k (k ⊗[ℚ] V)) :
    changeS σ (p ⊓ q) = changeS σ p ⊓ changeS σ q := by
  simp [changeS, BC.bc_inf, Submodule.map_equiv_eq_comap_symm, Submodule.comap_inf]

theorem changeS_iInf {ι : Sort*} (p : ι → Submodule k (k ⊗[ℚ] V)) :
    changeS σ (⨅ i, p i) = ⨅ i, changeS σ (p i) := by
  simp [changeS, BC.bc_iInf, Submodule.map_equiv_eq_comap_symm, Submodule.comap_iInf]

end ExtQ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
