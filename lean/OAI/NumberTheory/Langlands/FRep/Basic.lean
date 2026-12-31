module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
## Basic representation operations on actions, dimensions and characters
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

variable (f : H →* G) (χ : G →* k)

/-! ### Action formulas

Usually rfl suffices; these are also provided as rewrite rules. Not global simp, as
sometimes you need to match the representation argument.
-/

theorem ρ_comp (h : H) : (X.comp f).ρ h = X.ρ (f h) := rfl

theorem ρ_prod (g : G) : (X.prod Y).ρ g = (X.ρ g).prodMap (Y.ρ g) := rfl

theorem ρ_pi_apply {ι : Type} [Finite ι] (X : ι → FRep k G) (g : G)
    (x : pi X) (i : ι) : ((pi X).ρ g x) i = (X i).ρ g (x i) := rfl

theorem ρ_tensor (g : G) :
    (X.tensor Y).ρ g = TensorProduct.map (X.ρ g) (Y.ρ g) := rfl

theorem ρ_dual (g : G) : X.dual.ρ g = Module.Dual.transpose (X.ρ g⁻¹) := rfl

theorem ρ_linHom_apply (g : G) (x : X →ₗ[k] Y) :
    (X.linHom Y).ρ g x = Y.ρ g ∘ₗ x ∘ₗ X.ρ g⁻¹ := rfl

theorem ρ_one (g : G) : (1 : FRep k G).ρ g = 1 := rfl

theorem ρ_twist (g : G) : (X.twist χ).ρ g = χ g • X.ρ g := rfl

theorem ρ_line_apply (g : G) (x : k) : (line χ).ρ g x = χ g * x := rfl

/-! ### Iso invariance -/

section
variable {X Y} {U V : FRep k G}

/-- Transport Hom along isomorphisms. -/
def Equiv.homCongr (e : X.Equiv Y) (d : U.Equiv V) :
    X.Hom U ≃ₗ[k] Y.Hom V where
  toFun f := d.toIntertwiningMap.comp (f.comp e.symm.toIntertwiningMap)
  invFun f := d.symm.toIntertwiningMap.comp (f.comp e.toIntertwiningMap)
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp
  left_inv f := by ext; simp
  right_inv f := by ext; simp

theorem Iso.dim : X.Iso Y → X.dim = Y.dim
  | ⟨e⟩ => e.toLinearEquiv.finrank_eq

theorem Iso.homDim : X.Iso Y → U.Iso V → X.homDim U = Y.homDim V
  | ⟨e⟩, ⟨d⟩ => (Equiv.homCongr e d).finrank_eq

theorem Iso.char (h : X.Iso Y) : X.char = Y.char := by
  obtain ⟨e⟩ := h
  funext g
  unfold FRep.char
  rw [← e.conj_apply_self, LinearMap.trace_conj']

theorem Iso.det (h : X.Iso Y) : X.det = Y.det := by
  obtain ⟨e⟩ := h
  ext g
  change (X.ρ g).det = (Y.ρ g).det
  rw [← e.conj_apply_self]
  exact (LinearMap.det_conj _ _).symm

end

/-! ### Dimension -/

@[simp] theorem dim_comp : (X.comp f).dim = X.dim := rfl

@[simp] theorem dim_prod : (X.prod Y).dim = X.dim + Y.dim :=
  Module.finrank_prod

@[simp] theorem dim_pi {ι : Type} [Fintype ι] (X : ι → FRep k G) :
    (pi X).dim = ∑ i, (X i).dim :=
  Module.finrank_pi_fintype k

@[simp] theorem dim_tensor : (X.tensor Y).dim = X.dim * Y.dim :=
  Module.finrank_tensorProduct

@[simp] theorem dim_dual : X.dual.dim = X.dim :=
  Subspace.dual_finrank_eq

@[simp] theorem dim_twist : (X.twist χ).dim = X.dim := rfl

instance : Subsingleton (0 : FRep k G) := inferInstanceAs (Subsingleton Unit)

@[simp] theorem dim_zero : (0 : FRep k G).dim = 0 := Module.finrank_zero_iff.mpr inferInstance

@[simp] theorem dim_one : (1 : FRep k G).dim = 1 := Module.finrank_self _

@[simp] theorem dim_line : (line χ).dim = 1 := Module.finrank_self _

@[simp] theorem dim_copies (n : ℕ) : (X.copies n).dim = n * X.dim := by simp [copies]

theorem dim_pos_iff : 0 < X.dim ↔ Nontrivial X :=
  Module.finrank_pos_iff

theorem dim_eq_zero_iff : X.dim = 0 ↔ Subsingleton X := Module.finrank_zero_iff

@[simp] theorem iso_zero_iff : X.Iso 0 ↔ X.dim = 0 :=
  ⟨fun h => h.dim.trans dim_zero, fun h =>
    ⟨.mk (.ofFinrankEq _ _ (h.trans dim_zero.symm)) (fun _ => Subsingleton.elim ..)⟩⟩

theorem Embeds.dim_le {X Y : FRep k G} : X.Embeds Y → X.dim ≤ Y.dim
  | ⟨f, hf⟩ => LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hf

/-! ### Characters -/

@[simp] theorem char_one_group : X.char 1 = X.dim := by
  unfold char
  rw [map_one, LinearMap.trace_one]
  rfl

theorem char_mul_comm (g h : G) : X.char (g * h) = X.char (h * g) := by
  unfold char
  rw [map_mul X.ρ, map_mul X.ρ, LinearMap.trace_mul_comm]

theorem char_conj (g h : G) : X.char (g * h * g⁻¹) = X.char h := by
  rw [mul_assoc, char_mul_comm, mul_assoc, inv_mul_cancel, mul_one]

theorem char_conj' (g h : G) : X.char (g⁻¹ * h * g) = X.char h := by
  rw [char_mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

@[simp] theorem char_comp (h : H) : (X.comp f).char h = X.char (f h) := rfl

@[simp] theorem char_prod : (X.prod Y).char = X.char + Y.char :=
  funext fun g => LinearMap.trace_prodMap' (X.ρ g) (Y.ρ g)

@[simp] theorem char_tensor : (X.tensor Y).char = X.char * Y.char :=
  funext fun g => LinearMap.trace_tensorProduct' (X.ρ g) (Y.ρ g)

@[simp] theorem char_dual (g : G) : X.dual.char g = X.char g⁻¹ :=
  LinearMap.trace_transpose' (X.ρ g⁻¹)

@[simp] theorem char_one : (1 : FRep k G).char = 1 := by
  funext g
  change (1 : FRep k G).char 1 = 1
  rw [char_one_group, dim_one, Nat.cast_one]

@[simp] theorem char_zero : (0 : FRep k G).char = 0 := by
  funext g
  change (0 : FRep k G).char 1 = 0
  rw [char_one_group, dim_zero, Nat.cast_zero]

@[simp] theorem char_twist (g : G) : (X.twist χ).char g = χ g * X.char g :=
  map_smul (LinearMap.trace k X) (χ g) (X.ρ g)

@[simp] theorem char_line (g : G) : (line χ).char g = χ g := by simp [line]

private theorem trace_pi {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (f : ∀ i, V i →ₗ[k] V i) :
    LinearMap.trace k _ (LinearMap.pi (fun i => f i ∘ₗ LinearMap.proj i)) =
      ∑ i, LinearMap.trace k _ (f i) := by
  classical
  have : LinearMap.pi (fun i => f i ∘ₗ LinearMap.proj i) =
      ∑ i, LinearMap.single k V i ∘ₗ f i ∘ₗ LinearMap.proj i := by
    apply LinearMap.ext; intro x; funext i
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  congr 1; apply LinearMap.ext; intro x; simp

@[simp] theorem char_pi {ι : Type} [Fintype ι] (X : ι → FRep k G) :
    (pi X).char = ∑ i, (X i).char := by
  funext g
  rw [Finset.sum_apply]
  exact trace_pi (fun i => (X i).ρ g)

@[simp] theorem char_copies (n : ℕ) : (X.copies n).char = n • X.char := by simp [copies]

/-! ### Determinants -/

@[simp] theorem det_comp : (X.comp f).det = X.det.comp f := rfl

@[simp] theorem det_prod : (X.prod Y).det = X.det * Y.det :=
  MonoidHom.ext fun g => LinearMap.det_prodMap (X.ρ g) (Y.ρ g)

@[simp] theorem det_one : (1 : FRep k G).det = 1 := by
  ext g
  change (1 : FRep k G).det 1 = 1
  rw [map_one]

@[simp] theorem det_zero : (0 : FRep k G).det = 1 := by
  ext g
  change (0 : FRep k G).det 1 = 1
  rw [map_one]

@[simp] theorem det_twist : (X.twist χ).det = χ ^ X.dim * X.det := by
  ext g
  rw [MonoidHom.mul_apply, MonoidHom.pow_apply]
  exact LinearMap.det_smul _ _

@[simp] theorem det_line : (line χ).det = χ := by simp [line]

@[simp] theorem det_dual (g : G) : X.dual.det g = X.det g⁻¹ :=
  LinearMap.det_dualMap _

end OAI.NumberTheory.Langlands.FRep
