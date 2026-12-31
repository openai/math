module

public import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Fixed subspaces

For a subgroup, the dimension of invariants. For a normal subgroup the fixed space is
again a representation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G]
  (X Y : FRep k G) (S : Subgroup G)

/-- Space of invariants (as in `Representation.invariants` on restriction). -/
def fixedSubmodule : Submodule k X where
  carrier := {x | ∀ g : S, X.ρ g x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' _ _ hx g := by rw [map_smul, hx g]

@[simp] theorem mem_fixedSubmodule (x : X) :
    x ∈ X.fixedSubmodule S ↔ ∀ g ∈ S, X.ρ g x = x :=
  ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩

theorem fixedSubmodule_antitone : Antitone X.fixedSubmodule :=
  fun _ _ h _ hx g => hx ⟨g, h g.2⟩

theorem fixedSubmodule_eq_top :
    X.fixedSubmodule S = ⊤ ↔ S ≤ X.ρ.ker := by
  rw [eq_top_iff]
  constructor
  · intro h g hg
    change X.ρ g = 1
    ext x
    exact h (show x ∈ (⊤ : Submodule k X) from True.intro) ⟨g, hg⟩
  · intro h x _ g
    rw [show X.ρ g = 1 from h g.2]
    rfl

/-- Dimension of invariants. -/
def fixedDim : ℕ := Module.finrank k (X.fixedSubmodule S)

theorem fixedDim_le : X.fixedDim S ≤ X.dim :=
  (X.fixedSubmodule S).finrank_le

theorem fixedDim_eq_dim : X.fixedDim S = X.dim ↔ S ≤ X.ρ.ker := by
  rw [← fixedSubmodule_eq_top]
  refine ⟨fun h => Submodule.eq_top_of_finrank_eq h, fun h => ?_⟩
  rw [fixedDim, h, finrank_top]
  rfl

theorem fixedDim_antitone : Antitone X.fixedDim :=
  fun _ _ h => Submodule.finrank_mono (X.fixedSubmodule_antitone h)

@[simp] theorem fixedDim_bot : X.fixedDim ⊥ = X.dim :=
  X.fixedDim_eq_dim _ |>.mpr bot_le

@[simp] theorem fixedDim_zero : (0 : FRep k G).fixedDim S = 0 :=
  Nat.eq_zero_of_le_zero ((fixedDim_le _ _).trans dim_zero.le)

@[simp] theorem fixedDim_one : (1 : FRep k G).fixedDim S = 1 :=
  ((fixedDim_eq_dim (1 : FRep k G) S).mpr (fun _ _ => rfl)).trans dim_one

theorem fixedDim_comp {H : Type*} [Group H] (f : H →* G) (T : Subgroup H) :
    (X.comp f).fixedDim T = X.fixedDim (T.map f) := by
  have h : ((X.comp f).fixedSubmodule T : Submodule k X) = X.fixedSubmodule (T.map f) := by
    ext x
    simp [ρ_comp]
  change Module.finrank k (((X.comp f).fixedSubmodule T : Submodule k X)) = _
  rw [h]
  rfl

section Normal

variable [n : S.Normal]

/-- Invariants as subrepresentation. -/
@[instance_reducible] def fixedSubrep : X.Subrep :=
  ⟨X.fixedSubmodule S, by
    intro g x hx
    rw [mem_fixedSubmodule] at hx ⊢
    intro s hs
    have h := congr_arg (X.ρ g) (hx _ (n.conj_mem' s hs g))
    simpa [← Module.End.mul_apply, ← map_mul, ← mul_assoc] using h⟩

/-- Action on invariants. -/
@[instance_reducible] def fixed : FRep k G := X.sub (X.fixedSubrep S)

@[simp] theorem dim_fixed : (X.fixed S).dim = X.fixedDim S := rfl

theorem ρ_fixed_apply (g : G) (x : X.fixed S) :
    ((X.fixed S).ρ g x).1 = X.ρ g x.1 := rfl

theorem le_ker_fixed : S ≤ (X.fixed S).ρ.ker := by
  intro g hg
  change (X.fixed S).ρ g = 1
  exact LinearMap.ext fun x => Subtype.ext (x.2 ⟨g, hg⟩)

/-- Inclusion of invariants. -/
def fixedIncl : (X.fixed S).Hom X :=
  ⟨(X.fixedSubmodule S).subtype, fun _ => rfl⟩

theorem embeds_fixed : (X.fixed S).Embeds X :=
  ⟨X.fixedIncl S, Subtype.val_injective⟩

theorem fixed_iso_of_le (h : S ≤ X.ρ.ker) : (X.fixed S).Iso X := by
  let e : X.fixed S ≃ₗ[k] X :=
    LinearEquiv.ofBijective (X.fixedSubmodule S).subtype ⟨Subtype.val_injective, by
      intro x
      exact ⟨⟨x, by rw [(X.fixedSubmodule_eq_top S).mpr h]; trivial⟩, rfl⟩⟩
  exact ⟨.mk e (fun _ => rfl)⟩

end Normal

section Maps

variable {X Y}

/-- Map on invariants. -/
def Hom.fixedSubmodule (f : X.Hom Y) (S : Subgroup G) :
    X.fixedSubmodule S →ₗ[k] Y.fixedSubmodule S :=
  f.toLinearMap.restrict (by
    intro x hx g
    change Y.ρ _ (f x) = _
    rw [← f.isIntertwining, hx g]
    rfl)

/-- Map on invariant subrepresentations. -/
def Hom.fixed (f : X.Hom Y) (S : Subgroup G) [S.Normal] : (X.fixed S).Hom (Y.fixed S) :=
  ⟨f.fixedSubmodule S,
    fun g => LinearMap.ext fun x => Subtype.ext (f.isIntertwining _ _ g x.1)⟩

/-- Equivalence on invariants. -/
def Equiv.fixedSubmodule (e : X.Equiv Y) (S : Subgroup G) :
    X.fixedSubmodule S ≃ₗ[k] Y.fixedSubmodule S where
  toLinearMap := Hom.fixedSubmodule e.toIntertwiningMap S
  invFun := Hom.fixedSubmodule e.symm.toIntertwiningMap S
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Equivalence on invariant subrepresentations. -/
def Equiv.fixed (e : X.Equiv Y) (S : Subgroup G) [S.Normal] :
    (X.fixed S).Equiv (Y.fixed S) :=
  .mk (e.fixedSubmodule S) (Hom.fixed e.toIntertwiningMap S).isIntertwining'

theorem Iso.fixed (e : X.Iso Y) (S : Subgroup G) [S.Normal] :
    (X.fixed S).Iso (Y.fixed S) :=
  ⟨e.some.fixed S⟩

theorem Iso.fixedDim (e : X.Iso Y) (S : Subgroup G) : X.fixedDim S = Y.fixedDim S :=
  (e.some.fixedSubmodule S).finrank_eq

end Maps

/-- Invariants commute with products. -/
def prodFixedEquiv :
    (X.prod Y).fixedSubmodule S ≃ₗ[k] X.fixedSubmodule S × Y.fixedSubmodule S where
  toFun x := (⟨x.1.1, fun g => congr_arg Prod.fst (x.2 g)⟩,
    ⟨x.1.2, fun g => congr_arg Prod.snd (x.2 g)⟩)
  invFun x := ⟨(x.1.1, x.2.1), fun g => Prod.ext (x.1.2 g) (x.2.2 g)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fixedDim_prod :
    (X.prod Y).fixedDim S = X.fixedDim S + Y.fixedDim S :=
  (X.prodFixedEquiv Y S).finrank_eq.trans Module.finrank_prod

theorem fixed_prod [S.Normal] :
    ((X.prod Y).fixed S).Iso ((X.fixed S).prod (Y.fixed S)) :=
  ⟨.mk (X.prodFixedEquiv Y S) (fun _ => rfl)⟩

/-- Invariants commute with finite products. -/
def piFixedEquiv {ι : Type} [Finite ι] (X : ι → FRep k G) (S : Subgroup G) :
    (pi X).fixedSubmodule S ≃ₗ[k] (∀ i, (X i).fixedSubmodule S) where
  toFun x i := ⟨x.1 i, fun g => congr_fun (x.2 g) i⟩
  invFun x := ⟨fun i => (x i).1, fun g => funext fun i => (x i).2 g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fixedDim_pi {ι : Type} [Fintype ι] (X : ι → FRep k G) (S : Subgroup G) :
    (pi X).fixedDim S = ∑ i, (X i).fixedDim S :=
  (piFixedEquiv X S).finrank_eq.trans (Module.finrank_pi_fintype k)

theorem fixed_pi {ι : Type} [Finite ι] (X : ι → FRep k G) (S : Subgroup G) [S.Normal] :
    ((pi X).fixed S).Iso (pi fun i => (X i).fixed S) :=
  ⟨.mk (piFixedEquiv X S) (fun _ => rfl)⟩

end OAI.NumberTheory.Langlands.FRep
