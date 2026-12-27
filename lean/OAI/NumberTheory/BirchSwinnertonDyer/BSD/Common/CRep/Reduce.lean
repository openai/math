module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeronModPow

/-!
# Reducing continuous p-adic representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.CRep

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
  (X : CRep ℤ_[p] G) [IsModuleTopology ℤ_[p] X]

/-- Reduction modulo `p^n`, with the discrete topology.
Restriction of action commutes definitionally. -/
abbrev modPow (n : ℕ) : CRep ℤ_[p] G :=
  of (W := ModPow p n X) {
    toFun := fun g ↦ ModPow.map p n (X.ρ g)
    map_one' := by
      ext x
      simp
    map_mul' := by
      intro g h
      ext x
      simp
  } (continuous_prod_of_discrete_right.2 (fun x ↦ by
    induction x with
    | _ a =>
      simpa [Function.comp_def] using (ModPow.continuous_mk p n).comp
        (continuous_ρ continuous_id' (continuous_const (y := a)))))

/-- Coefficient reduction. -/
def toModPow (n : ℕ) : X ⟶ X.modPow n :=
  ⟨ModPow.mkₗ p n, fun g x ↦ (ModPow.map_mk p n (X.ρ g).toAddMonoidHom x).symm, ModPow.continuous_mk p n⟩

lemma modPow_ρ_mk (n : ℕ) (g : G) (x : X) :
    (X.modPow n).ρ g (ModPow.mk p n x) = ModPow.mk p n (X.ρ g x) :=
  ModPow.map_mk p n (X.ρ g).toAddMonoidHom x

lemma toModPow_apply (n : ℕ) (x : X) :
    X.toModPow n x = ModPow.mk p n x := rfl

lemma toModPow_surjective (n : ℕ) :
    Function.Surjective (X.toModPow n) :=
  ModPow.mk_surjective p n

lemma toModPow_exact (n : ℕ) :
    Function.Exact (fun x ↦ (p : ℤ_[p]) ^ n • x) (X.toModPow n) := by
  intro x
  rw [toModPow_apply, ModPow.mk_eq_zero, ← Nat.cast_pow]
  simp only [Set.mem_range, Nat.cast_smul_eq_nsmul]

lemma hom_ext_modPow {n : ℕ} {Y : CRep ℤ_[p] G} {f g : X.modPow n ⟶ Y}
    (h : ∀ x : X, f (ModPow.mk p n x) = g (ModPow.mk p n x)) :
    f = g :=
  hom_ext ((ModPow.mk_surjective p n).forall.mpr h)

/-- Lifting property of reduction. -/
def modPowLift (n : ℕ) {Y : CRep ℤ_[p] G} (f : X ⟶ Y)
    (hf : ∀ x, p.val ^ n • f x = 0) :
    X.modPow n ⟶ Y :=
  ⟨ModPow.liftₗ p n f.hom.toAddMonoidHom hf, fun g x ↦ by
    obtain ⟨x, rfl⟩ := ModPow.mk_surjective p n x
    rw [modPow_ρ_mk, ModPow.liftₗ_mk, ModPow.liftₗ_mk]
    exact f.comm .., continuous_of_discreteTopology⟩

@[simp] lemma modPowLift_mk (n : ℕ) {Y : CRep ℤ_[p] G} (f : X ⟶ Y)
    (hf : ∀ x, p.val ^ n • f x = 0) (x : X) :
    X.modPowLift n f hf (ModPow.mk p n x) = f x :=
  ModPow.liftₗ_mk p n f.hom.toAddMonoidHom hf x

/-- Reduction transition. -/
def modPowDesc {m n : ℕ} (h : m ≤ n) : X.modPow n ⟶ X.modPow m :=
  ⟨ModPow.desc h, fun g x ↦ by
    obtain ⟨x, rfl⟩ := ModPow.mk_surjective p n x
    rw [modPow_ρ_mk, ModPow.desc_mk, ModPow.desc_mk, modPow_ρ_mk],
    continuous_of_discreteTopology⟩

@[simp] lemma modPowDesc_mk {m n : ℕ} (h : m ≤ n) (x : X) :
    X.modPowDesc h (ModPow.mk p n x) = ModPow.mk p m x :=
  ModPow.desc_mk h x

lemma modPowDesc_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (X.modPowDesc h) :=
  ModPow.desc_surjective h

@[simp, reassoc] lemma toModPow_desc {m n : ℕ} (h : m ≤ n) :
    X.toModPow n ≫ X.modPowDesc h = X.toModPow m := by
  ext x
  rw [comp_apply, toModPow_apply, modPowDesc_mk, toModPow_apply]

@[simp] lemma modPowDesc_refl (n : ℕ) :
    X.modPowDesc (le_refl n) = 𝟙 _ :=
  hom_ext_modPow X fun _ ↦ modPowDesc_mk ..

@[simp, reassoc] lemma modPowDesc_comp {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n) :
    X.modPowDesc h' ≫ X.modPowDesc h = X.modPowDesc (h.trans h') :=
  hom_ext fun x ↦ ModPow.desc_desc h h' x

variable {X} {Y Z : CRep ℤ_[p] G}
  [IsModuleTopology ℤ_[p] Y] [IsModuleTopology ℤ_[p] Z]

/-- Reduce a coefficient morphism. -/
def Hom.modPow (f : X ⟶ Y) (n : ℕ) : X.modPow n ⟶ Y.modPow n :=
  ⟨ModPow.map p n f.hom.toAddMonoidHom, fun g x ↦ by
    obtain ⟨x, rfl⟩ := ModPow.mk_surjective p n x
    rw [modPow_ρ_mk, ModPow.map_mk, ModPow.map_mk, modPow_ρ_mk]
    exact congrArg _ (f.comm g x),
    continuous_of_discreteTopology⟩

@[simp] lemma map_modPow_mk (f : X ⟶ Y) (n : ℕ) (x : X) :
    f.modPow n (ModPow.mk p n x) = ModPow.mk p n (f x) :=
  ModPow.map_mk p n f.hom.toAddMonoidHom x

@[reassoc] lemma toModPow_natural (f : X ⟶ Y) (n : ℕ) :
    X.toModPow n ≫ f.modPow n = f ≫ Y.toModPow n := by
  ext x
  rw [comp_apply, comp_apply, toModPow_apply, toModPow_apply, map_modPow_mk]

@[reassoc] lemma modPowDesc_natural (f : X ⟶ Y) {m n : ℕ} (h : m ≤ n) :
    X.modPowDesc h ≫ f.modPow m = f.modPow n ≫ Y.modPowDesc h :=
  hom_ext fun x ↦ (ModPow.desc_map h f.hom.toAddMonoidHom x).symm

@[simp] lemma modPow_id (n : ℕ) : (𝟙 X : X ⟶ X).modPow n = 𝟙 _ :=
  hom_ext_modPow _ fun _ ↦ map_modPow_mk ..

lemma modPow_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g).modPow n = f.modPow n ≫ g.modPow n := by
  refine hom_ext_modPow _ fun x ↦ ?_
  rw [comp_apply, map_modPow_mk, map_modPow_mk, map_modPow_mk]
  rfl

lemma modPow_add (f g : X ⟶ Y) (n : ℕ) :
    (f + g).modPow n = f.modPow n + g.modPow n := by
  refine hom_ext_modPow _ fun x ↦ ?_
  change _ = f.modPow n _ + g.modPow n _
  rw [map_modPow_mk, map_modPow_mk, map_modPow_mk, ← map_add]
  rfl

@[simp] lemma modPow_zero (n : ℕ) :
    (0 : X ⟶ Y).modPow n = 0 := by
  have h := modPow_add (0 : X ⟶ Y) 0 n
  simpa using h.symm

lemma modPow_surjective (f : X ⟶ Y) (h : Function.Surjective f) (n : ℕ) :
    Function.Surjective (f.modPow n) :=
  ModPow.map_surjective p n f.hom.toAddMonoidHom h

lemma modPow_exact (f : X ⟶ Y) (g : Y ⟶ Z) (h : Function.Exact f g)
    (hg : Function.Surjective g) (n : ℕ) :
    Function.Exact (f.modPow n) (g.modPow n) := by
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := ModPow.mk_surjective p n y
    rw [map_modPow_mk, ModPow.mk_eq_zero]
    rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (h (y - p.val ^ n • a)).mp (by rw [map_sub, map_nsmul, hz, sub_self])
    refine ⟨ModPow.mk p n x, ?_⟩
    rw [map_modPow_mk, hx, map_sub, map_nsmul, ModPow.nsmul_eq_zero, sub_zero]
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := ModPow.mk_surjective p n x
    rw [map_modPow_mk, map_modPow_mk, h.apply_apply_eq_zero, map_zero]

omit [IsModuleTopology ℤ_[p] Z] in
lemma modPow_injective [Module.IsTorsionFree ℤ_[p] Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Function.Exact f g)
    (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (f.modPow n) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x, rfl⟩ := ModPow.mk_surjective p n x
  rw [map_modPow_mk, ModPow.mk_eq_zero, ModPow.mk_eq_zero]
  rintro ⟨y, hy⟩
  have hz := h.apply_apply_eq_zero x
  rw [← hy, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow] at hz
  have hp : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  obtain ⟨z, rfl⟩ := (h y).mp ((smul_eq_zero.mp hz).resolve_left hp)
  exact ⟨z, hf (by rw [map_nsmul, hy])⟩

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
