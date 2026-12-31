module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Exact

/-! # Rational extension of actions on towers -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Adic.Hom

variable {S : Site} {X : Spc} {A B : Adic ℓ S X}

section

local instance level (n) {F : Sh S X} : Module ℤ_[ℓ] (F.Hom (B.obj n)) :=
  Tower.moduleOfKilled (B.killed n).codomain

instance : SMul ℤ_[ℓ] (A.Hom B) where
  smul a f := ⟨a • f.app, fun n => by
    let V := (A.obj (n+1)).Hom (B.obj n)
    let p : _ →+ V := .mk' ((B.step n).comp) (fun _ _ => by ext; simp [V])
    let q : (A.obj n).Hom (B.obj n) →+ V := .mk' (fun g => g.comp (A.step n)) (fun _ _ => rfl)
    change p (a • f.app (n+1)) = q (a • f.app n)
    rw [Tower.map_smul_padic p (B.killed n).codomain,
      Tower.map_smul_padic q (B.killed n).codomain]
    exact congrArg _ (f.comm n)⟩

instance : Module ℤ_[ℓ] (A.Hom B) where
  one_smul f := Hom.ext (one_smul _ f.app)
  mul_smul a b f := Hom.ext (mul_smul a b f.app)
  smul_zero a := Hom.ext (smul_zero a)
  smul_add a f g := Hom.ext (smul_add a f.app g.app)
  add_smul a b f := Hom.ext (add_smul a b f.app)
  zero_smul f := Hom.ext (zero_smul _ f.app)

end

omit [Fact ℓ.Prime] in
def ptMap (p) : A.Hom B →+ (A.pt p).Hom (B.pt p) :=
  .mk' (fun f => f.pt p) (fun _ _ => rfl)

omit [Fact ℓ.Prime] in
def Hmap (i) : A.Hom B →+ (A.H i).Hom (B.H i) :=
  .mk' (fun f => f.H i) (fun _ _ => add_H ..)

end Adic.Hom

namespace Tower

variable {T U : Tower ℓ} {M V : Type*} [AddCommGroup M] [AddCommGroup V]
  [Module ℤ_[ℓ] M] [Module ℚ_[ℓ] V]

def opQ (f : M →+ T.Hom U) : M →ₗ[ℤ_[ℓ]] T.Q →ₗ[ℚ_[ℓ]] U.Q :=
  Qmap.comp (show M →ₗ[ℤ_[ℓ]] T.lim →ₗ[ℤ_[ℓ]] U.lim from {
    toFun := fun x => (f x).lim
    map_add' := fun _ _ => by rw [map_add, Hom.add_lim]
    map_smul' := fun a x => LinearMap.ext fun y => by
      let g : M →+ U.lim := .mk' (fun z => (f z).lim y)
        (fun _ _ => by rw [map_add, Hom.add_lim]; rfl)
      change (linear g) (a • x) = a • (linear g) x
      rw [map_smul]
  })

lemma opQ_smul (f : M →+ T.Hom U) (a : ℤ_[ℓ]) (x) :
    (f (a • x)).Q = algebraMap ℤ_[ℓ] ℚ_[ℓ] a • (f x).Q :=
  (map_smul (opQ f) a x).trans (IsScalarTower.algebraMap_smul ℚ_[ℓ] _ _).symm

open scoped nonZeroDivisors

lemma rational_of_clear [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    (i : M →ₗ[ℤ_[ℓ]] V) (inj : Injective i)
    (clears : ∀ v, ∃ k : ℕ, ∃ x, i x = (ℓ ^ k : ℕ) • v) :
    IsLocalizedModule ℤ_[ℓ]⁰ i := by
  refine ⟨fun x => ?_, fun y => ?_,fun e => ⟨1,congrArg _ (inj e)⟩⟩
  · apply (Module.End.isUnit_iff _).mpr
    change Bijective (fun v : V => x.val • v)
    rw [← funext (IsScalarTower.algebraMap_smul ℚ_[ℓ] x.val)]
    exact (IsLocalization.map_units ℚ_[ℓ] x).smul_bijective
  · obtain ⟨k,m,hm⟩ := clears y
    have h : ((ℓ ^ k : ℕ) : ℤ_[ℓ]) ≠ 0 :=
      by exact_mod_cast pow_ne_zero k (Fact.out (p := ℓ.Prime)).ne_zero
    refine ⟨⟨m,_,mem_nonZeroDivisors_of_ne_zero h⟩,?_⟩
    exact (Nat.cast_smul_eq_nsmul ..).trans hm.symm

lemma extend_op (q : M →+ V)
    (lin : ∀ (z : ℤ_[ℓ]) x, q (z • x) = algebraMap ℤ_[ℓ] ℚ_[ℓ] z • q x)
    (inj : Injective q)
    (clears : ∀ v, ∃ k : ℕ, ∃ x, q x = (ℓ ^ k : ℕ) • v)
    (p : M →+ T.Hom U) :
    ∃ f : V →ₗ[ℚ_[ℓ]] T.Q →ₗ[ℚ_[ℓ]] U.Q, ∀ x, f (q x) = (p x).Q := by
  let := Module.compHom V (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V := ⟨fun z a x => by
    rw [Algebra.smul_def]
    exact mul_smul _ _ _⟩
  let i : M →ₗ[ℤ_[ℓ]] V := { q with map_smul' := lin }
  have := rational_of_clear i inj clears
  have h := IsLocalizedModule.isBaseChange ℤ_[ℓ]⁰ ℚ_[ℓ] i
  exact ⟨_, h.lift_eq (opQ p)⟩

end Tower

lemma Adic.Hom.smul_Q {S : Site} {X : Spc} {A B : Adic ℓ S X}
    (a : ℤ_[ℓ]) (f : A.Hom B) (p) :
    ((a • f).pt p).Q = algebraMap ℤ_[ℓ] ℚ_[ℓ] a • (f.pt p).Q :=
  Tower.opQ_smul (Adic.Hom.ptMap p) a f

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
