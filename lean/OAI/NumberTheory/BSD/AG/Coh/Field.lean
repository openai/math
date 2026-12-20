module
public import OAI.NumberTheory.BSD.AG.Coh.VB
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Field base change

Over a field, base change to a nonzero algebra preserves and reflects
vanishing, dimension, and finiteness.
-/

public section

namespace OAI.NumberTheory.BSD.AG

open Function

namespace BC

open TensorProduct

variable {K S M N : Type*} [Field K] [CommRing S] [Nontrivial S] {σ : K →+* S}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module S N] {a : M →ₛₗ[σ] N}

theorem injective_field (h : BC a) : Injective a := by
  let := σ.toAlgebra
  intro x y e
  apply Module.Flat.tensorProduct_mk_injective K M S
  apply h.isoTensor.injective
  simpa using e

theorem subsingleton_field (h : BC a) : Subsingleton N ↔ Subsingleton M :=
  ⟨fun _ ↦ h.injective_field.subsingleton,h.subsingleton⟩

theorem finrank_field (h : BC a) : Module.finrank S N = Module.finrank K M := by
  let := σ.toAlgebra
  rw [← h.isoTensor.finrank_eq, Module.finrank_baseChange]

theorem finite_field (h : BC a) : Module.Finite S N ↔ Module.Finite K M := by
  refine ⟨?_,h.finite⟩
  intro hN
  let := σ.toAlgebra
  let b := Module.Free.chooseBasis K M
  have := Module.Finite.finite_basis ((b.baseChange S).map h.isoTensor)
  exact .of_basis b

end BC

variable {K : Type} [Field K] {X Y : Space} [QCS X] [Over K X] {f : AG.Hom Y X}

namespace VB

variable (E : VB X)

section
variable {B : Type} [CommRing B] [Nontrivial B] [Over B Y] {σ : K →+* B}
  (c : f.CartOver σ)
include c

theorem van_pull_field (n : ℕ) : Subsingleton ((E.pull f).H n) ↔ Subsingleton (E.H n) :=
  (E.bc_H_field c n).subsingleton_field

theorem acyclic_pull_field : (E.pull f).Acyclic ↔ E.Acyclic :=
  forall_congr' fun n ↦ E.van_pull_field c (n+1)

theorem finrank_H_pull_field (n : ℕ) :
    Module.finrank B ((E.pull f).H n) = Module.finrank K (E.H n) :=
  (E.bc_H_field c n).finrank_field

theorem finrank_Γ_pull_field : Module.finrank B (E.pull f).Γ = Module.finrank K E.Γ :=
  (E.bc_Γ_field c).finrank_field

end

variable {K' : Type} [Field K'] [Over K' Y] {σ : K →+* K'} (c : f.CartOver σ)
include c

theorem euler_pull_field : (E.pull f).euler K' = E.euler K :=
  finsum_congr fun n ↦ congrArg (fun d : ℕ ↦ (-1 : ℤ)^n * d) (E.finrank_H_pull_field c n)

theorem finiteCoh_pull_field : (E.pull f).FiniteCoh K' ↔ E.FiniteCoh K := by
  constructor
  · rintro ⟨h,d,hd⟩
    exact ⟨fun n ↦ (E.bc_H_field c n).finite_field.mp (h n),
      d,fun n hn ↦ (E.van_pull_field c n).mp (hd n hn)⟩
  · rintro ⟨h,d,hd⟩
    exact ⟨fun n ↦ (E.bc_H_field c n).finite (h n),
      d,fun n hn ↦ (E.van_pull_field c n).mpr (hd n hn)⟩

end VB

namespace Line

variable (L : Line X)

section
variable {B : Type} [CommRing B] [Nontrivial B] [Over B Y] {σ : K →+* B}
  (c : f.CartOver σ)
include c

theorem van_pull_field (n : ℕ) : Subsingleton ((L.pull f).H n) ↔ Subsingleton (L.H n) :=
  (L.bc_H_field c n).subsingleton_field

theorem acyclic_pull_field : (L.pull f).Acyclic ↔ L.Acyclic :=
  forall_congr' fun n ↦ L.van_pull_field c (n+1)

theorem finrank_H_pull_field (n : ℕ) :
    Module.finrank B ((L.pull f).H n) = Module.finrank K (L.H n) :=
  (L.bc_H_field c n).finrank_field

theorem finrank_Γ_pull_field : Module.finrank B (L.pull f).Γ = Module.finrank K L.Γ :=
  (L.bc_Γ_field c).finrank_field

end

variable {K' : Type} [Field K'] [Over K' Y] {σ : K →+* K'} (c : f.CartOver σ)
include c

theorem euler_pull_field : (L.pull f).euler K' = L.euler K :=
  finsum_congr fun n ↦ congrArg (fun d : ℕ ↦ (-1 : ℤ)^n * d) (L.finrank_H_pull_field c n)

theorem finiteCoh_pull_field : (L.pull f).FiniteCoh K' ↔ L.FiniteCoh K :=
  L.vb.finiteCoh_pull_field c

end Line
end OAI.NumberTheory.BSD.AG
