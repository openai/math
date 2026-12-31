module

public import OAI.GroupTheory.Langlands.GC.Perfect
public import OAI.GroupTheory.Langlands.GC.Character
public import OAI.GroupTheory.Langlands.GC.GMod.Discrete
import Mathlib.Order.Filter.Finite

/-!
# Paired modules
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

variable {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]
  {p : ℕ} {A B D : GMod G}

/-- The properties we use to dualize p-primary modules into D. -/
structure Dualizing (p : ℕ) (D : GMod G) : Prop where
  discrete : DiscreteTopology D
  divisible : Divisible D
  good : ∀ {n m : ℕ}, m ∣ p ^ n → GoodTorsion D m

theorem Dualizing.card (d : Dualizing p D) (h : A.FiniteP p) :
    Nat.card (A →+ D) = Nat.card A := by
  have := h.finite
  obtain ⟨n,k⟩ := h.killed
  exact card_dual d.divisible _ k (fun _ _ hm ↦ d.good hm)

theorem Dualizing.finite (d : Dualizing p D) (h : A.FiniteP p) :
    Finite (A →+ D) :=
  letI := h.finite
  (Nat.card_pos_iff.mp (by rw [d.card h]; exact Nat.card_pos)).2

theorem Dualizing.res (d : Dualizing p D) (r : J →ₜ* G) :
    Dualizing p (D.res r) :=
  ⟨d.discrete,d.divisible,d.good⟩

/-- Pair of mutually dual modules. -/
structure DM (p : ℕ) (D : GMod G) where
  A : GMod G
  B : GMod G
  e : GMod.Pair A B D
  hA : A.FiniteP p
  hB : B.FiniteP p
  dual : Nondegenerate e.mul
  d : Dualizing p D

namespace DM

variable (X Y Z : DM p D)

instance : Finite X.A := X.hA.finite
instance : Finite X.B := X.hB.finite
instance : DiscreteTopology X.A := X.hA.discrete
instance : DiscreteTopology X.B := X.hB.discrete

abbrev flip : DM p D :=
  ⟨_,_,X.e.flip,X.hB,X.hA,X.dual.flip,X.d⟩

abbrev res (r : J →ₜ* G) : DM p (D.res r) :=
  ⟨_,_,X.e.res r,X.hA.res r,X.hB.res r,X.dual,X.d.res r⟩

theorem card_le : Nat.card X.A ≤ Nat.card X.B := by
  have := X.d.finite X.hB
  rw [← X.d.card X.hB]
  exact Nat.card_le_card_of_injective _ X.dual.left.injective

theorem card : Nat.card X.A = Nat.card X.B :=
  le_antisymm X.card_le X.flip.card_le

theorem bijective : Function.Bijective X.e.mul := by
  have := X.d.finite X.hB
  rw [Nat.bijective_iff_injective_and_card,X.d.card X.hB]
  exact ⟨X.dual.left.injective,X.card⟩

theorem ext_left {x y} (h : ∀ z, X.e.mul x z = X.e.mul y z) : x = y :=
  X.dual.left.injective (AddMonoidHom.ext h)

theorem ext_right {x y} (h : ∀ z, X.e.mul z x = X.e.mul z y) : x = y :=
  X.flip.ext_left h

/-- Represent additive functionals on A by B. -/
def repr : (X.A →+ D) ≃+ X.B :=
  (AddEquiv.ofBijective X.e.mul.flip X.flip.bijective).symm

theorem mul_repr (x f) : X.e.mul x (X.repr f) = f x :=
  DFunLike.congr_fun (X.repr.symm_apply_apply f) _

def adj (f : X.A →+ Y.A) : Y.B →+ X.B :=
  X.repr.toAddMonoidHom.comp ((pre D f).comp Y.e.mul.flip)

theorem mul_adj (f) (x y) :
    X.e.mul x (X.adj Y f y) = Y.e.mul (f x) y :=
  X.mul_repr _ ((Y.e.mul.flip y).comp f)

def adjoint (f : GMod.Hom X.A Y.A) : GMod.Hom Y.B X.B where
  f := X.adj Y f.f
  cont := continuous_of_discreteTopology
  comm g y := X.ext_right fun x ↦ by
    rw [← X.A.act_act_inv g x,mul_adj,f.comm,Y.e.comm,X.e.comm,mul_adj]

theorem mul_adjoint (f) (x y) :
    X.e.mul x ((X.adjoint Y f).f y) = Y.e.mul (f.f x) y :=
  X.mul_adj _ _ _ _

theorem adjoint_retract (f : GMod.Hom X.A Y.A) (g : GMod.Hom Y.A X.A)
    (r : ∀ x, g.f (f.f x) = x) (y) :
    (X.adjoint Y f).f ((Y.adjoint X g).f y) = y :=
  X.ext_right fun x ↦ by rw [mul_adjoint,mul_adjoint,r]

theorem ses_adjoint {f : GMod.Hom X.A Y.A} {g : GMod.Hom Y.A Z.A}
    (h : SES f.f g.f) :
    SES (Y.adjoint Z g).f (X.adjoint Y f).f := by
  have s := h.pre X.d.divisible

  apply s.transfer Z.repr Y.repr X.repr
  · intro x
    exact Y.ext_right (fun _ ↦ by rw [mul_adjoint,mul_repr,mul_repr,pre_apply])
  · intro y
    exact X.ext_right (fun _ ↦ by rw [mul_adjoint,mul_repr,mul_repr,pre_apply])

open Filter Topology

variable [IsTopologicalGroup G]

theorem exists_pair (d : Dualizing p D) (A : GMod G) (h : A.FiniteP p) :
    ∃ (B : GMod G) (e : GMod.Pair A B D), B.FiniteP p ∧ Nondegenerate e.mul := by
  have := h.finite
  have := h.discrete
  have := d.discrete
  let : TopologicalSpace (A →+ D) := ⊥
  have : DiscreteTopology (A →+ D) := ⟨rfl⟩
  let ρ (g : G) : (A →+ D) →+ A →+ D :=
    AddMonoidHom.mk' (fun f ↦ (D.ρ g).comp (f.comp (A.ρ g⁻¹)))
      (fun _ _ ↦ AddMonoidHom.ext fun _ ↦ map_add (D.ρ g) _ _)
  have eρ (g f x) : ρ g f x = D.ρ g (f (A.ρ g⁻¹ x)) := rfl
  have hs (f : A →+ D) : ∀ᶠ g in 𝓝 (1 : G), ρ g f = f := by
    have : ∀ᶠ g in 𝓝 (1 : G), ∀ x, ρ g f x = f x := eventually_all.mpr fun x ↦ by
      filter_upwards [A.eventually_act x, D.eventually_act (f x)] with g ha hd
      rw [eρ, show A.ρ g⁻¹ x = x from (A.act_injective g) (by rw [A.act_act_inv,ha]),hd]

    exact this.mono (fun _ h ↦ AddMonoidHom.ext h)
  let B := GMod.ofDiscrete ρ
    (fun f ↦ AddMonoidHom.ext fun x ↦ by rw [eρ,inv_one,A.act_one,D.act_one])
    (fun g k f ↦ AddMonoidHom.ext fun x ↦ by
      rw [eρ,eρ,eρ,D.act_mul,mul_inv_rev,A.act_mul]) hs
  let e : GMod.Pair A B D := {
    mul := (AddMonoidHom.id (A →+ D)).flip
    cont := continuous_of_discreteTopology
    comm g x f := by
      change ρ g f (A.ρ g x) = D.ρ g (f x)
      rw [eρ,A.act_inv_act] }
  obtain ⟨n,hk⟩ := h.killed
  refine ⟨B,e, ⟨d.finite h,inferInstance, n, ?_⟩, ⟨?_, fun _ h ↦ AddMonoidHom.ext h⟩⟩
  · intro f
    refine AddMonoidHom.ext (fun x ↦ ?_)
    rw [AddMonoidHom.smul_apply, ← map_nsmul,hk,map_zero]; rfl
  · intro x hx
    exact separates d.divisible x (d.good (addOrderOf_dvd_of_nsmul_eq_zero (hk x))) hx

abbrev left (d : Dualizing p D) (A : GMod G) (h : A.FiniteP p) : DM p D :=
  let s := (exists_pair d A h).choose_spec
  ⟨A,_,s.choose,h,s.choose_spec.1,s.choose_spec.2,d⟩

end DM

end OAI.GroupTheory.Langlands.GC
