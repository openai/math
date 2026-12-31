module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic

/-!
# Comparing fields on different orbits

Used in the reflecting proof, station (ADS Chapters Q, I). For two speeds,
we can relate one or more orbits of phase points under the deck and
flow actions. This suffices for instance to apply the solvers in the
presence of vacant sites or to reindex.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab

set_option autoImplicit false

@[expose] public section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

structure Relation (σ τ : Speed) (r : Phase → Phase → Prop) : Prop where
  d0 : σ.d0 = τ.d0
  omega : σ.Ω = τ.Ω
  nonempty : ∃ θ φ, r θ φ
  deck : ∀ {θ φ}, r θ φ → r (θ + Phase.deck) (φ + Phase.deck)
  flow : ∀ {θ φ}, r θ φ → ∀ t : K, r (θ + t • σ.ν) (φ + t • τ.ν)

def AgreeT {A : Type} (r : Phase → Phase → Prop) (f g : TField A) (U : Set (KV 4)) : Prop :=
  ∀ ⦃θ φ⦄, r θ φ → Set.EqOn (f θ) (g φ) U

def AgreeW {A : Type} (r : Phase → Phase → Prop) (f g : WField A) : Prop :=
  ∀ ⦃θ φ⦄, r θ φ → f θ = g φ

theorem Relation.eq (σ : Speed) : Relation σ σ Eq where
  d0 := rfl
  omega := rfl
  nonempty := ⟨0, 0, rfl⟩
  deck := fun h => congrArg (· + _) h
  flow := fun h _ => congrArg (· + _) h

theorem Relation.translate (σ : Speed) (a : Phase) :
    Relation σ σ (fun θ φ => θ + a = φ) where
  d0 := rfl
  omega := rfl
  nonempty := ⟨0, 0 + a, rfl⟩
  deck := by rintro _ _ rfl; exact add_right_comm ..
  flow := by rintro _ _ rfl _; exact add_right_comm ..

variable {A : Type} {σ τ : Speed} {r : Phase → Phase → Prop}

theorem Relation.flip (h : Relation σ τ r) : Relation τ σ (fun φ θ => r θ φ) where
  d0 := h.d0.symm
  omega := h.omega.symm
  nonempty := let ⟨θ, φ, g⟩ := h.nonempty; ⟨φ, θ, g⟩
  deck := h.deck
  flow := h.flow

variable {f g : TField A} {U : Set (KV 4)}

theorem AgreeT.stamp (h : AgreeT r f g U) (hr : Relation σ τ r) :
    AgreeT r (stamp σ.ν f) (stamp τ.ν g) U :=
  fun _ _ e x hx => h (hr.flow e (x 0)) hx

theorem AgreeT.unstamp (h : AgreeT r f g U) (hr : Relation σ τ r) :
    AgreeT r (unstamp σ.ν f) (unstamp τ.ν g) U := by
  intro _ _ e x hx
  have b := hr.flow e (-x 0)
  rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at b
  exact h b hx

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab
