module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Point

/-!
# Probes for the syntomic square

Bundle a good lift and test point with operations (Frobenius lift and
compatible derivation).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open scoped Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}

structure Probe (p : ℕ) (π : R →+* k) where
  T : Type
  S : Type
  [instT : CommRing T]
  [instS : CommRing S]
  s : R →+* T
  r : k →+* S
  ρ : T →+* S
  σ : T →+* T
  δ : Derivation ℤ T T
  good : GoodTest p T
  reduction : Reduction p ρ
  comm : ρ.comp s = r.comp π
  frob : FrobLift p σ
  rel : ∀ x, δ (σ x) = p * σ (δ x)

namespace Probe

attribute [instance] instT instS

variable {X Y Z W : Probe p π}

lemma kill (X : Probe p π) : (p : X.S) = 0 := X.reduction.kill

structure Map (X Y : Probe p π) where
  φ : X.T →+* Y.T
  ψ : X.S →+* Y.S
  s : φ.comp X.s = Y.s
  r : ψ.comp X.r = Y.r
  ρ : ψ.comp X.ρ = Y.ρ.comp φ
  σ : φ.comp X.σ = Y.σ.comp φ
  δ : ∀ x, φ (X.δ x) = Y.δ (φ x)

namespace Map

@[ext] lemma ext {f g : X.Map Y} (h : f.φ = g.φ) : f = g := by
  have : f.ψ = g.ψ := X.reduction.ext (by rw [f.ρ, g.ρ, h])
  cases f; cases g
  congr

@[simps]
def id (X : Probe p π) : X.Map X where
  φ := .id _
  ψ := .id _
  s := rfl
  r := rfl
  ρ := rfl
  σ := rfl
  δ _ := rfl

@[simps]
def comp (g : Y.Map Z) (f : X.Map Y) : X.Map Z where
  φ := g.φ.comp f.φ
  ψ := g.ψ.comp f.ψ
  s := by rw [RingHom.comp_assoc, f.s, g.s]
  r := by rw [RingHom.comp_assoc, f.r, g.r]
  ρ := by rw [RingHom.comp_assoc, f.ρ, ← RingHom.comp_assoc, g.ρ, RingHom.comp_assoc]
  σ := by rw [RingHom.comp_assoc, f.σ, ← RingHom.comp_assoc, g.σ, RingHom.comp_assoc]
  δ x := by rw [RingHom.comp_apply, f.δ, g.δ, RingHom.comp_apply]

@[simp] lemma comp_id (f : X.Map Y) : f.comp (.id _) = f := rfl
@[simp] lemma id_comp (f : X.Map Y) : (id _).comp f = f := rfl

lemma comp_assoc (h : Z.Map W) (g : Y.Map Z) (f : X.Map Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Map
end Probe
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
