module
public import Mathlib.Algebra.Algebra.Pi
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Tor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet C11EC

variable {C : Sheet} [C.Linear KB]

/-- Joint indexing set. Lane first, then torsion-point parameter tuple. -/
abbrev GridBase (I Λ : Type) := Λ × (I → Γ)

structure Grid (V : C.Ob) (I Λ : Type) where
  B : (GridBase I Λ → KB) →ₐ[KB] V.End
  σ : (I → Γ) → V.End
  σ_zero : σ 0 = 1
  σ_add (a b) : σ (a + b) = σ a * σ b
  σ_mul_B (a f) : σ a * B f = B (fun w ↦ f (w.1, w.2 - a)) * σ a

namespace Grid

variable {V V₁ V₂ : C.Ob} {I Λ I₁ Λ₁ I₂ Λ₂ : Type}
  (g : Grid V I Λ)

attribute [simp] σ_zero

theorem ext {g h : Grid V I Λ}
    (hB : ∀ f, g.B f = h.B f) (hσ : ∀ a, g.σ a = h.σ a) : g = h := by
  have e : g.B = h.B := AlgHom.ext hB
  have d : g.σ = h.σ := funext hσ
  cases g; cases h; cases e; cases d; rfl

/-- Lane-only functions. -/
def color : (Λ → KB) →ₐ[KB] V.End :=
  g.B.comp (AlgHom.pi fun w ↦ Pi.evalAlgHom _ _ w.1)

/-- Parameter-only functions. -/
def zone : ((I → Γ) → KB) →ₐ[KB] V.End :=
  g.B.comp (AlgHom.pi fun w ↦ Pi.evalAlgHom _ _ w.2)

def lane : Selector V.End Λ := Selector.ofPi g.color

def mask : Selector V.End (GridBase I Λ) := Selector.ofPi g.B

theorem color_apply (f) : g.color f = g.B (fun w ↦ f w.1) := rfl

theorem zone_apply (f) : g.zone f = g.B (fun w ↦ f w.2) := rfl

theorem lane_apply (s) : g.lane s = g.color (s.indicator 1) := rfl

theorem mask_apply (s) : g.mask s = g.B (s.indicator 1) := rfl

/-- Commutes with grid action. -/
structure Commutes (x : V.End) : Prop where
  B (f) : Commute x (g.B f)
  σ (a) : Commute x (g.σ a)

theorem σ_mul_neg (a) : g.σ a * g.σ (-a) = 1 := by
  rw [← g.σ_add, add_neg_cancel, g.σ_zero]

theorem σ_neg_mul (a) : g.σ (-a) * g.σ a = 1 := by
  rw [← g.σ_add, neg_add_cancel, g.σ_zero]

theorem σ_unit (a) : IsUnit (g.σ a) :=
  ⟨⟨_, _, g.σ_mul_neg a, g.σ_neg_mul a⟩, rfl⟩

theorem commute_σ (a b) : Commute (g.σ a) (g.σ b) := by
  show _ * _ = _ * _
  rw [← g.σ_add, ← g.σ_add, add_comm]

theorem commute_B (f f') : Commute (g.B f) (g.B f') := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul, mul_comm]

theorem B_mul_σ (f a) : g.B f * g.σ a = g.σ a * g.B (fun w ↦ f (w.1, w.2 + a)) := by
  rw [g.σ_mul_B]
  simp only [sub_add_cancel, Prod.mk.eta]

theorem commutes_color (f) : g.Commutes (g.color f) where
  B _ := g.commute_B _ _
  σ a := g.B_mul_σ _ a

theorem commutes_lane (s) : g.Commutes (g.lane s) := g.commutes_color _

/-- Relabeling. Index map points out (from factor indices), so tuple restriction
points in (to factor tuples), as does the lane map. -/
structure Reindex (g₁ : Grid V₁ I₁ Λ₁) (e : I₁ ≃ I) (l : Λ ≃ Λ₁) (f : C.Arr) : Prop where
  on : f :ₒ V₁ ⟶ V
  iso : f.Iso
  σ (a) : (g.σ a).arr ⊚ f = f ⊚ (g₁.σ (fun i ↦ a (e i))).arr
  B (u : GridBase I₁ Λ₁ → KB) :
    (g.B (fun w ↦ u (l w.1, fun i ↦ w.2 (e i)))).arr ⊚ f = f ⊚ (g₁.B u).arr

structure IsProd [C.Tensor]
    (g₁ : Grid V₁ I₁ Λ₁) (g₂ : Grid V₂ I₂ Λ₂)
    (e : I₁ ⊕ I₂ ≃ I) (l : Λ ≃ Λ₁ × Λ₂) (f : C.Arr) : Prop where
  on : f :ₒ V₁ * V₂ ⟶ V
  iso : f.Iso
  σ (a) : (g.σ a).arr ⊚ f =
     f ⊚ ((g₁.σ (fun i ↦ a (e (.inl i)))).arr * (g₂.σ (fun i ↦ a (e (.inr i)))).arr)
  B (u : GridBase I₁ Λ₁ → KB) (v : GridBase I₂ Λ₂ → KB) :
    (g.B (fun w ↦
      u ((l w.1).1, fun i ↦ w.2 (e (.inl i))) *
      v ((l w.1).2, fun i ↦ w.2 (e (.inr i))))).arr ⊚ f =
        f ⊚ ((g₁.B u).arr * (g₂.B v).arr)

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
