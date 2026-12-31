module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law

/-!
Splitting term ranks at a bit.

Moment functionals of the form
`U ↦ rk(A ∩ U) - rk(A ∩ C ∩ U)`
will give positive measures on the pattern space, specified by
their values on all positive bit words U.

Here is their splitting formula. At a bit z:
* On the positive branch we intersect A with z.
* On the negative branch we adjoin z to C.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

def tile (u : Word) : Term := u.paint Sum.inl

def torch (z : Edge) : Term := .var (.inl z)

def patchAt (z : Edge) (b : Bool) (p : Term) := p.inlay (patch z b)

def flipWord (z : Edge) (b : Bool) (u : Word) : Word :=
  u.inlay (fun x => if x = z then if b then .top else .bot else .var x)

lemma inks_patchAt (z : Edge) (b : Bool) (p : Term) :
    (patchAt z b p).inks ⊆ p.inks.erase (.inl z) := by
  rw [patchAt, Expr.inks_inlay]
  simp only [Finset.subset_iff, Finset.mem_biUnion, Finset.mem_erase]
  rintro x ⟨y, hy, h⟩
  unfold patch at h
  split at h
  · cases b <;> simp at h
  · rw [Expr.inks_var, Finset.mem_singleton] at h
    subst x
    exact ⟨by assumption, hy⟩

lemma inks_flipWord (z : Edge) (b : Bool) (p : Word) :
    (flipWord z b p).inks ⊆ p.inks.erase z := by
  rw [flipWord, Expr.inks_inlay]
  simp only [Finset.subset_iff, Finset.mem_biUnion, Finset.mem_erase]
  rintro x ⟨y, hy, h⟩
  split at h
  · cases b <;> simp at h
  · rw [Expr.inks_var, Finset.mem_singleton] at h
    subst x
    exact ⟨by assumption, hy⟩

lemma patchAt_tile (z : Edge) (b : Bool) (p : Word) :
    patchAt z b (tile p) = tile (flipWord z b p) := by
  unfold patchAt tile flipWord
  rw [Expr.inlay_paint, Expr.paint, Expr.inlay_inlay]
  apply Expr.inlay_congr
  intro x _
  by_cases h : x = z <;> cases b <;> simp [patch, h]

namespace Decoration

open NumberTheory.Langlands

def form (d : Decoration) (p : Term) : d.L := p.eval d.label

variable (d : Decoration)
@[simp] lemma form_tile (p : Word) : d.form (tile p) = p.eval d.edge := by
  rw [form, tile, Expr.eval_paint]; rfl

@[simp] lemma form_torch (z : Edge) : d.form (torch z) = d.edge z := rfl
@[simp] lemma form_inf (p q : Term) : d.form (.inf p q) = d.form p ⊓ d.form q := rfl
@[simp] lemma form_sup (p q : Term) : d.form (.sup p q) = d.form p ⊔ d.form q := rfl
@[simp] lemma form_top : d.form .top = ⊤ := rfl
@[simp] lemma form_bot : d.form .bot = ⊥ := rfl

def splitMass (p q : Term) (u : Word) :=
  rk (d.form p ⊓ u.eval d.edge) - rk (d.form p ⊓ u.eval d.edge ⊓ d.form q)

lemma splitMass_nonneg (p q : Term) (u : Word) : 0 ≤ d.splitMass p q u :=
  sub_nonneg.mpr (rk_mono inf_le_left)

namespace Fits
variable {d} {r : Word → ℝ} {density η : ℝ}
 (h : d.Fits r density η)
include h

lemma expand (z : Edge) (p q : Term) :
    rk (d.form p ⊓ d.form q) =
    rk (d.form (patchAt z false p) ⊓ d.form q) -
    rk (d.form (patchAt z false p) ⊓ d.form q ⊓ d.edge z) +
    rk (d.form (patchAt z true p) ⊓ d.form q ⊓ d.edge z) :=
  h.expansion z p q

lemma adjoin (z : Edge) (p q : Term) :
    rk (d.form q ⊓ (d.form p ⊔ d.edge z)) =
    rk (d.form q ⊓ d.form p) - rk (d.form q ⊓ d.form p ⊓ d.edge z) +
    rk (d.form q ⊓ d.edge z) := by
  have h₁ := h.expand z p q
  have h₂ := h.expand z p (.inf q (torch z))
  have h₃ := h.expand z (.sup p (torch z)) q
  have e₀ : d.form (patchAt z false (.sup p (torch z))) = d.form (patchAt z false p) := by
    simp [patchAt, torch, patch]
  have e₁ : d.form (patchAt z true (.sup p (torch z))) = ⊤ := by
    simp [patchAt, torch, patch]
  simp [e₀, e₁] at h₃
  simp [inf_assoc] at h₂
  simp only [inf_assoc, inf_comm, inf_left_comm] at *
  linarith only [h₁, h₂, h₃]

lemma split_at (p q : Term) (z : Edge) (u : Word) :
    d.splitMass p q u =
    d.splitMass p (.sup q (torch z)) (flipWord z false u) +
    d.splitMass (.inf p (torch z)) q (flipWord z true u) := by
  have h₁ := h.expand z (tile u) p
  have h₂ := h.expand z (tile u) (.inf p q)
  have h₃ := h.adjoin z q (.inf p (tile (flipWord z false u)))
  unfold splitMass
  simp [patchAt_tile, inf_assoc, inf_comm, inf_left_comm] at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃]

end Fits
end Decoration

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
