module

public import OAI.NumberTheory.Langlands.BlochKato.Section.IntFam

/-!
# Family lattice automorphisms

Used to track supports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

variable {D : DivSys}

/-- Symmetries of a (fractional or integral) family lattice. We impose
compatibility only at effective divisors; on fractional families this implies
compatibility for all divisors. -/
structure FamSym {A : Type} [CompleteLattice A]
    (scalar : D → A) (ell : Width → Gap A) (cut : D.pr → A → A) where
  iso : A ≃o A
  ell (w x y) : ell w (iso x) (iso y) = ell w x y
  cut_pos {p} (hp : 0 ≤ p) (x) : iso (cut p x) = cut p (iso x)
  scalar_pos {d} (hd : 0 ≤ d) : iso (scalar d) = scalar d

abbrev Fam.Aut (F : Fam D) := FamSym F.scalar F.ell fun p => F.cut p

abbrev IntFam.Aut (A : IntFam D) := FamSym A.scalar A.ell A.cut

namespace FamSym

variable {A : Type} [CompleteLattice A]
  {sc : D → A} {e : Width → Gap A} {c : D.pr → A → A}

instance : CoeFun (FamSym sc e c) (fun _ => A → A) := ⟨fun σ => σ.iso⟩

@[ext] theorem ext {σ τ : FamSym sc e c} (h : ∀ x, σ x = τ x) : σ = τ := by
  have : σ.iso = τ.iso := by ext; apply h
  cases σ; cases τ; congr

attribute [simp] FamSym.ell

instance : One (FamSym sc e c) where
  one := ⟨.refl _, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

instance : Mul (FamSym sc e c) where
  mul σ τ := {
    iso := τ.iso.trans σ.iso
    ell := fun w x y => (σ.ell w (τ x) (τ y)).trans (τ.ell ..)
    cut_pos := fun hp x => (congrArg σ (τ.cut_pos hp x)).trans (σ.cut_pos hp _)
    scalar_pos := fun hd => (congrArg σ (τ.scalar_pos hd)).trans (σ.scalar_pos hd) }

instance : Inv (FamSym sc e c) where
  inv σ := {
    iso := σ.iso.symm
    ell := fun w x y => by
      rw [← σ.ell, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    cut_pos := fun hp x => σ.iso.injective (by
      rw [OrderIso.apply_symm_apply, σ.cut_pos hp, OrderIso.apply_symm_apply])
    scalar_pos := fun hd => σ.iso.injective (by
      rw [OrderIso.apply_symm_apply, σ.scalar_pos hd]) }

variable (σ τ : FamSym sc e c)

@[simp] theorem one_apply (x) : (1 : FamSym sc e c) x = x := rfl

@[simp] theorem mul_apply (x) : (σ * τ) x = σ (τ x) := rfl

@[simp] theorem inv_apply_apply (x) : σ⁻¹ (σ x) = x := σ.iso.symm_apply_apply x

@[simp] theorem apply_inv_apply (x) : σ (σ⁻¹ x) = x := σ.iso.apply_symm_apply x

instance : Group (FamSym sc e c) where
  mul_assoc _ _ _ := ext fun _ => rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  inv_mul_cancel σ := ext σ.inv_apply_apply

@[simp] theorem symm_iso : σ.iso.symm = (σ⁻¹).iso := rfl

end FamSym

namespace FamSym

variable {F : Fam D} (σ : F.Aut)

@[simp] theorem cut (p) (x) : σ (F.cut p x) = F.cut p (σ x) := by
  obtain ⟨q, hq, hqp⟩ := exists_ge_ge 0 (-p)
  have h : 0 ≤ q + p := by
    rw [← neg_add_cancel p]
    exact add_le_add hqp le_rfl
  apply (F.cut q).injective
  rw [← σ.cut_pos hq _, ← F.cut_add, ← F.cut_add, σ.cut_pos h]

@[simp] theorem scalar (d) : σ (F.scalar d) = F.scalar d := by
  obtain ⟨p, hp⟩ := D.exists_ge (-d)
  apply (F.cut p).injective
  rw [← σ.cut, F.cut_scalar]
  apply σ.scalar_pos
  rw [← neg_add_cancel d]
  exact add_le_add hp le_rfl

end FamSym

/-- Result statement: lift integral symmetries to fractions. -/
def HasSymLifts : Prop :=
  ∀ {D} {A : IntFam D} {F : Fam D} (H : Hull A F), ∃ f : A.Aut →* F.Aut,
    ∀ σ x, f σ (H.inc x) = H.inc (σ x)

end OAI.NumberTheory.Langlands.BlochKato.Section
