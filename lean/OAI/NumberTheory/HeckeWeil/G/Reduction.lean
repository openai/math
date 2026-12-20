module
public import OAI.NumberTheory.HeckeWeil.G.Proto

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Stable reductions transfer to proto-heights -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ} {S : Bare ν}
variable {T : Tests S} {A B : S.F}

/-- Conversion of one point to another with a gain (in any context). -/
def Reduction (T : Tests S) (s : Finset P) (x : S.X A) (y : S.X B) (r : ℝ) : Prop :=
  ∀ ⦃C⦄ (z : S.X C) {a}, ChargeBound T s (x ⊗ᵍ z) a →
    ChargeBound T s (y ⊗ᵍ z) (a - r)

variable {x : S.X A} {y : S.X B} {r : ℝ} {s : Finset P}

namespace ChargeBound
variable {C} {z : S.X C} {a : ℝ}

lemma assoc (h : ChargeBound T s ((x ⊗ᵍ y) ⊗ᵍ z) a) :
    ChargeBound T s (x ⊗ᵍ y ⊗ᵍ z) a := by simpa using h.act (S.F.assoc ..)

lemma unassoc (h : ChargeBound T s (x ⊗ᵍ y ⊗ᵍ z) a) :
    ChargeBound T s ((x ⊗ᵍ y) ⊗ᵍ z) a := by simpa using h.act (S.F.assoc ..)⁻¹ᵍ

lemma turn (h : ChargeBound T s (x ⊗ᵍ y ⊗ᵍ z) a) :
    ChargeBound T s (y ⊗ᵍ x ⊗ᵍ z) a := by
  have p := h.unassoc.act (S.F.swap A B ⊠ᵍ S.F.id C)
  simp only [Web.act_par, Web.act_swap, Web.act_id] at p
  exact p.assoc

end ChargeBound

namespace Reduction

lemma mono (f : Reduction T s x y r) {r'} (hr : r' ≤ r) : Reduction T s x y r' :=
  fun _ z _ hx => (f z hx).mono (by linarith)

lemma pow (f : Reduction T s x y r) (n : ℕ) :
    Reduction T s (powPt x n) (powPt y n) (n * r) := by
  induction n with
  | zero =>
    intro _ _ _ hx
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact hx
  | succ n ih =>
    rw [powPt_succ, powPt_succ]
    intro _ _ _ hx
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ r, ← sub_sub]
    exact (ih _ (f _ hx.assoc).turn).turn.unassoc

lemma shift (x : S.X A) (t : ℝ) : Reduction T s x (shift x t) 0 := by
  intro _ _ _ hx
  rw [sub_zero, Lat.shift_ten]
  exact hx.shift t

lemma mix (I : Slots) (g : I.GLQ) (x : S.X (S.F.copy I ▣ A)) :
    Reduction T s x (mix I g x) 0 := by
  intro _ _ _ hx
  have h := ((hx.act (S.F.assoc ..)).mix I g).act (S.F.assoc ..)⁻¹ᵍ
  rw [Blocks.mix_ten, Web.inv_act] at h
  rwa [sub_zero]

end Reduction

namespace Proto
variable {h : HeightFn S} (H : Proto T h)
include H

open Filter

lemma transfer (f : ∀ᶠ s in atTop, Reduction T s x y r) :
    h y + ↑r ≤ h x := by
  classical
  refine WT.upper fun a ha => ?_
  rw [WT.slide_le, ← WithTop.coe_add]
  refine H.upper_of_fee fun n _ C z b hb s hs => ?_
  obtain ⟨t, ft, hst⟩ := (f.and (eventually_ge_atTop s)).exists
  have hx : ChargeBound T t (powPt x n ⊗ᵍ z) (n * a + b) :=
    H.charge (by
      rw [H.ten, H.pow, WithTop.coe_add, WithTop.coe_mul]
      exact add_le_add (WT.mul_le (by positivity) ha.le) hb) (hs.trans hst)
  exact ((ft.pow n z hx).fee.restrict hs hst).mono (le_of_eq (by ring))

lemma transfer_zero (f : ∀ s, Reduction T s x y 0) : h y ≤ h x := by
  simpa using H.transfer (.of_forall f)

lemma shift (x : S.X A) (t : ℝ) : h (shift x t) = h x := by
  apply le_antisymm (H.transfer_zero fun _ => Reduction.shift x t)
  apply H.transfer_zero
  intro s
  simpa using Reduction.shift (T := T) (s := s) (AR.shift x t) (-t)

lemma anchor (A) (t : ℝ) : h (anchor t : S.X A) = 0 := (H.shift _ _).trans (H.zero A)

lemma dev (x : S.X A) : h (dev x) = h x := H.shift ..

lemma mix (I : Slots) (g : I.GLQ) (x : S.X (S.F.copy I ▣ A)) :
    h (mix I g x) = h x := by
  apply le_antisymm (H.transfer_zero fun _ => Reduction.mix I g x)
  apply H.transfer_zero
  intro s
  simpa [mix_symm] using Reduction.mix (T := T) (s := s) I g.symm (G.mix I g x)

end OAI.NumberTheory.HeckeWeil.G.Proto
