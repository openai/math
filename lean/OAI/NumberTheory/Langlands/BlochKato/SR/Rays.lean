module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Price

/-!
# Readings at ray legs

In either orientation the hidden reading at a ray leg is the aligned
sum of the two axis readings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S}

open scoped _root_.Matrix

namespace Screen

open Analysis.Langlands

variable (T : Screen B S) (i : T.I)

theorem V_mul (f g) : T.V i (f*g) = T.V i f * T.V i g := by
  unfold V
  rw [T.cast.V_mul, blowUp_mul]

@[simp] theorem V_one : T.V i 1 = 1 := by
  rw [V, T.cast.tint.V_one, blowUp_one]

theorem V_cancel (g) (x : T.Block i) : T.V i g *ᵥ T.V i g⁻¹ *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, ← V_mul, mul_inv_cancel, V_one, Matrix.one_mulVec]

theorem Vinv_cancel (g) (x : T.Block i) : T.V i g⁻¹ *ᵥ T.V i g *ᵥ x = x := by
  simpa only [inv_inv] using T.V_cancel i g⁻¹ x

theorem tilde_eq (o g y) : T.tilde i o g y = T.V i g⁻¹ *ᵥ T.O i o g y := by
  unfold tilde O V Reel.Hidden.tilde blockRead
  rw [blowUp_mul, Matrix.mulVec_mulVec]

theorem V_tilde (o g y) : T.V i g *ᵥ T.tilde i o g y = T.O i o g y := by
  rw [tilde_eq, V_cancel]

theorem O_add (o g y y') : T.O i o g (y+y') = T.O i o g y + T.O i o g y' :=
  Matrix.mulVec_add _ _ _

theorem tilde_add (o g y y') : T.tilde i o g (y+y') = T.tilde i o g y + T.tilde i o g y' :=
  Matrix.mulVec_add _ _ _

theorem O_true (g y) : T.O i true g y = T.tilde i false g⁻¹ y := rfl

theorem tilde_true (g y) : T.tilde i true g y = T.O i false g⁻¹ y := by
  rw [tilde_eq, O_true, V_tilde]

theorem turn_O (o g y) : T.O i (!o) g y = T.tilde i o g⁻¹ y := by
  cases o
  · exact T.O_true ..
  · rw [tilde_true, inv_inv]; rfl

theorem turn_tilde (o g y) : T.tilde i (!o) g y = T.O i o g⁻¹ y := by
  rw [tilde_eq, turn_O, V_tilde]

variable {a : Lab finiteKit}

theorem vertical (o p) :
    (T.view o i).axis true p = (T.view (!o) i).axis false p := by
  cases o <;> rfl

theorem ray_swap (o p) {s : ℝ} (hs : 0 < s) (x : State (T.E i).X a) (t z) :
    ((T.view o i).ray p s).J x t z =
      s * ((T.view (!o) i).ray p s⁻¹).J x (s⁻¹ • t) z.swap := by
  cases o
  · change _ = s * (s⁻¹ *
      ((T.E i).ray p s⁻¹⁻¹).J x (s⁻¹⁻¹ • s⁻¹ • t) z.swap.swap)
    rw [Prod.swap_swap, inv_inv, mul_inv_cancel_left₀ hs.ne',
        smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rfl
  · rfl

theorem rel_swap (o) (x : State (T.E i).X a) (t z) :
    (T.view o i).rel.J x t z =
      Age.u z⁻¹ * (T.view (!o) i).rel.J x (Age.u z • t) z⁻¹ := by
  cases o
  · change _ = _ * (Age.u z⁻¹⁻¹ * (T.E i).rel.J x
      ((Age.u z⁻¹⁻¹)⁻¹ • Age.u z • t) z⁻¹⁻¹)
    have h := (Age.u_pos z).ne'
    rw [inv_inv, smul_smul, inv_mul_cancel₀ h, one_smul,
      Age.u_inv, inv_mul_cancel_left₀ h]
    rfl
  · change Age.u z⁻¹ * (T.E i).rel.J x ((Age.u z⁻¹)⁻¹ • t) z⁻¹ = _
    rw [Age.u_inv, inv_inv]
    rfl

variable {p : Nat.Primes}

theorem mark_conj (w : Phase (T.Gr i) p) :
    IsConj (B.C.label _ (B.C.phi _ p))⁻¹ (T.mark i w) := by
  change IsConj _ (B.C.geom _ p w.val.2)
  refine isConj_iff.mpr ⟨B.C.label _ w.val.2, ?_⟩
  simp [Reel.geom, mul_assoc]

/-- Label of a leg. -/
abbrev lamp (l : ℤ) (z : PhasePair (T.Gr i) p) := T.record i (T.leg i l z)

theorem lamp_swap (l) (z : PhasePair (T.Gr i) p) :
    T.lamp i (-l) z.swap = (T.lamp i l z)⁻¹ := by
  unfold lamp record leg Reel.leg
  rw [phaseLeg_swap, B.C.record_inv]

end Screen

namespace Venue

/-- Axis block. The side `b` is absolute. -/
abbrev stripe (A : Venue T) (b : Bool) (i : T.I) (f : T.Label i) (y : T.Y i) : T.Block i :=
  blockRead (B := B) (A.read b i f) y

theorem stripe_add (A : Venue T) (b i f y y') :
    A.stripe b i f (y+y') = A.stripe b i f y + A.stripe b i f y' :=
  Matrix.mulVec_add _ _ _

namespace Good

variable {A : Venue T} (h : A.Good) (i : T.I)
include h

private theorem splits_O_false (l) (z : PhasePair (T.Gr i) A.p) (y) :
    T.O i false (T.lamp i l z) y =
      A.stripe true i (T.mark i z.2) y +
        T.V i (T.lamp i l z) *ᵥ A.stripe false i (T.mark i z.1) y := by
  have e : T.lamp i l z * T.mark i z.1 * (T.lamp i l z)⁻¹ = T.mark i z.2 :=
    mul_inv_eq_iff_eq_mul.mpr (B.C.record_leg_flag _ l z).symm
  have r := h.splits i _ (T.mark_conj i z.1) (T.lamp i l z) (T.cast.dye ..)
  rw [one_smul,e] at r
  change blowUp n (B.Y.O _ (T.lamp i l z)) *ᵥ y = _
  rw [r, blowUp_add, Matrix.add_mulVec, blowUp_mul, ← Matrix.mulVec_mulVec]
  rfl

theorem splits_O (o l) (z : PhasePair (T.Gr i) A.p) (y) :
    T.O i o (T.lamp i l z) y =
      A.stripe (!o) i (T.mark i z.2) y +
        T.V i (T.lamp i l z) *ᵥ A.stripe o i (T.mark i z.1) y := by
  cases o
  · exact h.splits_O_false ..
  · have r := h.splits_O_false i (-l) z.swap y
    rw [T.lamp_swap] at r
    rw [T.O_true, T.tilde_eq, inv_inv, r, Matrix.mulVec_add, T.V_cancel, add_comm]
    rfl

theorem splits_tilde (o l) (z : PhasePair (T.Gr i) A.p) (y) :
    T.tilde i o (T.lamp i l z) y =
      T.V i (T.lamp i l z)⁻¹ *ᵥ A.stripe (!o) i (T.mark i z.2) y +
        A.stripe o i (T.mark i z.1) y := by
  rw [T.tilde_eq, h.splits_O, Matrix.mulVec_add, T.Vinv_cancel]

end Good
end Venue

end OAI.NumberTheory.Langlands.BlochKato.SR
