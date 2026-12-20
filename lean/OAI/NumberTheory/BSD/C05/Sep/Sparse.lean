module

public import OAI.NumberTheory.BSD.C05.Sep.Gate
public import OAI.NumberTheory.BSD.C05.Sep.PermCost
public import Mathlib.Algebra.BigOperators.Expect
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Sparse gates

Two gate types used alongside the Walsh gate:

* Permutation of register bits: gives `permCost`.
* Test by a list of sets (diagonal signs):
  gives mean squared sign displacement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open ShaFiniteness HeckeWeil.AR ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open Fintype (card)
open Equiv (Perm)
open C02 (Slot)
open scoped Classical BigOperators

variable {D : Slot} {C : Stage}

namespace Gate

section Bits

variable {P : Type} [Fintype P] [DecidableEq P] (π : D → Perm P)

def bitIndex : Perm (Bits P × D) where
  toFun x := (x.1 ∘ π x.2, x.2)
  invFun x := (x.1 ∘ (π x.2).symm, x.2)
  left_inv _ := Prod.ext (funext (by simp)) rfl
  right_inv _ := Prod.ext (funext (by simp)) rfl

variable (h : card (Bits P) ≤ card D)

@[implicit_reducible] def bits (h : card (Bits P) ≤ card D) : Gate D where
  k := Slot.of (Bits P)
  small := h
  mat := Matrix.of fun i j => if j = bitIndex π i then 1 else 0
  bij := by
    convert (Equiv.arrowCongr (bitIndex π).symm (Equiv.refl ℚ)).bijective
    funext x i
    simp [Matrix.mulVec, dotProduct]

variable [C.Rational]

lemma bits_iso (X : C.Obj) : (bits π h).iso X = bitPerm (fun _ => X) π := by
  ext x
  funext b s
  rw [iso_apply, act_apply, bitPerm_apply]
  dsimp only [bits, Slot.of] at *
  rw [Fintype.sum_eq_single (b ∘ π s)]
  · rw [Fintype.sum_eq_single s]
    · simp [bitIndex]
    · intro d hd
      simp [bitIndex, hd]
  · intro c hc
    exact Finset.sum_eq_zero fun d _ => by simp [bitIndex, hc]

lemma permCost_bits [C.Full] {X : C.Obj} (x : (C.copies D X).Flt) :
    permCost π x = (bits π h).δ x ^ 2 * card D := by
  rw [permCost, ← bits_iso π h, Nat.card_eq_fintype_card, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact dist_sq_eq (bits π h) x

end Bits

end Gate

section Mirror

variable {S : Type} [Finite S] (X : S → C.Obj)

def mirror (s : Set S) : (C.pi X).End :=
  maskHom X sᶜ - maskHom X s

lemma mirror_apply (s : Set S) (v : C.pi X) (i : S) [Decidable (i ∈ s)] :
    mirror X s v i = if i ∈ s then -(v i) else v i := by
  change maskHom X sᶜ v i - maskHom X s v i = _
  by_cases h : i ∈ s <;> simp [h]

lemma mirror_involutive (s : Set S) : Function.Involutive (mirror X s) := by
  intro x
  funext i
  by_cases h : i ∈ s <;> simp [mirror_apply, h]

def mirrorIso (s : Set S) : C.pi X ≅ₒ C.pi X :=
  ⟨mirror X s, (mirror_involutive X s).bijective⟩

end Mirror

namespace Gate

section Signs

variable {I : Type} [Fintype I] [Nonempty I] (s : I → Set D)

def signEntry (i : I × D) : ℚ :=
  if i.2 ∈ s i.1 then -1 else 1

@[implicit_reducible] def signs (h : card I ≤ card D) : Gate D where
  k := Slot.of I
  small := h
  mat := Matrix.diagonal (signEntry s)
  bij := by
    apply Function.Involutive.bijective
    intro x
    dsimp only [Slot.of] at *
    funext i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    by_cases hi : i.2 ∈ s i.1 <;> simp [signEntry, hi]

variable (h : card I ≤ card D) [C.Rational]

lemma signs_act (X : C.Obj) :
    (signs s h).act X = Hom.piMap (fun i : I => mirror (fun _ => X) (s i)) := by
  ext v
  funext i d
  rw [act_apply]
  dsimp only [signs, Slot.of] at *
  change I at i
  change C.copies I (C.copies D X) at v
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single d]
    · by_cases hd : d ∈ s i <;> simp [signEntry, hd, mirror_apply]
    · intro d' hd'
      simp [hd'.symm]
  · intro j hj
    exact Finset.sum_eq_zero fun _ _ => by simp [hj.symm]

lemma mean_dist_signs [C.Full] {X : C.Obj} (x : (C.copies D X).Flt) :
    (𝔼 i, dist x ((mirrorIso (fun _ => X) (s i)).mapF x) ^ 2) =
    (signs s h).δ x ^ 2 * card D := by
  let y := fun i => (mirrorIso (fun _ => X) (s i)).mapF x
  have hy : ((signs s h).iso X).mapF (Flt.copies I x) = Flt.pi y := by
    apply cut_ext
    intro t
    rw [Iso.cut_mapF, Flt.cut_copies, Flt.cut_pi, iso_hom, signs_act]
    simp only [y, Iso.cut_mapF]
    exact Cut.piMap_map_pi _ _
  have eq := Flt.dist_sq_pi (fun _ : I => x) y
  rw [← hy] at eq
  rw [Finset.expect_eq_sum_div_card, ← eq, Finset.card_univ,
    div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact dist_sq_eq (signs s h) x

end Signs

/-- Compare gate error on log scale. -/
lemma err_sq_le (g : Gate D) {a b : ℕ} (hb : 0 < b)
    (hk : card g.k ≤ 2 ^ a) (hD : 2 ^ b ≤ card D) :
    g.err ^ 2 ≤ (a : ℝ) / b := by
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hl := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
    (show (card g.k : ℝ) ≤ 2 ^ a by exact_mod_cast hk)
  have hu := Real.log_le_log (pow_pos h₂ _)
    (show (2 : ℝ) ^ b ≤ card D by exact_mod_cast hD)
  rw [Real.log_pow] at hl hu
  unfold err
  cash only [Real.log_pos (show (1:ℝ) < 2 by norm_num), hl, hu, Nat.cast_pos (α := ℝ) |>.mpr hb]

lemma err_zero (g : Gate D) (h : card g.k = 1) : g.err = 0 := by
  simp [err, h]

end Gate
end OAI.NumberTheory.BSD.Sep
