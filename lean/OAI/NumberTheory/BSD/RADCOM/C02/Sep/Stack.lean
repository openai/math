module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Conversion
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

/-!
# Stacks

Ordinary volume of a direct sum — stack tagged on the transverse
as well as center alphabet — is exactly the mean with an entropy
correction. Without transverse tagging this is an upper bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable {I : Type} [Fintype I] {A : I → Type} {E : Type} {F : I → Type}

namespace QBox

/-- Stack with varying rows. -/
@[instance_reducible] def pile (x : ∀ i, QBox (A i) E) : QBox (Σ i, A i) E where
  C := Σ i, (x i).C
  s c := (x c.1).s c.2
  col c a j := if h : a.1 = c.1 then (x c.1).col c.2 (h ▸ a.2) j else 0

/-- Tagged stack (direct sum). -/
@[instance_reducible] def blocks (x : ∀ i, QBox (A i) (F i)) :
    QBox (Σ i, A i) (Σ i, F i) where
  C := Σ i, (x i).C
  s c := (x c.1).s c.2
  col c a j := if h : a.1 = c.1 then
    (if e : j.1 = c.1 then (x c.1).col c.2 (h ▸ a.2) (e ▸ j.2) else 0) else 0

lemma full_pile [∀ i, Finite (A i)] {x : ∀ i, QBox (A i) E} (hx : ∀ i, (x i).Full) :
    (pile x).Full := by
  let := fun i => Fintype.ofFinite (A i)
  refine full_iff.mpr ?_
  rintro b hb ⟨i,a⟩
  refine full_iff.mp (hx i) (fun a => b ⟨i,a⟩) (fun c j => ?_) a
  specialize hb ⟨i,c⟩ j
  rw [Fintype.sum_sigma, Finset.sum_eq_single i] at hb
  · simpa [pile] using hb
  · intro k _ h
    simp [pile, h]
  · simp

lemma plant_in {B : Type} (x : QBox B E) [Finite E] (z : Plane) :
    (x.plant z).In {z} := by
  rintro p ⟨u,v,h⟩
  rw [plant_rel] at h
  by_cases hp : p = 0 <;> by_cases he : p = z <;> simp_all

end QBox

namespace Sep.Fare
open QBox
variable (f : Fare) [Price.ScoreRules]
  [∀ i, Finite (A i)] [∀ i, Finite (F i)]

lemma w_blocks_vol (x : ∀ i, QBox (A i) (F i)) :
    f.w (blocks x) = f.law.vol 1 (Gen.sum {f.z} fun i => (x i).plant f.z) := by
  have hg (i) : ((x i).plant f.z).In {f.z} := plant_in ..
  rw [w_def]
  refine f.vol_congr (fun k => (⟨k.1,k.2.1⟩,⟨k.1,k.2.2⟩)) id
    ?_ ?_ (fun _ _ _ => ⟨_,rfl⟩) (fun _ => rfl) ?_
  · rintro p ⟨i,c,e⟩ ⟨j,d,a⟩
    rw [plant_rel]
    by_cases h : i = j
    · subst j
      simp [blocks, Gen.sum, Gen.rel_sumView, plant_rel]
    · simp [blocks, Gen.sum, Gen.sumView, Gen.tags_eq hg, h, Ne.symm h]
  · rintro a ⟨⟨i,c⟩,j,e⟩ h
    by_cases he : j = i
    · subst j; exact ⟨⟨i,c,e⟩,rfl⟩
    · simp [plant, blocks, he] at h
  · rintro ⟨i,a⟩ ⟨j,c,e⟩
    by_cases h : i = j
    · subst j; simp [plant, blocks, Gen.sum]
    · simp [plant, blocks, Gen.sum, Matrix.blockDiagonal'_apply, h]

lemma w_pile_blocks [Finite E] [Nonempty (Σ i, A i)]
    {x : ∀ i, QBox (A i) E} (hx : ∀ i, (x i).Full)
    [Law.VolRules] : f.w (pile x) ≤ f.w (blocks x) := by
  let fold : ((Σ _ : I, E) → ℚ) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun v e => ∑ i, v ⟨i,e⟩
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  refine f.w_pass (full_pile hx) fold (le_of_columns fun c => ?_)
  convert ((blocks x).pass fold).column c using 1
  funext a e
  by_cases h : a.1 = c.1 <;> simp [pass, pile, blocks, fold, h]

variable [WidthRules] [VolAPI]

def rcard (D : Type) : ℝ := Nat.card D

open Real in
lemma w_blocks {x : ∀ i, QBox (A i) (F i)} (hx : ∀ i, (x i).Full) :
    rcard (Σ i, A i) * f.w (blocks x) = (∑ i, rcard (A i) * f.w (x i)) +
      f.h / 2 * (rcard (Σ i, A i) * log (rcard (Σ i, A i)) - ∑ i, rcard (A i) * log (rcard (A i))) := by
  rw [w_blocks_vol]
  have H := Law.total_sum f.law 1 (fun i => (hx i).plant f.z) (fun i => plant_in ..)
  rw [abs_one, one_mul, width_pair, dist_zero_left] at H
  exact H

end Sep.Fare

namespace QBox
variable {B D G : Type}

/-- Tagged binary stack. -/
@[instance_reducible] def plus (x : QBox B E) (y : QBox D G) :
    QBox (B ⊕ D) (E ⊕ G) where
  C := x.C ⊕ y.C
  s := Sum.elim x.s y.s
  col := Sum.elim
    (fun c => Sum.elim (fun b => Sum.elim (x.col c b) 0) 0)
    (fun d => Sum.elim 0 (fun a => Sum.elim 0 (y.col d a)))

lemma Full.plus [Finite B] [Finite D]
    {x : QBox B E} {y : QBox D G} (hx : x.Full) (hy : y.Full) :
    (x.plus y).Full := by
  let := Fintype.ofFinite B
  let := Fintype.ofFinite D
  refine full_iff.mpr ?_
  rintro b hb (a|a)
  · refine full_iff.mp hx (b ∘ Sum.inl) (fun c i => ?_) a
    simpa [QBox.plus] using hb (.inl c) (.inl i)
  · refine full_iff.mp hy (b ∘ Sum.inr) (fun c i => ?_) a
    simpa [QBox.plus] using hb (.inr c) (.inr i)

private def pair (x : QBox B E) (y : QBox D G) :
    ∀ i : Bool, QBox (bif i then D else B) (bif i then G else E)
  | false => x
  | true => y

private def split (C : Bool → Type) : (C false ⊕ C true) ≃ Σ i, C i where
  toFun := Sum.elim (Sigma.mk false) (Sigma.mk true)
  invFun
    | ⟨false,c⟩ => .inl c
    | ⟨true,c⟩ => .inr c
  left_inv _ := by cases ‹_ ⊕ _› <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

private lemma iso_plus (x : QBox B E) (y : QBox D G) :
    (x.plus y).Iso (blocks (pair x y))
      (.sumEquivSigmaBool _ _) (.sumEquivSigmaBool _ _) := by
  refine ⟨split (fun i => (pair x y i).C), ?_, ?_⟩
  · rintro (_|_) <;> rfl
  · rintro (_|_) (_|_) (_|_) <;>
      dsimp only [blocks] <;> split_ifs <;> first | contradiction | rfl

end QBox

namespace Sep.Fare
open QBox Real

lemma rcard_pos (B : Type) [Finite B] [Nonempty B] : 0 < rcard B :=
  Nat.cast_pos.mpr Nat.card_pos

variable (f : Fare) [Price.ScoreRules] [WidthRules] [VolAPI]

lemma w_plus {B G : Type} [Finite B] [Nonempty B] [Finite E] [Finite G]
    {x : QBox B E} {y : QBox B G} (hx : x.Full) (hy : y.Full) :
    f.w (x.plus y) = (f.w x + f.w y) / 2 + f.h / 2 * log 2 := by
  let : ∀ i, Finite (bif i then B else B)
    | true => inferInstanceAs (Finite B)
    | false => inferInstanceAs (Finite B)
  let : ∀ i, Finite (bif i then G else E)
    | true => inferInstanceAs (Finite G)
    | false => inferInstanceAs (Finite E)
  have hp := rcard_pos B
  have hc : rcard (Σ i, bif i then B else B) = 2 * rcard B := by
    rw [rcard, ← Nat.card_congr (Equiv.sumEquivSigmaBool B B),
      Nat.card_sum, Nat.cast_add, two_mul]; rfl
  have h := f.w_blocks (x := pair x y) (by rintro (_|_); exact hx; exact hy)
  rw [← f.w_iso (iso_plus x y), hc, Fintype.sum_bool, Fintype.sum_bool,
    log_mul (by norm_num) hp.ne'] at h
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) hp).ne'
  rw [h]
  dsimp [pair]
  rw [show rcard (bif true then B else B) = rcard B from rfl,
    show rcard (bif false then B else B) = rcard B from rfl]
  ring

end Sep.Fare
end OAI.NumberTheory.BSD.RADCOM
