module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.OrderDistance

/-!
Adapted from PeriodBounds.LimitStates.ExactIntervals
(itself ported from Schanuel.Growth.ExactIntervals).

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid

open Nonstandard Set
variable [M : World] [Arith M]
variable {X Y Z : Type*} [Lattice X] [Lattice Y] [Lattice Z]
variable [ValuedOrder X] [ValuedOrder Y] [ValuedOrder Z]

structure Joint (F : X → Y) : Prop where
  gap_le (x y) : gap (F x) (F y) ≤ gap x y
  gap_eq {a b x y} (h : ht (F b) - ht (F a) = ht b - ht a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    gap (F x) (F y) = gap x y

namespace Joint

variable {F : X → Y} {a b x y : X}

lemma mono_of_nonexp (ne : ∀ x y, gap (F x) (F y) ≤ gap x y) : Monotone F := by
  intro x y h
  rw [← gap_zero]
  exact le_antisymm ((ne x y).trans_eq (gap_zero.mpr h)) (gap_nonneg ..)

lemma ht_sub_le_of_nonexp (ne : ∀ x y, gap (F x) (F y) ≤ gap x y) (h : a ≤ b) :
    ht (F b) - ht (F a) ≤ ht b - ht a := by
  rw [← gap_of_le h, ← gap_of_le (mono_of_nonexp ne h)]
  exact ne ..

lemma ht_eq_of_nonexp (ne : ∀ x y, gap (F x) (F y) ≤ gap x y)
    (h : ht (F b) - ht (F a) = ht b - ht a)
    (hx : x ∈ Icc a b) :
    ht (F x) - ht (F a) = ht x - ht a := by
  linarith [ht_sub_le_of_nonexp ne hx.1,ht_sub_le_of_nonexp ne hx.2]

lemma of_inf (ne : ∀ x y, gap (F x) (F y) ≤ gap x y)
    (hF : ∀ x y, F (x ⊓ y) = F x ⊓ F y) : Joint F where
  gap_le := ne
  gap_eq {a b x y} h hx hy := by
    have hm : x ⊓ y ∈ Icc a b := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
    rw [gap_via_inf,gap_via_inf, ← hF]
    linarith [ht_eq_of_nonexp ne h hx,ht_eq_of_nonexp ne h hm]

lemma of_sup (ne : ∀ x y, gap (F x) (F y) ≤ gap x y)
    (hF : ∀ x y, F (x ⊔ y) = F x ⊔ F y) : Joint F where
  gap_le := ne
  gap_eq {a b x y} h hx hy := by
    have hm : x ⊔ y ∈ Icc a b := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
    rw [gap_via_sup,gap_via_sup, ← hF]
    linarith [ht_eq_of_nonexp ne h hy,ht_eq_of_nonexp ne h hm]

lemma mono (hF : Joint F) : Monotone F :=
  mono_of_nonexp hF.gap_le

lemma ht_sub_le (hF : Joint F) (h : a ≤ b) :
    ht (F b) - ht (F a) ≤ ht b - ht a :=
  ht_sub_le_of_nonexp hF.gap_le h

lemma ht_eq (hF : Joint F) (h : ht (F b) - ht (F a) = ht b - ht a)
    (hx : x ∈ Icc a b) : ht (F x) - ht (F a) = ht x - ht a :=
  ht_eq_of_nonexp hF.gap_le h hx

lemma ht_sub (hF : Joint F) (h : ht (F b) - ht (F a) = ht b - ht a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ht (F x) - ht (F y) = ht x - ht y := by
  linarith [hF.ht_eq h hx,hF.ht_eq h hy]

lemma ht_iff (hF : Joint F) (h : ht (F b) - ht (F a) = ht b - ht a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ht (F x) = ht (F y) ↔ ht x = ht y := by
  rw [← sub_eq_zero,hF.ht_sub h hx hy,sub_eq_zero]

lemma le_iff (hF : Joint F) (h : ht (F b) - ht (F a) = ht b - ht a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F x ≤ F y ↔ x ≤ y := by
  rw [← gap_zero,hF.gap_eq h hx hy,  gap_zero]

lemma injOn (hF : Joint F) (h : ht (F b) - ht (F a) = ht b - ht a) :
    InjOn F (Icc a b) :=
  fun _ hx _ hy e =>
    le_antisymm ((hF.le_iff h hx hy).mp e.le) ((hF.le_iff h hy hx).mp e.ge)

lemma inf (hF : Joint F) (h : ht (F b) - ht (F a) = ht b - ht a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F (x ⊓ y) = F x ⊓ F y := by
  refine eq_of_ht_le (le_inf (hF.mono inf_le_left) (hF.mono inf_le_right)) ?_
  have hm : x ⊓ y ∈ Icc a b := ⟨le_inf hx.1 hy.1,inf_le_left.trans hx.2⟩
  rw [ht_inf,hF.gap_eq h hx hy,gap_via_inf]
  linarith [hF.ht_sub h hx hm]

lemma sup (hF : Joint F) (h : ht (F b) - ht (F a) = ht b - ht a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    F (x ⊔ y) = F x ⊔ F y := by
  symm
  refine eq_of_ht_le (sup_le (hF.mono le_sup_left) (hF.mono le_sup_right)) ?_
  have hm : x ⊔ y ∈ Icc a b := ⟨hx.1.trans le_sup_left,sup_le hx.2 hy.2⟩
  rw [ht_sup,hF.gap_eq h hx hy,gap_via_sup]
  linarith [hF.ht_sub h hy hm]

variable {G : Y → Z}

lemma ht_eq_comp_iff (hG : Joint G) (hF : Joint F) (h : a ≤ b) :
    ht (G (F b)) - ht (G (F a)) = ht b - ht a ↔
    ht (F b) - ht (F a) = ht b - ht a ∧
      ht (G (F b)) - ht (G (F a)) = ht (F b) - ht (F a) := by
  have := hF.ht_sub_le h
  have := hG.ht_sub_le (hF.mono h)
  constructor
  · intro e
    constructor <;> linarith
  · exact fun ⟨p,q⟩ => q.trans p

lemma comp (hG : Joint G) (hF : Joint F) : Joint (G ∘ F) where
  gap_le x y := (hG.gap_le ..).trans (hF.gap_le x y)
  gap_eq h hx hy := by
    obtain ⟨h₁,h₂⟩ := (hG.ht_eq_comp_iff hF (hx.1.trans hx.2)).mp h
    exact (hG.gap_eq h₂ ⟨hF.mono hx.1,hF.mono hx.2⟩ ⟨hF.mono hy.1,hF.mono hy.2⟩).trans
      (hF.gap_eq h₁ hx hy)

end Joint

lemma joint_inf (x : X) : Joint (· ⊓ x) :=
  Joint.of_inf (fun a b => gap_inf _ _ _) (fun a b => by
    rw [inf_inf_inf_comm a x b x, inf_idem])

lemma joint_sup (x : X) : Joint (· ⊔ x) :=
  Joint.of_sup (fun a b => gap_sup _ _ _) (fun a b => by
    rw [sup_sup_sup_comm a x b x, sup_idem])

end OAI.AlgebraicGeometry.ZilberPink.Grid
