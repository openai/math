module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Kpt

/-!
# Price of moving from one compact to another

Extension of fee to (in particular) compact predicates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set
open scoped ENNReal

variable {W : Field} {α β ι κ : Type}

def micro (Y : Set (Tu W α)) (B : Obs W α) :=
  ⨅ A : Above Y, fee A B

def price (Y Z : Set (Tu W α)) :=
  ⨆ B : Above Z, micro Y B

variable {Y Z T : Set (Tu W α)} {A : ι → Obs W α}

theorem micro_bound {D : Obs W α} (h : Y ⊆ eval D) (B) :
    micro Y B ≤ fee D B :=
  iInf_le _ (⟨D,h⟩ : Above Y)

theorem micro_price {D : Obs W α} (Y) (h : Z ⊆ eval D) :
    micro Y D ≤ price Y Z :=
  le_iSup (fun B : Above Z => micro Y B.val) (⟨D,h⟩ : Above Z)

theorem micro_mono (h : Y ⊆ Z) (D) : micro Y D ≤ micro Z D :=
  le_iInf fun A => micro_bound (h.trans A.prop) D

theorem micro_anti (Y) {B C : Obs W α} (h : B ≤ C) : micro Y C ≤ micro Y B :=
  iInf_mono fun _ => fee_anti _ h

theorem micro_triangle (Y) (B C : Obs W α) : micro Y C ≤ micro Y B + fee B C := by
  rw [micro,micro, ENNReal.iInf_add]
  exact le_iInf fun A => (micro_bound A.prop _).trans (fee_triangle ..)

theorem price_mono (h : Y ⊆ Z) (T) : price Y T ≤ price Z T :=
  iSup_mono fun _ => micro_mono h _

theorem price_anti (Y) (h : Z ⊆ T) : price Y T ≤ price Y Z :=
  iSup_le fun B => micro_price Y (h.trans B.prop)

theorem price_triangle (Y Z T : Set (Tu W α)) : price Y T ≤ price Y Z + price Z T := by
  refine iSup_le fun C => le_trans ?_ (add_le_add le_rfl (micro_price _ C.prop))
  rw [micro,micro, ENNReal.add_iInf]
  exact le_iInf fun B => (micro_triangle _ _ _).trans (add_le_add (micro_price _ B.prop) le_rfl)

theorem price_zero (h : Y ⊆ Z) : price Y Z = 0 :=
  le_zero_iff.mp (iSup_le fun B => (micro_bound (h.trans B.prop) _).trans_eq (fee_zero le_rfl))

theorem price_empty (h : Y.Nonempty) : price Y ∅ = ⊤ := by
  obtain ⟨_,hx⟩ := h
  refine top_unique (le_trans ?_ (micro_price (D := ⊥) _ (empty_subset _)))
  refine le_iInf fun A => (fee_impossible (eval_possible (A.prop hx)) ?_).ge
  intro e
  obtain ⟨_,_,r⟩ := e.exists
  exact r

variable [Countable α]

theorem Net.micro_eq (a : Net A Y) (B) :
    micro Y B = ⨅ i, fee (A i) B := by
  refine le_antisymm (le_iInf fun i => micro_bound (a.inside i) B) ?_
  refine le_iInf fun C => ?_
  have h := (entailed a.sys C).mp (fun _ s => C.prop (a.of_sat s))
  refine le_trans ?_ (h.bound B)
  refine le_iInf₂ fun D d => ?_
  obtain ⟨_,⟨i,t⟩,r⟩ := a.sys.refine d
  exact iInf_le_of_le i (fee_mono _ (t.trans r))

theorem Net.price_eq (a : Net A Z) (Y) :
    price Y Z = ⨆ i, micro Y (A i) := by
  refine le_antisymm (iSup_le fun C => ?_) (iSup_le fun i => micro_price Y (a.inside i))
  have e : micro Z C = 0 :=
    le_zero_iff.mp ((micro_bound C.prop _).trans_eq (fee_zero le_rfl))
  conv => rhs; rw [← add_zero (iSup _),← e,a.micro_eq,ENNReal.add_iInf]
  exact le_iInf fun i => (micro_triangle _ _ _).trans (add_le_add (le_iSup (fun i => micro Y (A i)) i) le_rfl)

theorem price_fee (A B : Obs W α) :
    price (eval A) (eval B) = fee A B := by
  rw [(net_eval B).price_eq,iSup_const,(net_eval A).micro_eq,iInf_const]

theorem Kpt.reflection (b : Kpt Z) (h : price Y Z = 0) :
    Y ⊆ Z := by
  refine fun _ hx => b.separated _ (fun C c => ?_)
  have t : Need (theory Y).basis C := by
    refine le_zero_iff.mp (le_trans ?_ ((micro_price Y c).trans_eq h))
    exact le_iInf fun A => (Conj.gen A.prop).bound C
  exact eval_need (Γ := (theory Y).basis) (fun _ a => a hx) t

theorem price_local (a : Kpt Y) (b : Kpt Z) (le : Y ∩ Z ⊆ T) :
    price Y T ≤ price Y Z := by
  apply le_trans (price_anti Y le)
  rw [(a.net.inter b.net).price_eq]
  refine iSup_le fun ⟨A,B⟩ => le_trans ?_ (micro_price Y B.prop)
  refine le_iInf fun C => ?_
  have h : Y ⊆ eval (A.val ⊓ C.val) :=
    fun _ hx => eval_inf.mpr ⟨A.prop hx,C.prop hx⟩
  exact (micro_bound h _).trans ((fee_local (le_inf
    (inf_le_left.trans inf_le_left) inf_le_right)).trans (fee_mono _ inf_le_right))

variable [Countable β]

theorem price_projection (a : Kpt Y) {Z : Set (Tu W β)} (b : Kpt Z)
    (f : β → α) (hf : Function.Injective f) :
    price Y (restr f ⁻¹' Z) = price (restr f '' Y) Z := by
  rw [(b.net.sub f).price_eq,b.net.price_eq]
  refine iSup_congr fun B => ?_
  rw [a.net.micro_eq,(a.net.project f hf).micro_eq]
  exact iInf_congr fun A => fee_proj A.val B.val f hf

omit [Countable α] [Countable β] in
theorem project_orb (x : Tu W α) (f : β → α) :
    restr f '' orb x = orb (restr f x) :=
  (range_comp ..).symm

theorem price_restr (x : Tu W α) {Z : Set (Tu W β)} (b : Kpt Z)
    (f : β → α) (hf : Function.Injective f) :
    price (orb x) (restr f ⁻¹' Z) = price (orb (restr f x)) Z := by
  rw [price_projection (k_orb _) b f hf,project_orb]

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
