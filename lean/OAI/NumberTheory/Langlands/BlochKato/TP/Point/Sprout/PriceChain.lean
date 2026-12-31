module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Price
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.FeeChain

/-!
# Price chain inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set
open scoped ENNReal

variable {W : Field} {α β : Type}

abbrev fst : Tu W (α ⊕ β) → Tu W α := restr Sum.inl
abbrev snd : Tu W (α ⊕ β) → Tu W β := restr Sum.inr

def times (Y : Set (Tu W α)) (Z : Set (Tu W β)) : Set (Tu W (α ⊕ β)) :=
  fst ⁻¹' Y ∩ snd ⁻¹' Z

variable [Countable α] [Countable β]
    {Y U : Set (Tu W α)} {Z : Set (Tu W β)}

private theorem timesNet (a : Kpt Y) (b : Kpt Z) :
    Net (fun i : Above Y × Above Z => i.1.val.prod i.2.val) (times Y Z) :=
  (a.net.sub Sum.inl).inter (b.net.sub Sum.inr)

theorem Kpt.times (a : Kpt Y) (b : Kpt Z) : Kpt (times Y Z) :=
  (timesNet a b).kpt

private theorem chain_micro (a : Kpt Y) (b : Kpt Z) (ny : Y.Nonempty) (nz : Z.Nonempty)
    (T : Obs W (α ⊕ β)) (U : Obs W α) (fin : micro Y U ≠ ⊤) :
    micro Y T.left + micro Z (T ⊓ U.sub Sum.inl).right ≤ micro (times Y Z) T := by
  obtain ⟨A₀,h⟩ := iInf_lt_iff.mp (lt_top_iff_ne_top.mpr fin)
  rw [(timesNet a b).micro_eq]
  obtain ⟨_,hy⟩ := ny
  obtain ⟨_,hz⟩ := nz
  refine le_iInf fun ⟨A,B⟩ => ?_
  have m : Y ⊆ eval (A.val ⊓ A₀.val) := fun _ z => eval_inf.mpr ⟨A.prop z,A₀.prop z⟩
  apply le_trans (add_le_add (micro_bound m _) (micro_bound B.prop _))
  apply le_trans (fee_chain _ _ T U (eval_possible (m hy)) (eval_possible (B.prop hz))
    (ne_top_of_le_ne_top h.ne (fee_mono _ inf_le_right)))
  exact fee_mono _ (inf_le_inf (Obs.sub_mono inf_le_left _) le_rfl)

theorem price_chain (a : Kpt Y) (b : Kpt Z) (ny : Y.Nonempty) (nz : Z.Nonempty)
    {T : Set (Tu W (α ⊕ β))} (t : Kpt T) (u : Kpt U) (fin : price Y U ≠ ⊤) :
    price Y (fst '' T) + price Z (snd '' (T ∩ fst ⁻¹' U)) ≤ price (times Y Z) T := by
  rw [(t.net.project Sum.inl Sum.inl_injective).price_eq,
    ((t.net.inter (u.net.sub Sum.inl)).project Sum.inr Sum.inr_injective).price_eq]
  rw [ENNReal.iSup_add]
  refine iSup_le fun A => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun ⟨B,C⟩ => ?_
  apply le_trans _ (le_trans
    (chain_micro a b ny nz (A.val ⊓ B.val) C.val (ne_top_of_le_ne_top fin (micro_price _ C.prop)))
    (micro_price _ (fun _ h => eval_inf.mpr ⟨A.prop h,B.prop h⟩)))
  exact add_le_add (micro_anti _ (Obs.project_mono inf_le_left _ _))
    (micro_anti _ (Obs.project_mono (inf_le_inf inf_le_right le_rfl) _ _))

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
