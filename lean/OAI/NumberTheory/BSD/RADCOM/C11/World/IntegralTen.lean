module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit

/-!
# Integrality on words

A tensor of integral letter arrows (one column) is integral on the word (one column).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Sheet.Arr Sheet.Ob

variable {C : Sheet}

private theorem integral_back {S : Shell C} {c d : Chart S ℝ} (hc : c.Law) (h : c.Same d)
    {A B f} (hf : d.Integral A B f) : c.Integral A B f := by
  have r := ((h _).iff _).mpr hf.reg
  have h₁ : c.d A = d.d A := (h _).eq (hc.full hf.ok_src)
  have h₂ : c.deg _ f.graph = d.deg _ f.graph := (h _).eq r
  exact ⟨⟨hf.ok_src,hf.ok_tgt,hf.on,r⟩, by rw [Chart.pole,h₁,h₂]; exact hf.pole_eq⟩

namespace C11.Words.Law

variable [C.Tensor] [C.Rectangle] [C.Length]
variable {W : C.Ob} {U : Type} {w : Words W U} (hw : w.Law)
include hw

private theorem main :
    ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (p : I → U) (f : I → C.Arr),
      (∀ i, (w.letter (p i)).Integral W.oneCol W.oneCol (f i)) →
      (w.chart p).Integral (W.word I).oneCol (W.word I).oneCol (Finset.univ.ten f) := by
  apply GoodSplit.induction_dec
  · intro I _ _ _ p f hf
    rw [Finset.ten_univ_unique _ default]
    exact integral_back (hw.law _) (hw.unique _ default)
      ((Chart.rebase_integral_iff _ _).mpr (hf default))
  · intro I J K _ _ _ _ _ _ _ _ _ ihj ihk e _ p f hf
    have b := (hw.boxed e p).integral (hw.law _) (hw.law _) (hw.law _)
      (ihj _ (fun j => f (e (.inl j))) (fun _ => hf _))
      (ihk _ (fun k => f (e (.inr k))) (fun _ => hf _))
    have iso := (hw.columns p).isom_columnBox (hw.law _) (W.wordSplit_on e) (W.wordSplit_iso e)
    have hh := (iso.inv (hw.law _)).toIntegral.comp (hw.law _) (b.comp (hw.law _) iso.toIntegral)
    have tf (i) : f i :ₒ W ⟶ W := (hf i).on
    unfold wordSplit at hh
    rwₒ [← splitTen_nat_on e tf, ← comp_assoc, Iso.inv_comp, id_comp] at hh
    exact hh

theorem integral_ten {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {p : I → U} {f : I → C.Arr}
    (hf : ∀ i, (w.letter (p i)).Integral W.oneCol W.oneCol (f i)) :
    (w.chart p).Integral (W.word I).oneCol (W.word I).oneCol (Finset.univ.ten f) :=
  hw.main I p f hf

end C11.Words.Law

end OAI.NumberTheory.BSD.RADCOM
