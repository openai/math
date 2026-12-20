module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Independent
public import Mathlib.SetTheory.Cardinal.Finite
import OAI.NumberTheory.BSD.RADCOM.C04.First.Paint

/-!
# More rank independence lemmas
-/

@[expose] public section
noncomputable section
namespace iSupIndep

open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [RankLat L] {ι : Type*} {x y u : ι → L}

lemma mono_subtype (h : iSupIndep u) (s : Set ι) (hx : ∀ i ∈ s, x i ≤ u i) :
    iSupIndep (fun i : s => x i) :=
  (h.comp Subtype.val_injective).mono fun i => hx i i.property

lemma len_biSup (h : iSupIndep u) (s : Set ι) [Fintype s] (hx : ∀ i ∈ s, x i ≤ u i) :
    len (⨆ i ∈ s, x i) = ∑ i : s, len (x i) := by
  simpa only [iSup_subtype] using (h.mono_subtype s hx).len_iSup

lemma len_biSup_const (h : iSupIndep u) (s : Set ι) [Finite s] (hx : ∀ i ∈ s, x i ≤ u i)
    {r : ℝ} (hr : ∀ i ∈ s, len (x i) = r) :
    len (⨆ i ∈ s, x i) = Nat.card s * r := by
  let := Fintype.ofFinite s
  simp [h.len_biSup s hx, hr _ (Subtype.property _), Nat.card_eq_fintype_card]

variable [Finite ι]

lemma biSup_inf_biSup (h : iSupIndep u) (s t : Set ι)
    (hx : ∀ i ∈ s, x i ≤ u i) (hy : ∀ i ∈ t, y i ≤ u i) :
    (⨆ i ∈ s, x i) ⊓ (⨆ i ∈ t, y i) = ⨆ i ∈ s ∩ t, x i ⊓ y i := by
  rw [h.iSup_inf_iSup (fun i => iSup_le (hx i)) (fun i => iSup_le (hy i))]
  refine iSup_congr fun i => ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

lemma complemented_biSup (h : iSupIndep u) (hc : IsComplemented (⨆ i, u i))
    (s : Set ι) (hx : ∀ i ∈ s, x i ≤ u i) (hx' : ∀ i ∈ s, IsComplemented (x i)) :
    IsComplemented (⨆ i ∈ s, x i) := by
  refine h.complemented_iSup hc (fun i => iSup_le (hx i)) (fun i => ?_)
  by_cases hi : i ∈ s
  · simpa [hi] using hx' i hi
  · simp [hi]
    exact ⟨⊤, isCompl_bot_top⟩

end iSupIndep
