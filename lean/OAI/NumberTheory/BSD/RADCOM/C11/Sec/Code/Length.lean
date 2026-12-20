module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Coord
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Weave
public import OAI.NumberTheory.BSD.RADCOM.Selector.Length
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-! Lengths of modeled codes and their sectors. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode
open Sheet

variable {C : Sheet} {T : Type} {V : C.Ob} (s : SectCode V T)

open Ob Hom Module OAI.NumberTheory.HeckeWeil.AR

variable {s} {p : V.End} {J : Type}

theorem Intertwines.evs {z} {f} [Finite J]
    (h : s.Intertwines z p f) (e : J → T) :
    z.evs e ⊚ f.arr = (p.cols J).arr ⊚ s.evs e := by
  apply (V.colsStack J).pr_ext
    ((z.on_evs e).comp f.on) ((p.cols J).on.comp (s.on_evs e))
  intro j
  rw [← Arr.comp_assoc, pr_evs, h.ev]
  conv_rhs => rw [← Arr.comp_assoc, Hom.arr_cols, colsMap,
    (V.colsStack J).pr_diag _ (fun _ ↦ p.on), Arr.comp_assoc, pr_evs]

theorem commute_returns [Finite J] {ρ : T → V.End}
    (hr : ∀ t, Commute p (ρ t)) (e : J → T) :
    (p.cols J).arr ⊚ (returns ρ e).arr = (returns ρ e).arr ⊚ (p.cols J).arr := by
  rw [arr_returns, Hom.arr_cols, colsMap,
    (V.colsStack J).diag_comp_diag (V.colsStack J) _ (fun i ↦ (ρ (e i)).on),
    (V.colsStack J).diag_comp_diag (V.colsStack J) _ (fun _ ↦ p.on)]
  congr 1
  exact funext fun i ↦ congrArg arr (hr (e i)).eq


variable {K W : Type} [Field K] [C.Linear K]
  {B : (W → K) →ₐ[K] V.End}
  {ρ : T → V.End}
  {D : W → Submodule K (T → K)}

namespace IsModel
variable (h : s.IsModel B ρ D)
include h

variable [C.Length] [C.Complete]

private theorem len_masks [Fintype J] {e : J → T} (hd : Separates D (Set.range e))
    (S : W → Finset J) (hs : ∀ w, finrank K (D w) = (S w).card)
    (hb : ∀ a, Commute p (B a)) (hr : ∀ t, Commute p (ρ t)) (hp : p * p = p) :
    len (s.through p.arr.im) = len ((p.cols J).arr.map (masks B S)) := by
  classical
  obtain ⟨f, hf⟩ := h.exists_intertwines hb hr
  obtain ⟨M, hu, hm⟩ := h.im_evs S hd hs
  rw [h.through_eq_im hf hp, Arr.len_im,
    ← (h.mono_evs hd).len_comp (f := f.arr) (by simp), ← Arr.len_im,
    hf.evs, Arr.im_comp, hm]
  have im : (V.opMat (M.map B)).Iso := (V.iso_opMat_iff_isUnit _).mpr (hu.map B.mapMatrix)
  have comm := commute_opMat V (M.map B) p (fun i j ↦ hb (M i j))
  rw [← Arr.map_comp, ← Arr.comp_assoc, commute_returns hr, Arr.comp_assoc,
    comm, ← Arr.comp_assoc, Arr.map_comp]
  refine ((h.iso_returns e).comp im ((V.opMat_on _).tgt.trans (returns ρ e).on.src.symm)).mono.len_map ?_
  rw [Arr.src_comp, (V.opMat_on _).src]
  simpa using (p.cols J).arr.map_le_full (masks B S)

variable {Λ : Type} [Fintype Λ]

private theorem len_lane [Fintype J] {e : J → T} (hd : Separates D (Set.range e))
    (L : Selector V.End Λ) (l : W → Λ)
    (hL : ∀ G, L G = Selector.ofPi B (l ⁻¹' G))
    (S : Λ → Finset J) (hs : ∀ w, finrank K (D w) = (S (l w)).card)
    (hb : ∀ a, Commute p (B a)) (hr : ∀ t, Commute p (ρ t)) (hp : p * p = p) :
    len (s.through p.arr.im) = ∑ i, (S i).card * len (p.arr.im ⊓ L.cut {i}) := by
  classical
  rw [h.len_masks hd (fun w ↦ S (l w)) hs hb hr hp, Hom.arr_cols, colsMap, masks,
    (V.colsStack J).map_diag_box (V.colsStack J) (fun _ ↦ p.on),
    (V.colsStack J).len_box (fun _ ↦ ?_)]
  · have comm : L.Intertwines L p.arr := (L.commutes_iff_intertwines p).mp (by
      intro G
      rw [hL]
      exact (hb _).symm)
    trans ∑ j, ∑ i, if j ∈ S i then len (p.arr.im ⊓ L.cut {i}) else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, ← comm.stable_im.len_inf_finset, ← comm.map_cut]
      have hg : ({w | j ∈ S (l w)} : Set W) =
          l ⁻¹' ↑(Finset.univ.filter (fun i ↦ j ∈ S i)) := by ext; simp
      rw [hg, Selector.cut, Selector.cut, hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    simp
  · simp only [colsStack_part]
    exact (p.arr.map_le_full _).trans (by rw [tgt_arr])

theorem len_through_im {E : Set T} (hE : E.Finite) (hd : Separates D E)
    (L : Selector V.End Λ) (l : W → Λ) (hl : Function.Surjective l)
    (hL : ∀ G, L G = Selector.ofPi B (l ⁻¹' G))
    (n : Λ → ℝ) (hn : ∀ w, (finrank K (D w) : ℝ) = n (l w))
    (hb : ∀ a, Commute p (B a)) (hr : ∀ t, Commute p (ρ t)) (hp : p * p = p) :
    len (s.through p.arr.im) = ∑ i, n i * len (p.arr.im ⊓ L.cut {i}) := by
  let := hE.fintype
  have hd' : Separates D (Set.range (fun t : E ↦ t.val)) := by rw [Subtype.range_val]; exact hd
  have hex (i) : ∃ F : Finset E, (F.card : ℝ) = n i := by
    obtain ⟨w, rfl⟩ := hl i
    have hle := LinearMap.finrank_le_finrank_of_injective (hd'.sample_injective w)
    rw [finrank_fintype_fun_eq_card, ← Finset.card_univ] at hle
    obtain ⟨F, _, eq⟩ := Finset.exists_subset_card_eq hle
    exact ⟨F, by rw [eq, hn]⟩
  choose S hS using hex
  have hcard (w) : finrank K (D w) = (S (l w)).card := by
    exact_mod_cast (hn w).trans (hS _).symm
  rw [h.len_lane hd' L l hL S hcard hb hr hp]
  simp only [hS]

theorem rk_obj {E : Set T} (hE : E.Finite) (hd : Separates D E)
    (L : Selector V.End Λ) (l : W → Λ) (hl : Function.Surjective l)
    (hL : ∀ G, L G = Selector.ofPi B (l ⁻¹' G))
    (n : Λ → ℝ) (hn : ∀ w, (finrank K (D w) : ℝ) = n (l w)) :
    s.obj.rk = ∑ i, n i * len (L.cut {i}) := by
  have eq := h.len_through_im (p := 1) hE hd L l hl hL n hn
    (fun _ ↦ Commute.one_left _) (fun _ ↦ Commute.one_left _) (one_mul _)
  simpa only [arr_one, im_id, through_full, len_full,
    inf_eq_right.mpr (L.cut_le_full _)] using eq

end IsModel
end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
