module

public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.AG.Dense
public import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
public import OAI.NumberTheory.Langlands.AG.ExtensionAPI

/-!
# Section tools for tile proofs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma QC.Line.powSec_double_succ (L : Line X) (s : L.sheaf.Sec) (n : ℕ) :
    L.powSec s (n+1+1) = (L.powSec s (n+1)).tensor s := by
  apply pow_sec_ext
  intro A x e
  rw [e.coeff_powSec, _root_.pow_succ, ← e.coeff_powSec, ← Frame.coeff_mul]
  rfl

lemma ELine.inv_powSec (L : ELine G) {s : L.sheaf.val.Sec} (hs : L.sheaf.Inv s) (n : ℕ) :
    (L.pow n).sheaf.Inv (L.val.powSec s n) := by
  cases n with
  | zero =>
    rw [QC.Line.powSec_zero]
    exact fun _ _ _ _ _ => rfl
  | succ n =>
    induction n with
    | zero => rw [QC.Line.powSec_one]; exact hs
    | succ n ih => rw [QC.Line.powSec_double_succ]; exact ih.tensor hs

namespace EQC

open Langlands

variable {M : EQC G} {f : Y ⟶ X} {F : GD.Map H G f} {s : M.val.Sec}

private lemma zero_eval {A} {x y : X A} {a} (h : G.Edge a x y)
    (e : M.act h (s.eval x) = s.eval y) :
    (M.moveSec s - s.pull G.tgt).eval a = 0 := by
  obtain ⟨rfl, rfl⟩ := h
  exact sub_eq_zero.mpr e

lemma inv_supported (hc : F.Cart) (hr : Reduced G.arr) (hm : M.val.IsBundle)
    (hs : ((pull F).obj M).Inv (s.pull f))
    (hu : s.nonvanishing ⊆ range (ptMap f)) :
    M.Inv s := by
  refine (inv_iff _ _).mpr (sub_eq_zero.mp (QC.Sec.zero_of_dense_zero _ (hm.pull _) hr ?_))
  refine fun p => subset_closure ?_
  by_cases h : ptMap G.src p ∈ range (ptMap f)
  · obtain ⟨q, rfl⟩ := hc.sq.range_ptMap.symm.subset (mem_preimage.mpr h)
    cases q with | point _ a p =>
      have e : H.Edge a _ _ := ⟨rfl, rfl⟩
      rw [ptMap_point]
      exact QC.Sec.mem_zeroSet _ (zero_eval (e.push F) (hs e)) p
  · have h₁ : ptMap G.src p ∉ s.nonvanishing := mt (fun hv => hu hv) h
    have h₂ : ptMap G.tgt p ∉ s.nonvanishing := mt (fun hv => hu hv) (mt (hc.range p).mpr h)
    induction p using Pt.inductionField with | point _ a =>
      rw [ptMap_point, QC.Sec.nonvanishing_field, not_ne_iff] at h₁ h₂
      exact QC.Sec.mem_zeroSet _ (zero_eval ⟨rfl, rfl⟩ (by rw [h₁, h₂, map_zero])) _

end EQC

lemma ELine.cut_supported (L : ELine G) {f : Y ⟶ X} {F : GD.Map H G f}
    (hc : F.Cart) (hr : Reduced G.arr) {s : L.sheaf.val.Sec} {V}
    (hs : (L.pull F).sheaf.Inv (s.pull f))
    (hv : (s.pull f).nonvanishing = V) (hu : s.nonvanishing ⊆ range (ptMap f)) :
    L.cls.Cut (ptMap f '' V) := by
  rw [← hv, s.nonvanishing_pull L.isLine.isBundle, image_preimage_eq_of_subset hu]
  exact EPic.cut_cls.mpr ⟨s, EQC.inv_supported hc hr L.isLine.isBundle hs hu, rfl⟩

end OAI.NumberTheory.Langlands.AG
