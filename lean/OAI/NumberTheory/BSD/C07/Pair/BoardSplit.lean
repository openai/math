module

public import OAI.NumberTheory.BSD.C09.Rect
public import OAI.NumberTheory.BSD.C07.Pair.Board
public import OAI.NumberTheory.BSD.C07.Pair.HorizSplit
public import OAI.NumberTheory.BSD.C14.Box.PointSpec

/-!
# Splitting off horizontal spectators

Given a grouping of horizontal axes, identify the board with its first
part tensored with the spectator. Slot, vertical panel and horizontal
panels in the first group become cylinders on the smaller board.
This formula carries over directly to rectangles and cones (a lattice
calculation, also on the fibers).
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C07.Board
open AC Bundle

variable [_root_.OAI.NumberTheory.BSD.RFClosed]

variable {S : ArithSys} {E : Geo} {κ η α β : Type}
  [Finite κ] [Finite η] [Finite α] [Finite β]
  (T : Board S E κ η) (e : α ⊕ β ≃ η)

abbrev left : Board S E κ α := { T with c := fun i => T.c (e (.inl i)) }

omit [Finite β] in
theorem left_eq : T.left e = T.take (e ∘ Sum.inl) := rfl

omit [Finite β] in
theorem Valid.left {T : Board S E κ η} {m : PktMode} (ht : T.Valid m) :
    (T.left e).Valid m :=
  ht.take (e ∘ Sum.inl)

abbrev right := horizObj S.coord (fun i => T.c (e (.inr i)))

def split : T.obj ≅ᵦ (T.left e).obj ⊗ᵦ T.right e :=
  ((Iso.refl _).tens (horizSplit S.coord T.c e)).trans (assoc ..).symm

section
variable {E' : Geo} {κ' : Type} [Finite κ'] {T' : Board S E' κ' η}

theorem assoc_split :
    (assoc T.vert (T.left e).horiz (T.right e)).hom ∘ᵦ (T.split e).hom =
      T.vert.id ⊗ₕᵦ (horizSplit S.coord T.c e).hom := by
  rw [split, Iso.trans_hom, Iso.hom_symm_hom_assoc]
  rfl

variable {T}

theorem split_nat_of_sq (f : T.vert ⟶ᵦ T'.vert) (g : T.horiz ⟶ᵦ T'.horiz)
    (l : (T.left e).horiz ⟶ᵦ (T'.left e).horiz) (r : T.right e ⟶ᵦ T'.right e)
    (h : (horizSplit S.coord T'.c e).hom ∘ᵦ g =
      l ⊗ₕᵦ r ∘ᵦ (horizSplit S.coord T.c e).hom) :
    (T'.split e).hom ∘ᵦ f ⊗ₕᵦ g = (f ⊗ₕᵦ l) ⊗ₕᵦ r ∘ᵦ (T.split e).hom := by
  rw [← (assoc T'.vert (T'.left e).horiz (T'.right e)).cancel_left,
    ← Hom.comp_assoc, assoc_split, Hom.tens_comp_tens, Hom.id_comp, h,
    ← Hom.comp_assoc, assoc_nat, Hom.comp_assoc, assoc_split,
    Hom.tens_comp_tens, Hom.comp_id]

theorem split_nat (f : T.vert ⟶ᵦ T'.vert)
    (g : ∀ i, Horiz.Z S.coord (T.c i) ⟶ᵦ Horiz.Z S.coord (T'.c i)) :
    (T'.split e).hom ∘ᵦ f ⊗ₕᵦ Hom.tensor g =
      (f ⊗ₕᵦ Hom.tensor (fun i => g (e (.inl i)))) ⊗ₕᵦ Hom.tensor (fun j => g (e (.inr j))) ∘ᵦ
        (T.split e).hom :=
  split_nat_of_sq e _ _ _ _ (horizSplit_nat S.coord e g)

end

theorem dmap_split (X : T.vert.DCut) (Y : (T.left e).horiz.DCut) (Z : (T.right e).DCut) :
    (T.split e).fiber.hom.dmap ((X ⊗ᵈ Y) ⊗ᵈ Z) =
      X ⊗ᵈ (horizSplit S.coord T.c e).fiber.hom.dmap (Y ⊗ᵈ Z) := by
  rw [split]
  simp only [tens_fiber, Iso.trans_fiber, Iso.symm_fiber, assoc_fiber, Iso.tens_fiber,
    Iso.refl_fiber, Obj.Iso.trans_hom, Obj.Iso.tens_hom, Obj.Hom.comp_dmap]
  rw [Obj.dmap_assoc_symm_tens, Obj.Iso.dmap_tens, Obj.Iso.refl_hom, Obj.Hom.id_dmap]

theorem dmap_split_vert (X : T.vert.DCut) :
    (T.split e).fiber.hom.dmap
        ((X ⊗ᵈ (⊤ : (T.left e).horiz.DCut)) ⊗ᵈ (⊤ : (T.right e).DCut)) =
      X ⊗ᵈ (⊤ : T.horiz.DCut) := by
  rw [dmap_split, Obj.DCut.top_tens_top]
  exact congrArg (X ⊗ᵈ ·) (map_top (horizSplit S.coord T.c e).fiber.dmapIso)

theorem dmap_split_slot (b : Box) :
    (T.split e).fiber.hom.dmap ((T.left e).slot b ⊗ᵈ (⊤ : (T.right e).DCut)) =
      T.slot b :=
  T.dmap_split_vert e _

theorem dmap_split_v (u : Col κ) (g : Dyad) (d : ℝ) :
    (T.split e).fiber.hom.dmap ((T.left e).v u g d ⊗ᵈ (⊤ : (T.right e).DCut)) =
      T.v u g d :=
  T.dmap_split_vert e _

theorem dmap_split_h_inl (i : α) (g : Dyad) (k : ℝ) :
    (T.split e).fiber.hom.dmap ((T.left e).h i g k ⊗ᵈ (⊤ : (T.right e).DCut)) =
      T.h (e (.inl i)) g k := by
  rw [h, h, dmap_split, dmap_horizSplit_inl]

theorem dmap_split_h_inr (j : β) (g : Dyad) (k : ℝ) :
    (T.split e).fiber.hom.dmap ((⊤ : (T.left e).obj.DCut) ⊗ᵈ
        horizPkt S.coord E (fun i => T.c (e (.inr i))) j g k) =
      T.h (e (.inr j)) g k := by
  rw [h, ← Obj.DCut.top_tens_top, dmap_split, dmap_horizSplit_inr]

variable (P : S.A.Point)

theorem dmap_split_dspec (X : (T.left e).obj.DCut) (Z : (T.right e).DCut) :
    (P.map (T.split e).hom).dmap (P.dbox (T.left e).obj (T.right e)
      (P.dspec (T.left e).obj X) (P.dspec (T.right e) Z)) =
        P.dspec T.obj ((T.split e).fiber.hom.dmap (X ⊗ᵈ Z)) := by
  rw [← P.dspec_tens, P.dmap_dspec_iso]
  rfl

theorem dmap_split_slotAt (b : Box) :
    (P.map (T.split e).hom).dmap
        (P.dbox (T.left e).obj (T.right e) ((T.left e).slotAt P b) ⊤) =
      T.slotAt P b := by
  rw [slotAt, slotAt, ← P.dspec_top, dmap_split_dspec, dmap_split_slot]

theorem dmap_split_vAt (u : Col κ) (g : Dyad) (d : ℝ) :
    (P.map (T.split e).hom).dmap
        (P.dbox (T.left e).obj (T.right e) ((T.left e).vAt P u g d) ⊤) =
      T.vAt P u g d := by
  rw [vAt, vAt, ← P.dspec_top, dmap_split_dspec, dmap_split_v]

theorem dmap_split_hAt_inl (i : α) (g : Dyad) (k : ℝ) :
    (P.map (T.split e).hom).dmap
        (P.dbox (T.left e).obj (T.right e) ((T.left e).hAt P i g k) ⊤) =
      T.hAt P (e (.inl i)) g k := by
  rw [hAt, hAt, ← P.dspec_top, dmap_split_dspec, dmap_split_h_inl]

theorem dmap_split_hAt_inr (j : β) (g : Dyad) (k : ℝ) :
    (P.map (T.split e).hom).dmap (P.dbox (T.left e).obj (T.right e) ⊤
      (P.dspec (T.right e) (horizPkt S.coord E (fun i => T.c (e (.inr i))) j g k))) =
        T.hAt P (e (.inr j)) g k := by
  rw [hAt, ← P.dspec_top, dmap_split_dspec, dmap_split_h_inr]

def up : CompleteLatticeHom (P.obj (T.left e).obj).DCut (P.obj T.obj).DCut :=
  (show CompleteLatticeHom _ _ from (P.mapIso (T.split e)).dmapIso).comp
    (completeOfContinuous (P.dleft (T.left e).obj (T.right e)) (by
      rw [show ⇑(P.dleft (T.left e).obj (T.right e)) =
        (Function.uncurry (P.dbox (T.left e).obj (T.right e))) ∘ (fun x => (x, ⊤)) from rfl]
      exact (P.continuous_dbox _ _).comp (continuous_id.prodMk continuous_const)))

theorem up_apply (X : (P.obj (T.left e).obj).DCut) :
    T.up e P X = (P.map (T.split e).hom).dmap (P.dbox (T.left e).obj (T.right e) X ⊤) :=
  rfl

theorem dmap_split_rectAt (u : Col κ) (i : α) (τ g : Dyad) (d k : ℝ) :
    (P.map (T.split e).hom).dmap
        (P.dbox (T.left e).obj (T.right e) ((T.left e).rectAt P u i τ g d k) ⊤) =
      T.rectAt P u (e (.inl i)) τ g d k := by
  rw [← up_apply, rectAt, rectAt, map_inf, up_apply, up_apply,
    dmap_split_vAt, dmap_split_hAt_inl]

theorem dmap_split_diagAt (u : Col κ) (i : α) (τ : Dyad) (l d : ℝ) :
    (P.map (T.split e).hom).dmap
        (P.dbox (T.left e).obj (T.right e) ((T.left e).diagAt P u i τ l d) ⊤) =
      T.diagAt P u (e (.inl i)) τ l d := by
  rw [← up_apply]
  simp only [diagAt, diagCut, triCut, map_iSup, map_inf]
  simp only [up_apply, dmap_split_slotAt, dmap_split_rectAt]

variable {ι : Type}

theorem dmap_split_coneAt [Fintype ι] (u : ι → Col κ) (j : ι → α) (τ : ι → Dyad) (l d : ℝ) :
    (P.map (T.split e).hom).dmap
        (P.dbox (T.left e).obj (T.right e) ((T.left e).coneAt P u j τ l d) ⊤) =
      T.coneAt P u (fun i => e (.inl (j i))) τ l d := by
  rw [← up_apply]
  simp only [coneAt, coneCut, map_iSup, map_inf, map_iInf]
  simp only [up_apply, dmap_split_slotAt, dmap_split_rectAt]

theorem dmap_split_diagsAt (u : ι → Col κ) (j : ι → α) (τ : ι → Dyad) (l d : ι → ℝ) :
    (P.map (T.split e).hom).dmap
        (P.dbox (T.left e).obj (T.right e) ((T.left e).diagsAt P u j τ l d) ⊤) =
      T.diagsAt P u (fun i => e (.inl (j i))) τ l d := by
  rw [← up_apply, diagsAt, diagsAt, map_iInf]
  exact iInf_congr fun i => T.dmap_split_diagAt e P _ _ _ _ _

theorem dmap_split_rect (u : Col κ) (i : α) (τ g : Dyad) (d k : ℝ) :
    (T.split e).fiber.hom.dmap
        ((T.left e).rect u i τ g d k ⊗ᵈ (⊤ : (T.right e).DCut)) =
      T.rect u (e (.inl i)) τ g d k :=
  T.dmap_split_rectAt e S.A.genPoint u i τ g d k

theorem dmap_split_diag (u : Col κ) (i : α) (τ : Dyad) (l d : ℝ) :
    (T.split e).fiber.hom.dmap
        ((T.left e).diag u i τ l d ⊗ᵈ (⊤ : (T.right e).DCut)) =
      T.diag u (e (.inl i)) τ l d :=
  T.dmap_split_diagAt e S.A.genPoint u i τ l d

theorem dmap_split_cone [Fintype ι] (u : ι → Col κ) (j : ι → α) (τ : ι → Dyad) (l d : ℝ) :
    (T.split e).fiber.hom.dmap
        ((T.left e).cone u j τ l d ⊗ᵈ (⊤ : (T.right e).DCut)) =
      T.cone u (fun i => e (.inl (j i))) τ l d :=
  T.dmap_split_coneAt e S.A.genPoint u j τ l d

theorem dmap_split_diags (u : ι → Col κ) (j : ι → α) (τ : ι → Dyad) (l d : ι → ℝ) :
    (T.split e).fiber.hom.dmap
        ((T.left e).diags u j τ l d ⊗ᵈ (⊤ : (T.right e).DCut)) =
      T.diags u (fun i => e (.inl (j i))) τ l d :=
  T.dmap_split_diagsAt e S.A.genPoint u j τ l d

end OAI.NumberTheory.BSD.C07.Board
