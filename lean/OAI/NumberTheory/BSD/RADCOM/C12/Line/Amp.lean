module

public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Action
import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange

/-! # Tensoring with spectators -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
open CategoryTheory Sheet Arr Ob

variable {W : Coh} {X : AG.Space KB} {F : W.LineAction X}

attribute [local wt] src_map tgt_map

theorem amp_obj (F : W.LineAction X) (A l) :
    (F.amp A).obj l = F.obj l * A := rfl

theorem amp_map (F : W.LineAction X) (A l m s) :
    (F.amp A).map l m s = F.map l m s * A.id := rfl

theorem Linear.amp [W.C.Linear KB] [W.C.Compatible KB] (h : F.Linear) (A) :
    (F.amp A).Linear where
  map_sca l a := by rw [amp_map, h.map_sca, amp_obj, Compatible.tensor]

theorem Ex.amp (h : F.Ex) {A} (ha : W.Bundle A) : (F.amp A).Ex where
  bundle l := (h.bundle l).mul ha
  map_one l := by rw [amp_map, h.map_one, amp_obj, Ob.id_mul]
  map_add l m s t hs ht := by rwₒ [amp_map, h.map_add l m hs ht, add_mul_arr]; rfl
  map_comp l m n s t hs ht := by rwₒ [amp_map, amp_map, amp_map, ← comp_mul_id, h.map_comp l m n hs ht]
  shortExact l D s t hs ht hb := by
    let M := plusMul (F.obj (l+D)) (F.obj (l+D)) A
    have p := ha.flat.shortExact_mul_id (h.shortExact l D hs ht hb)
    have u : Conj (F.obj l * A).id M (F.col l D s t * A.id) ((F.amp A).col l D s t) := by
      simp only [M, col, amp_map]
      refine ⟨by wt, by wt, by wt, iso_plusMul .., ?_⟩
      rwₒ [plusMul_pair, comp_id]
    have v : Conj M (F.obj (l+D+D) * A).id (F.row l D s t * A.id)
        ((F.amp A).row l D s t) := by
      simp only [M, row, amp_map]
      refine ⟨by wt, by wt, iso_plusMul .., by wt, ?_⟩
      rwₒ [id_comp, copair_mul (X := F.obj (l+D)) (Y := F.obj (l+D)) (Z := A), neg_mul_arr]
    exact (u.shortExact_iff v).mp p

variable {P Y : AG.Space KB} {l : P ⟶ X} {r : P ⟶ Y}
  {G : W.LineAction P} {H : W.LineAction Y}
  {γ : AG.Line X → AG.Line Y → W.C.Arr}

theorem Product.amp (h : G.Product l r F H γ) (A B) :
    ∃ γ', (G.amp (A*B)).Product l r (F.amp A) (H.amp B) γ' := by
  refine ⟨fun L M => γ L M * (A*B).id ⊚ interchange (F.obj L) A (H.obj M) B, ?_, ?_, ?_⟩
  · intro L M
    rw [amp_obj, amp_obj, amp_obj]
    have t := h.on L M
    wt
  · intro L M
    have t := h.on L M
    have i := h.iso L M
    wt
  · intro L L' M M' s t hs ht
    have a := h.on L M
    have b := h.on L' M'
    rwₒ [amp_map, amp_map, amp_map, ← comp_assoc, ← comp_mul_id,
      comp_assoc (γ L' M' * _),
      interchange_nat_on (b := A) (d := B) (F.map_on ..) (by wt) (H.map_on ..) (by wt),
      ← Ob.id_mul, ← comp_assoc, ← comp_mul_id, h.natural L L' M M' hs ht]

end OAI.NumberTheory.BSD.RADCOM.Coh.LineAction
