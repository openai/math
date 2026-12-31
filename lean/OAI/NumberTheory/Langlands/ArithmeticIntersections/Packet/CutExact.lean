module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutDirect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAdd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutTable

/-!
# Exact tensoring
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
variable {X X' Y Y' R T : Cut S} {D E : Table S}

namespace Cut

theorem rk_tensor (b : Y.Bare) (d : Apart Y X) :
    (X ⊗ᵤ Y).rk = X.rk * Y.rk := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,h,k⟩ := d.symm.exists_direct b
  rw [tensor_place_of h, rk_place, rk_place, rk_place]
  exact S.len_rect _ _ k

theorem gap_tensor (b : Y.Bare) (d : Apart Y X) (d' : Apart Y X') :
    (X ⊗ᵤ Y).gap (X' ⊗ᵤ Y) = X.gap X' * Y.rk := by
  rw [Cut.gap, Cut.gap, ← inf_tensor b d d', rk_tensor b d, rk_tensor b (d.infK d'), sub_mul]

theorem tensor_gap (b : Y.Bare) (b' : Y'.Bare) (d : Apart X Y) (d' : Apart X Y') :
    (X ⊗ᵤ Y).gap (X ⊗ᵤ Y') = X.rk * Y.gap Y' := by
  rw [Cut.gap, Cut.gap, ← tensor_inf b b' d d', rk_tensor b d.symm,
    rk_tensor (b.of_le inf_le_left) (d.infK d').symm, mul_sub]

theorem sup_tensor (b : Y.Bare) (d : Apart Y X) (d' : Apart Y X') :
    (X ⊔ X') ⊗ᵤ Y = (X ⊗ᵤ Y) ⊔ (X' ⊗ᵤ Y) := by
  symm
  apply Cut.eq_of_le_of_rk_ge
  · exact sup_le (tensor_mono le_sup_left le_rfl) (tensor_mono le_sup_right le_rfl)
  rw [rk_tensor b (d.supK d'), Cut.rk_sup_eq, Cut.rk_sup_eq, gap_tensor b d d',
    rk_tensor b d', add_mul]

theorem tensor_sup (b : Y.Bare) (b' : Y'.Bare) (d : Apart X Y) (d' : Apart X Y') :
    X ⊗ᵤ (Y ⊔ Y') = (X ⊗ᵤ Y) ⊔ (X ⊗ᵤ Y') := by
  symm
  apply Cut.eq_of_le_of_rk_ge
  · exact sup_le (tensor_mono le_rfl le_sup_left) (tensor_mono le_rfl le_sup_right)
  rw [rk_tensor (b.sup b') (d.supK d').symm, Cut.rk_sup_eq, Cut.rk_sup_eq,
    tensor_gap b b' d d', rk_tensor b' d'.symm, mul_add]

theorem ker_tensor (b : Y.Bare) (d : Apart Y R) :
    R.ker ⊗ᵤ Y = (R ⊗ᵤ Y).ker :=
  ker_tensor_of b R.ran.in_keys Y.in_keys (d.ranK.symm.directKeys b)

theorem mulVal_tensor (b : Y.Bare) (d : Apart Y R) :
    R.mulVal ⊗ᵤ Y = (R ⊗ᵤ Y).mulVal :=
  mulVal_tensor_of b R.dom.in_keys Y.in_keys (d.domK.symm.directKeys b)

theorem dom_tensor (b : Y.Bare) (d : Apart Y R) :
    R.dom ⊗ᵤ Y = (R ⊗ᵤ Y).dom := by
  symm
  apply Cut.eq_of_le_of_rk_ge (dom_tensor_ge b _)
  refine le_of_eq (add_left_cancel (a := (R ⊗ᵤ Y).mulVal.rk) ?_)
  rw [rk_mulVal_add_rk_dom, ← mulVal_tensor b d, rk_tensor b d.mulValK,
    rk_tensor b d.domK, rk_tensor b d, ← add_mul, rk_mulVal_add_rk_dom]

theorem ran_tensor (b : Y.Bare) (d : Apart Y R) :
    R.ran ⊗ᵤ Y = (R ⊗ᵤ Y).ran := by
  rw [← dom_rev, dom_tensor b d.revK, rev_tensor b, dom_rev]

private theorem image_via_ran (R X : Cut S) :
    R.image X = (R ⊓ X.prod R.ran).ran := by
  apply ext
  intro y
  exact ⟨fun ⟨x,h,k⟩ => ⟨x,k,h,x,k⟩, fun ⟨x,k,h,_⟩ => ⟨x,h,k⟩⟩

theorem image_tensor (b : Y.Bare) (d : Apart Y R) (e : Apart Y X) :
    R.image X ⊗ᵤ Y = (R ⊗ᵤ Y).image (X ⊗ᵤ Y) := by
  rw [image_via_ran, image_via_ran, ran_tensor b (d.infK (e.prodK d.ranK)),
    inf_tensor b d (e.prodK d.ranK), prod_tensor b, ran_tensor b d]

end Cut

namespace Table

theorem Each.eq_of_contract_eq (h : D.Each X Y) (k : E.Each X' Y)
    (b : Y.Bare) (d : Apart Y X) (d' : Apart Y X')
    (he : D.contract = E.contract) : D = E :=
  (h.in_of ((X ⊔ X').in_keys.of_le le_sup_left) Y.in_keys).eq_of_contract_eq
    (k.in_of ((X ⊔ X').in_keys.of_le le_sup_right) Y.in_keys)
    ((d.supK d').symm.directKeys b) he

end Table

namespace Table
open scoped Classical

private def plus (D E : Table S) : Table S := fun p => D p + E p

private def minus (D : Table S) : Table S := fun p => -D p

private theorem finite (h : D.Each X Y) (r : Key) : Set.Finite (Function.support
    (fun p : Key × Key => if p.1 + p.2 = r then D p else 0)) := by
  refine (X.keys.finite_toSet.prod Y.keys.finite_toSet).subset ?_
  intro p hp
  by_contra hn
  apply hp
  dsimp only
  split
  · exact h.in_of X.in_keys Y.in_keys p hn
  · rfl

private theorem contract_plus (h : D.Each X Y) (k : E.Each X' Y) :
    (plus D E).contract = D.contract + E.contract := by
  apply Pt.ext
  intro r
  rw [contract_apply, Pt.add_apply, contract_apply, contract_apply,
    ← finsum_add_distrib (finite h r) (finite k r)]
  exact finsum_congr (fun p => by split <;> [rfl; exact (add_zero _).symm])

private theorem contract_minus (D : Table S) :
    (minus D).contract = -D.contract := by
  apply Pt.ext
  intro r
  rw [contract_apply, Pt.neg_apply, contract_apply, ← finsum_neg_distrib]
  exact finsum_congr (fun p => by split <;> [rfl; exact (neg_zero).symm])

end Table

namespace Cut

theorem seq_tensor (b : Y.Bare) (d : Apart Y R) (e : Apart Y T) :
    (R ≫ₖ T) ⊗ᵤ Y = (R ⊗ᵤ Y) ≫ₖ (T ⊗ᵤ Y) := by
  symm
  apply eq_of_dom_mulVal
  · apply le_pair.mpr
    intro x z
    rw [pair_mem_seq]; rintro ⟨y,h₀,k₀⟩
    obtain ⟨D,E,h,rfl,rfl⟩ := (pair_mem_tensor b).mp h₀
    obtain ⟨F,G,k,f,rfl⟩ := (pair_mem_tensor b).mp k₀
    cases show F = E from k.fst.eq_of_contract_eq h.snd b e.domK d.ranK f
    apply Table.Each.mem_pair _ b
    exact Table.pair_each.mpr ⟨fun l => ⟨E.col l,h.1 l,k.1 l⟩, h.fst.2, k.snd.2⟩
  · rw [← dom_tensor b (d.seqK e), dom_seq, dom_seq, image_tensor b d.revK e.domK,
      rev_tensor b, dom_tensor b e]
  · rw [← mulVal_tensor b (d.seqK e), mulVal_seq, mulVal_seq,
      image_tensor b e d.mulValK, mulVal_tensor b d]

theorem add_tensor (b : Y.Bare) (d : Apart Y R) (e : Apart Y T) :
    (R + T) ⊗ᵤ Y = R ⊗ᵤ Y + T ⊗ᵤ Y := by
  symm
  apply eq_of_dom_mulVal
  · apply le_pair.mpr
    intro x y
    rw [pair_mem_add]; rintro ⟨u,v,h₀,k₀,rfl⟩
    obtain ⟨D,E,h,rfl,rfl⟩ := (pair_mem_tensor b).mp h₀
    obtain ⟨F,G,k,f,rfl⟩ := (pair_mem_tensor b).mp k₀
    cases show F = D from k.fst.eq_of_contract_eq h.fst b e.domK d.domK f
    rw [← Table.contract_plus (D := E) (E := G) h.snd k.snd]
    apply Table.Each.mem_pair _ b
    exact Table.pair_each.mpr ⟨fun l => ⟨E.col l,G.col l, h.1 l, k.1 l, rfl⟩,
      h.fst.2, fun i => add_mem (h.snd.2 i) (k.snd.2 i)⟩
  · rw [← dom_tensor b (d.addK e), dom_add, dom_add, inf_tensor b d.domK e.domK,
      dom_tensor b d, dom_tensor b e]
  · rw [← mulVal_tensor b (d.addK e), mulVal_add, mulVal_add, sup_tensor b d.mulValK e.mulValK,
      mulVal_tensor b d, mulVal_tensor b e]

theorem neg_tensor (b : Y.Bare) (R : Cut S) :
    (-R) ⊗ᵤ Y = -(R ⊗ᵤ Y) := by
  have le (R : Cut S) : (-R) ⊗ᵤ Y ≤ -(R ⊗ᵤ Y) := by
    apply le_pair.mpr
    intro x y h₀
    obtain ⟨D,E,h,rfl,rfl⟩ := (pair_mem_tensor b).mp h₀
    rw [pair_mem_neg, ← Table.contract_minus]
    apply Table.Each.mem_pair _ b
    exact Table.pair_each.mpr ⟨h.1, h.fst.2, fun i => neg_mem (h.snd.2 i)⟩
  exact le_antisymm (le R) (by simpa using neg_mono (le (-R)))

theorem sub_tensor (b : Y.Bare) (d : Apart Y R) (e : Apart Y T) :
    (R - T) ⊗ᵤ Y = R ⊗ᵤ Y - T ⊗ᵤ Y := by
  rw [sub_def, add_tensor b d e.negK, neg_tensor b]
  rfl

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
