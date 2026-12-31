module

public import OAI.NumberTheory.Langlands.AG.Bank
public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
# A criterion for palette equivariance from field points
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.palette

open Set _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {X Z Y W : Space k} {f : Z ⟶ X} {g : W ⟶ Y} {a : W ⟶ Z} {b : Y ⟶ X}
  {α : Type} (cf : Colorable f) (s : IsPullback a g f b)

variable {G : GD X} {H : GD Y} {P : G.Action f} {Q : H.Action g} {F : H.Map G b}

lemma Picked.act {x : palette f α A} {z : Z A} {i : α}
    (h : Picked x z i) (P : G.Action f) (m : G.arr A) (e e') :
    Picked ((action P α).act m x e) (P.act m z e') i := by
  unfold Picked
  rw [read_act]
  have he : G.src.app (G.arr.map (𝟙 A) m) = f.app z := by
    rwa [G.arr.map_id]
  have he' : P.act (G.arr.map (𝟙 A) m) z he = P.act m z e' :=
    P.act_congr (G.arr.map_id _) rfl
  refine ⟨?_,?_⟩
  · rw [X.map_id,P.app_act]
    rfl
  · rw [Coloring.color_act' P m (read x) e _ _ _ _ he']
    exact h.color _

private lemma round (P : G.Action f) (F : H.Map G b) (m n : H.arr A) (e)
    (y : Y A) (hid : H.comp m n e = H.id.app y)
    (z : Z A) (hz hz') :
    P.act (F.arr.app n) (P.act (F.arr.app m) z hz) hz' = z := by
  have ee : G.tgt.app (F.arr.app m) = G.src.app (F.arr.app n) := by rw [F.src,F.tgt,e]
  have he : G.comp _ _ ee = G.id.app (b.app y) :=
    (F.comp m n e).symm.trans (by rw [hid,F.map_id])
  rw [← P.act_comp _ _ _ ee hz]
  have : G.src.app (G.id.app (b.app y)) = f.app z := by
    rw [← he,G.src_comp,hz]
  exact (P.act_congr he rfl).trans (P.act_id _ _ this)

theorem equivariant_of_picked {u : W ⟶ palette f α}
    (over : ∀ {A} (w : W A), (proj f α).app (u.app w) = b.app (g.app w))
    (forward : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A →
      ∀ (m : H.arr A) w z i e e', Picked (u.app w) z i →
      Picked (u.app (Q.act m w e)) (P.act (F.arr.app m) z e') i) :
    Q.Equivariant (action P α) F u := by
  have main {A : CommAlgCat.{0} k} (hA : IsField A) (m : H.arr A) (w) (e e') z i :
      Picked (u.app (Q.act m w e)) z i ↔
      Picked ((action P α).act (F.arr.app m) (u.app w) e') z i := by
    let n := H.inv.app m
    have hns : H.src.app n = H.tgt.app m := H.src_inv m
    have hnt : H.tgt.app n = H.src.app m := H.tgt_inv m
    have eqn : G.src.app (F.arr.app n) = G.tgt.app (F.arr.app m) := by rw [F.src,F.tgt,hns]
    by_cases ez : G.src.app (F.arr.app n) = f.app z
    · have ezz : G.src.app (F.arr.app m) = f.app (P.act _ z ez) := by
        rw [P.app_act,F.tgt,F.src,hnt]
      have hz := round P F n m hnt _ (H.inv_comp ..) z ez ezz
      constructor
      · intro h
        have t := forward hA n (Q.act m w e) z i (by rw [Q.app_act,hns]) ez h
        rw [Q.inv_act] at t
        exact hz ▸ t.act P (F.arr.app m) e' ezz
      · intro h
        have t := h.act P (F.arr.app n) (by rw [(action P α).app_act,eqn]) ez
        rw [round (action P α) F m n hns.symm _ (H.comp_inv ..)] at t
        exact hz ▸ forward hA m w _ _ e ezz t
    · apply iff_of_false
      · intro h
        apply ez; rw [← h.over,over,Q.app_act,eqn,F.tgt]
      · intro h
        apply ez; rw [← h.over,(action P α).app_act,eqn]
  refine ⟨over, fun m w e => ext_picked ?_ ?_⟩
  · rw [over,Q.app_act,(action P α).app_act,F.tgt]
  · intro B hB φ z i
    rw [← u.naturality,← Q.act_map, ← (action P α).act_map]
    let m' := H.arr.map φ m
    let w' := W.map φ w
    have ew' : H.src.app m' = g.app w' := by
      rw [H.src.naturality,g.naturality,e]
    have eu' : G.src.app (F.arr.app m') = (proj f α).app (u.app w') := by
      rw [over,F.src,ew']
    rw [main hB m' w' ew' eu']
    exact iff_of_eq (congrArg (fun x => Picked x z i)
      ((action P α).act_congr (F.arr.naturality ..) (u.naturality ..)))

lemma bank_equivariant (h : Q.Equivariant P F a) (α : Type) :
    (action Q α).Equivariant (action P α) F (bank cf s α) := by
  apply equivariant_of_picked (bank_proj_app cf s)
  intro A _ m x z i e e' hx
  obtain ⟨w,hw,rfl⟩ := (picked_bank ..).mp hx
  exact (picked_bank ..).mpr ⟨_,hw.act Q m e (e.trans hw.over),h.act ..⟩

end OAI.NumberTheory.Langlands.AG.palette
