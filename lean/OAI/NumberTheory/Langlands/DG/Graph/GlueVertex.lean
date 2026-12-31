module

public import OAI.NumberTheory.Langlands.DG.Graph.QuiverFull
public import OAI.NumberTheory.Langlands.DG.Restrict
import OAI.NumberTheory.Langlands.DG.SwapDiag
public import OAI.NumberTheory.Langlands.DG.SeqConst
import OAI.NumberTheory.Langlands.DG.Component

/-!
# Gluing quiver cocones under a cross-edge extension criterion
-/

public section

namespace OAI.NumberTheory.Langlands.DG.Graph

open CategoryTheory Category

section Basic

variable {C A B : Type*} [Category* C] [Category* A] [Category* B]

/-- Ability to glue vertices of a quiver along maps that admit extension
across each edge. -/
structure CanGlue (G : Graph) (u : G.Obj → C ⥤ B) : Prop where
  out (X : C) (v : G.Obj → B) (t : ∀ i, (u i).obj X ⟶ v i) :
    (∀ ⦃i j⦄, G.edge i j → ∀ f : (u i).obj X ⟶ v j, ∃ g, t i ≫ g = f) →
    ∃ (Y : C) (l : X ⟶ Y), ∀ i, ∃ e : (u i).obj Y ≅ v i, (u i).map l ≫ e.hom = t i
  into (X : C) (v : G.Obj → B) (t : ∀ i, v i ⟶ (u i).obj X) :
    (∀ ⦃i j⦄, G.edge i j → ∀ f : v i ⟶ (u j).obj X, ∃ g, g ≫ t j = f) →
    ∃ (Y : C) (l : Y ⟶ X), ∀ i, ∃ e : v i ≅ (u i).obj Y, e.hom ≫ (u i).map l = t i

lemma CanGlue.comp {G : Graph} {u : G.Obj → C ⥤ B} (h : G.CanGlue u)
    (F : A ⥤ C) [F.Full] [F.EssSurj] :
    G.CanGlue (fun i => F ⋙ u i) where
  out X v t k := by
    obtain ⟨Y,l,w⟩ := h.out (F.obj X) v t k
    obtain ⟨Y',⟨d⟩⟩ := Functor.EssSurj.mem_essImage F Y
    refine ⟨Y',F.preimage (l ≫ d.inv), fun i => ?_⟩
    obtain ⟨e,r⟩ := w i
    refine ⟨(u i).mapIso d ≪≫ e, ?_⟩
    change (u i).map (F.map (F.preimage _)) ≫ (u i).map d.hom ≫ _ = _
    rw [F.map_preimage, ← assoc, ← Functor.map_comp, assoc, Iso.inv_hom_id, comp_id,r]
  into X v t k := by
    obtain ⟨Y,l,w⟩ := h.into (F.obj X) v t k
    obtain ⟨Y',⟨d⟩⟩ := Functor.EssSurj.mem_essImage F Y
    refine ⟨Y',F.preimage (d.hom ≫ l), fun i => ?_⟩
    obtain ⟨e,r⟩ := w i
    refine ⟨e ≪≫ (u i).mapIso d.symm, ?_⟩
    change (e.hom ≫ (u i).map d.inv) ≫ (u i).map (F.map (F.preimage _)) = _
    rw [F.map_preimage, assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc,r]

end Basic

variable (G : Graph) (D : DGCat.{0})

lemma glue_vert : G.CanGlue (fun i => (vert (K := G.shape) D i).h) where
  out X v t k := by
    choose b w using fun i j (a : G.edge i j) => k a (X.arm (G.arrow_gen a) ≫ t j)
    obtain ⟨l,r⟩ := G.full (X := X) (Y := G.ofArms v (b _ _)) t (fun a => by
      rw [G.ofArms_arm]; exact (w _ _ a).symm)
    exact ⟨_,l,fun i => ⟨.refl _, (comp_id _).trans (r i)⟩⟩
  into X v t k := by
    choose b w using fun i j (a : G.edge i j) => k a (t i ≫ X.arm (G.arrow_gen a))
    obtain ⟨l,r⟩ := G.full (X := G.ofArms v (b _ _)) (Y := X) t (fun a => by
      rw [G.ofArms_arm]; exact w _ _ a)
    exact ⟨_,l,fun i => ⟨.refl _, (id_comp _).trans (r i)⟩⟩

noncomputable abbrev focus (K : Shape) (i : G.Obj) :=
  ((vert (K := G.shape) D i).post K).h

lemma glue_focus (K : Shape) : G.CanGlue (G.focus D K) := by
  have : (swapDiag K G.shape D).h.IsEquivalence :=
    .mk' (swapDiag G.shape K D).h
      (eqToIso (by rw [← Strict.comp_h, swapDiag_swapDiag, Strict.id_h]))
      (eqToIso (by rw [← Strict.comp_h, swapDiag_swapDiag, Strict.id_h]))
  have h := (G.glue_vert _).comp (swapDiag K G.shape D).h
  simp_rw [← Strict.comp_h, vert_swap] at h
  exact h

variable {D}

lemma atV_focus {K : Shape} {X Y : Diag K (G.shape ⤇ D)} (f : X ⟶ Y) (i : G.Obj) (j : K.Obj) :
    atV ((G.focus D K i).map f) j = atV (atV f j) i :=
  atV_post _ _ _

lemma focus_step (Y : Diag seq (G.shape ⤇ D)) (i : G.Obj) (n : ℕ) :
    ((G.focus D seq i).obj Y).step n = atV (Y.step n) i :=
  (vert (K := G.shape) D i).post_arm Y (seq.arrow_gen n)

lemma seq_const_of_focus {Y : Diag seq (G.shape ⤇ D)}
    (h : ∀ i, seq.IsConst ((G.focus D seq i).obj Y)) : seq.IsConst Y :=
  fun n => G.isIso (fun i => by rw [← G.focus_step]; exact h i n)

lemma glue_seq (X : Diag seq (G.shape ⤇ D)) (v : G.Obj → D.Obj)
    (t : ∀ i, (G.focus D seq i).obj X ⟶ seq.const (v i))
    (k : ∀ ⦃i j⦄, G.edge i j → ∀ f : (G.focus D seq i).obj X ⟶ seq.const (v j),
      ∃ g, t i ≫ g = f) :
    ∃ (B : Diag G.shape D) (l : ∀ n, X.ob n ⟶ B),
      (∀ n, X.step n ≫ l (n+1) = l n) ∧
      ∀ n i, ∃ e : B.ob i ≅ v i, atV (l n) i ≫ e.hom = atV (t i) n := by
  obtain ⟨Y,f,h⟩ := (G.glue_focus D seq).out X (fun i => seq.const (v i)) t k
  have yc := G.seq_const_of_focus (Y := Y) fun i =>
    (seq.isConst_const _).iso (h i).choose.symm
  obtain ⟨d⟩ := yc.iso_const
  refine ⟨_, fun n => atV (f ≫ d.hom) n, fun n => ?_, fun n i => ?_⟩
  · rw [seq.naturality,seq.const_step]
    exact comp_id _
  · obtain ⟨e,w⟩ := h i
    let F := G.focus D seq i
    let e' := (F.mapIso d).symm ≪≫ e
    have w' : F.map (f ≫ d.hom) ≫ e'.hom = t i := by
      change _ ≫ F.map d.inv ≫ _ = _
      rw [← assoc, ← F.map_comp, assoc, Iso.hom_inv_id, comp_id]
      exact w
    refine ⟨isoV e' n, ?_⟩
    rw [← w',atV_comp]
    rw [← G.atV_focus]
    rfl

lemma focus_back (Y : Diag twr (G.shape ⤇ D)) (i : G.Obj) (n : ℕ) :
    ((G.focus D twr i).obj Y).back n = atV (Y.back n) i :=
  (vert (K := G.shape) D i).post_arm Y (twr.arrow_gen n)

lemma twr_const_of_focus {Y : Diag twr (G.shape ⤇ D)}
    (h : ∀ i, twr.IsConst ((G.focus D twr i).obj Y)) : twr.IsConst Y :=
  fun n => G.isIso (fun i => by rw [← G.focus_back]; exact h i n)

lemma glue_twr (X : Diag twr (G.shape ⤇ D)) (v : G.Obj → D.Obj)
    (t : ∀ i, twr.const (v i) ⟶ (G.focus D twr i).obj X)
    (k : ∀ ⦃i j⦄, G.edge i j → ∀ f : twr.const (v i) ⟶ (G.focus D twr j).obj X,
      ∃ g, g ≫ t j = f) :
    ∃ (B : Diag G.shape D) (l : ∀ n, B ⟶ X.ob n),
      (∀ n, l (n+1) ≫ X.back n = l n) ∧
      ∀ n i, ∃ e : v i ≅ B.ob i, e.hom ≫ atV (l n) i = atV (t i) n := by
  obtain ⟨Y,f,h⟩ := (G.glue_focus D twr).into X (fun i => twr.const (v i)) t k
  have yc := G.twr_const_of_focus (Y := Y) fun i =>
    (twr.isConst_const _).iso (h i).choose
  obtain ⟨d⟩ := yc.iso_const
  refine ⟨_, fun n => atV (d.inv ≫ f) n, fun n => ?_, fun n i => ?_⟩
  · rw [← twr.naturality,twr.const_back]
    exact id_comp _
  · obtain ⟨e,w⟩ := h i
    let F := G.focus D twr i
    let e' := e ≪≫ F.mapIso d
    have w' : e'.hom ≫ F.map (d.inv ≫ f) = t i := by
      change (_ ≫ F.map d.hom) ≫ _ = _
      rw [assoc, ← F.map_comp, Iso.hom_inv_id_assoc]
      exact w
    refine ⟨isoV e' n, ?_⟩
    rw [← w',atV_comp]
    rw [← G.atV_focus]
    rfl

end OAI.NumberTheory.Langlands.DG.Graph
