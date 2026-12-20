module

public import OAI.NumberTheory.BSD.C09.Chart.Pull

/-!
# Transport across a full-degree graph

A graph rule that works even *before* constructing a chart. Lets us
postpone proving invariance of degrees on mixed cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Degree

/-- Restricting a transverse cut of full degree. -/
theorem extd_transversal {L : Type*} [RankLat L] (D : Degree L)
    {c b w : L} (meet : c ⊓ b = ⊥) (join : c ⊔ b = ⊤)
    (tight : D.extd b + D.extd c = D.extd ⊤) (le : b ≤ w) :
    D.extd (w ⊓ c) + D.extd b = D.extd w := by
  apply le_antisymm
  · refine (D.supermod_extd _ _).trans_eq ?_
    rw [inf_assoc, meet, inf_bot_eq, inf_sup_assoc_of_le _ le, join, inf_top_eq, extd_bot, zero_add]
  · have hc : D.extd c ≠ ⊥ :=
      (WithBot.add_ne_bot.mp (by rw [tight]; simp)).2
    have : w ⊔ c = ⊤ := top_unique (by rw [← join, sup_comm c]; exact sup_le_sup le le_rfl)
    rw [← WithBot.add_le_add_iff_right hc, add_assoc, tight, ← this]
    exact D.supermod_extd w c

variable {G : Stage} [G.Full] {X Y : G.Obj}

/-- If the graph of an isomorphism is full-degree on both sides,
the isomorphism transports degrees. -/
theorem extd_iso_of_graph
    (D : Degree (X ×ₒ Y).Cut) (A : Degree X.Cut) (B : Degree Y.Cut)
    (prod : ∀ U V, D.extd (U.prod V) = A.extd U + B.extd V)
    (e : X ≅ₒ Y)
    (graph : D.extd e.hom.graph = A.extd ⊤) (top : A.extd ⊤ = B.extd ⊤)
    (U) :
    B.extd (e.cut U) = A.extd U := by
  have total : D.extd ⊤ = A.extd ⊤ + B.extd ⊤ := by rw [← prod, Cut.prod_top_top]
  have same :
      U.prod ⊤ ⊓ e.hom.graph = (⊤ : X.Cut).prod (e.cut U) ⊓ e.hom.graph := by
    apply Cut.ext
    rintro ⟨x,y⟩
    simp only [Cut.mem_inf, Cut.mem_prod, Cut.mem_top, Hom.mem_graph, true_and, and_true]
    change (x ∈ U ∧ e x = y) ↔ y ∈ e.cut U ∧ e x = y
    apply and_congr_left
    rintro rfl
    rw [e.apply_mem_cut]
  have h :
      D.extd (U.prod ⊤ ⊓ e.hom.graph) + D.extd ((⊥ : X.Cut).prod (⊤ : Y.Cut)) =
        D.extd (U.prod ⊤) := by
    apply D.extd_transversal
    · apply bot_unique
      rintro ⟨x,y⟩
      simp only [Cut.mem_inf, Cut.mem_prod, Hom.mem_graph, Cut.mem_bot]
      rintro ⟨rfl,rfl,_⟩
      rw [map_zero]
      rfl
    · apply top_unique
      rintro ⟨x,y⟩ -
      refine Cut.mem_sup.mpr ⟨(x,e x),rfl,(0,y-e x),by simp,?_⟩
      change (x+0,e x + (y-e x)) = (x,y)
      simp
    · rw [prod, extd_bot, zero_add, graph, total, add_comm]
    · intro p hp
      rw [Cut.mem_prod] at hp ⊢
      exact ⟨(bot_le : ⊥ ≤ U) hp.1,hp.2⟩
  have k :
      D.extd ((⊤ : X.Cut).prod (e.cut U) ⊓ e.hom.graph) +
          D.extd ((⊤ : X.Cut).prod (⊥ : Y.Cut)) =
        D.extd ((⊤ : X.Cut).prod (e.cut U)) := by
    apply D.extd_transversal
    · apply bot_unique
      rintro ⟨x,y⟩
      simp only [Cut.mem_inf, Cut.mem_prod, Hom.mem_graph, Cut.mem_bot]
      rintro ⟨hxy,-,rfl⟩
      have : x = 0 := e.injective (by rw [map_zero]; exact hxy)
      subst x
      rfl
    · apply top_unique
      rintro ⟨x,y⟩ -
      refine Cut.mem_sup.mpr ⟨(e.symm y,y),e.apply_symm_apply y,
        (x-e.symm y,0),by simp,?_⟩
      change (e.symm y + (x-e.symm y), y+0) = (x,y)
      simp
    · rw [prod, extd_bot, add_zero, graph, total, top]
    · intro p hp
      rw [Cut.mem_prod] at hp ⊢
      exact ⟨hp.1, (bot_le : ⊥ ≤ e.cut U) hp.2⟩
  rw [same, prod, prod, extd_bot, zero_add] at h
  rw [prod, prod, extd_bot, add_zero, top, h, add_comm] at k
  exact WithBot.add_left_cancel (by simp) k.symm

end OAI.NumberTheory.BSD.Degree
