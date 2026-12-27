module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rank

/-! # Anchor rank -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone

open P2 P6 Motion _root_.CategoryTheory CategoryTheory SharedCat Log

variable {C : Context} {s : Finset ℝ} {I : Type} (h : C.Zone s) (u : I → ℝ)
variable (k : I → ℝ → Dock)

lemma anchor_rank (i : I) {v : Raw C.R.A} (r : RepBy
    ((Obj.change (VP.eval i)).obj ((Γ ((h.wx u).XG (.clear _) (fun _ => 1))).obj
      (h.anchor u k))) v) :
    C.R.rankA.raw (𝟙 v) = ∏ a : ↥s, (k i a).len := by
  let d := h.anchor u k
  have hs : (d.eval i).twist.seam = 0 := rfl
  have hn : (d.eval i).twist.seam.Null := by rw [hs]; simp
  have hw (a : ↥s) : (d.eval i).twist.width a = (k i a).len * C.R.b := by
    simp [d,anchor]
    exact width_baseline_apply ..
  have hl : (d.eval i).leg = 0 := rfl
  have ha : (d.eval i).twist.graph.IsAcyclic := by
    have : (d.eval i).twist.graph = ⊥ := by
      ext a b
      change ¬ _ ↔ False
      exact iff_false_intro (not_not_intro (hn ..))
    simp only [this, SimpleGraph.isAcyclic_bot]
  have hz : (h.wx u).Valid (fun _ => 1) := .one _ (h.wx u).allows
  rw [WX.rank_formula hz (h.anchor_conc u k _) i ha r ⟨2,Nat.prime_two⟩, GM.val_null _ _ _ _ hn]
  have hc : Fintype.card (1 : Wrd (h.wx u).I).ι = 1 := Fintype.card_unit
  simp only [hc,hw,hl]
  simp [Finset.prod_mul_distrib,C.R.b_pos.ne']
  exact Finset.prod_congr (Finset.ext
    (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_attach _ _))) (fun _ _ => rfl)

lemma anchor_ne_zero [Nonempty I] {v} (r : RepBy
    ((Γ ((h.wx u).XG (.clear _) (fun _ => 1))).obj (h.anchor u k)) v) :
    𝟙 v ≠ 0 := by
  intro e
  obtain ⟨i⟩ := ‹Nonempty I›
  have a := h.anchor_rank u k i (r.change (VP.eval i))
  rw [← CategoryTheory.Functor.map_id, e, Functor.map_zero, Rank.raw_zero] at a
  exact (Finset.prod_pos (s := Finset.univ) (fun (j : ↥s) _ => (k i j).len_pos)).ne a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone
