module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormProto
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AF

/-!
# Proof of algebraic lift rules

Key lemma: if a relation lifts and we have recovery for a cut on which the
lifted map splits degree over kernel and image, we also get recovery for its
image and kernel (restricted to the cut). This feeds composition of lifts,
by applying it to the recovered graph.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S}
variable {A C E G : ∀ i, (R i).Bundle} {B D F H : S.Bundle}
variable {b : Bridge p A B} {d : Bridge p C D}
variable {e : Bridge p E F} {j : Bridge p G H}

namespace Bridge.LiftProof

attribute [local instance] RecoverRules.proof RelRules.proof

variable {r : ∀ i, RelA (A i).gen (C i).gen} {f : Mor B.obj D.obj}

theorem d_graph_map (B D : S.Bundle) (f : Mor B.obj D.obj) :
    (B.bip D).d (B.map D f).graph = B.deg :=
  Bundle.Integral.d_graph_eq ⟨_, rfl⟩

theorem mor (b : Bridge p A B) (d : Bridge p C D)
    (f : ∀ i, Mor (A i).obj (C i).obj) :
    b.Lifts d (fun i => ((A i).map (C i) (f i)).asRel) (b.mor d f) := by
  refine ⟨Cut.recover_of_balances (b.GenMor_mor d f) ?_⟩
  simp only [RelA.sb_asRel, d_graph_map]
  exact .coe b.tendsto_deg

private theorem refl (b : Bridge p A B) : b.Lifts b (fun _ => .refl _) (aid _) := by
  simpa only [Bundle.map_aid, RelA.aid_asRel, mor_aid] using mor b b (fun _ => aid _)

private theorem asRel (h : b.Lifts d r f) :
    (b.bip d).Recover (fun i => (r i).sb) (B.map D f).asRel.sb :=
  h.recover

theorem prod (h : b.Lifts d r f) {s g} (h' : e.Lifts j s g) :
    (b.bip e).Lifts (d.bip j) (fun i => (r i).prod (s i)) (bip.map f g) := by
  constructor
  rw [Bundle.map_bip_map, ← RelA.sb_asRel, Mor.asRel_bip_map]
  simp only [RelA.sb_prod]
  simpa only [Bundle.map_interleave] using ((asRel h).prod (asRel h')).iso
    ((b.bip e).bip (d.bip j)) (fun _ => bip.interleave ..) (bip.interleave ..)
    (by simpa only [Bundle.map_interleave] using b.GenMor_interleave d e j)

theorem right (h : b.Lifts d r f) (e : Bridge p E F) :
    (b.tensor e).Lifts (d.tensor e)
      (fun i => (tRight (E i).gen).relMap (r i)) (f ▷ₐ F.obj) := by
  constructor
  have hm := (tRight F.gen).relMap_asRel (B.map D f)
  change _ = (B.map D f ▷ₐ F.gen).asRel at hm
  rw [Bundle.map_tensor, Bundle.map_aid, ← RelA.sb_asRel, ← hm]
  simp only [AF.sb_relMap]
  simpa only [Bundle.map_bipIso_right] using ((asRel h).right e).iso
    ((b.tensor e).bip (d.tensor e)) (fun _ => (tRight _).bipIso ..) ((tRight _).bipIso ..)
    (by simpa only [Bundle.map_bipIso_right] using b.GenMor_rightBip d e)

theorem left (h : b.Lifts d r f) (e : Bridge p E F) :
    (e.tensor b).Lifts (e.tensor d)
      (fun i => (tLeft (E i).gen).relMap (r i)) (F.obj ◁ₐ f) := by
  constructor
  have hm := (tLeft F.gen).relMap_asRel (B.map D f)
  change _ = (F.gen ◁ₐ B.map D f).asRel at hm
  rw [Bundle.map_tensor, Bundle.map_aid, ← RelA.sb_asRel, ← hm]
  simp only [AF.sb_relMap]
  simpa only [Bundle.map_bipIso_left] using ((asRel h).left e).iso
    ((e.tensor b).bip (e.tensor d)) (fun _ => (tLeft _).bipIso ..) ((tLeft _).bipIso ..)
    (by simpa only [Bundle.map_bipIso_left] using b.GenMor_leftBip d e)

theorem push_ker (h : b.Lifts d r f) {X Y} (hX : b.Recover X Y)
    (he : D.d ((B.map D f).push Y) + B.d ((B.map D f).ker ⊓ Y) = B.d Y) :
    d.Recover (fun i => (r i).push (X i)) ((B.map D f).push Y) ∧
    b.Recover (fun i => (r i).ker ⊓ X i) ((B.map D f).ker ⊓ Y) := by
  have hp := h.rel.push hX.cut
  have hk := h.rel.ker.inf hX.cut
  rw [RelA.asRel_push] at hp
  rw [RelA.ker_asRel] at hk
  have ht := h.rel.dom.sup hX.cut
  rw [RelA.dom_asRel, top_sup_eq] at ht
  have his := hp.under.add hk.under
  have all := (ht.under.add his).match_lower (h.recover.balances.add hX.balances)
    (.of_forall fun i => (A i).d_rel_le (C i) (r i) (X i))
    (by rw [he, Bundle.d_top, d_graph_map])
  have sub := (ht.under.split his all).2
  obtain ⟨bp, bk⟩ := hp.under.split hk.under sub
  exact ⟨hp.recover_of_balances bp, hk.recover_of_balances bk⟩

theorem range_ker (h : b.Lifts d r f) (hf : IsBundle f.range.quot) :
    d.Recover (fun i => (r i).range) (B.map D f).range ∧
    b.Recover (fun i => (r i).ker) (B.map D f).ker := by
  have he : D.d ((B.map D f).push ⊤) + B.d ((B.map D f).ker ⊓ ⊤) = B.d ⊤ := by
    rw [Mor.push_top, inf_top_eq, Bundle.d_top, ← Bundle.fiber_range, ← Bundle.fiber_ker,
      Bundle.d_fiber_eq_iff.mpr hf, Bundle.d_fiber_eq_iff.mpr (S.isBundle_quot_ker f),
      ← EReal.coe_add, ← Mor.push_top, S.deg_push, top_inf_eq, sub_add_cancel, S.deg_top]
    rfl
  simpa only [Mor.push_top, RelA.push_top, inf_top_eq] using push_ker h b.recover_top he

private theorem map_graph {N : Ac} [Abel N] {X Y Z : N} (f : Mor X Y) (g : Mor Y Z) :
    (bip.map (aid X) g).push f.graph = (f ≫ₐ g).graph ∧
    (bip.map (aid X) g).ker ⊓ f.graph = ⊥ := by
  constructor
  · rw [← RelA.sb_asRel, ← RelA.sb_asRel, RelA.seq_asRel, RelA.sb_seq, ← RelA.aid_asRel,
      ← Mor.asRel_bip_map, RelA.asRel_push]
  · apply bot_unique
    intro x hx
    simp at hx
    change x = 0
    apply bip.el_ext
    · simp [hx.1.1]
    · simp [← hx.2, hx.1.1]

theorem seq (h : b.Lifts d r f) {s g} (h' : d.Lifts e s g) :
    b.Lifts e (fun i => r i ≫ᵣ s i) (f ≫ₐ g) := by
  let fg := (B.bip D).map (B.bip F) (bip.map (aid _) g)
  have hboth : fg.push (B.map D f).graph = (B.map F (f ≫ₐ g)).graph ∧
      fg.ker ⊓ (B.map D f).graph = ⊥ := by
    simp only [fg, Bundle.map_bip_map, Bundle.map_aid, Bundle.map_seq B D F f g]
    exact map_graph _ _
  have he : (B.bip F).d (fg.push (B.map D f).graph) +
      (B.bip D).d (fg.ker ⊓ (B.map D f).graph) = (B.bip D).d (B.map D f).graph := by
    rw [hboth.1, hboth.2, d_graph_map, Bundle.d_bot, add_zero, d_graph_map]
  constructor
  rw [← hboth.1]
  simp only [RelA.sb_seq]
  exact (push_ker (prod (refl b) h') h.recover he).1

end Bridge.LiftProof
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
