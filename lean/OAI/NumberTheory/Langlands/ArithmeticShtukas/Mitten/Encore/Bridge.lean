module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.RefrainAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Across the footlights

When two sales show the same coupon at the cash register, we need the actual panel cuts
(in the lamp) close to each other. Here is the pointwise estimate we will use.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open Filter LatticeModifications Custodian
open scoped Ac _root_.Topology
open PIT Supply Emission Lander Teller Wall Cabinet

-- composite definitional equalities of the repetition
set_option backward.isDefEq.lazyProjDelta false

namespace Encore

variable {N T : Ac.{0}} [Abel T] [Measured T]
-- Pulling by the bill map does not lose information.
lemma dist_split {X Y : N} (e : AF N T) {f : Mor X Y} (s : ∃ g, g ≫ₐ f = aid _)
    (A B : Sb (e Y)) :
    dist A B ≤ dist ((e.map f).pull A) ((e.map f).pull B) := by
  obtain ⟨g,h⟩ := s
  have := (e.map g).dist_pull_le ((e.map f).pull A) ((e.map f).pull B)
  rwa [← Mor.seq_pull, ← Mor.seq_pull, ← e.map_seq, h, e.map_aid, Mor.aid_pull, Mor.aid_pull] at this

variable {B : Bench} {p : Lamp B} {h : Holder p} {X : B.N}

lemma def_cost (v : h.Valid) {a b : h.c.Cut X} (r : h.sal a) (s : h.sal b) :
    p.ν ((h.showCut a).defect (h.showCut b)) ≤ dist a b / h.width := by
  rw [Lamp.ν_defect, Lamp.len_defect, ← v.inf r s]
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ ((len p.C).nonneg _)) p.pos.le).trans ?_
  rw [mul_sub,v.length r,v.length (h.shelf.inf r s),← sub_div]
  apply div_le_div_of_nonneg_right _ h.pos.le
  exact show gap a b ≤ gap a b + gap b a from le_add_of_nonneg_right (gap_nonneg _ _)

lemma via_bill (v : h.Valid) {Y : B.N} {f : Mor Y X}
    (hf : ∃ g, g ≫ₐ f = aid _)
    (c : h.c.Cut Y) {a b : h.c.Cut X} (r : h.sal a) (s : h.sal b) :
    p.ν ((h.showCut a).defect (h.showCut b)) ≤
      (dist c ((h.c.ev.map f).pull a) + dist c ((h.c.ev.map f).pull b)) / h.width := by
  apply (def_cost v r s).trans
  apply div_le_div_of_nonneg_right _ h.pos.le
  exact le_trans (dist_split _ hf a b) (dist_triangle_left ..)

end Encore
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
