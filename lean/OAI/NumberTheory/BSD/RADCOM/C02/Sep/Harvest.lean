module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Pack
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Scene

/-!
# Harvesting ticket estimates

A contact bounds the discrepancy in value of each ticket
by the stacking entropy error. Similarly, panel separation
forces separation on the swap ticket, since other tickets
are rare.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Plan
open QBox OAI.NumberTheory.HeckeWeil G T

variable (r : Plan) {H : Hall}

def Ticket.val {r : Plan} (t : Ticket r) (s : Scene H r.E) : ℝ :=
  s.val t.row (t.T 0)

structure Harvest (s : Scene H r.E) : Prop where
  ok : s.Valued
  base : 0 ≤ s.val r.E r.base
  ask (j : Menu r.p) : (r.ask j).val s ≤ r.peak (r.ask j).k (r.ask j).s + 2*r.ρ
  low : r.star.val s ≤ 1e-7
  apart : 0.19^2 ≤ s.sq r.star.row (r.star.T 0) ((r.star.T 0).mix r.star.g)

variable {s : Scene H r.E}

private lemma val_slab (v : s.Valued) (i : r.Label) :
    s.val r.std (r.slab i 0) = (r.test i).val s := by
  have h := (r.test i).good 0
  exact (v.val_iso ((r.extra i).prod (r.test i).row) r.std
    (h.repeatOn _) (r.slab_iso i 0)).trans (v.val_repeat _ _ h)

private lemma val_tally (v : s.Valued) :
    r.tally (fun i => (r.test i).val s) = (r.L + r.N) * s.val r.front (r.pack 0) := by
  have h := fun p : r.sheets => r.slab_good p.1 0
  rw [v.val_iso (r.sheets.prod r.std) r.front (good_stack h) (r.pack_iso _),
    ← r.sheets_card, v.val_stack _ _ h]
  exact Finset.sum_congr rfl fun _ _ => (r.val_slab v _).symm

private def delta (s : Scene H r.E) (i : r.Label) : ℝ :=
  s.sq r.std (r.slab i 0) ((r.slab i 0).perm (r.turn r.pad))

private lemma sq_tally (v : s.Valued) :
    r.tally (r.delta s) = (r.L + r.N) * s.sq r.front (r.pack 0) r.panel.Q := by
  have h := fun p : r.sheets => r.slab_good p.1 0
  have k := fun p => (h p).perm (r.turn _)
  rw [v.sq_iso (r.sheets.prod r.std) r.front (good_stack h) (good_stack k)
      (r.pack_iso _) r.pack_iso_turn, ← r.sheets_card]
  exact (v.sq_stack _ _ h k).symm

private lemma sq_star (v : s.Valued) :
    r.delta s none = s.sq r.star.row (r.star.T 0) ((r.star.T 0).mix r.star.g) := by
  have h := r.star.good 0
  have k := h.mix r.star.g
  refine Eq.trans ?_ (v.sq_repeat r.pad r.star.row h k)
  refine v.sq_iso r.std r.std (h.repeatOn _) (k.repeatOn _) (r.slab_star _) ?_
  exact (r.slab_star _).perm (r.turn r.pad) (r.turn r.pad) (fun _ => rfl)

variable {f : Fare}

private lemma star_apart (h : s.Renders f r.panel) :
    0.19^2 ≤ s.sq r.star.row (r.star.T 0) ((r.star.T 0).mix r.star.g) := by
  have v := h.valued
  rw [← r.sq_star v]
  refine r.tally_apart _ (fun i =>
    v.sq_range _ (r.slab_range _) ((r.slab_range _).perm _) r.M_pos.le) ?_
  rw [r.sq_tally v, ← r.sheets_card]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h.apart _) (by positivity)

variable [Price.ScoreRules] [WidthAPI] [VolAPI]

private lemma slack (hf : f.h = r.h) (h : s.Renders f r.panel) (i : r.Label) :
    (r.test i).val s ≤ f.w ((r.test i).T 0) + r.ρ := by
  have hc : f.w (r.pack 0) = s.val r.front (r.pack 0) := h.contact
  refine r.tally_compare (fun i => (r.test i).val s) (fun i => f.w ((r.test i).T 0))
    (fun i => h.dominates _ _ ((r.test i).good 0)) ?_ i
  rw [r.val_tally h.valued, ← hc]
  exact r.w_pack hf 0

lemma harvest [StripAPI] (hf : f.h = r.h) (h : s.Renders f r.panel) : r.Harvest s where
  ok := h.valued
  base := (r.base_w f).trans (h.dominates _ _ r.base_range.good)
  apart := r.star_apart h
  ask j := by
    let t := r.ask j
    rw [two_mul, ← add_assoc]
    exact (r.slack hf h (some j)).trans
      (add_le_add ((t.bound hf 0).normal t.k_pos t.nn) le_rfl)
  low := by
    suffices f.w (r.star.T 0) + r.ρ ≤ 1e-7 from (r.slack hf h none).trans this
    linarith [(r.star.bound hf 0).swap (by norm_num), r.ρ_small]

end OAI.NumberTheory.BSD.RADCOM.Sep.Plan
