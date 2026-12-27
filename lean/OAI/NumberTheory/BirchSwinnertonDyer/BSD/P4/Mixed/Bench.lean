module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 BSD.Bound Log Filter SharedCat

variable {lo hi t : ℝ}

/-- Band radius t; markers at endpoints lo, hi. -/
structure Box (lo hi t : ℝ) : Prop where
  low : -t ≤ lo
  pair : lo ≤ hi
  high : hi ≤ t

namespace Box

variable (v : Box lo hi t)

lemma eventual (h : lo ≤ hi) : ∀ᶠ t in atTop, Box lo hi t := by
  filter_upwards [eventually_ge_atTop (-lo), eventually_ge_atTop hi] with t k h'
  exact ⟨by linarith, h, h'⟩

variable {α : Type} {b : Budget α} (B : α → AxBlock ℝ Unit)
    {c : α → ℝ} (h : Lin b.u c)

def duration (t : ℝ) (hc : Lin b.u c) (d : ℝ) (k : -t ≤ d) :
    Cut (Ctrl b.u ℝ) :=
  ⟨hc.mult t + hc.mult d, by rw [← map_add]; exact map_nonneg hc.mult (by linarith)⟩

/-- Reel with these markers exactly. -/
def run : Reel α :=
  ⟨b, B, c, h.mult t, duration t h lo v.low, duration t h hi (v.low.trans v.pair),
    duration t h t (v.low.trans (v.pair.trans v.high))⟩

lemma center : (v.run B h).Center t :=
  ⟨fun _ => rfl, fun _ => neg_add_cancel_left _ _⟩

lemma near (i) : (v.run B h).z₁ i = lo * Real.exp (c i) :=
  neg_add_cancel_left _ _

lemma middle (i) : (v.run B h).z₂ i = hi * Real.exp (c i) :=
  neg_add_cancel_left _ _

lemma range :
    Germ.Range lo hi c (v.run B h).h (v.run B h).s (v.run B h).m (v.run B h).l :=
  ⟨(show _ + _ ≤ h.mult t + _ from add_le_add le_rfl (h.mult.monotone' v.pair)),
   (show _ + _ ≤ h.mult t + _ from add_le_add le_rfl (h.mult.monotone' v.high)),
   fun _ => le_rfl,fun _ => le_rfl,t+t,fun _ => (add_mul ..).symm.le⟩

end Box

abbrev Bench (M : ModelPlan) := M.axes × ℝ

namespace Bench
variable (M : ModelPlan)

abbrev cost : Budget (Bench M) := .basic Prod.snd

abbrev lin : Lin (cost M).u Prod.snd := (cost M).v_lin

def spot (i : Bench M) : AxBlock ℝ Unit where
  k := ⟨fun _ => i.1, fun _ _ _ => rfl⟩
  s := M.pool i.1
  mem _ := M.mem_pool _

lemma allows (i : Bench M) : M.Allows (spot M i) :=
  ⟨fun _ => i.1.property, fun _ => Set.Subset.rfl⟩

abbrev reel (v : Box lo hi t) : Reel (Bench M) :=
  v.run (spot M) (lin M)

end Bench

def Seeded (M : ModelPlan) (lo hi : ℝ) (P : Request) : Prop :=
  lo ≤ hi ∧ ∀ᶠ t in atTop, ∀ v : Box lo hi t, P _ (Bench.reel M v)

lemma Grows.seeded {M : ModelPlan} {P} {g : ℝ}
    (h : Grows M.Allows g P) (hg : 0 ≤ g) :
    Seeded M (-g) g P :=
  ⟨by linarith, Eventually.mono h fun _ s v =>
    s _ (v.center ..)
      ⟨Budget.light_basic _, Bench.allows M, Bench.lin M, v.range ..⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
