module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Leaf
import OAI.Geometry.Langlands.EF.Obar.ObarRules

/-!
# Ordered-bar expansion proof
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

open Obar

private lemma unit_two (f : c.Fam) :
    Two (c.p.M * c.v) jobOffset 1 (fun j : c.PathJob f => iv (j = 0)) := by
  classical
  have h0 : jobOffset (0 : c.PathJob f) = 0 := by
    simp [jobOffset]
  have h := Four.singleton (h := 0) (x := 1) Unit (by simp)
  refine (h.mono (Nat.zero_le _)).coarsen (fun _ => 0) (fun _ _ => ?_) (fun j => ?_)
  · rw [h0]; rfl
  · simp [finsum_unique, iv, eq_comm]

variable (σ : c.Perm) (x : c.Pins)

lemma piece_two (τ : c.Tokens) (z : c.Key) :
    Two (c.p.M * c.v) jobOffset
      (if c.live τ z then ∏ᶠ i, c.stage.arc (τ (c.getArc σ τ z i))
        (c.arcPins σ x (c.getArc σ τ z i)) else 1)
      (fun j => c.piece σ τ z j (c.pathPins σ τ x z)) := by
  unfold piece
  by_cases h : c.live τ z = true
  · simp only [ite_eq_left h]
    exact c.stage.two (c.valid z.1) (c.arcTokens σ τ z)
      (c.same_bin σ τ z h) (c.pathPins σ τ x z)
  · simp only [ite_eq_right h]
    exact c.unit_two z.1

private lemma first_two (h : c.targets x.2 = σ) :
    Two (∑ᶠ _ : c.Addr, c.p.M * c.v) c.tokSum ((c.tile c.V).demand c.u x)
      (fun τ => ∏ᶠ a, c.stage.arc (τ a) (c.arcPins σ x a)) := by
  rw [c.demand_eq σ x h]
  exact Two.prod (fun a => c.stage.one (c.arcPins σ x a))

private lemma second_two (τ : c.Tokens) :
    Two (∑ᶠ _ : c.Key, c.p.M * c.v) c.jobSum
      (∏ᶠ a, c.stage.arc (τ a) (c.arcPins σ x a))
      (fun J => c.term σ τ J x) := by
  rw [← c.prod_arcs σ τ]
  exact Two.prod (c.piece_two σ x τ)

lemma expand_good (h : c.targets x.2 = σ) :
    Four (c.total 200) Label.weight ((c.tile c.V).demand c.u x)
      (fun i => c.leaf i x) := by
  classical
  have hh := Two.extend (c.first_two σ x h) (c.second_two σ x) (Bits.card c.Tokens).le
  refine (hh.mono ?_).coarsen (fun z => c.label z.1 z.2) (fun z _ => c.weight_label _ _) (fun i => ?_)
  · exact max_le (by tile_grade) (by tile_grade)
  · rw [c.leaf_batch σ i x h, FS.sum_sigma]
    simp [batch, iv]

lemma expand :
    Four (c.total 200) Label.weight ((c.tile c.V).demand c.u x)
      (fun i => c.leaf i x) := by
  by_cases h : Function.Bijective (c.targets x.2)
  · exact c.expand_good (Equiv.ofBijective _ h) x rfl
  · rw [funext (fun i => c.leaf_zero i x h)]
    have : (c.tile c.V).demand c.u x = 0 := by
      unfold targets at h
      simp [Param.demand, tag, h]
    rw [this]
    exact Four.zero _ _

end OAI.Geometry.Langlands.EF.Tile.Setup
