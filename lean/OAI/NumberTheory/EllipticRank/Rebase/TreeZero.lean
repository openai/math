module
public import OAI.NumberTheory.EllipticRank.Rebase.Arbor
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

section
variable {G : Scale} {I J : NSA.Obj} [Testable I] [G.Small J]
variable (w f : I → G.R)

theorem tree_zero
    (pos : ∀ i, 0 < w i) (bound : ∀ i, w i + 1 < G.res (hcard J))
    (step : ∀ i, f i ≤ 0 ∨ ∃ c : J ⟶ᵢ I, (∀ t, w (c t) = w i + 1) ∧
      (G.res (hcard J) - 1) * f i ≤ Scale.sum (fun t => f (c t)))
    (x : I)
    (lw : Legal w := by legal) (lf : Legal f := by legal) : f x ≤ 0 := by
  by_contra! hx
  have : Nonempty I := ⟨x⟩
  obtain ⟨i,h⟩ := Legal.exists_max (f := fun i => w i * f i) (by legal)
  have ff := pos_of_mul_pos_right ((mul_pos (pos x) hx).trans_le (h x)) (pos i).le
  obtain ⟨c,e,s⟩ := (step i).resolve_left (not_le.mpr ff)
  have u : (w i + 1) * ((G.res (hcard J) - 1) * f i) ≤
      G.res (hcard J) * (w i * f i) := by
    apply le_trans (mul_le_mul_of_nonneg_left s (by linarith [pos i]))
    rw [← Scale.sum_mul _ (by legal), ← Scale.sum_const]
    apply Scale.sum_mono (by legal) (by legal)
    intro t; rw [← e t]; exact h (c t)
  linarith [mul_lt_mul_of_pos_right (bound i) ff]

end

namespace Arbor

abbrev depth := SlackN 4
abbrev degree := SlackN 3
abbrev Nodes := Leaf depth degree
abbrev Fork := HFin degree

theorem degree_pos : 0 < degree := by
  have p : (0 : ℝˢ) < SlackN 3 := by trop
  unfold degree; standardize with p; exact_mod_cast p

instance : Nonempty Fork := by
  have p := degree_pos
  standardize with p; exact ⟨⟨0,p⟩⟩

instance : Testable Nodes := by
  have r : ((degree^depth : ℕˢ) : ℝˢ) ≤ Cloud 2 := by
    have e : ((degree^depth : ℕˢ) : ℝˢ) =
        hexp ((depth : ℝˢ)*hlog degree) := by
      have p := degree_pos
      standardize with p
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
      push_cast; rfl
    rw [e]
    have h : (SlackN 4 : ℝˢ)*hlog degree ≤ Slack 2 := by
      change (SlackN 4 : ℝˢ)*hlog (Slack 3) ≤ _
      trop
    change hexp ((SlackN 4 : ℝˢ)*hlog degree) ≤ hexp (Slack 2)
    standardize with h
    exact Real.exp_le_exp.mpr h
  rw [testable_iff_card]
  unfold Nodes depth degree at *
  trop [size_leaf (SlackN 4) (show 0 < SlackN 3 from degree_pos)]

variable (z : Plates true) [Rooted z]
include z

theorem room (p) : hcard (z.k.fin p) ≤ 2^depth := by
  have a : hlog z.k.dg ≤ (depth : ℝˢ)*hlog 2 := by
    unfold depth
    trop [(Rooted.mesh (z := z)).low_bar,z.fits.log_dg, hlog_two]
  zstd z with a
  rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  have w := Real.exp_le_exp.mpr a
  push_cast at w
  rw [Real.exp_log (by exact_mod_cast Module.finrank_pos),Real.exp_nat_mul,Real.exp_log (by norm_num)] at w
  exact_mod_cast w

theorem modest : z.G.Mod degree := by
  have i : z.G ≤ EjS 17 ∧ EjS 17 ≤ z.G := by rw [Rooted.mid (z := z)]; exact ⟨le_rfl,le_rfl⟩
  unfold degree; trop

theorem small : z.G.Small Fork := by
  exact ⟨inferInstance, by rw [hcard_hFin]; exact modest z⟩

omit z [Rooted z] in
@[trop_trigger level] theorem level_bounds (i : Nodes) :
    0 ≤ level i ∧ level i ≤ SlackN 4 := by
  change _ ∧ level i ≤ depth
  standardize
  exact ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ i.1.isLt⟩

theorem zero [z.G.Small Fork] (f : Nodes → z.G.R)
    (step : ∀ i, f i ≤ 0 ∨ ∃ c : Fork ⟶ᵢ Nodes, (∀ t, level (c t) = level i + 1) ∧
      (z.G.res (hcard Fork) - 1) * f i ≤ Scale.sum (fun t => f (c t)))
    (i) (lf : Legal f := by legal) : f i ≤ 0 := by
  have h : z.G.Mod (SlackN 3) := modest z
  refine tree_zero (J := Fork) (fun i => z.G.res (level i) + 1) f ?_ ?_ ?_ i (by
    change Legal (fun i : Nodes => z.G.res' (level i) (by trop) + 1)
    legal)
  · intro i; rtrop
  · intro i
    rw [show hcard Fork = SlackN 3 from hcard_hFin degree]
    rtrop
  intro x
  rcases step x with e|⟨c,e,w⟩
  · exact .inl e
  exact .inr ⟨c,fun t => by rw [e,Scale.res_add (by trop) (by trop),Scale.res_one],w⟩

end Arbor

end OAI.NumberTheory.RankCircuits.Square
