module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiLength
public import OAI.NumberTheory.BirchSwinnertonDyer.PadMatrix

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ActionImpl

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Linear changes
-/

open EquivLike _root_.Matrix Matrix CAT _root_.Filter Filter Topology

namespace World

variable {S : World} {I : Span}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g g' : Matrix α α ℝ} {h : Matrix β β ℝ}

namespace Sky

lemma caps_fit : ∀ {b c} (p : FitsBands g b c)
    {x : S.Sky (Labels b)} {l u : ℝ}, x.Caps l u → (x.perm (toEquiv p.map)).Caps l u := by
  exact caps_fit_impl

lemma fit_rate : ∀ (α : Type) [Fintype α] [DecidableEq α] (B K : ℝ),
    ∃ K', ∀ {g : Matrix α α ℝ} {b c} (p : FitsBands g b c),
    EntryBound g B → EntryBound g⁻¹ B →
    ∀ {S : World} {I : Span} {t} {x : S.Sky (Labels b)}, x.BoundedBy I →
    (x.Cool I.lo K t → (x.perm (toEquiv p.map)).Cool I.lo K' t) ∧
    (x.Warm I.hi K t → (x.perm (toEquiv p.map)).Warm I.hi K' t) := by
  exact fit_rate_impl

end Sky

namespace Pad

lemma view_act : ∀ {b c} (p : FitsBands g b c) (x : S.Pad I α),
    (x.act g).view c = (x.view b).perm (toEquiv p.map) := by
  exact view_act_impl

lemma act_reindex : ∀ (e : α ≃ β) (g : Matrix α α ℝ) (x : S.Pad I α),
    (x.perm e).act (reindex e e g) = (x.act g).perm e := by
  exact act_reindex_impl

lemma act_blockSum : g.det ≠ 0 → h.det ≠ 0 → ∀ (x : S.Pad I α) (y : S.Pad I β),
    (x.ten y).act (blockSum g h) = (x.act g).ten (y.act h) := by
  exact act_blockSum_impl

lemma act_perm : ∀ (e : α ≃ α) (x : S.Pad I α),
    x.act ((1 : Matrix α α ℝ).submatrix id e) = x.perm e := by
  exact act_perm_impl

lemma continuousAt_act : g.det ≠ 0 → ∀ (x : S.Pad I α),
    ContinuousAt (Function.uncurry act) (g,x) := by
  exact continuousAt_act_impl

lemma act_mul : g.det ≠ 0 → g'.det ≠ 0 → ∀ (x : S.Pad I α),
    x.act (g * g') = (x.act g').act g := by
  exact act_mul_impl

lemma isometry_act : ∀ (g : Matrix α α ℝ),
    Isometry (act (S:=S) (I:=I) g) := by
  exact isometry_act_impl

lemma preserves_act : ∀ (g : Matrix α α ℝ),
    W.Preserves (act (S:=S) (I:=I) g) := by
  exact preserves_act_impl

lemma grade_act : g.det ≠ 0 → h.det ≠ 0 →
    ∀ (f : Matrix β α ℝ) (z : S.Pad I (α ⊕ β)),
    (z.act (fromBlocks g 0 f h)).head = z.head.act g ∧
    (z.act (fromBlocks g 0 f h)).tail = z.tail.act h := by
  exact grade_act_impl

lemma act_rate : ∀ (α : Type) [Fintype α] [DecidableEq α] (B K : ℝ),
    ∃ K', ∀ {g : Matrix α α ℝ}, (∀ i j, |g i j| ≤ B) → (∀ i j, |g⁻¹ i j| ≤ B) →
    ∀ {S : World} {I : Span} {x : S.Pad I α} {t},
    (x.Cool K t → (x.act g).Cool K' t) ∧
    (x.Warm K t → (x.act g).Warm K' t) := by
  exact act_rate_impl

lemma act_scalar_rate : ∀ (α : Type) [Fintype α] [DecidableEq α] (K : ℝ),
    ∃ K', ∀ (s : ℝ) {S : World} {I : Span} {x : S.Pad I α} {t},
    (x.Cool K t → (x.act (Real.exp s • 1)).Cool K' (t + s / Real.log 2)) ∧
    (x.Warm K t → (x.act (Real.exp s • 1)).Warm K' (t + s / Real.log 2)) := by
  exact act_scalar_rate_impl

lemma len_act : ∀ {x : S.Pad I α}, x.Local → ∀ g : Matrix α α ℝ,
    (x.act g).len = x.len - I.width * Real.log |g.det| := by
  exact len_act_impl

end Pad
end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
