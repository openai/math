module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Children
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.Profile.ColoredMass

/-!
# Box cuts on scalar diagrams

`mixed:diagram` on a hub at any width. Interpretation: split as cuts
(direct sum for the generic fiber), not as integral direct sum.
Subdivision claims stated for binary subdivisions; these generate
general finite ones.

For all widths of a spindle use `Spindle.Valid.holds` at target widths.
For rooted hubs use `Rooted.child`; subquotient compatibility is
`steps_between`, `steps_proj`, with exact coherence of projection maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Hub

open Set Profile TimeGroup

variable {R : Arith} {x : Hub R} {A : Palettes R} {K : Set GField}
  {r w : ℝ} (hx : x.Works A K r w) {F : GField} (hF : F ∈ K)
  {a b c : ℝ}

/-- Half-open box cut. -/
abbrev bar (x : Hub R) (F : GField) (a b c : ℝ) (s : Set F.G) : x.X.Cut :=
  x.slot F (colored a b s c)

include hx hF

theorem rank_bar (hab : a ≤ b) (hc : 0 ≤ c) (s : Set F.G) :
    R.rank (x.bar F a b c s).obj =
      r * min w ((b-a) * (s.ncard / Nat.card F.G) * c) := by
  rw [bar, (hx.active hF).slot_rank, mass_colored, max_eq_left (sub_nonneg.mpr hab),
    max_eq_left hc]

theorem refine_bar {E} (hE : E ∈ K) (h : F ≤ E) (s : Set F.G) :
    x.bar E a b c (GField.res h ⁻¹' s) = x.bar F a b c s := by
  rw [bar, bar, ← hx.refine hF hE h]
  rfl

theorem mono_bar {a' b' c'} (ha : a' ≤ a) (hb : b ≤ b') (hc : c ≤ c')
    {s s' : Set F.G} (hs : s ⊆ s') :
    x.bar F a b c s ≤ x.bar F a' b' c' s' := by
  apply (hx.active hF).mono
  intro z
  rw [colored, coe_bar, colored, coe_bar]
  by_cases hz : z ∈ rect a b s
  · have hz' : z ∈ rect a' b' s' :=
      ⟨Ioc_subset_Ioc ha hb hz.1, hs hz.2⟩
    rw [indicator_of_mem hz, indicator_of_mem hz']
    exact max_le_max_right _ hc
  rw [indicator_of_notMem hz]
  exact indicator_nonneg (fun _ _ => le_max_right _ _) z

private lemma split_pair {s t u : Set F.G} {a₁ b₁ a₂ b₂}
    (hd : Disjoint (rect a₁ b₁ s) (rect a₂ b₂ t))
    (hu : rect a₁ b₁ s ∪ rect a₂ b₂ t = rect a b u)
    (hm : (colored a b u c).mass ≤ w) :
    x.bar F a₁ b₁ c s ⊔ x.bar F a₂ b₂ c t = x.bar F a b c u ∧
    x.bar F a₁ b₁ c s ⊓ x.bar F a₂ b₂ c t = ⊥ := by
  have e : colored a₁ b₁ s c + colored a₂ b₂ t c = colored a b u c := by
    ext z
    simp only [Profile.add_apply, colored, coe_bar, ← hu]
    rw [indicator_union_of_disjoint hd]
  have hh : colored a₁ b₁ s c ⊓ colored a₂ b₂ t c = 0 := by
    ext z
    by_cases hz : z ∈ rect a₁ b₁ s
    · have hz' := Set.disjoint_left.mp hd hz
      rw [Profile.inf_apply, bar_notMem _ _ hz']
      exact min_eq_right (Profile.nonneg_apply ..)
    rw [Profile.inf_apply, bar_notMem _ _ hz]
    exact min_eq_left (Profile.nonneg_apply ..)
  have h0 : (colored a₁ b₁ s c ⊓ colored a₂ b₂ t c).mass = 0 := by rw [hh, mass_zero]
  rw [bar, bar, bar, ← (hx.active hF).slot_add h0, ← e]
  exact ⟨rfl, ((hx.active hF).slot_disjoint h0 (e.symm ▸ hm)).eq_bot⟩

theorem split_color {s t : Set F.G} (hd : Disjoint s t)
    (hm : (colored a b (s ∪ t) c).mass ≤ w) :
    x.bar F a b c s ⊔ x.bar F a b c t = x.bar F a b c (s ∪ t) ∧
    x.bar F a b c s ⊓ x.bar F a b c t = ⊥ :=
  split_pair hx hF (Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp hd h.2 h'.2)
    (by ext; simp [and_or_left]) hm

theorem split_band {s : Set F.G} {y : ℝ} (ha : a ≤ y) (hb : y ≤ b)
    (hm : (colored a b s c).mass ≤ w) :
    x.bar F a y c s ⊔ x.bar F y b c s = x.bar F a b c s ∧
    x.bar F a y c s ⊓ x.bar F y b c s = ⊥ :=
  split_pair hx hF (Set.disjoint_left.mpr fun _ h h' => h'.1.1.not_ge h.1.2)
    (by ext; rw [mem_union, mem_rect, mem_rect, mem_rect,
      ← or_and_right, ← mem_union, Ioc_union_Ioc_eq_Ioc ha hb]) hm

end Hub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
