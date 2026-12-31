module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Gem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic

/-!
# K starters dominate standard prefixes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Literal

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

lemma arc_shrink [VerticalSystem] {V : Venue} {L : Type} [Finite L]
    {G : Type} [AddCommGroup G] [Module ℝ G] {f : G → Pad V L} (h : Desk.Shape f)
    {t : ℝ} {x : G} {b : Pad V L}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (lo : f 0 ≤ b) (hi : f x ≤ b) :
    f (t • x) ≤ b := by
  simpa using (h.arc t 0 x).le ht lo hi

variable [VerticalSystem] {V : Venue} {I X : Type}

lemma Quiver.zero_le [Finite X] [Nonempty X] {D : Type} [Kit V] (q : Quiver V D X) :
    q.board 0 ≤ axis (info id) 0 :=
  Kit.idle fun r _ x y e => by change x = y at e; subst y; exact r.code.rel.refl' x

namespace Gem

variable [Finite X] (g : Gem V I X)

def tests : Quiver V C X := ∑ᶠ i, {g.duplicate i}

lemma initial_hold (σ) :
    axis (info id) 0 ≤ g.initial.board σ := by
  rw [initial,Quiver.board_add,Quiver.board_singleton,Rod.board_post]
  exact le_sup_left

lemma board (σ) :
    g.quiver.board σ = g.initial.board σ ⊔ g.tests.board σ ⊔
      axis (info id) (g.forward σ) := by
  simp [quiver,tests,port]

lemma initial_slot {σ τ} (h : σ 0 = τ 0) :
    g.initial.board σ = g.initial.board τ := by
  simp [initial,Quiver.board_finsum,wall,back,Rod.bare,Rod.board,Rod.site,
    Dial.tick,h]


lemma tests_slot [Finite I] {σ τ} (h : σ 1 = τ 1) :
    g.tests.board σ = g.tests.board τ := by
  simp [tests,Quiver.board_finsum,duplicate,Rod.board,Rod.site,flag,h]

/-- Centered at promoted port. -/
def window (σ : C → ℝ) := (g.quiver.board σ).vert (-g.forward σ)

lemma window_hold (σ) :
    axis (info id) 0 ≤ g.window σ := by
  rw [window,g.board,Pad.vert_sup,vert_axis,add_neg_cancel]
  exact le_sup_right

variable [Kit V] [Nonempty X]

lemma window_shrink (σ : C → ℝ) {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g.window (t • σ) ≤ g.window σ := by
  have sh : Desk.Shape g.window := (Kit.shape _).vert (-g.forward)
  refine arc_shrink sh ht ?_ le_rfl
  simp only [window,map_zero,neg_zero,Pad.vert_zero]
  exact g.quiver.zero_le.trans (g.window_hold _)


private lemma part {q : Quiver V C X} {b : Pad V X}
    (i : C) (slot : ∀ {σ τ}, σ i = τ i → q.board σ = q.board τ)
    {σ τ} (hs : 0 < σ i) (h : σ i ≤ τ i)
    (lo : axis (info id) 0 ≤ b) (hi : q.board τ ≤ b) :
    q.board σ ≤ b := by
  have hp := hs.trans_le h
  have ht : σ i / τ i ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr h⟩
  refine le_trans ?_ (arc_shrink (Kit.shape q) ht (q.zero_le.trans lo) hi)
  exact (slot (by simp [div_mul_cancel₀ _ hp.ne'])).le

lemma window_climb [Finite I] {σ τ : C → ℝ}
    (pos : ∀ i, 0 < σ i) (s : σ 0 ≤ τ 0) (t : σ 1 ≤ τ 1) (endpt : σ 2 = τ 2) :
    g.window σ ≤ g.window τ := by
  have e : g.forward σ = g.forward τ := by simp [forward,Dial.tick,endpt]
  rw [window,g.board,window,g.board,e]
  apply Pad.vert_mono
  refine sup_le_sup_right ?_ _
  have lo : axis (info id) 0 ≤ g.initial.board τ ⊔ g.tests.board τ :=
    (g.initial_hold τ).trans le_sup_left
  exact sup_le (part _ (g.initial_slot) (pos _) s lo le_sup_left)
    (part _ (g.tests_slot) (pos _) t lo le_sup_right)


/-- Any frozen positive triple of ticks is dominated, once the last
actual tick and the ratios of the other two actual ticks against it
are large enough. Exact pad inclusion at the promoted site. -/
lemma dominates [Finite I] {σ : C → ℝ} (pos : ∀ i, 0 < σ i) :
    ∃ K : ℝ, ∀ τ : C → ℝ, K ≤ τ 2 → K * τ 2 ≤ τ 0 → K * τ 2 ≤ τ 1 →
      g.window σ ≤ g.window τ := by
  let K := max (σ 2) (max (σ 0 / σ 2) (σ 1 / σ 2))
  refine ⟨K,fun τ a b c => ?_⟩
  have h := (le_max_left ..).trans a
  have hp := (pos 2).trans_le h
  let t := σ 2 / τ 2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (pos 2).le hp.le,(div_le_one hp).mpr h⟩
  have e : t * τ 2 = σ 2 := div_mul_cancel₀ _ hp.ne'
  have claim (i) (k : σ i / σ 2 ≤ K) (d : K * τ 2 ≤ τ i) : σ i ≤ t * τ i := by
    refine ((div_le_iff₀ (pos 2)).mp k).trans ?_
    rw [← e,mul_left_comm]
    exact mul_le_mul_of_nonneg_left d ht.1
  refine le_trans (g.window_climb pos ?_ ?_ e.symm) (g.window_shrink τ ht)
  · exact claim 0 (le_max_of_le_right (le_max_left ..)) b
  · exact claim 1 (le_max_of_le_right (le_max_right ..)) c

end Gem

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
