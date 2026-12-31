module

public import Mathlib.Data.Fintype.Prod
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Reversible traversal (§CB, configuration graph method)

A function `f` assigns to each vertex a successor. We want to visit all vertices which
lead to a distinguished root (fixed point). Use two registers, each of vertex size. One
step swaps the registers if joined by an edge, then advances the second register by a
fixed cycle. As in the paper this splices cycles so as to traverse the tree of vertices
leading to the root.

We prove it by cuts instead of induction on the splicings: since the walk is periodic,
crossing any edge of the tree entails crossing that edge in reverse eventually.

Only the component leading to the root matters; there's no hypothesis on the other
components, so a timer making the whole graph a forest is not needed.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Rev.LMT

open Function

variable {V : Type*}

def Reaches (f : V → V) (x y : V) := ∃ n : ℕ, f^[n] x = y

namespace Reaches
variable {f : V → V} {x y z : V}

@[refl] theorem refl (x) : Reaches f x x := ⟨0, rfl⟩

theorem trans : Reaches f x y → Reaches f y z → Reaches f x z := by
  rintro ⟨n, hn⟩ ⟨m, hm⟩
  exact ⟨m + n, by rw [iterate_add_apply, hn, hm]⟩

theorem one : Reaches f x (f x) := ⟨1, rfl⟩

theorem tail (h : Reaches f x y) (hne : x ≠ y) : Reaches f (f x) y := by
  rcases h with ⟨_ | n, hn⟩
  · exact (hne hn).elim
  exact ⟨n, hn⟩

private theorem induction {P : V → Prop} (h : Reaches f x y)
    (hx : P x) (step : ∀ z, P z → P (f z)) : P y := by
  rcases h with ⟨n, rfl⟩
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    exact step _ ih

private theorem crossing {P : V → Prop} (h : Reaches f x y)
    (hx : ¬P x) (hy : P y) : ∃ z, Reaches f x z ∧ ¬P z ∧ P (f z) := by
  by_contra hn
  have : Reaches f x y ∧ ¬P y :=
    h.induction (P := fun v => Reaches f x v ∧ ¬P v) ⟨refl _, hx⟩ fun z hz =>
      ⟨hz.1.trans one, fun hf => hn ⟨z, hz.1, hz.2, hf⟩⟩
  exact this.2 hy

private theorem back [Fintype V] (hf : Injective f) (x : V) : Reaches f (f x) x := by
  obtain ⟨_ | n, hn, h⟩ := hf.mem_periodicPts x
  · exact (Nat.lt_irrefl _ hn).elim
  · exact ⟨n, h⟩

private theorem symm [Fintype V] (hf : Injective f) (h : Reaches f x y) : Reaches f y x :=
  h.induction (P := fun v => Reaches f v x) (refl _) fun v hv => (back hf v).trans hv

theorem short [Fintype V] (hf : Injective f) (h : Reaches f x y) :
    ∃ n < Fintype.card V, f^[n] x = y := by
  obtain ⟨n, hn⟩ := h
  have hper := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
  exact ⟨_, (Nat.mod_lt n hper).trans_le minimalPeriod_le_card, by
    rw [iterate_mod_minimalPeriod_eq, hn]⟩

end Reaches

def Adj (f : V → V) (x y : V) := f x = y ∨ f y = x

open Classical in
def step (f inc : V → V) (s : V × V) : V × V :=
  if Adj f s.1 s.2 then (s.2, inc s.1) else (s.1, inc s.2)

variable {f inc : V → V} {x y r : V}

theorem Adj.symm (h : Adj f x y) : Adj f y x := Or.symm h

theorem step_pos (h : Adj f x y) : step f inc (x, y) = (y, inc x) := ite_eq_left h

theorem step_neg (h : ¬Adj f x y) : step f inc (x, y) = (x, inc y) := ite_eq_right h

theorem step_injective (hi : Injective inc) : Injective (step f inc) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [step] at h
  split at h <;> split at h <;> obtain ⟨rfl, e⟩ := Prod.mk.inj h <;> obtain rfl := hi e
  · rfl
  · rename_i hp hn
    exact (hn hp.symm).elim
  · rename_i hn hp
    exact (hn hp.symm).elim
  · rfl

private theorem closer (hr : f r = r) (hx : Reaches f x r) : Reaches f (f x) r := by
  rcases eq_or_ne x r with rfl | h
  · rw [hr]
  · exact hx.tail h

private theorem neighbor (hr : f r = r) (hx : Reaches f x r) (h : Adj f x y) :
    Reaches f y r := by
  rcases h with rfl | rfl
  · exact closer hr hx
  · exact Reaches.one.trans hx

private theorem not_up (hr : f r = r) (hx : Reaches f x r) (hne : f x ≠ x) :
    ¬Reaches f (f x) x := by
  intro h
  have back : Reaches f r x := by
    refine hx.induction (P := fun y => Reaches f y x) (Reaches.refl _) fun y hy => ?_
    rcases eq_or_ne y x with rfl | hne'
    · exact h
    · exact hy.tail hne'
  exact hne (back.induction (P := fun y => f y = y) hr fun _ e => congrArg f e)

variable [Fintype V]

private theorem reverse_edge (hr : f r = r) (hi : Injective inc)
    (hx : Reaches f x r) : Reaches (step f inc) (x, f x) (f x, x) := by
  by_cases h : f x = x
  · rw [h]
  -- Only this edge crosses the cut of vertices reaching x.
  have hp := Reaches.back (f := step f inc) (step_injective hi) (x, f x)
  have start := @Reaches.one _ (step f inc) (x, f x)
  rw [step_pos (Or.inl rfl)] at hp start
  obtain ⟨⟨a, b⟩, hab, ha, ht⟩ := hp.crossing (P := fun z => Reaches f z.1 x)
    (not_up hr hx h) (Reaches.refl _)
  by_cases hadj : Adj f a b
  · rw [step_pos hadj] at ht
    change Reaches f b x at ht
    rcases hadj with rfl | rfl
    · exact (ha (Reaches.one.trans ht)).elim
    · rcases eq_or_ne b x with rfl | hd
      · exact start.trans hab
      · exact (ha (ht.tail hd)).elim
  · rw [step_neg hadj] at ht
    exact (ha ht).elim

private theorem advance (hr : f r = r) (hi : Injective inc) (hx : Reaches f x r) (i : V) :
    Reaches (step f inc) (x, i) (x, inc i) := by
  by_cases h : Adj f x i
  · have hs : Reaches (step f inc) (x, i) (i, x) := by
      rcases h with rfl | rfl
      · exact reverse_edge hr hi hx
      · exact Reaches.symm (step_injective hi) (reverse_edge hr hi (Reaches.one.trans hx))
    rw [← step_pos (inc := inc) h.symm]
    exact hs.trans Reaches.one
  · rw [← step_neg h (inc := inc)]
    exact Reaches.one

/-- During the first |V|² steps from a root we visit precisely its tree,
including every choice of second register. -/
theorem walk (hr : f r = r) (cycle : ∀ a b, Reaches inc a b) (x i j : V) :
    (∃ n < Fintype.card V * Fintype.card V, (step f inc)^[n] (r, i) = (x, j))
      ↔ Reaches f x r := by
  constructor
  · rintro ⟨n, -, hn⟩
    have ht : Reaches (step f inc) (r, i) (x, j) := ⟨n, hn⟩
    refine ht.induction (P := fun z => Reaches f z.1 r) (Reaches.refl _) ?_
    rintro ⟨a, b⟩ ha
    by_cases h : Adj f a b
    · rw [step_pos h]; exact neighbor hr ha h
    · rw [step_neg h]; exact ha
  · have hi : Injective inc := by
      apply Finite.injective_iff_surjective.mpr
      intro a
      obtain ⟨n, hn⟩ := cycle (inc a) a
      exact ⟨inc^[n] a, ((iterate_succ_apply' ..).symm.trans hn)⟩
    have move (a b c : V) (ha : Reaches f a r) : Reaches (step f inc) (a, b) (a, c) :=
      (cycle b c).induction (P := fun z => Reaches (step f inc) (a, b) (a, z))
        (Reaches.refl _) fun z hz => hz.trans (advance hr hi ha z)
    rintro ⟨n, hn⟩
    rw [← Fintype.card_prod]
    apply Reaches.short (step_injective hi)
    induction n generalizing x j with
    | zero =>
      change x = r at hn
      subst x
      exact move _ _ _ (Reaches.refl _)
    | succ n ih =>
      refine (ih (f x) x hn).trans (Reaches.one.trans ?_)
      rw [step_pos (Or.inr rfl)]
      exact move x _ _ ⟨n + 1, hn⟩

end OAI.MathematicalPhysics.NewtonianGravity.Rev.LMT
