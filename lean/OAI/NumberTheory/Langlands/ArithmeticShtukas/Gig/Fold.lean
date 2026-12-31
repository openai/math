module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Hosts
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute

/-!
# Regular shots: uniqueness of visit, climate after its lag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

private theorem uniq {α β : Type} {f : α → β} {l : List α}
    (h : l.Pairwise (fun x y => f x ≠ f y)) {x y}
    (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl|mx <;> rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    · exact (h1 _ hy e).elim
    · exact (h1 _ mx e.symm).elim
    · exact ih h2 mx hy

variable {U : UFrame I} {c : County g K I} {v w : LongVisit g K I}

theorem Hosts.eq_of_prime (a : Hosts c v) (b : Hosts c w)
    (ok : c.OK U) (e : v.d.p = w.d.p) : v = w := by
  cases c with
  | long l => exact uniq (LongPlan.OK.distinct ok) a b e
  | absolute p =>
    obtain ⟨k,vk,_,_,mk⟩ := a
    obtain ⟨s,ws,_,_,ms⟩ := b
    have eq := uniq (AbsPlan.OK.distinct ok) mk ms e
    have ks : k = s := by
      funext j
      exact congrArg (fun z : Visit g K => z.l.turn (.inr j)) eq
    have hd : v.d = w.d := congrArg Visit.d eq
    have hk : v.k = w.k := by rw [vk,ws,ks]
    cases v; cases w
    congr

variable {x : Ramp g.clock I} {p : Tablet g} {d : g.d.Leg → ℝ}

theorem Shot.good_prime (h : Shot U c x p v d) : v.d.p ∉ g.S₀ := by
  cases c with
  | long l => exact (LongPlan.OK.visits h.eligible.ok v h.hosts).good
  | absolute a =>
    obtain ⟨k,_,_,_,m⟩ := h.hosts
    exact (AbsPlan.OK.visit h.eligible.ok m).good

/-- Palette colors after the negative lag converge to the shifted tablet. -/
theorem Shot.folds (h : Shot U c x p v d) (a) (ha : a ∈ x.shape) :
    Tendsto (fun i => g.clock.shift (-v.lag i) (x.colors i a)) U.f
      (𝓝 ((p.shift d).col a)) := by
  have e := h.drift.prodMk_nhds (h.tunes.paints a ha)
  refine ((g.clock.continuous_shift.tendsto _).comp e).congr ?_
  intro i
  change g.clock.shift (c.r i - v.lag i)
    (g.clock.shift (-c.r i) (x.colors i a)) = _
  rw [g.clock.shift_shift, ← add_sub_assoc, neg_add_cancel, zero_sub]

/-- A common visit and common hue force limiting colors to agree,
even with different reference gauges and off-name palettes. -/
theorem Shot.folds_agree {c' : County g K I} {y : Ramp g.clock I} {q : Tablet g}
    {d' : g.d.Leg → ℝ}
    (h : Shot U c x p v d) (k : Shot U c' y q v d')
    {a b} (ha : a ∈ x.shape) (hb : b ∈ y.shape)
    (matchHue : ∀ᶠ i in U.f, x.colors i a = y.colors i b) :
    (p.shift d).col a = (q.shift d').col b := by
  apply tendsto_nhds_unique _ (k.folds b hb)
  refine (h.folds a ha).congr' ?_
  filter_upwards [matchHue] with i hi
  exact congrArg _ hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
