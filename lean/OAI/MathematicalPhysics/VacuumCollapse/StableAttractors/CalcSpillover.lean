module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation

/-!
# Uniformity by saturation

The principle `Spillover.uniform` appears also as `ev_follows_uniform`
(implicit `p`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]

/-- The monad itself is a `Sat` set (allowing pullback). -/
theorem sat_follows (l : Filter α) [l.IsCountablyGenerated] {β : ℋ (Type*)}
    (x : ℋ (β → α)) :
    Sat fun j : ℋ β => Follows (x j) l := by
  obtain ⟨s, hb⟩ := l.exists_antitone_basis
  exact ⟨fun n => fun j => x j ∈ s n, fun _ =>
    hb.tendsto_right_iff.trans (forall_congr' fun _ => ⟨fun h => h trivial, fun h _ => h⟩)⟩

namespace Spillover

/-- A `Sat` set that misses a monad is separated at
the scale of a standard neighborhood. Here we formulate
with `¬P` as the `Sat` set, and test membership in
the monad via an internal map `x`. -/
theorem uniform_sat {β : ℋ (Type*)} (x : ℋ (β → α)) (P : (ℋ β) → Prop)
    (hs : Sat fun j => ¬P j)
    (h : ∀ j : ℋ β, Follows (x j) l → P j) :
    ∃ s ∈ l, ∀ j : ℋ β, Ev (x j ∈ s) → P j := by
  obtain ⟨s, hb⟩ := l.exists_antitone_basis
  obtain ⟨n, hn⟩ := hs.finite_stage (fun i => Sat.ev (fun j => x j ∈ s i))
    (fun j hj hx => hj (h j (hb.tendsto_right_iff.mpr fun i _ => hx i)))
  refine ⟨s n, hb.mem n, fun j hx => ?_⟩
  by_contra hnot
  exact hn j hnot fun i hi => hx.mono fun he => hb.antitone hi he

/-- An internal predicate holding on an entire monad
holds uniformly on some standard neighborhood. -/
theorem uniform (p : ℋ (α → Prop))
    (h : ∀ x : ℋ α, Follows x l → Ev (p x)) :
    ∃ s ∈ l, Ev (∀ x ∈ s, p x) := by
  obtain ⟨s, hs, he⟩ := uniform_sat id (fun x => Ev (p x))
    ((Sat.ev (fun x => ¬p x)).iff fun _ => Ev.not_iff) h
  exact ⟨s, hs, Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr (he x)⟩

theorem standard {p : ℋ (α → Prop)}
    (h : ∀ x : ℋ α, Follows x l → Ev (p x)) :
    ∀ᶠ x in l, Ev (p x) := by
  obtain ⟨s, hs, he⟩ := uniform p h
  exact eventually_of_mem hs fun x hx => he.mono fun g => g x hx

/-- Eventually a neighborhood within the fiber, at any point of the monad. -/
theorem germ [TopologicalSpace α] [FirstCountableTopology α]
    {p : ℋ (α → Prop)} {a : α} (h : ∀ x : ℋ α, Cv x a → Ev (p x))
    {y : ℋ α} (hy : Cv y a) :
    Ev (∀ᶠ z in 𝓝 y, p z) := by
  obtain ⟨s, hs, he⟩ := uniform p h
  evt [he, hy.ev (eventually_eventually_nhds.mpr hs)] with g h
  exact h.mono g

/-- If every positive infinitesimal increment works, some standard
positive increment works. -/
theorem right {p : ℋ (ℝ → Prop)} {r : ℝ}
    (h : ∀ x : ℋ ℝ, Cv x r → Ev (r < x) → Ev (p x)) :
    ∃ x > r, Ev (p x) := by
  have he : ∀ᶠ x in 𝓝[>] r, Ev (p x) :=
    standard fun x hx => (tendsto_nhdsWithin_iff.mp hx).elim (h x)
  exact (eventually_mem_nhdsWithin.and he).exists

/-- A saturation form of diagonal extraction. If an internal predicate
is realizable with `x`-value in every standard neighborhood, it's
realizable within the monad. -/
theorem extractVia {β : ℋ (Type*)} (l : Filter α) [l.IsCountablyGenerated]
    (x : ℋ (β → α)) (p : ℋ (β → Prop))
    (h : ∀ s ∈ l, ∃ y : ℋ β, Ev (x y ∈ s) ∧ Ev (p y)) :
    ∃ y : ℋ β, Follows (x y) l ∧ Ev (p y) := by
  by_contra! bad
  obtain ⟨s, hs, he⟩ := uniform_sat x (fun y => ¬Ev (p y))
    ((Sat.ev p).iff fun _ => not_not.symm) bad
  obtain ⟨y, hx, hp⟩ := h s hs
  exact he y hx hp

/-- If standard realizations of an internal predicate are frequent,
there is a realization within the monad. -/
theorem extract (l : Filter α) [l.IsCountablyGenerated] (p : ℋ (α → Prop))
    (h : ∃ᶠ x in l, Ev (p x)) :
    ∃ x : ℋ α, Follows x l ∧ Ev (p x) := by
  refine extractVia l id p fun s hs => ?_
  obtain ⟨x, hp, hx⟩ := (h.and_eventually hs).exists
  exact ⟨x, Ev.all hx, hp⟩

theorem tiny_pos (p : ℋ (ℝ → Prop)) (h : ∀ ε > 0, Ev (p ε)) :
    ∃ ε : ℋ ℝ, Cv ε 0 ∧ Ev (0 < ε) ∧ Ev (p ε) := by
  have he : ∀ᶠ ε in 𝓝[>] 0, Ev (p ε) := eventually_mem_nhdsWithin.mono h
  obtain ⟨ε, hε, hp⟩ := extract _ p he.frequently
  obtain ⟨hc, hpos⟩ := tendsto_nhdsWithin_iff.mp hε
  exact ⟨ε, hc, hpos, hp⟩

theorem tiny (p : ℋ (ℝ → Prop)) (h : ∀ ε > 0, Ev (p ε)) :
    ∃ ε : ℋ ℝ, Cv ε 0 ∧ Ev (p ε) := by
  obtain ⟨ε, hc, -, hp⟩ := tiny_pos p h
  exact ⟨ε, hc, hp⟩

/-- Diagonal limit with an internal predicate. -/
theorem diagonal [l.NeBot] {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {g : α → E} {y : E} (hg : Tendsto g l (𝓝 y))
    (f : ℋ (α → E)) (p : ℋ (α → Prop))
    (h : ∀ᶠ x in l, Ev (p x) ∧ Cv (f x) (g x)) :
    ∃ x : ℋ α, Follows x l ∧ Ev (p x) ∧ Cv (f x) y := by
  obtain ⟨x, hx, hp⟩ := extractVia (l ×ˢ 𝓝 y) (fun x => (x, f x)) p (by
    intro s hs
    obtain ⟨a, ha, b, hb, sub⟩ := mem_prod_iff.mp hs
    have he := hg.eventually (interior_mem_nhds.mpr hb)
    obtain ⟨x, ⟨hp, hf⟩, hb, ha⟩ := (h.and (he.and ha)).exists
    exact ⟨x, (hf.ev (mem_interior_iff_mem_nhds.mp hb)).mono fun hx => sub ⟨ha, hx⟩, hp⟩)
  exact ⟨x, hx.fst, hp, hx.snd⟩

end Spillover

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
