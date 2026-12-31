module

public import OAI.NumberTheory.Langlands.BlochKato.Price.HomeTargets
public import OAI.NumberTheory.Langlands.BlochKato.Price.Tuple
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash
import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.Universal
import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.Limits
import OAI.NumberTheory.Langlands.BlochKato.Price.ToPhase
import OAI.NumberTheory.Langlands.BlochKato.Price.ProfileProof
import OAI.NumberTheory.Langlands.BlochKato.Price.Synthesis
import OAI.NumberTheory.Langlands.BlochKato.Price.HomeClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import OAI.NumberTheory.Langlands.BlochKato.Price.Cash

/-!
# Phase realization, amalgamation, finite conflict, simultaneous licenses

See also `HomeClosure` (`homeAPI`, moving tests home),
`GlueClosure` (`priced_external`, pricing the external product
for gluing), `SpaceClosure` (`spaceAPI`, operations).
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

attribute [local instance] spaceAPI inflateAPI profileAPI

section

open Filter Topology
open scoped Classical

private theorem compact {k I : Type} [NormedField k] [IsUltrametricDist k]
    {s : Set I} (ne : s.Nonempty)
    (d : I → I → ℝ) (G : Set (Set (Profile k I)))
    (good : ∀ P ∈ G, Profile.Upward s P) (h : Profile.Feasible s d G) :
    ∃ φ : Profile k I, φ.Space s ∧ (∀ P ∈ G, φ ∈ P) ∧
      ∀ a ∈ s, ∀ b ∈ s, φ.width {a, b} ≤ d a b := by
  -- index fragments
  let J := Finset I × Finset (Set (Profile k I))
  let U : Ultrafilter J := Ultrafilter.of atTop
  have high (p F) : ∀ᶠ j in U, ((p, F) : J) ≤ j :=
    Ultrafilter.of_le atTop (eventually_ge_atTop ((p, F) : J))
  -- a phase space per fragment
  have frag (j : J) : ∃ v : Profile k I, v.Space s ∧
      (∀ a ∈ s, ∀ b ∈ s, a ∈ j.1 → b ∈ j.1 → v.width {a, b} ≤ d a b) ∧
      (∀ P ∈ G, P ∈ j.2 → v ∈ P) := by
    obtain ⟨φ, g, w, r⟩ := h
      (j.1.filter (· ∈ s)) (fun _ hi => (Finset.mem_filter.mp hi).2)
      (j.2.filter (· ∈ G)) (fun _ hi => (Finset.mem_filter.mp hi).2)
    obtain ⟨ψ, sp, l⟩ := g.toSpace ne
    refine ⟨ψ, sp, ?_, fun _ hg hj => r _ sp.regular l _
      (Finset.mem_filter.mpr ⟨hj, hg⟩)⟩
    intro a ha b hb i j'
    have hp : (↑({a, b} : Finset I) : Set I) ⊆ s := by
      simp [Set.insert_subset_iff, ha, hb]
    rw [← g.width_eq sp.occurs l hp]
    exact w _ (by simp [ha, i]) _ (by simp [hb, j'])
  choose v sp w r using frag
  have bd (a) (ha : a ∈ s) (b) (hb : b ∈ s) : ∀ᶠ j in U, (v j).width {a, b} ≤ d a b := by
    filter_upwards [high {a, b} ∅] with j hj
    exact w j a ha b hb (hj.1 (by simp)) (hj.1 (by simp))
  obtain ⟨φ, reg, t, tw⟩ := Profile.Space.limit U ne sp
    (fun a ha b hb => ⟨_, bd a ha b hb⟩)
  -- the limit realizes all conditions; upgrade once more
  obtain ⟨C, perf, le⟩ := Profile.coherent ne (φ := φ) (by
    intro p hp
    simpa only [Profile.pull_id] using reg.along (f := id) hp.2 hp.1)
  rw [reg.realized.cut] at le
  have space := perf.space
  refine ⟨C.profile, space, ?_, ?_⟩
  · intro P hP
    apply (good P hP).up reg space.regular le
    have t2 : Tendsto
        (fun j => (⟨v j, (sp j).regular⟩ : {φ : Profile k I // φ.Regular s})) U
        (𝓝 ⟨φ, reg⟩) := tendsto_subtype_rng.mpr t
    refine (good P hP).closed.mem_of_tendsto t2 ?_
    filter_upwards [high ∅ {P}] with j hj
    exact r j P hP (hj.2 (by simp))
  · intro a ha b hb
    have hp : Active s {a, b} := ⟨by simp, by simp [Set.insert_subset_iff, ha, hb]⟩
    rw [← reg.realized.occurs.width_eq space.occurs le hp.2]
    exact le_of_tendsto (tw a ha b hb) (bd a ha b hb)

end

variable (k : Type) [NormedField k] [IsUltrametricDist k]

/-- `price:thm:phase`; see also `ordinary_space` about
ordinary prices and `tupleCompactness` spelling out finite-tuple constraints. -/
theorem phaseTheorem : PhaseResult k where
  perfect := PhaseAPI.perfect
  realize _ := PhaseAPI.realize
  coherent ne _ h :=
    let ⟨C, m, le⟩ := Profile.coherent ne h
    ⟨C.profile, m.space, le⟩
  joint _ _ overlap h h' := h.joint h' overlap
  compact := compact
  universal := exists_universal k

theorem tupleCompactness : TupleCompactness k := (phaseTheorem k).tuple

variable {k}
variable {I : Type} {s t : Set I}

/-- `price:thm:gluing`; also `priced_external` for the product specification. -/
theorem amalgamation (C : Room k s) (D : Room k t) (overlap : (s ∩ t).Nonempty) :
    Amalgamation C D :=
  deriveAmalgamation C D overlap

/-- `price:thm:conflict`. -/
theorem finiteConflict {p : Finset I} (C : Room k (p : Set I))
    (D : Room k s) (hp : Active s p) : FiniteConflict C D := by
  have eq := Set.inter_eq_left.mpr hp.2
  have a := deriveAmalgamation C D (by rw [eq]; exact hp.1)
  constructor
  · intro h t ht g f _ deal z
    obtain ⟨E, ⟨L, -⟩, ⟨R, -⟩, -⟩ := a.strong.mp (a.weak.mpr h)
    obtain ⟨u, v, hu, hv, supply⟩ := L.pass.deals _ _ ht.2 ht.1 g f deal
    have on := ht.mono hp.2
    rw [← hu, ← hv, ← R.eval_price on.1, ← R.eval_price on.2]
    exact E.deal_eval supply _
  · intro crit
    have honored : C.Honors D := by
      intro t ht g f deal
      rcases (C.nn f).eq_or_lt with zero | pos
      · rw [← zero, mul_zero]
        exact C.nn _
      rw [← le_div_iff₀ pos]
      apply D.profile_le_of_eval (ht.mono hp.2) (div_nonneg (C.nn g) pos.le)
      intro z
      rw [mul_comm, ← mul_div_assoc, le_div_iff₀ pos]
      exact crit t ht g f pos deal z
    obtain ⟨φ, phase, c, d⟩ := honored.common hp
    apply a.weak.mp
    refine a.overlap φ ?_ ?_ ?_
    · rwa [eq]
    · rwa [eq, C.profile_cut]
    · rwa [eq]

/-- `price:pairs:simultaneous`; see also `scalar_license`. -/
theorem simultaneous {J : Type} {t : J → Set I}
    (C : ∀ j, Room k (t j)) (ne : s.Nonempty)
    (nt : ∀ j, (t j).Nonempty) (sub : ∀ j, t j ⊆ s) : Simultaneous s C :=
  deriveSimultaneous C ne nt sub

/-- Phase spaces are regular in the phase theorem's compactness. -/
theorem regular_of_space {φ : Profile k I} (sp : φ.Space s) : φ.Regular s := sp.regular

/-- The ordinary prices of any room, in particular of a scalar
room, are ordinary prices in a phase space. -/
theorem ordinary_space (C : Room k s) (ne : s.Nonempty) :
    ∃ φ : Profile k I, φ.Space s ∧
      ∀ x : Plain k I, x.On s → φ x.test = C.h (C.draw x) := by
  obtain ⟨φ, sp, le⟩ := C.occurs.toSpace ne
  refine ⟨φ, sp, fun x hx => ?_⟩
  rw [← C.occurs.ordinary sp.regular.realized.occurs le hx, C.profile_plain hx]

/-- Licensing a scalar room is precisely specifying ordinary prices. -/
theorem scalar_license (C : Room k s) (scalar : C.toPre = Counter.Cash.model k s)
    (φ : Profile k I) (sp : φ.Space s) :
    C.profile ≤ φ ↔ ∀ x : Plain k I, x.On s → C.h (C.draw x) = φ x.test :=
  (Room.cash_spotted scalar).license sp.regular.realized

end OAI.NumberTheory.Langlands.BlochKato.Price
