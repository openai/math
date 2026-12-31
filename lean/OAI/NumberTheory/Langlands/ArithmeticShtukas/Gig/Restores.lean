module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Fold
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Long

/-!
# Restoration and angular hypotheses for high shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {U : UFrame I} {c : County g K I} {v : LongVisit g K I}
variable {x : Ramp g.clock I} {p : Tablet g} {d : g.d.Leg → ℝ}

theorem Hosts.nonneg (h : Hosts c v) (ok : c.OK U) :
    ∀ᶠ i in U.f, 0 ≤ v.k i := by
  cases c with
  | long _ => exact (LongPlan.OK.visits ok _ h).nonneg
  | absolute _ =>
    obtain ⟨_,hk,pos,_⟩ := h
    rw [hk]; exact Eventually.of_forall fun _ => pos

theorem Hosts.restores (h : Hosts c v) (ok : c.OK U) :
    ∀ᶠ i in U.f, g.Fixes (v.d.frobs (v.k i)) := by
  cases c with
  | long _ => exact (LongPlan.OK.visits ok _ h).restores
  | absolute _ =>
    obtain ⟨_,hk,_,fix,_⟩ := h
    rw [hk]; exact Eventually.of_forall fun _ => fix

theorem Hosts.mono (h : Hosts c v) (ok : c.OK U) :
    ∀ᶠ i in U.f, Monotone (v.k i) := by
  cases c with
  | long _ => exact (LongPlan.OK.visits ok _ h).mono
  | absolute _ =>
    obtain ⟨k,hk,_,_,m⟩ := h
    have alc := (AbsPlan.OK.visit ok m).left
    rw [hk]
    apply Eventually.of_forall
    intro _ i j hij
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    exact alc.mono (i := .inr i) (j := .inr j) (Nat.add_lt_add_left h _)

theorem Shot.color (h : Shot U c x p v d)
    (range : ∀ a ∈ x.shape, g.d.Range g.clock v.d.P ((p.shift d).col a)) :
    x.All (v.Color U) :=
  fun a ha => ⟨_,range a ha,h.folds a ha⟩

theorem Shot.range_long {l : LongPlan g K I} (h : Shot U (.long l) x p v d) :
    ∀ a ∈ x.shape, g.d.Range g.clock v.d.P ((p.shift d).col a) := by
  intro a ha
  obtain ⟨z, hz, tends⟩ := h.eligible.all a ha v h.hosts
  have : z = (p.shift d).col a := tendsto_nhds_unique tends (h.folds a ha)
  exact this ▸ hz

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
