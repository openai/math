module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases
public import OAI.NumberTheory.Langlands.UFrame.Cascade
import OAI.NumberTheory.Langlands.ArithmeticShtukas.CascadeMore

/-!
# Climate through epochs, without lag escape

Even though lag need not escape in the inner frame, visits have
positive turn and are still tight relative to the county reference.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

structure LongVisit.Taut (v : LongVisit g K I) (u : UFrame I) : Prop where
  good : v.d.p ∉ g.S₀
  pos : ∀ᶠ i in u.f, ∀ a, 0 < v.k i a
  mono : ∀ᶠ i in u.f, Monotone (v.k i)
  restores : ∀ᶠ i in u.f, g.Fixes (v.d.frobs (v.k i))

structure LongPlan.Taut (p : LongPlan g K I) (u : UFrame I) : Prop where
  visits : ∀ v ∈ p.visits, v.Taut u
  ne : p.visits ≠ []
  few : p.visits.length ≤ 2
  distinct : p.visits.Pairwise (fun x y => x.d.p ≠ y.d.p)
  split : p.visits.length ≤ 1 ∨ ∃ v ∈ p.visits, g.SplitAt v.d
  ref : ∀ v ∈ p.visits, ∃ s, Tendsto (p.r - v.lag) u.f (𝓝 s)

def County.Stable : County g K I → UFrame I → Prop
  | .absolute p => fun _ => p.OK
  | .long p => p.Taut

structure County.Mild (p : County g K I) (u : UFrame I) (x : Ramp g.clock I) : Prop
    extends Variegated (p.Color u) x where
  stable : p.Stable u

lemma LongVisit.OK.taut {v : LongVisit g K I} (h : v.OK U) : v.Taut U :=
  ⟨h.good, eventually_all.mpr (fun a => (h.tendsto a).eventually (eventually_gt_atTop 0)),
    h.mono, h.restores⟩

lemma LongPlan.OK.taut {p : LongPlan g K I} (h : p.OK U) : p.Taut U :=
  ⟨fun _ hv => (h.visits _ hv).taut, h.ne, h.few, h.distinct, h.split, h.ref⟩

lemma County.OK.stable {p : County g K I} (h : p.OK U) : p.Stable U := by
  cases p with
  | absolute => exact h
  | long => exact LongPlan.OK.taut h

lemma County.Eligible.mild {p : County g K I} {x} (h : p.Eligible U x) : p.Mild U x :=
  ⟨h.toVariegated, h.ok.stable⟩

variable {W : J → UFrame I}

lemma LongVisit.Taut.cascade {v : LongVisit g K I} (h : v.Taut U) (c : V.Cascade U W) :
    ∀ᶠ j in V.f, v.Taut (W j) := by
  filter_upwards [c h.pos, c h.mono, c h.restores] with j hp hm hr
  exact ⟨h.good, hp, hm, hr⟩

lemma LongPlan.Taut.cascade {p : LongPlan g K I} (h : p.Taut U) (c : V.Cascade U W) :
    ∀ᶠ j in V.f, p.Taut (W j) := by
  have hv : ∀ᶠ j in V.f, ∀ v ∈ p.visits, v.Taut (W j) :=
    (eventually_all_finite p.visits.finite_toSet).mpr fun _ hv => (h.visits _ hv).cascade c
  have hr : ∀ᶠ j in V.f, ∀ v ∈ p.visits, ∃ s, Tendsto (p.r - v.lag) (W j).f (𝓝 s) :=
    (eventually_all_finite p.visits.finite_toSet).mpr fun _ hv => c.limit (h.ref _ hv)
  filter_upwards [hv, hr] with j hv hr
  exact ⟨hv, h.ne, h.few, h.distinct, h.split, hr⟩

lemma County.Stable.cascade {p : County g K I} (h : p.Stable U) (c : V.Cascade U W) :
    ∀ᶠ j in V.f, p.Stable (W j) := by
  cases p with
  | absolute => exact .of_forall fun _ => h
  | long => exact LongPlan.Taut.cascade h c

lemma County.Mild.cascade {p : County g K I} {x} (h : p.Mild U x) (c : V.Cascade U W) :
    ∀ᶠ j in V.f, p.Mild (W j) x := by
  filter_upwards [h.stable.cascade c, h.toVariegated.cascade_county c] with j hs hv
  exact ⟨hv, hs⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
