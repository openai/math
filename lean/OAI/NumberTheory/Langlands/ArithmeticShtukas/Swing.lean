module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mild
import OAI.NumberTheory.Langlands.ArithmeticShtukas.CascadeMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# High years: conditions at an individual visit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter Topology LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {v v' : LongVisit g K I} {x : Ramp g.clock I}

structure LongVisit.Swing (v : LongVisit g K I) (U : UFrame I) (x : Ramp g.clock I) : Prop
    extends Variegated (v.Color U) x where
  good : v.d.p ∉ g.S₀
  nonneg : ∀ᶠ i in U.f, 0 ≤ v.k i
  restores : ∀ᶠ i in U.f, g.Fixes (v.d.frobs (v.k i))

lemma County.Mild.swing {p : LongPlan g K I} (h : Mild (.long p) U x) (hv : v ∈ p.visits) :
    v.Swing U x where
  nonempty := h.nonempty
  all a ha := h.all a ha v hv
  good := ((show p.Taut U from h.stable).visits v hv).good
  nonneg := (((show p.Taut U from h.stable).visits v hv).pos).mono
    fun _ hi a => (hi a).le
  restores := ((show p.Taut U from h.stable).visits v hv).restores

def Vista.longVisit (a : Vista g K) : LongVisit g K I := ⟨a.clear, 0⟩

lemma County.Mild.clear_swing {p : AbsPlan g K} (h : Mild (.absolute p) U x) :
    p.vista.longVisit.Swing U x where
  nonempty := h.nonempty
  all a ha := by
    obtain ⟨c,hc,e⟩ := h.all a ha
    refine ⟨c,hc.vista.range,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [e] with i hi
    rw [hi]
    simp [Vista.longVisit, LongVisit.fold, ClockData.fold, g.d.lag_highFold]
  good := (show p.OK from h.stable).vista.good
  nonneg := Eventually.of_forall fun _ => le_rfl
  restores := by
    refine Eventually.of_forall fun i => ?_
    simp [Vista.longVisit]

namespace LongVisit

variable {W : J → UFrame I}

lemma Swing.cascade (h : v.Swing U x) (c : V.Cascade U W) :
    ∀ᶠ i in V.f, v.Swing (W i) x := by
  have hx : ∀ᶠ i in V.f, Variegated (v.Color (W i)) x :=
    h.toVariegated.cascade fun _ h => h.cascade c
  filter_upwards [c h.nonneg, c h.restores, hx] with i hk hr he
  exact ⟨he,h.good,hk,hr⟩

/-- Sufficient for sharing. -/
def Duet (v v' : LongVisit g K I) (U : UFrame I) : Prop :=
  v = v' ∨ (v.d.p ≠ v'.d.p ∧ ∃ t, Tendsto (v.lag - v'.lag) U.f (𝓝 t))

lemma Duet.refl : v.Duet v U := .inl rfl

lemma Duet.symm (h : v.Duet v' U) : v'.Duet v U := by
  obtain e | ⟨n,t,ht⟩ := h
  · exact .inl e.symm
  · exact .inr ⟨n.symm, -t, by simpa using! ht.neg⟩

lemma Duet.cascade (h : v.Duet v' U) (c : V.Cascade U W) :
    ∀ᶠ i in V.f, v.Duet v' (W i) := by
  obtain e | ⟨n,t⟩ := h
  · exact .of_forall fun _ => .inl e
  · exact (c.limit t).mono fun _ he => .inr ⟨n,he⟩

end LongVisit


lemma LongPlan.Taut.duet {p : LongPlan g K I} (h : p.Taut U)
    (hv : v ∈ p.visits) (hv' : v' ∈ p.visits) :
    v.Duet v' U := by
  by_cases e : v = v'
  · exact .inl e
  have : Std.Symm (fun v v' : LongVisit g K I => v.d.p ≠ v'.d.p) := ⟨fun _ _ => Ne.symm⟩
  obtain ⟨a,ha⟩ := h.ref v hv
  obtain ⟨b,hb⟩ := h.ref v' hv'
  refine .inr ⟨h.distinct.forall hv hv' e, b - a, ?_⟩
  simpa using! hb.sub ha

end OAI.NumberTheory.Langlands.ArithmeticShtukas
