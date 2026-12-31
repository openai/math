module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cases

/-!
# Dropping appointments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace County

/-- Weakening by forgetting. -/
structure Retreat (c e : County g K I) : Prop where
  ok {U : UFrame I} : c.OK U → e.OK U
  drops (i) : (c.acre i).DropsTo (e.acre i)
  color {U : UFrame I} {t} : c.Color U t → e.Color U t

namespace Retreat

variable {c e : County g K I}

lemma eligible (h : Retreat c e) {x} (hx : c.Eligible U x) :
    e.Eligible U x where
  nonempty := hx.nonempty
  all a ha := h.color (hx.all a ha)
  ok := h.ok hx.ok

lemma ab {p q : AbsPlan g K} (v : q.vista = p.vista) (s : q.extra.Sublist p.extra) :
    Retreat (I := I) (.absolute p) (.absolute q) where
  ok h :=
    have hp : p.OK := h
    show q.OK from
    { vista := v.symm ▸ hp.vista
      extra x hx := hp.extra x (s.subset hx)
      distinct := hp.distinct.sublist (by
        unfold AbsPlan.visits
        rw [v]
        exact s.cons_cons _)
      few := s.length_le.trans hp.few
      wall x hx h := by
        have e := hp.wall x (s.subset hx) h
        rw [e] at s
        exact (List.sublist_singleton.mp s).resolve_left (List.ne_nil_of_mem hx) }
  drops _ :=
    { ref := congrArg Vista.r v.symm
      sub := by
        change q.visits ⊆ p.visits
        unfold AbsPlan.visits
        rw [v]
        exact (s.cons_cons _).subset }
  color := fun ⟨x, hx, e⟩ =>
    ⟨x, ⟨v.symm ▸ hx.vista, fun a ha => hx.extra a (s.subset ha)⟩, e⟩

lemma plain {p : AbsPlan g K} :
    Retreat (I := I) (.absolute p) (.absolute p.vista.plain) :=
  ab rfl (List.nil_sublist _)

lemma lng {p q : LongPlan g K I} (r : q.r = p.r) (s : q.visits.Sublist p.visits)
    (ne : q.visits ≠ []) :
    Retreat (.long p) (.long q) where
  ok {U} h :=
    have hp : p.OK U := h
    show q.OK U from
    { visits x hx := hp.visits x (s.subset hx)
      ne := ne
      few := s.length_le.trans hp.few
      distinct := hp.distinct.sublist s
      split := by
        by_cases h : q.visits.length ≤ 1
        · exact .inl h
        · rw [s.eq_of_length (by have := hp.few; have := s.length_le; omega)]
          exact hp.split
      ref x hx := r.symm ▸ hp.ref x (s.subset hx) }
  drops i :=
    { ref := congrFun r.symm i
      sub := (s.map _).subset }
  color h x hx := h x (s.subset hx)

end Retreat
end County
end OAI.NumberTheory.Langlands.ArithmeticShtukas
