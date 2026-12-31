module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Tack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra

/-!
# Stage criteria for B and M

Receipts for unary checks and incidence. We use the track indexing
to separate the case of comparing two takes in the same track, where
we use the full weak-or-strong test, and tests between entirely different
tracks where we use strong bonds. The comparison with the arch,
also always strong, is included here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc ZoomCalc.Cart

open Silo Stage Spark Stave

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

class Dressed : Prop where
  bridge [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.bridge.Score
  mate [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.mate.Score

class Gala : Prop where
  yearsBridge [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.bridge.Years
  yearsMate [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.mate.Years
  duetsBridge [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.bridge.Duets
  duetsMate [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.mate.Duets
  duet [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .bridge .mate
  archBridge [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .arc .bridge
  archMate [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .arc .mate

class Drape.Performance : Prop where
  surveyed [AlmanacTables] [Zoom] [Desk] [Calendar] ⦃p : Province⦄ ⦃s : Stagebill⦄ :
    p.OK → s.OK p → ∀ ⦃j a t⦄, Plays j a → a.At s t → ∀ v, a.Surveyed v
  splendid [AlmanacTables] [Zoom] [Desk] [Calendar] ⦃p : Province⦄ ⦃s : Stagebill⦄ :
    p.OK → s.OK p → ∀ ⦃j a t⦄, Plays j a → a.At s t → t.cap = 0 → Splendid (a.costume t)
  same [AlmanacTables] [Zoom] [Desk] [Calendar] ⦃p : Province⦄ ⦃g : Ensemble⦄ :
    p.OK → g.OK p → ∀ ⦃d a d' b j t⦄, Versus g d a d' b → Plays j a → Plays j b →
      a.At (g.day d) t → b.At (g.day d') t →
        ∀ i : Bool, ∃ B, ∀ ⦃t'⦄,
          a.Pays (g.day d) t' → b.Pays (g.day d') t' → a.Duet b t' i B

class Incidence : Prop where
  bm [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .bridge .mate
  archBridge [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .arc .bridge
  archMate [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .arc .mate
  duet [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a b : Take} {t}
      {s s' : Stagebill} :
    p.OK → s.OK p → s'.OK p →
      (a.role = .bridge ∨ a.role = .mate) → (b.role = .bridge ∨ b.role = .mate) →
      a.cell ≠ b.cell → a.Pays s t → b.Pays s' t → ∀ i, a.Duet b t i .clear

/-- Location check for visible wings. -/
structure Usher : Prop where
  casts [AlmanacTables] [Zoom] [Desk] [Calendar] {a : Take} :
    a.plays → a.role = .bridge ∨ a.role = .mate → ∃ i, Plays i a
  places [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} {i a t} :
    p.OK → s.OK p → Plays i a → a.At s t →
      ∀ {e v c}, Bright ((a.half e v).haze a.short c) → a.Places ((a.half e v).win.pos c)

namespace Usher

open Drape

variable [Performance] (h : Usher)
include h

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar] {r : Role} (hr : r = .bridge ∨ r = .mate)
include hr

private lemma years : r.Years := by
  intro p s hp hs a t r_a ha
  subst r
  obtain ⟨i, k⟩ := h.casts ha.plays hr
  exact {
    surveyed _ := Performance.surveyed hp hs k ha
    splendid _ := Performance.splendid hp hs k ha
    places _ _ _ := h.places hp hs k ha
    clad := by
      rcases hr with e|e <;> rw [e] <;> intro n <;> exact False.elim (not_le_of_gt (by decide) n)
  }

private lemma duets [Incidence] : r.Duets := by
  intro p g hp hg d a d' b t v r_a r_b ha hb wing
  have ar : a.role = .bridge ∨ a.role = .mate := r_a.symm ▸ hr
  have br : b.role = .bridge ∨ b.role = .mate := r_b.symm ▸ hr
  by_cases e : a.cell = b.cell
  · obtain ⟨i,k⟩ := h.casts ha.plays ar
    have k' : Plays i b :=
      ⟨r_b.trans (r_a.symm.trans k.role), (show b.color = a.color from
        congrArg (fun c : Year.Cell => c.2) e.symm).trans k.col⟩
    exact Performance.same hp hg v k k' ha hb wing
  · exact ⟨.clear, fun _ l r => Incidence.duet hp (hg.day _) (hg.day _) ar br e l r wing⟩

end

theorem gala [Incidence] : Gala where
  yearsBridge := @fun _ _ _ _ => h.years (.inl rfl)
  yearsMate := @fun _ _ _ _ => h.years (.inr rfl)
  duetsBridge := @fun _ _ _ _ => h.duets (.inl rfl)
  duetsMate := @fun _ _ _ _ => h.duets (.inr rfl)
  duet := @fun _ _ _ _ => Incidence.bm
  archBridge := @fun _ _ _ _ => Incidence.archBridge
  archMate := @fun _ _ _ _ => Incidence.archMate

end Usher

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
