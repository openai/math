module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake

/-!
# Also paying at cheaper rates

Small toll in the initializing year: asking the analytic
geometry to work on a broader width. Large enough for our
ruling and tile constructions away from the glider and pole
layers. We will exploit this when the probe width tests in
`Stagecast.Climate` reach beyond our ordinary weather in the
initial year of the iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

def soft (y : Slip) : ℝ := y.x / y.page.v 244.49

/-- Like `Roomy`, with one extra option. -/
def Fees (t : Toll) (i : ℤ) (y : Slip) (w : ℝ) (k : Crop) (r : Year.Rank) : Prop :=
  Roomy t i y w k r ∨
    (r ≠ 4 ∧ r ≤ 8 ∧ y.age = 0 ∧ w ≤ s 650 ∧
     t.η = y.year.η ∧ 0 ≤ t.fee ∧ t.fee ≤ t.cap ∧ 1000*t.cap ≤ t.charge ∧
     (t.fee = t.η ∨ (6 ≤ r ∧ t.fee = 0)) ∧
     soft y ≤ t.charge ∧ t.charge ≤ y.year.charge ∧ t.cap ≤ y.year.uCap)

/-- Like `Take.At`, admitting also this cheaper rate. -/
structure Take.Pays (a : Take) (s : Stagebill) (t : Toll) : Prop where
  plays : a.plays
  eq : a.b = s.b
  fees : Fees t s.i a.b.slip s.w a.crop a.role.rank

omit [Rider] [Aperture] [Vista] in
theorem Take.At.pays {a : Take} {s : Stagebill} {t : Toll} (h : a.At s t) : a.Pays s t :=
  ⟨h.plays, h.eq, .inl h.roomy⟩

def Role.Live (r : Role) : Prop :=
  ∀ ⦃p : Province⦄, p.OK →
    ∀ ⦃s : Stagebill⦄, s.OK p →
    ∀ ⦃a : Take⦄, a.role = r →
    ∀ ⦃t : Toll⦄, a.Pays s t → a.Solo t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
