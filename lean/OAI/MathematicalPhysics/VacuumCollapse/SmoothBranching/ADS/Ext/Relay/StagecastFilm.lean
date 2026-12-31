module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing

/-!
# Comparing different crops or simulations

Cf. ADS rattach. Criterion for using the symmetry principle
on individual staves of the relay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [Rider] [PiecerAll]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Available from an admissible year. -/
structure Take.Valid (a : Take) (p : Province) : Prop where
  plays : a.plays
  event : ∃ i w, Event p i a.b w

omit [Rider] in
theorem Take.At.valid {a : Take} {s : Stagebill} {t : Toll} {p : Province}
    (h : a.At s t) (hs : s.OK p) : a.Valid p :=
  ⟨h.plays, s.i, s.w, h.eq.symm ▸ hs⟩

/-- Validity checks already on a single take. -/
structure Take.Clean (a : Take) : Prop where
  solo : a.Solo (Toll.base a.b.slip.year)
  formulas (v e) {c} : 9/10 ≤ (a.half e v).ink c →
    Lens.Formulas (a.gear (Toll.base a.b.slip.year)) (a.half e v).shot
      ((a.stave v).wing e) (Lens.lens.mu (a.half e v).shot) c
  flag_sail {v x} : 0 < (a.stave v).sail.flag x →
    ∃ e c, (a.half e v).win.pos c = x ∧ 0 < (a.half e v).flag c

/-- Behavior of a stave for different crops and brochures.
Here the ports are constant. -/
structure Take.Refresh (a b : Take) : Prop where
  port : (a.stave 0).port = (b.stave 0).port
  crop : a.b = b.b → ∀ x, a.b.hall.d ^ s 630 ≤ a.b.hall.level x →
    ∀ v, a.Tip b v v x

def Role.Refresh (r : Role) : Prop :=
  ∀ ⦃p : Province⦄, p.OK →
    ∀ ⦃a b : Take⦄, a.role = r → a.Same b →
    a.Valid p → b.Valid p → a.Refresh b

end

/-- The comparison API for the relay pieces. -/
class Film : Prop where
  clean [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.Valid p → a.Clean
  refresh [AlmanacTables] [Zoom] [Desk] [Calendar] (r : Role) : r.Refresh
  facing [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}
    {a b : Take} {v w U} :
    p.OK → a.Valid p → b.Valid p → a.Overlap b v w U →
    Passport.Facing a.pitch a.ratio U .ident false false
      (a.stave v) (b.stave w) (a.band v) (b.band w)

section
omit [Block] [Aperture] [Vista] [Bell] [Rider]
variable [Zoom]

namespace Take.Clean
variable {a : Take}

theorem between (h : a.Clean) (v e l) {s t r : K} (hst : s ≤ t) (htr : t ≤ r) :
    min ((a.half e v).light (l,s)) ((a.half e v).light (l,r)) ≤ (a.half e v).light (l,t) :=
  ((h.solo.fit.broad e).groom v).between l hst htr

variable {v : K} {e : Bool} {c : DSL.Coord K}

theorem ink (h : a.Clean) (hc : 0 < (a.half e v).light c) :
    9/10 ≤ (a.half e v).ink c := by
  have : (a.half e v).ink c = 1 := ((h.solo.fit.broad e).groom v).aperture.extend hc
  rw [this]
  norm_num

theorem plus (h : a.Clean) (hc : 0 < (a.half e v).light c) :
    let warp := ((a.stave v).wing e).warp
    warp.plus (warp.bend c) = (a.half e v).plus c :=
  (h.formulas _ _ (h.ink hc)).plus

theorem minus (h : a.Clean) (hc : 0 < (a.half e v).light c) :
    let warp := ((a.stave v).wing e).warp
    warp.minus (warp.bend c) = (a.half e v).minus c :=
  (h.formulas _ _ (h.ink hc)).minus

end Take.Clean

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
