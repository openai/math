module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Lobby

/-!
# Changing portfolios: checking cell matches via facing

A bridge between geometric verifications at a cell and the rotation
criterion for an exterior WKB call there. In particular this is a tool
for proving exact symmetry of both effective coefficients of the call,
including the optical one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false

public section

open Rotate ZoomCalc DSL Stave

variable [Zoom]

/-- The bright-gate compatibility controls the band. Thus the optical
comparison works on **all** momenta. -/
theorem Facing.bandMatch {pitch ratio U i flip full s t b c τ g g'}
    (h : Facing pitch ratio U i flip full s t b c)
    (nom : NomMatch i U g g')
    (leg : ∀ e, (s.wing e).chart.Legal)
    (leg' : ∀ e, (t.wing e).chart.Legal) :
    BandMatch i U τ flip g g' s t b c := by
  apply BandMatch.of_light nom h.stave leg leg' h.light
  have hb {y : K} (hy : 1 / 8 ≤ y) : Bright y :=
    ⟨1 / 8, by norm_num, by simpa [map_ofNat] using hy⟩
  rintro x hx (_|e) hy
  · exact h.band hx (.inl (hb hy))
  · exact h.band hx (.inr ⟨e, hb hy⟩)

variable [Request] [Design] [Forecast] [Rotate.GlassTheory]

/-- Local geometric criterion for comparing two cells from two
portfolios. -/
theorem Portfolio.Valid.cell
    {ρ ρ' : Type} {p : Portfolio ρ} {p' : Portfolio ρ'} {P t C P' t' C'}
    (h : p.Valid P t C) (h' : p'.Valid P' t' C')
    {a} (ha : a ∈ C) (ha' : a ∈ C')
    (hl : p.leaflet = p'.leaflet)
    {v v'} {φ : Map} {flip full U Y}
    (nom : NomMatch φ.iso U (p.base v) (p'.base v'))
    (hf : Facing (p.year.pen a 20000) (p.leaflet.ratio a) U φ.iso flip full
      (p.stave a v) (p'.stave a v') (p.band a v) (p'.band a v'))
    (hy : Set.MapsTo Prod.fst Y U) :
    CellMatch φ U Y 1 p.year p.leaflet a flip full (p.lobby v) (p'.lobby v') := by
  refine ⟨nom, hf.stave, ?_⟩
  simp only [Portfolio.lobby, hl]
  apply BandMatch.glass _ hy
  exact hf.bandMatch nom
    (fun e => ((h.each ha).quality.wing e).chart.legal v)
    (fun e => ((h'.each ha').quality.wing e).chart.legal v')

namespace Evidence

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom]
  [ArcTheory] {e : Spacing K} {b : Brochure} {q : Survey} {toll : Toll}
  (h : Evidence e b q toll)
include h

theorem cell_breeze {a} (ha : a ∈ cells b.hall.lane q) {α α' : Sky} {t z}
    (ht : Round e.inherited e.slow (α' 2 - α 2) (α' 0 + t - α 0))
    (hz : IntK (b.hall.mz * (α' 1 + z - α 1) / (2*K.pi))) {star Y} :
    CellMatch ⟨.az t z, star⟩ Set.univ Y 1 b.slip.year b.slip.leaflet a false true
      (b.lobbyISO q (wind α) (α 2)) (b.lobbyISO q (wind α') (α' 2)) :=
  h.valid.cell h.valid ha ha rfl (h.nom_breeze ht hz) (h.facing_breeze ht hz ha)
    (fun _ _ => Set.mem_univ _)

theorem cell {a} (ha : a ∈ cells b.hall.lane q) {v v' t z}
    (ht : Round e.inherited e.slow (v' - v) t)
    (hz : IntK (b.hall.mz * z / (2*K.pi))) {star Y} :
    CellMatch ⟨.az t z, star⟩ Set.univ Y 1 b.slip.year b.slip.leaflet a false true
      (b.lobby q v) (b.lobby q v') := by
  have k := h.cell_breeze ha (α := calm v) (α' := calm v')
    (t := t) (z := z) (star := star) (Y := Y)
  simp only [wind_calm, calm_zero, calm_one, calm_two, zero_add, sub_zero] at k
  rw [Brochure.lobbyISO_ident] at k
  exact k ht hz

end Evidence

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
