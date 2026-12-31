module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Passport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Plate

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ripple

/-!
# A gallery of cap exposures

Read all the static and yearly geometry (based on
`Environment`, independently of the packets).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open Ultra ZoomCalc Geod Silo
open scoped Matrix Short

variable [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar]

namespace Ground

/-- Our basic geometry conditions through a year. -/
structure Live (p : Ground) (b : Brochure) (w : ℝ) : Prop extends p.Lives b w, p.Weather b w

variable (p : Ground) (b : Brochure)

@[expose] def staticPlate (a : Year.Cell) (i : Seat) : Plate p.park i :=
  ⟨fun _ => p.hall.ann.gCart, 0, b.slip.leaflet.tau a⟩

@[expose] def plate (i : Seat) : Plate p.park i :=
  ⟨b.nom, b.slip.dial.Δ ^ 2, b.slip.leaflet.tau i.cell⟩

namespace Live

variable {p b} {w : ℝ} (h : p.Live b w)
include h

theorem stone : p.park.m.Link (issue b.print).m := h.link h.coast

theorem charts₀ : p.park.m.Charts (fare w) := h.charts le_rfl

theorem targets : p.Targets (fare w) := ⟨h.coast,h.idle⟩

theorem fitted (i v) : (p.pane b i v).Fitted (fare w) := (h.safe i v).fitted _

variable [TransferTheory] [FilterTheory] [ArcTheory] [D.Geo.MeridianTheory]

theorem static_ready (a i) : (p.staticPlate b a i).Ready (fare w) wear where
  coast := h.coast
  safe _ := h.idle _
  joint := Or.inl (fun _ => rfl)
  copies := by
    let T : Hy ℝ := (issue b.print).y.tau a
    exact ⟨T, fun _ => (issue b.print).m.static (colors T) T i,
      fun _ => Pane.copy h.stone (Layer.link_fixed h.stone (h.reads_tau a))
        h.charts₀ (h.fine a) i⟩
  precision := h.precision
  valid := ⟨wear_nonneg,wear_le h.nonneg⟩
  tau_pos := h.tau_pos a
  tau_high := h.tau_high a
  tau_small := h.tau_small a

theorem pane_copy (i) {v} {g : Hy (Cloth ℝ)} (hg : Models (b.nom v) g) :
    Pane.Copy (fare w) ((issue b.print).tau i) (p.pane b i v)
      ((issue b.print).pane ((issue b.print).swatch i) i g) :=
  Pane.copy h.stone (e := ⟨_,b.nom v,b.slip.leaflet.tau i.cell⟩)
    (E := ⟨_,g,_⟩) ⟨h.dial.Δ.pow 2, hg.mono (Set.subset_univ _), h.reads_tau i.cell⟩
    h.charts₀ (h.fine i.cell) i

theorem ready (i) : (p.plate b i).Ready (fare w) wear where
  coast := h.coast
  safe := h.safe _
  joint := Or.inr (fun v _ ha => h.joint i v ha le_rfl)
  copies := by
    obtain ⟨g,u⟩ := h.models
    refine ⟨_, fun V => (issue b.print).pane ((issue b.print).swatch i) i
      (fun x => g (V,x)), fun hv => h.pane_copy i ?_⟩
    exact fun _ _ _ hx => u trivial (hv.pair hx)
  precision := h.precision
  valid := ⟨wear_nonneg,wear_le h.nonneg⟩
  tau_pos := h.tau_pos _
  tau_high := h.tau_high _
  tau_small := h.tau_small _

omit [TransferTheory] [FilterTheory] [ArcTheory] [D.Geo.MeridianTheory] in
theorem stable [GenericTheory] (i) : (p.plate b i).Stable := by
  intro v u
  exact {
    left := (h.safe _ _).toSails
    right := (h.safe _ _).toSails
    radial := rfl
    lat := rfl
    y := rfl
    aim := by
      erw [sub_self, Cart.size_zero]
      ks p.park []
    jet := fun hx => by rw [add_zero]; exact h.sway i v u hx }

variable [ShootAPI]

/-- Eastern corner target reads. -/
theorem target (k) : Reads (p.tip .east k) (Rim.target b.print.card k) :=
  let a : Year.Cell := ⟨3, ⟨0,c_pos (by decide)⟩⟩
  h.stone.tip (h.reads_tau a) (h.targets.corners h.charts₀ _) (h.fine a) _ _

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [MatchAPI] [Hammock.Theory]

theorem ok (i v) : (p.pane b i v).OK := (h.ready i).ok v

theorem heights (a : Year.Cell) : p.park.m.Heights (fare w) (b.slip.leaflet.tau a) where
  toCorners := h.targets.corners h.charts₀ _
  fit i := (h.idle i).fitted _
  ok i := (h.static_ready a i).ok 0

theorem height (i k v) : (p.piece b i k v).h = p.height i :=
  h.targets.pane_height (h.heights i.cell) i

theorem copy (i k) {v} {g : Hy (Cloth ℝ)} (hg : Models (b.nom v) g) :
    Piece.Copy (fare w) ((issue b.print).tau i)
      (p.piece b i k v) ((issue b.print).rawPiece i k g) where
  toCopy := h.pane_copy i hg
  h := h.stone.height (h.reads_tau i.cell) (h.fine _) (h.heights _) i
  gap := h.dial.Δ
  tide := h.reads_tide k
  gap_ne := h.Δ.1.ne'
  tide_ne := (h.tide_pos k).ne'

/-- Joint lifting input. -/
theorem copies (i k) :
    ∃ Q : Hy (ℝ → Piece ℝ), ∀ {v} {V : Hy ℝ},
      Reads v V → Piece.Copy (fare w) ((issue b.print).tau i)
        (p.piece b i k v) (Q V) := by
  obtain ⟨g,u⟩ := h.models
  exact ⟨fun V => (issue b.print).rawPiece i k (fun x => g (V,x)),
    fun hv => h.copy i k (fun _ _ _ hx => u trivial (hv.pair hx))⟩

end Live

@[expose] def easel (i : Seat) (k : Crop) : Easel :=
  let t := p.piece b i k 0
  ⟨t.m,i,t.t,t.tau,t.h,t.gap,t.tide⟩

end Ground

namespace Ground.Live

variable {p : Ground} {b w} (h : p.Live b w)
include h

theorem tube (i v a) : (p.pane b i v).pos a ∈ p.hall.ann.tube :=
  (h.safe i v).tube ((p.ride b i v).fit_box _ a) mem_disc_self

theorem tools (i k) : (p.easel b i k).Ready (fare w) :=
  ⟨(h.safe i 0).start le_rfl⟩

theorem paint (i k) : (p.easel b i k).Colors (toll b w k) where
  gap := (Lives.gap_stamp b).low.mono (by unfold toll; price [h.fare_nonneg,h.surf_nonneg k])
  tide := (h.tide_stamp k).low.mono (by unfold toll; price [h.fare_nonneg,h.gap_pos])
  nonneg := h.fare_nonneg.trans (h.fare_le k)
  level _ hx := (h.level hx).mono (h.fare_le k)

end Ground.Live

variable [Aperture] [Vista] [Bell] [Rider] [Cash] [Environment]

theorem Ground.live [AlmanacTables] {p : Ground} (hp : p.OK)
    {i b w} (h : Event p.toProvince i b w) : p.Live b w :=
  ⟨Ground.lives hp h, Environment.weather hp h⟩

omit [Zoom] [Desk] [Calendar] in
theorem corner [TransferTheory] [FilterTheory] [ArcTheory]
    [D.Geo.MeridianTheory] [Geod.Theory] [GenericTheory] [IntegrationTheory] :
    Corner where
  targeted hp h b :=
    have g := Ground.live (p := ground hp) hp h
    ⟨(g.targets.depth_tip .east b).trans (by norm_num),
     (g.targets.z_tip .east b).trans (by norm_num),
     g.target b⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Rim.corner

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
