module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Tied
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Corners
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.SquareMiss

/-!
# Booking airfare
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [Probe.PricingAPI]
  {i : Poster W L.d X} {j : Poster W L.d Y}
  {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
  {p : Bridge X.base.toDial b.cache}
  {n : ℕ} {Ω : Jordan μ}

abbrev Poster.inn (i : Poster W L.d X) : Inn :=
  ⟨X.base.berth,i.house.home⟩

lemma Poster.OK.managed (h : i.OK L) : Managed i.inn L i.sonar :=
  ⟨h.integral,h.report⟩

omit [Probe.PricingAPI] in
abbrev footing (h : X.Bright) (r : Index) : Foot L X.H X.O where
  active := X.right r
  coef := X.fiber r
  disp k := h.right r _ (by cases k <;> exact le_rfl)
  showCoef := h.fiber r

namespace Pilot

variable (d : Pilot L i j K b p n Ω)

abbrev flight := cross p.send p.back d.lot.line

lemma taut : d.flight.Taut j.sonar b.badge i.inn.home d.ξ :=
  taut_cross d.fits.send d.fits.back (fun s _ h => d.fits.home s h) d.opens.taut

lemma ticket {u v : X.O.Act} (q : u ⟶ v) :
    IsoArrow (d.D.pin.bow.act q)
      ((p.back.h ⋙ d.x.h).map ((cashBow Ω d.lot.T).act (p.send.h.map q))) := by
  let e := p.back.hComp d.x
  exact joins (d.claim.ticket q) ⟨e.app _,e.app _,e.hom.naturality _⟩

lemma bill_app (v) : IsoArrow (d.D.pin.bow.β.app v)
    ((p.back.h ⋙ d.x.h).map (d.lot.line.α.app (p.send.obj v))) := by
  have h := d.ticket (𝟙 v)
  rw [p.send.h.map_id,act_id,act_id] at h
  exact joins h (turns ((d.opens.target _).map _))

lemma tied : Tied (G := L) (X := i.inn) (Y := j.inn) d.flight
    d.D.pin.edge d.D.pin.bow d.x d.z where
  source := d.claim.showsX
  dest := d.claim.showsY
  box v := d.bill_app v
  badge v := joins (d.claim.edge v) (turns ((d.opens.rocket _).map d.z.h))
  label := d.opens.label
  taps := d.claim.source
  exact := d.matched.pinS
  exactL := d.claim.exact
  pure u l := d.claim.pure u (d.opens.y ▸ (show d.lot.line.y ≤ u from l))
  bounded := d.claim.bare
  lands := d.claim.home

lemma tiedFoot (r : Index) :
    TiedFoot (G := L) (X := i.inn) (Y := j.inn)
      (footing d.left.bright r) (footing d.right.bright r)
      d.D.pin.edge d.D.pin.bow d.D.stage.edge d.D.stage.bow := by
  obtain ⟨ev,seed,dst,q,-⟩ := d.matched.square r
  refine ⟨d.matched.stageL, d.left.light.stage.integral,
    corner_app (d.matched.sync r), ?_, fun v => ⟨seed.app v⟩⟩
  intro v
  refine ⟨seed.app _ ≪≫ d.D.pin.L.mapIso (ev v), dst v, ?_⟩
  rw [Iso.trans_hom, Category.assoc]
  exact q v

end Pilot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
