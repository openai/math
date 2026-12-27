module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Device


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 LegTwist Rect Bead

variable {C : Context} {W : WX C} {N : W.α → ℝ}

local notation "Q" => Glass.rat C.R

/-! ## Scalar receipt -/

namespace Airwave

variable (t : W.Airwave) (h : t.Tall 1)

public abbrev markS (τ : ℕ) :
    W.slat [] (t.word 1) ⟶ t.slot τ 1 :=
  W.propπ (t.strip τ) 1

public abbrev peelS (τ : ℕ) : t.podium h ⟶ t.input τ 1 :=
  t.answer h (t.markS τ)

public lemma hearS {τ v} (z : t.Voucher N τ v) :
    W.portray N (mill (t.feed h) ≫ v) = W.portray N (W.toReal.map (t.peelS h τ)) :=
  ((t.shine_feed h N).follows (z.shine.rise (t.tune 1) (t.widen τ 1))).equation
    (t.shine_answer h (t.markS τ) N)
    (z.cut.plaque_edge W.valid_paper)

end Airwave

/-! ## The primary signal -/

namespace Transmitter

variable (t : W.Transmitter)

@[expose] public section

abbrev High := t.Tall t.tag
abbrev mid := plus t.Y t.s.hi

abbrev page (h : t.High) := t.leaf h
abbrev readOp (i : t.Y.obj.ι) := (W.barInk t.x t.Y t.q i).op t.sun

abbrev detect (i : t.Y.obj.ι) : t.cell t.tag ⟶ t.cell 1 :=
  W.station.eval0 t.ps (t.readOp i)

abbrev sense (i : t.Y.obj.ι) : t.band t.tag ⟶ t.pin :=
  (t.gauge t.tag).send (t.gauge 1) ((Γmap (t.detect i)).app t.pole)

/-- Deposit the Betti coordinate on the pin band. -/
abbrev emit (h : t.High) (i : t.Y.obj.ι) : t.page h ⟶ t.pin :=
  t.feed h ≫ t.sense i

abbrev stair : W.Stair :=
  ⟨t.x, _, _, t.light, .const .., t.lin, t.under⟩

variable (τ : ℕ)

abbrev hop : t.slot τ t.mid ⟶ W.slat (t.strip τ) (t.word t.tag) :=
  t.stair.beadRise t.s τ t.Y

lemma hop_iso : IsIso (t.hop τ) :=
  t.stair.iso_beadRise t.s τ (fun _ => le_rfl) t.Y

def mark : W.slat [] (t.word t.tag) ⟶ t.slot τ t.mid :=
  have := t.hop_iso τ
  W.propπ (t.strip τ) _ ≫ inv (t.hop τ)

lemma mark_hop :
    t.mark τ ≫ t.hop τ = W.propπ (t.strip τ) _ := by
  have := t.hop_iso τ
  simp [mark]

abbrev row (i : t.Y.obj.ι) : W.RayHom (t.input τ t.mid) (t.input τ 1) :=
  (W.beadStep t.light t.x).pullReal (sluice C t.s τ t.Y i).sound

abbrev peel (h : t.High) (τ : ℕ) : t.podium h ⟶ t.input τ t.mid :=
  t.answer h (t.mark τ)

end

/-! ## Hard reading -/

variable {τ : ℕ}

private abbrev top (N τ) (i : t.Y.obj.ι) := W.bar N (t.strip τ) t.x t.Y t.q i
private abbrev bottom (N τ) (i : t.Y.obj.ι) := W.bar N (t.strip τ) t.x t.Y (fun _ => t.s.hi) i

private lemma validTag : W.Valid (t.word t.tag) :=
  W.valid_postWord t.light t.x t.Y t.lin

private lemma edge_op {ps}
    (cut : W.Chisel N ps (t.strip τ)) (e : (Gate.arch t.x t.sun).cuts W.dial = ps) (i : t.Y.obj.ι) :
    (W.shPrec N).map (W.evalG0 Q ps (t.readOp i)) ≫ cut.edge W.valid_paper =
      cut.edge t.validTag ≫ t.top N τ i := by
  subst ps
  exact ((W.good_bar t.light t.x t.Y t.lin i).edge_from ⟨_,cut⟩).symm

private lemma edge_detect (cut : W.Chisel N t.ps (t.strip τ)) (i : t.Y.obj.ι) :
    tool N (t.detect i) ≫ cut.edge W.valid_paper =
      cut.edge t.validTag ≫ t.top N τ i := by
  rw [detect, tool0]
  exact t.edge_op cut t.cuts _

private lemma hard_hop (r : W.Radiant N) (τ) (i : t.Y.obj.ι) :
    (W.shPrec N).map (t.hop τ) ≫ t.top N τ i = t.bottom N τ i :=
  (r.mast t.x t.s τ).bar_inc t.light t.Y (.const ..) t.lin
    (t.stair.exchange t.Y).works (fun _ _ _ => WOp.mat_cutoff ..) i

private lemma hard_read (r : W.Radiant N) (cut : W.Chisel N t.ps (t.strip τ)) (i : t.Y.obj.ι) :
    (W.plaque N t.ps (t.word t.tag) ≫ tool N (t.detect i)) ≫ cut.edge W.valid_paper =
      (W.shPrec N).map (t.mark τ) ≫ t.bottom N τ i := by
  rw [Category.assoc, edge_detect, ← Category.assoc, cut.plaque_edge, ← t.hard_hop r,
    ← Category.assoc, ← Functor.map_comp, mark_hop]

private lemma shine_emit (N) (h : t.High) (i : t.Y.obj.ι) :
    Shine N (t.gem h) (t.tuneGem 1)
      (W.plaque N t.ps (t.word t.tag) ≫ tool N (t.detect i)) (mill (t.emit h i)) := by
  have d : Shine N (t.topGem t.tag) (t.topGem 1) (tool N (t.detect i)) (mill (t.sense i)) :=
    shine_mount N _ ((t.gauge t.tag).rel_send _ _)
  rw [mill, emit, Functor.map_comp, Functor.map_comp]
  exact (t.shine_feed h N).follows (d.rise (t.tune t.tag) (t.tune 1))

public lemma hear (h : t.High) (r : W.Radiant N) {v} (z : t.Voucher N τ v) (i : t.Y.obj.ι) :
    W.portray N (mill (t.emit h i) ≫ v) =
      W.portray N (W.toReal.map (t.peel h τ) ≫ t.row τ i) := by
  have k : Shine N (t.mic τ t.mid) (t.mic τ 1) (t.bottom N τ i) (t.row τ i) :=
    Shine.rise ((sluice C t.s τ t.Y i).shine r t.x) (t.holds τ t.mid) (t.holds τ 1)
  have g := (t.shine_emit N h i).follows (z.shine.rise (t.tune 1) (t.widen τ 1))
  exact g.equation ((t.shine_answer h (t.mark τ) N).follows k) (t.hard_read r z.cut i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Transmitter
