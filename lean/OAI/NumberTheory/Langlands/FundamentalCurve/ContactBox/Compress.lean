module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Plug
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Projector
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Plugs for tape wires
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L) (i : ℝ)

omit [Projector] [T.Valid] in
lemma _root_.OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Sector.width_mono {Ω : Type}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} (e : Sector μ) :
    Monotone e.width :=
  fun _ _ g => Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left g e.pos.le)

abbrev port (w u : ℝ≥0) := (m.hl i).rad (m.pin i false) w u

omit [Projector] [T.Valid] in
lemma port_seq {w u v} (h : w ≤ u) (k : u ≤ v) :
    m.port i w u ≫ₐ m.port i u v = m.port i w v :=
  (m.hl i).tape.radT_trans (m.uses i _) w.property h k

variable {s t : ℝ} {w u : ℝ≥0}

lemma port_transport {d} (hd : Arc.EndDate m.μ w d) (k : w ≤ u) :
    (m.arc i).Transport (m.port i w u) d :=
  ((m.hl i).arcLaws _).transport hd k (m.uses i _) (m.away i _)

abbrev portR (e : Sector m.μ) (s : ℝ) (w : ℝ≥0) (X) :
    Plug L.unary.toRankPP (X ⊗ₒ (m.hl e.tag).wire (e.width s)) (X ⊗ₒ (m.hl e.tag).wire w) :=
  ⟨X ◁ₐ m.port e.tag (e.width s) w, (m.arc e.tag).den w (e.span s) X⟩

abbrev portL (e : Sector m.μ) (s : ℝ) (w : ℝ≥0) (X) :
    Plug L.unary.toRankPP ((m.hl e.tag).wire (e.width s) ⊗ₒ X) ((m.hl e.tag).wire w ⊗ₒ X) :=
  ⟨m.port e.tag (e.width s) w ▷ₐ X, L.unary.ten.cyl X ((m.arc e.tag).kernel w (e.span s))⟩

variable {e : Sector m.μ} (hs : 0 ≤ s) (k : e.width s ≤ w)
include hs k

omit [Projector] [T.Valid] in
lemma portDate : Arc.EndDate m.μ w (e.span s) :=
  { e.date hs with fits := (e.date hs).fits.trans k }

lemma portFits (X) : (m.portR e s w X).Fits where
  fills := (m.port_transport e.tag (e.date hs) k).fills X
  ker := ((m.port_transport e.tag (e.date hs) k).den_pre
      (m.runs.shows e.tag (e.date hs)).toPacket
      (m.runs.shows e.tag (m.portDate hs k)).toPacket X).trans
    ((m.runs.shows e.tag (e.date hs)).den_bot (e.full hs) X)

lemma port_down {X} (x : L.unary.pred X) :
    (m.portR e s w X).down ((m.arc e.tag).wCut w (e.span s) x) = m.reel.wind e s x := by
  rw [Plug.down,sup_eq_left.mpr ((m.runs.shows e.tag (m.portDate hs k)).den_le_wCut x)]
  exact (m.port_transport e.tag (e.date hs) k).pre x

lemma port_up {a} (ha : Arc.Earlier a (e.span s)) {X} (x : L.unary.pred X) :
    (m.portR e s w X).up ((m.arc e.tag).wCut (e.width s) a x) = (m.arc e.tag).wCut w a x := by
  rw [← (m.port_transport e.tag ((e.date hs).earlier ha) k).pre]
  have p := m.runs.shows e.tag (m.portDate hs k)
  exact (m.portR e s w X).up_pre (m.portFits hs k _) ((p.den_le ha X).trans
    ((p.earlier ha).den_le_wCut x))

lemma port_up_den {a} (ha : Arc.Earlier a (e.span s)) (X) :
    (m.portR e s w X).up ((m.arc e.tag).den (e.width s) a X) = (m.arc e.tag).den w a X := by
  rw [← ((m.runs.shows e.tag (e.date hs)).earlier ha).wCut_bot,
    ← ((m.runs.shows e.tag (m.portDate hs k)).earlier ha).wCut_bot]
  exact m.port_up hs k ha ⊥

omit k

lemma twiceR (h : s ≤ t) (b : e.width t ≤ w) (X) (x) :
    (m.portR e s (e.width t) X).down ((m.portR e t w X).down x) =
      (m.portR e s w X).down x :=
  Plug.twice _ _ _ ((wl_seq ..).symm.trans
    (congrArg (X ◁ₐ ·) (m.port_seq e.tag (e.width_mono h) b)))
    (m.port_up_den (hs.trans h) b (Arc.spot_earlier e.meas hs h) X) _

omit hs [Projector] [T.Valid] in
lemma braid_down (X) (x) :
    L.unary.map (tBraid _ X).hom ((m.portL e s w X).down x) =
      (m.portR e s w X).down (L.unary.map (tBraid _ X).hom x) := by
  unfold Plug.down
  rw [L.unary.map_hom_pre _ _ (tBraid_nat ..), L.unary.map_sup]
  rfl

lemma twiceL (h : s ≤ t) (b : e.width t ≤ w) (X) (x) :
    (m.portL e s (e.width t) X).down ((m.portL e t w X).down x) =
      (m.portL e s w X).down x := by
  apply (L.unary.iso (tBraid _ X)).injective
  simp only [PP.iso_apply,braid_down]
  exact m.twiceR hs h b X _

include k

lemma carryR (d : w ≤ u) {X x y}
    (a : L.unary.map (X ◁ₐ m.port e.tag w u) x ≤ y) :
    (m.portR e s w X).down x ≤ (m.portR e s u X).down y := by
  refine Plug.down_le _ _ _ ((wl_seq ..).symm.trans
    (congrArg (X ◁ₐ ·) (m.port_seq e.tag k d))) (L.unary.map_le_iff.mpr ?_) a
  have sw := m.portDate hs k
  have su := m.portDate hs (k.trans d)
  exact ((m.port_transport e.tag sw d).den_pre (m.runs.shows e.tag sw).toPacket
    (m.runs.shows e.tag su).toPacket X).ge

lemma carryL (d : w ≤ u) {X x y}
    (a : L.unary.map (m.port e.tag w u ▷ₐ X) x ≤ y) :
    (m.portL e s w X).down x ≤ (m.portL e s u X).down y := by
  rw [← L.unary.map_hom_le_iff (tBraid _ X),braid_down,braid_down]
  apply m.carryR hs k d
  rw [← L.unary.map_hom_map _ _ (tBraid_nat ..)]
  exact L.unary.map_mono _ a

omit hs k [Projector] [T.Valid]

lemma portR_square {X Y} (f : Mor X Y) {x y}
    (a : L.unary.map (f ▷ₐ (m.hl e.tag).wire w) x ≤ y) :
    L.unary.map (f ▷ₐ _) ((m.portR e s w X).down x) ≤ (m.portR e s w Y).down y :=
  Plug.down_square _ _ _ _ (by simp [← tMap_seq]) ((m.arc e.tag).map_den ..) a

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
