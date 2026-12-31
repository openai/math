module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Slit
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Projection of whole slits to sector-age slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


open _root_.MeasureTheory

abbrev _root_.OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Sector.retag {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (d : Sector μ) (k : ℝ) : Sector μ := { d with tag := k }


variable {e d : Sector m.μ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {w u : ℝ≥0} (k : e.width s ≤ w)
include hs k

lemma up_cyl {X} {x : L.unary.pred X} (hx : L.constants.mem x) :
    (m.portR e s w X).up (L.unary.ten.cyl _ x) =
      L.unary.ten.cyl _ x ⊔ (m.portR e s w X).den := by
  have h := m.runs.cylinder e.tag (e.date hs.le) hx
  rw [(m.runs.shows e.tag (e.date hs.le)).den_bot (e.full hs.le),sup_bot_eq] at h
  rw [← h, m.port_up hs.le k (e.date hs.le).self]
  exact m.runs.cylinder e.tag (m.portDate hs.le k) hx

lemma up_lcyl {X} {x : L.unary.pred X} (hx : L.constants.mem x) :
    (m.portL e s w X).up (L.unary.ten.lcyl _ x) =
      L.unary.ten.lcyl _ x ⊔ (m.portL e s w X).den := by
  apply (L.unary.iso (tBraid _ X)).injective
  simp only [PP.iso_apply,Plug.up,L.unary.map_sup]
  rw [L.unary.map_hom_map _ _ (tBraid_nat ..),
    TensorPP.braid_lcyl,TensorPP.braid_lcyl]
  exact m.up_cyl hs k hx

include ht in
lemma down_swap (l : d.width t ≤ u) (x) :
    (m.portL e s w _).down ((m.portR d t u _).down x) =
      (m.portR d t u _).down ((m.portL e s w _).down x) := by
  let r : Plug L.unary.toRankPP
      (m.wire e.tag (e.width s) ⊗ₒ m.wire d.tag (d.width t))
      (m.wire e.tag w ⊗ₒ m.wire d.tag u) :=
    ⟨m.port e.tag (e.width s) w ⊗ₐ m.port d.tag (d.width t) u,
      (m.portL e s w _).den ⊔ (m.portR d t u _).den⟩
  refine (Plug.twice _ _ r ?_ ?_ x).trans (Plug.twice _ _ r ?_ ?_ x).symm
  · simp [r,← tMap_seq]
  · exact m.up_cyl ht l (m.runs.kernel e.tag (m.portDate hs.le k))
  · simp [r,← tMap_seq]
  · exact (m.up_lcyl hs k (m.runs.kernel d.tag (m.portDate ht.le l))).trans (sup_comm ..)

omit k

variable {a b : ℝ} (earlier : Arc.Earlier (e.span s) (d.span a))
    (ha : 0 < a)
include earlier ha

omit [Projector] [T.Valid] in
lemma width_earlier : e.width s ≤ d.width a :=
  NNReal.coe_le_coe.mp ((e.full hs.le).ge.trans (((d.date ha.le).earlier earlier).fits))

lemma down_twice (k : (d.retag e.tag).width a ≤ w) (X) (x) :
    (m.portL e s ((d.retag e.tag).width a) X).down ((m.portL (d.retag e.tag) a w X).down x) =
      (m.portL e s w X).down x := by
  apply (L.unary.iso (tBraid _ X)).injective
  simp only [PP.iso_apply,braid_down]
  exact Plug.twice (m.portR e s ((d.retag e.tag).width a) X) (m.portR (d.retag e.tag) a w X) (m.portR e s w X)
    ((wl_seq ..).symm.trans (congrArg (X ◁ₐ ·)
    (m.port_seq e.tag (m.width_earlier hs earlier ha) k))) (m.port_up_den (e := d.retag e.tag) ha.le k earlier X) _

lemma earlier_wCut {X} (x : L.unary.pred X) :
    (m.portR e s (d.width a) X).down ((m.arc e.tag).wCut (d.width a) (d.span a) x) =
      (m.arc e.tag).wCut (e.width s) (e.span s) x := by
  have g := m.runs.shows e.tag (d.date ha.le)
  rw [Plug.down, g.restrict earlier g.self]
  exact (m.port_transport e.tag (e.date hs.le) (m.width_earlier hs earlier ha)).pre x

include ht

lemma restrict_slit {v c : Sector m.μ} (hb : 0 < b) (r : Arc.Earlier (v.span t) (c.span b))
    (he : OnReel e) (hd : OnReel d) (hv : OnReel v) (hc : OnReel c)
    (F : Light L.K) :
    (m.portL e s ((d.retag e.tag).width a) _).down
        ((m.portR v t ((c.retag v.tag).width b) _).down (m.slit (d.retag e.tag) (c.retag v.tag) a b F)) =
      m.slit e v s t F := by
  obtain ⟨w,p,q,k⟩ := ((m.wide_slit hs ht he hv (F := F)).and ((m.wide_slit ha hb
    (e := d.retag e.tag) (d := c.retag v.tag) hd hc
    (F := F)).and (Filter.eventually_ge_atTop ((d.retag e.tag).width a)))).exists
  rw [← p,← q,wide,wide,← m.down_swap (e := d.retag e.tag) ha ht k (m.width_earlier (d := c.retag v.tag) ht r hb),
    m.down_twice hs earlier ha k,m.earlier_wCut (d := c.retag v.tag) ht r hb]

omit hs ht earlier ha

open Set

lemma area_all : m.μ.real (MulAction.orbit L.Z m.χ) = 1 := by
  have b : MulAction.orbit L.Z m.χ =ᵐ[m.μ] univ :=
    m.χ.ae_compactLaw_orbit.mono fun x hx => propext ⟨fun _ => trivial,fun _ => hx⟩
  rw [Measure.real,measure_congr b,measure_univ,ENNReal.toReal_one]

variable (j : ℝ)
def whole : Sector m.μ :=
  ⟨j, _, m.χ.isOpen_orbit.measurableSet,m.area_all.symm ▸ zero_lt_one⟩

lemma whole_on : OnReel (m.whole j) := m.onReel_iff.mpr (Subset.refl _)

lemma whole_width (h : 0 ≤ s) : ((m.whole j).width s : ℝ) = s := by
  rw [(m.whole j).width_eq h,show (m.whole j).σ = 1 from m.area_all,one_mul]

lemma earlier_whole (h : 0 ≤ s) (he : OnReel e) :
    Arc.Earlier (e.span s) ((m.whole j).span s) :=
  let b := e.date h
  ⟨b.nonneg,b.measurable,indicator_le_indicator_of_subset (m.onReel_iff.mp he)
    (fun _ => h)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
