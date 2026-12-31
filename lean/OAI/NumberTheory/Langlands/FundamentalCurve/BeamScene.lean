module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Beam
public import OAI.NumberTheory.Langlands.OrbitsScene
public import OAI.NumberTheory.Langlands.FundamentalCurve.ReadWall
public import OAI.NumberTheory.Langlands.FundamentalCurve.RectangleTheory.RectAPI
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.FundamentalCurve.Generic

/-! Tape realizations of the beams and rectangle moves. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {B : Base} [Ambient B.R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}

structure BeamScene (l : t.Label G) (m : PrimeMotion B.P G) : Prop extends OrbitScene l m where
  beam {w X} : l.SlotOK w X → Beam l m.sample w X
  core {w} {A : Profile G} : A.mass < w → m.sample.Core (t.T w) (l.kernel w A)


namespace BeamScene

variable (l : t.Label G) (m : PrimeMotion B.P G) (w : ℝ)
local notation "T" => t.T w
local notation "T₂" => Bundle.tensor (t.T w) (t.T w)

structure Good (A : Profile G) : Prop extends l.RegularLsc A where
  lt : A.mass < w

@[expose] def K (A : Profile G) := (T).sat (l.kernel w A)

@[expose] def kerJet (X A : Profile G) : (T₂).Cut :=
  jet l m.sample .tape w X T (l.kernel w A)

@[expose] def J (X A : Profile G) := (T₂).sat (kerJet l m w X A)

variable {l m w} (h : BeamScene l m) {A C X : Profile G}

local notation "ok" => Good l w
local notation "k" => K l w
local notation "j" => J l m w

include h

omit h [Ambient B.R] in
theorem Good.hw (ha : ok A) : 0 ≤ w := A.mass_nonneg.trans ha.lt.le

theorem good_ok (ha : ok A) : l.SlotOK w A := h.toOrbitScene.ok ha.toRegularLsc ha.lt
theorem rat (ha : ok A) : (T).Rational (l.kernel w A) :=
  h.toOrbitScene.rational ha.toRegularLsc ha.hw

theorem kb (ha : ok A) : IsBundle (k A).quot := (h.rat ha).isSat.2
omit h in
private theorem qr {R : Arith} {F : R.Bundle} {p} (hp : F.Rational p) :
    R.rk (F.sat p).quot = F.rank - rk p := by
  rw [F.rank_eq_rk, R.rk_exact (F.sat p).short, ← Bundle.rank_fiber, hp.fiber_sat]
  exact (add_sub_cancel_left ..).symm

theorem corank (ha : ok A) : B.R.rk (k A).quot = t.mult * A.mass := by
  rw [K, qr (h.rat ha), h.rank ha.lt.le, sub_sub_cancel]

open WireSys.SubRightAct

theorem spectral (ha : ok A) (hc : ok C) (hx : ok X) :
    (T₂).Rational (kerJet l m w X A) ∧ (T₂).Rational (kerJet l m w X C) ∧
    ∃ M : m.H.C, l.Record w A C ((m.horiz false).realize.c M) ∧
      ∀ y : Point B.R,
        t.mult * (X.mass * (t.mult * A.mass) -
          m.sample.band l (m.D.restrictSpec y) 0 X M) =
        readGap y (j X C) (j X A) := by
  have n := h.neutral hx.hw
  have ma := h.mem n ha.lt
  have mc := h.mem n hc.lt
  have ra := h.spec.descend_rat ma (h.rat ha)
  have rc := h.spec.descend_rat mc (h.rat hc)
  have z := (h.beam (h.good_ok hx)).gap (P₀ := .tape) hx.lt (h.rat hx)
    (X := n.inN) rc ra (h.spec.descend_spec mc) (h.spec.descend_spec ma)
    (h.core hc.lt) (h.core ha.lt)
  have qa := (z (Point.generic _)).2.1
  have qc := (z (Point.generic _)).1
  let f := (m.horiz false).bundle n.inN
  refine ⟨qa, qc, (f.sat (m.D.descend _) ⊔ f.sat (m.D.descend _)).quot,
    ((show m.D.DRecord _ _ _ from ⟨mc, ma, rc, ra, ⟨IsoA.refl _⟩⟩).realize h.spec.toWspLaws).symm,
    fun y => ?_⟩
  have r : m.H.rk (f.sat (m.D.descend (l.kernel w A))).quot = t.mult * A.mass := by
    calc
      _ = _ := qr ra
      _ = _ := by rw [h.spec.rk_descend ma, rank_horiz_bundle]; exact
        (qr (h.rat ha)).symm.trans (h.corank ha)
  rw [← r]
  exact (z y).2.2.trans (y.spGap_eq qc qa)


theorem K_anti (ha : ok A) (hc : ok C) (hle : A ≤ C) : k C ≤ k A :=
  ((h.rat hc).sat_le_sat (h.rat ha)).mpr (h.packet.anti (P₀ := .tape) ha.hw hle)

private theorem jet_sat (ha : ok A) (hx : ok X) :
    (T₂).IsSat (kerJet l m w X A) (j X A) := (h.spectral ha ha hx).1.isSat

private theorem wall_sat (ha : ok A) (hx : ok X) :
    (T₂).IsSat (Sb.wall (l.kernel w A) (l.kernel w X)) ((k A).wall (k X)) :=
  isSat_wall (h.rat ha) (h.rat hx)

theorem wall_bundle (ha : ok A) (hx : ok X) : IsBundle ((k A).wall (k X)).quot :=
  (h.wall_sat ha hx).2

variable [RectangleTheory]

theorem rect₁ {Y} (ha : ok A) (hx : ok X) (hc : ok C) (hy : ok Y)
    (hle : Y ≤ X) (rect : FirstRect Y A C) :
    j X A ≤ (k C).wall (k Y) := by
  have g := (h.beam (h.good_ok hx)).gen
  rw [(h.wall_sat hc hy).le_iff, (h.jet_sat ha hx).1]
  calc
    _ ≤ jet l m.sample .tape w Y T (l.kernel w A) :=
      le_sup_left.trans_eq ((g.lift (P₀ := .tape) hx.lt.le).restrict (h.core ha.lt) hle)
    _ ≤ _ := by
      have z := RectangleTheory.first h.setup.toSetup h.setup.toSetup
        (p := .tape) (w := w) (H := 0) (by rw [zero_add]; exact hy.lt.le) hx.hw rect
      rw [zero_add, g.D_zero (port := .tape) hx.hw, inf_top_eq] at z
      exact z

theorem rect₂ (ha : ok A) (hx : ok X) (hc : ok C)
    (rect : SecondRect X A C) :
    (k C).wall (k X) ≤ j X A := by
  have g := (h.beam (h.good_ok hx)).gen
  rw [(h.jet_sat ha hx).le_iff, (h.wall_sat hc hx).1]
  have z := RectangleTheory.second h.setup.toSetup h.setup.toSetup
    (p := .tape) (w := w) (H := 0) (by rw [zero_add]; exact hx.lt.le) hx.hw rect
  rw [zero_add, g.D_zero (port := .tape) hx.hw, inf_top_eq] at z
  exact sup_le z ((g.lift (P₀ := .tape) hx.lt.le).den_le (h.core ha.lt))

end BeamScene
end OAI.NumberTheory.Langlands.FundamentalCurve
