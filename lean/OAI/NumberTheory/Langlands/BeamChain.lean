module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.SceneSlice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalReading
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Recombine two components of a jet after window erosion. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
open FundamentalCurve
open scoped Ac

variable {R : Arith} [SlopeKit R] [EvalPointKit R] {v : Place R} (e : v.Eval)

theorem point_gap_mul_le {X : R.C} (U V : Sb X) [IsBundle V.quot]
    {d : ℝ} (hd : 0 ≤ d) :
    readGap e.point U V * d ≤ readGap (fun Y => e.trace Y d) U V := by
  rw [e.point.read.gap_eq, (e.read_trace d).gap_eq, e.point.apply_bundle V.quot, e.point_apply,
    (e.probe_trace d).bundle V.quot, max_eq_left hd, sub_mul, mul_comm (R.rk _)]
  exact sub_le_sub_left (e.trace_bounds _ hd).2 _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {B : Base} [Ambient B.R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}

namespace BeamScene

variable (l : t.Label G) (m : PrimeMotion B.P G) (w : ℝ)
local notation "T" => t.T w
local notation "T₂" => Bundle.tensor (t.T w) (t.T w)

variable {l m w} (h : BeamScene l m) {A C X : Profile G}

local notation "ok" => Good l w
local notation "k" => K l w
local notation "j" => J l m w

include h


theorem record (ha : ok A) (hc : ok C) : l.Record w A C (k A ⊔ k C).quot :=
  ⟨h.rat ha, h.rat hc, ⟨IsoA.refl _⟩⟩

open Profile

variable [SlopeKit B.R] {v : B.R.Place} (e : v.Eval)

variable {d : ℝ}
local notation "r" => fun Y => e.trace Y d

theorem erosion {b : Profile G} (ha : ok A) (hc : ok C) (hx : ok X)
    (hb : b.ContactTest) (cov : C.Covers (grow A.shadow b.shadow))
    (hd : ENNReal.ofReal d ≤ m.contactDepth e b) :
    readGap r ((k C).wall (k X)) ((k A).wall (k X)) = 0 := by
  have ht := h.record_lower e ha.toRegularLsc hc.toRegularLsc ha.lt (h.record ha hc) hb cov hd
  have := h.kb ha
  have := h.kb hx
  rw [(e.read_trace d).gap_wall (e.spectator_trace d), (e.read_trace d).gap_eq,
    (e.probe_trace d).bundle (k A).quot, sup_comm (k C), ht, h.corank ha, mul_comm (max ..),
    sub_self, zero_mul]

variable [RectangleTheory]

theorem leg {Y P Q b : Profile G}
    (hc : ok C) (hx : ok X) (hp : ok P) (hy : ok Y) (hq : ok Q) (hle : Y ≤ X)
    (rect : FirstRect Y C Q)
    (hb : b.ContactTest) (cov : Q.Covers (grow P.shadow b.shadow))
    (hd : ENNReal.ofReal d ≤ m.contactDepth e b) :
    readGap r (j X C) ((k P).wall (k Y)) ≤ 0 := by
  refine ((e.read_trace d).gap_triangle _ ((k Q).wall (k Y)) _).trans_eq ?_
  rw [readGap_of_le _ (h.rect₁ hc hx hq hy hle rect), h.erosion e hp hq hy hb cov hd, add_zero]

variable [EvalPointKit B.R]

omit [RectangleTheory] in
theorem combine {P Y Z} (hd : 0 ≤ d) (hp : ok P) (hx : ok X)
    (hy : ok Y) (hz : ok Z) (he : X = Y + Z)
    (u : readGap r (j X C) ((k P).wall (k Y)) ≤ 0)
    (u' : readGap r (j X C) ((k P).wall (k Z)) ≤ 0) :
    readGap e.point (j X C) ((k P).wall (k X)) * d ≤
      (t.mult * P.mass) * e.trace (k Y ⊔ k Z).quot d := by
  subst X
  have := h.kb hx
  have := h.kb hy
  have := h.kb hz
  have := h.kb hp
  have := h.wall_bundle hp hx
  apply (e.point_gap_mul_le _ _ hd).trans
  refine ((e.probe_trace d).wall_split (e.spectator_trace d)
    (h.K_anti hy hx (fun x => le_add_of_nonneg_right (Z.nonneg x)))
    (h.K_anti hz hx (fun x => le_add_of_nonneg_left (Y.nonneg x)))
    (by rw [h.corank hx, h.corank hy, h.corank hz, mass_add, mul_add]) _ _).trans ?_
  rw [h.corank hp]
  exact add_le_of_nonpos_left (add_nonpos u u')

theorem tail {E P b : Profile G} (ha : ok A) (hx : ok X) (hp : ok P) (he : ok E)
    (rect : SecondRect X A E)
    (hb : b.ContactTest) (cov : P.Covers (grow E.shadow b.shadow))
    (hd : 0 < m.contactDepth e b) :
    readGap e.point (j X C) (j X A) ≤ readGap e.point (j X C) ((k P).wall (k X)) := by
  apply (e.point.read.gap_triangle _ _ _).trans
  refine add_le_of_nonpos_right ((e.point.read.gap_triangle _ ((k E).wall (k X)) _).trans ?_)
  rw [readGap_of_le _ (h.rect₂ ha hx he rect), add_zero]
  have := h.wall_bundle he hx
  obtain ⟨s, -, hs, hs'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  have hs0 := ENNReal.ofReal_pos.mp hs
  apply nonpos_of_mul_nonpos_left _ hs0
  exact (e.point_gap_mul_le _ _ hs0.le).trans_eq (h.erosion e he hp hx hb cov hs'.le)

end BeamScene
end OAI.NumberTheory.Langlands.FundamentalCurve
