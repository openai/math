module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

variable [Shifts A] [H.Good A] {X : A.C} [Neutral X]

namespace Magnet

variable (z : TimeAxis) (t : Cut X) (b : ℝ≥0)

abbrev g := offer z [(t,2*b)]

/-- Distance-penalized maximum. -/
def M := (g z t b).value ⊤ b - b * size t

def point := (g z t b).great ⊤ b

lemma rat : Rational (point z t b) := ((g z t b).wins_great ⊤ b).rat

omit [Shifts A] [H.Good A] [Neutral X] in
private lemma score (x : Cut X) :
    (g z t b).score b x - b * size t = cutDeg x / z.R - b * dist x t := by
  simp only [g,offer_score,toll_cons,toll_nil,NNReal.coe_mul,NNReal.coe_ofNat,
    dist_eq_dirDist_add,dirDist,inf_comm t x]
  ring

lemma competitor {x : Cut X} (hx : Rational x) :
    cutDeg x / z.R - b * dist x t ≤ M z t b := by
  rw [← score]
  exact sub_le_sub ((g z t b).score_le (Arena.allows_top hx) b) le_rfl

lemma deg : M z t b ≤ cutDeg (point z t b) / z.R := by
  rw [M, ← ((g z t b).wins_great ⊤ b).eq,score]
  exact sub_le_self _ (by positivity)

lemma distance : b * dist (point z t b) t ≤ -M z t b := by
  rw [M, ← ((g z t b).wins_great ⊤ b).eq,score,neg_sub]
  rw [le_sub_iff_add_le]
  exact add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (cutDeg_nonpos _) z.R_pos.le)

lemma nonpos : M z t b ≤ 0 :=
  (deg ..).trans (div_nonpos_of_nonpos_of_nonneg (cutDeg_nonpos _) z.R_pos.le)

lemma top_iff (s : ℝ) : (∀ b, s ≤ M z t b) ↔ Rational t ∧ s ≤ cutDeg t / z.R := by
  constructor
  · intro h
    have lim : Tendsto (point z t) atTop (𝓝 t) := by
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
        (eventually_gt_atTop (-s / ε))] with b (lt : _ < (b : ℝ))
      by_contra! fail
      linarith only [distance z t b,h b,(div_lt_iff₀ he).mp lt,
        mul_le_mul_of_nonneg_left fail b.coe_nonneg]
    rw [le_div_iff₀ z.R_pos]
    exact le_cutDeg_of_tendsto_of_frequently lim tendsto_const_nhds
      (.of_forall fun b => ⟨rat z t b, (le_div_iff₀ z.R_pos).mp ((h b).trans (deg ..))⟩)
  · rintro ⟨r,h⟩ b
    exact h.trans (by simpa using competitor z t b r)

lemma test_point (h : ∀ ε > (0:ℝ), ∀ᶠ b : ℝ≥0 in atTop, -M z t b < b * ε) :
    Tendsto (point z t) atTop (𝓝 t) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h ε he] with b lt
  exact lt_of_mul_lt_mul_left ((distance ..).trans_lt lt) b.2

lemma test : Visible t ↔
    ∀ ε > (0:ℝ), ∀ᶠ b : ℝ≥0 in atTop, -M z t b < b * ε := by
  constructor
  · intro v ε he
    obtain ⟨x,hx,lt⟩ := Metric.mem_closure_iff.mp v ε he
    filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
      (eventually_gt_atTop (-(cutDeg x / z.R) / (ε - dist x t)))] with b (hb : _ < (b : ℝ))
    rw [dist_comm] at lt
    linarith only [competitor z t b hx,(div_lt_iff₀ (sub_pos.mpr lt)).mp hb]
  · exact fun h => isClosed_visible.mem_of_tendsto (test_point z t h)
      (.of_forall fun b => (rat z t b).visible)

variable (T : Tape A) [T.Good]
include T

lemma transport (f : Target X) :
    Act (fun z => point z (f.f z) b) ∧ ∀ z, M z (f.f z) b = M 1 (f.f 1) b := by
  have u := Transport.unconstrained T (Demand.empty.add f (2*b))
  refine ⟨u.great b, fun z => ?_⟩
  rw [M,M,f.act.rank z]
  exact congrArg (· - _) (congrFun (u.eq z) b)

omit T

lemma spectator (Y : A.C) [Neutral Y] :
    M z (cylR Y t) b = mass Y * M z t b := by
  rw [M,M,mul_sub, g, g, ← value_cyl]
  rw [cylR, size_tensorCut, size_cut_top,mul_left_comm (mass Y)]
  rfl

lemma cheap_iff {f : ℝ → Cut X} :
    Cheap f ↔ (∀ n, Visible (f n)) ∧ Tendsto (fun n => M 1 (f n) 1) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨u,free,d⟩ := h.approx
    refine ⟨h.visible, tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => competitor 1 (f n) 1 (free.rat n)) (fun n => nonpos ..)⟩
    simpa [TimeType.R,dist_comm] using free.cheap.sub d
  · rintro ⟨v,h⟩
    refine ⟨v,_, Free.of_lb (fun n => rat 1 (f n) 1) h
      (fun n => by simpa [TimeType.R] using deg 1 (f n) 1), ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto _ _ _ from neg_zero (G := ℝ) ▸ h.neg)
      (fun _ => dist_nonneg) (fun n => ?_)
    simpa [dist_comm] using distance 1 (f n) 1

end Magnet

open Magnet

lemma Cheap.uncyl {Y : A.C} [Neutral Y] {f : ℝ → Cut X}
    (h : Cheap (fun n => cylR Y (f n))) (pos : 0 < mass Y) : Cheap f := by
  rw [cheap_iff] at *
  constructor
  · intro n
    refine (test 1 _).mpr fun ε he => ?_
    filter_upwards [(test 1 _).mp (h.1 n) _ (mul_pos pos he)] with b lt
    rw [spectator,← mul_neg,mul_left_comm (b:ℝ)] at lt
    exact (mul_lt_mul_iff_right₀ pos).mp lt
  · simpa [spectator,← mul_assoc,pos.ne'] using h.2.const_mul (mass Y)⁻¹

namespace Act

variable {f : TimeAxis → Cut X}

lemma uncyl {Y : A.C} [Neutral Y]
    (h : Act (fun z => cylR Y (f z))) (pos : 0 < mass Y) : Act f := by
  refine unwrap (fun y => Cheap.uncyl (Y := Y) (h.cheap y) pos)
    (fun ε he => ⟨Y,inferInstance,_,_,_,bot,pos,by simp,h,fun z => ?_⟩)
  rw [bot_box,cylR,dist_self]
  positivity

variable (T : Tape A) [T.Good]
include T

lemma density (hf : Act f) :
    f ∈ closure {x | Act x ∧ Rational (x 1)} :=
  mem_closure_of_tendsto
    (tendsto_pi_nhds.mpr fun z => test_point z _ ((test z _).mp (hf.visible z)))
    (.of_forall fun b => ⟨(transport b T ⟨f,hf⟩).1,rat ..⟩)

lemma exact_degree (hf : Act f)
    (rat : Rational (f 1)) (z : TimeAxis) :
    Rational (f z) ∧ cutDeg (f z) = z.R * cutDeg (f 1) := by
  have eq b : M z (f z) b = M 1 (f 1) b := (transport b T ⟨f,hf⟩).2 z
  have e s : (Rational (f z) ∧ s ≤ cutDeg (f z) / z.R) ↔ s ≤ cutDeg (f 1) := by
    rw [← top_iff]
    simp_rw [eq,top_iff]
    simp [TimeType.R,rat]
  obtain ⟨r,lo⟩ := (e _).mpr le_rfl
  exact ⟨r,((div_eq_iff z.R_pos.ne').mp (((e _).mp ⟨r,le_rfl⟩).antisymm lo)).trans
    (mul_comm ..)⟩

end Act

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
