module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeColumns
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBoard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Closing station solutions

Reflecting proof; cf. ADS, station synthesis.
After solving the equations with multipliers, the actual packet
gradient vanishes:

* By moment matching, the compensation fields in the equations are zero.
* The time equation imposes the time test at every ordinary site;
  the stress equation gives the axial rotation test cumulatively,
  hence separately too. The Ward identities take care of both
  tests at the primary, and of all phase tests.
* These are tests for the true packet gradient, hence also for
  the extra columns. Conclude by column rigidity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc

open Screen
variable [Request] [Design] [Block] [Loom] [SiteTheory]

theorem vanish_all {f : Site → K} (h : integralZ siteZ f = 0)
    (g : ∀ i, i ≠ 0 → f i = 0) (i : Site) : f i = 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · rwa [siteZ_single 0 g] at h
  · exact g i hi

theorem vanish_prefix {f : Site → K} (h : integralZ siteZ f = 0)
    (h' : ∀ i : Site, i ≠ 0 → (∫ᶻ j, (if j ≠ 0 ∧ j ≤ i then f j else 0) ∂siteZ) = 0)
    (k : Site) : f k = 0 := by
  let g (j) := if j = 0 then 0 else f j
  have s (i) : (∫ᶻ j, (if j ≤ i then g j else 0) ∂siteZ) = 0 := by
    rcases eq_or_ne i 0 with rfl | hi
    · refine (integralZ_congr (fun j _ => ?_)).trans (integralZ_zero _)
      split
      · rename_i hj; exact ite_eq_left (le_antisymm hj j.nonneg)
      · rfl
    refine Eq.trans ?_ (h' i hi)
    exact integralZ_congr fun j _ => by by_cases hj : j = 0 <;> simp [g, hj]
  refine vanish_all h (fun i hi => ?_) k
  have step (j : Site) (hj : j < i) : (j : K) ≤ i-1 :=
    le_sub_iff_add_le.mpr (j.int.add_one_le i.int hj)
  let m : Site :=
    ⟨i-1, i.int.sub .one, step 0 (lt_of_le_of_ne i.nonneg (Ne.symm hi)),
      (sub_one_lt _).le.trans i.le_N⟩
  have test (j) : j < i ↔ j ≤ m :=
    ⟨step j, fun h => lt_of_le_of_lt h (show (m : K) < (i : K) from sub_one_lt _)⟩
  have e := siteZ_past_add g i
  simp only [test, s, zero_add] at e
  exact (show g i = f i from ite_eq_right hi) ▸ e

variable [Loft] [Vapor] [Through] [HullLaw] [LoftLaws] [RawAD]

namespace Sh.Coast
variable {r : ℝ} {x : Sh} (h : Coast r x)
    {y : Bank} (c : Bank.Covers x.grid x.speed.Ω x.lam y x.X)
include h c

theorem time_all (hy : x.timeMap y = 0) (i) : x.clockPair y i = 0 := by
  have eq (j) : budPair (x.lam j) (y j) (Bank.rTime x.grid x.X j) =
      (x.u j)⁻¹ * x.clockPair y j := budPair_bilinear.smul_right ..
  have d := h.near.ledger
  have t j (hj : j ≠ 0) : x.clockPair y j = 0 := by
    have e := congrFun hy j
    rw [timeMap, ite_eq_right hj] at e
    exact (mul_eq_zero.mp e).resolve_left (div_ne_zero (neg_ne_zero.mpr d.Δ_pos.ne')
      (mul_ne_zero (mul_ne_zero (d.mass _).1.ne' (d.u_pos _).ne') (mon_pos _).ne'))
  have e := vanish_all c.time (fun j hj => by rw [eq, t j hj, mul_zero]) i
  rw [eq] at e
  exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero (d.u_pos i).ne')

theorem torque_all (hy : x.loadMap y = 0) (i) : x.torquePair y i = 0 := by
  have same : cross3 axisZ x.speed.Ω = 0 := by
    simp only [speed, kcross3_smul, kcross3_self, smul_zero]
  have d := h.near.ledger
  refine vanish_prefix (f := x.torquePair y) (c.turn axisZ same) (fun j hj => ?_) i
  have e := congrFun hy j
  rw [loadMap, ite_eq_right hj] at e
  exact (mul_eq_zero.mp e).resolve_left (div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr d.Δ_pos.ne') (d.gap _).ne_zero)
    (mul_ne_zero two_ne_zero (d.u_pos _).ne'))

variable [ColumnLaw]

theorem strip (row : y + x.cols = 0) (t : x.timeMap y = 0) (s : x.loadMap y = 0) :
    x.t = 0 ∧ x.k = 0 ∧ x.ph = 0 := by
  have col : x.cols = -y := eq_neg_of_add_eq_zero_left (by rw [add_comm, row])
  refine ColumnLaw.rigid h (h.near.ledger.scales.mono (by price [])) ?_ ?_ ?_
  · intro i j
    rw [col, Pi.neg_apply, phaseTap_bilinear.neg_left, c.phaseTap, neg_zero]
  · intro i
    rw [col, Pi.neg_apply, budPair_bilinear.neg_left, neg_eq_zero]
    exact h.time_all c t i
  · intro i
    rw [col, Pi.neg_apply, budPair_bilinear.neg_left, neg_eq_zero]
    exact h.torque_all c s i

end Sh.Coast

variable [OptNorm] [SecNorm] [Tidy] [Portal] [Turn] [Wish]

public theorem close_station [TurnLaw] [MomentLaw] [ColumnLaw] [HullBridge]
    [Degree.DivisionTheory] : CloseLaw where
  success {p x} hp hx hlam hs he := by
    have r := Room.second.hi_mem
    have h := Sh.Coast.wallet r (hx.mono (by price []))
    obtain ⟨a,b⟩ := (Sh.wallet_iff r).mp hx
    have m : x.moment = Wish.target x.W x.g x.h :=
      sub_eq_zero.mp (congrArg RResid.moment he)
    obtain ⟨u,v⟩ := h.near.vanish h.near (congrArg MomentVec.trig m)
    have e : x.split p = x.G p := by rw [Sh.split, HullBridge.addCol_zero u v, add_zero]
    have row : x.G p + x.cols = 0 := by rw [← e]; exact congrArg RResid.pack he
    have t : x.timeMap (x.G p) = 0 := by rw [← e]; exact congrArg RResid.time he
    have ridge : x.day.Ridge := by rw [← Sh.sloop_one]; exact h.safe.ridge .one
    have c := (HullBridge.divide h.near.day_deck ridge hp).covers h.near.occ
    obtain ⟨d,j,f⟩ := h.strip c row t (congrArg RResid.stress he)
    refine ⟨⟨a,b,hlam,hs,d,j,f,m,u,v,h.near.impact m⟩, ?_, ?_⟩
    · rwa [x.cols_zero_of d j f, add_zero] at row
    · have w : x.sensor + x.U x.g 0 = 0 := congrArg RResid.sensor he
      rwa [u, Pi.zero_apply, add_zero] at w

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.close_station

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
