module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.UnaryWard
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol.Aria
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Sparks
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Acoustic bound (unary radius)

Apply the unary ward after the actor of the corrected solution cancels.
Power losses are absolute.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

def unaryCost : ℕ := 320

namespace Fare

private def debt (p : Fare) (a : ℝ) := 60*p.T*a*p.H^32

private theorem debt_sq (p : Fare) (a : ℝ) :
    3600*a^2*p.loss = (p.debt a / p.m)^2 := by unfold loss debt; ring

private theorem debt_pos (p : Fare) {a : ℝ} (ha : 0 < a) : 0 < p.debt a :=
  mul_pos (mul_pos (mul_pos (by norm_num) p.Tpos) ha) (pow_pos p.Hpos _)

private theorem total (p : Fare) {a : ℝ} (ha : 0 < a) :
    100*p.H*(100*p.H*p.debt a) ≤ p.T*a*p.H^unaryCost/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have p₁ : 1 ≤ p.H := by linarith [p.big]
  have h : 100*100*60*2 ≤ p.H^286 :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) p.big 21).trans
      (pow_le_pow_right₀ p₁ (by decide)))
  calc
    _ = p.T*a * ((100*100*60*2) * p.H^34) := by unfold debt; ring
    _ ≤ p.T*a * (p.H^286 * p.H^34) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (pow_pos p.Hpos _).le)
          (mul_nonneg p.Tpos.le ha.le)
    _ = _ := by rw [← pow_add]; rfl

private theorem total_price (p : Fare) (b : ℝ) :
    4*(b*p.price)+192*b/p.H = unaryCost*b/p.H := by
  norm_num [unaryCost,Fare.price]
  ring

end Fare

open Pad ED Slot Filter
open scoped NNReal
open Cap hiding Cost

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable [Module ℚ V] [Quartic] [Package] [ActorLaws]

variable {W} {M : ℕ}

omit [Code.Phases] [Module ℚ V] [Quartic] [Package] [ActorLaws] in
/-- Issue a request for given input. -/
theorem request_for (many : 2 ≤ M) {T H : ℝ} (hT : 1 ≤ T) (hH : 2 ≤ H)
    {l : dial W M} (hl : W.B.Bounded 0 T l.val) :
    ∃ r : Request W M, r.inputKey = l ∧ r.p.T = T ∧ r.p.H = H := by
  obtain ⟨t,ht,tiny,e⟩ := hl
  exact ⟨⟨⟨M,T,H,by exact_mod_cast many,hT,hH⟩,t,rfl,ht,tiny⟩,Subtype.ext e,rfl,rfl⟩

variable [W.B.Scalar] {z x : ℕ}

private theorem Carol.gauge_of_bid (car : Carol W M z)
    (ward : UnaryWard (Chart.little K) w W.B W.E M)
    (hx : Singing w z x) {a : ℕ} (ha : 0 < a) {v : Place ℚ} {b : ℝ} (hb : 1 ≤ b)
    (r : Request W M) {y : Pulse W.B (J M)} (hy : y ∈ W.B.slot W.E (J M) (perch K x v b))
    (by' : Bid W.E (horn W x v b) (wing K x v) (tack K z (dock false))
      r.t (4*(b*r.p.price)) (3600*(a:ℝ)^2*r.p.loss) y 0) :
    W.E.Force (unaryCost*b/r.p.H) fun g =>
      W.B.Gauge (perch K x v b) (r.p.T*a*r.p.H^unaryCost/2) (g • y) := by
  have a₀ : 0 < (a:ℝ) := by exact_mod_cast ha
  have b₀ := zero_le_one.trans hb
  have hL := tack_nonneg K z (dock false)
  have force := by'.collect (horn_regular W b₀) hL
    (perch_nonneg K x v hb)
  rw [Fare.debt_sq,r.mod] at force
  refine (force.bind ?_).mono (r.p.total_price b).le
  intro g disc
  rw [map_zero] at disc
  have spare := spare_badge w (perch K x v b) z
    ((perch_other K hx.1.symm v b).trans car.spare) (dock false)

  have hc := W.excellent.radial.closed
  have force₂ := ward x z hx.1 _ _ _ spare _ _
    (badge_nonneg K v b₀) (badge_nonneg K (berth v) zero_le_one)
    (badge_inf K (berth_ne v) b₀ zero_le_one)
    ((width_badge ..).trans (perch_wide K hx.2 v b).symm)
    r.p.H (r.p.debt a) (by linarith [r.p.big]) (r.p.debt_pos a₀)
    (g • y) ((Budget.mem_slot hc).mp (Submodule.smul_mem _ (Point.R.gen g) hy))
  simp only [poi_badge,one_smul,perch_vol K hx.2 v b₀] at force₂
  refine (force₂ disc).imp fun n gauge => ?_
  rw [mul_smul]
  exact gauge.mono hc (r.p.total a₀)

theorem Carol.acoustic_uniform (car : Carol W M z)
    (ward : UnaryWard (Chart.little K) w W.B W.E M)
    (hx : Singing w z x) {u} (hu : h u = 1) {a : ℕ} (ha : 0 < a) (v : Place ℚ)
    {b T H : ℝ} (hb : 1 ≤ b) (hT : 1 ≤ T) (hH : 2 ≤ H)
    {l : dial W M} (hl : W.B.Bounded 0 T l.val) :
    W.E.Force (unaryCost*b/H) fun g =>
      W.B.Gauge (perch K x v b) (T*a*H^unaryCost/2) (g • car.Z x u a v b l) := by
  obtain ⟨r,rfl,rfl,rfl⟩ := request_for car.paint.many hT hH hl
  exact car.gauge_of_bid ward hx ha hb r (car.Z_mem hx hu hb _ _ _) (car.Z_bid hx hu hb ha v r)

theorem Carol.acoustic_diff (car : Carol W M z)
    (ward : UnaryWard (Chart.little K) w W.B W.E M)
    (hx : Singing w z x) {u} (hu : h u = 1) (n : ℕ) {a : ℕ} (ha : 0 < a) (v : Place ℚ)
    {b T H : ℝ} (hb : 1 ≤ b) (hT : 1 ≤ T) (hH : 2 ≤ H)
    {l : dial W M} (hl : W.B.Bounded 0 T l.val) :
    W.E.Force (unaryCost*b/H) fun g =>
      W.B.Gauge (perch K x v b) (T*a*H^unaryCost/2)
        (g • (car.Z x u (a*n) v b l - a • car.Z x u n v b l)) := by
  obtain ⟨r,rfl,rfl,rfl⟩ := request_for car.paint.many hT hH hl
  exact car.gauge_of_bid ward hx ha hb r
    (sub_mem (car.Z_mem hx hu hb _ _ _) (nsmul_mem (car.Z_mem hx hu hb _ _ _) _))
    (car.diff_bid hx hb u n a ha v r)

theorem Carol.acoustic (car : Carol W M z)
    (ward : UnaryWard (Chart.little K) w W.B W.E M)
    (hx : Singing w z x) {u} (hu : h u = 1) {a : ℕ} (ha : 0 < a) (v : Place ℚ)
    {b T H : ℝ} (hb : 1 ≤ b) (hT : 1 ≤ T) (hH : 2 ≤ H)
    {l : dial W M} (hl : W.B.Bounded 0 T l.val) :
    W.E.Force (unaryCost*b*(1+Real.log M)/H) fun g =>
      W.B.Gauge (perch K x v b) (T*a*H^unaryCost) (g • car.Z x u a v b l) := by
  have b₀ := zero_le_one.trans hb
  have T₀ := zero_le_one.trans hT
  have H₀ : 0 ≤ H := by linarith
  have many : 1 ≤ (M:ℝ) := by exact_mod_cast one_le_two.trans car.paint.many
  exact ((car.acoustic_uniform ward hx hu ha v hb hT hH hl).mono
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Real.log_nonneg many))) H₀)).imp (fun _ gauge =>
        gauge.mono W.excellent.radial.closed (half_le_self (by positivity)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
