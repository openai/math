module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricRule
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricWard
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricBid
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Acoustic

/-!
# Solve a row of cancelling joint replies, locally at one comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

namespace Fare
variable (p : Fare)

private def purse (n : ℕ) (u : ℝ) :=
  p.T*u*p.H^32 * (10*10^n)

private theorem purse_pos (n) {u : ℝ} (hu : 0 < u) : 0 < p.purse n u := by
  have := p.Tpos
  have := p.Hpos
  unfold purse
  positivity

private theorem purse_sq (n u) :
    10^n * ((3*u^2)*(30*p.loss)) ≤ (p.purse n u / p.m)^2 := by
  calc
    _ = (90*10^n) * (u^2*p.loss) := by ring
    _ ≤ (100*(10^n)^2) * (u^2*p.loss) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) (by
          have : (1:ℝ) ≤ 10^n := one_le_pow₀ (by norm_num)
          nlinarith) (by positivity) (by norm_num)) (by unfold loss; positivity)
    _ = _ := by unfold purse loss; ring

private theorem purse_total (n) {u : ℝ} (hu : 0 < u) :
    400*p.H*(100*p.H*p.purse n u) ≤ p.T*u*p.H^lyricCost n/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have t := p.Tpos
  have h := p.Hpos
  have one : 1 ≤ p.H := by linarith [p.big]
  have big : 800000 ≤ p.H^20 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p.big 20)
  have small : 10 ≤ p.H^4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) p.big 4)
  calc
    _ = p.T*u * (p.H^34*(800000*10^n)) := by unfold purse; ring
    _ ≤ p.T*u * (p.H^34*(p.H^20*(p.H^4)^n)) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ one (by unfold lyricCost; omega)) (by positivity)

private theorem purse_price (n : ℕ) (h m : ℝ) :
    let V := (4*h)*(4*m)
    n * (2*(V*p.price)) + 192*V/p.H =
      lyricCost n * m * (h/p.H) := by
  intro V
  unfold lyricCost price V
  push_cast
  ring

end Fare

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]
variable {W : World (Chart.little K) w χ.weight}
variable [RadAPI] [NeZero M] [W.B.Scalar] [SMulCommClass K0 W.E.R W.R]

theorem Scene.lyric_solve (h : Scene R W) (s : Seat R w z) (car : Carol W M z)
    {T H : ℝ} (hT : 1 ≤ T) (hH : 2 ≤ H)
    {l : dial W M} (hl : W.B.Bounded 0 T l.val)
    {ι : Type} [Fintype ι]
    {p : ι → (d → GaussRat) × (d → GaussRat)}
    {a : ι → Pulse W.B (J M)}
    (reply : ∀ i : ι, s.Reply car (p i) l (a i))
    {m : ι → ℤ} {u : ℝ} (hu : 1 ≤ u) (bd : ∀ i, |(m i : ℝ)| ≤ u)
    (cancel : ∑ i, m i • p i = 0) :
    let C := lyricCost (Fintype.card ι)
    ∀ A : ℝ, T*u*H^C/2 ≤ A →
    W.E.Force (C * s.e.moment * (s.h/H)) fun g =>
      s.Solved W A (g • ∑ i, m i • (a i - car.base l)) := by
  obtain ⟨r,rfl,rfl,rfl⟩ := request_for car.paint.many hT hH hl
  obtain ⟨b,pr,bid⟩ := h.lyric_row s car r reply hu bd cancel
  let n := Fintype.card ι
  have fee := r.p.purse_sq n u
  rw [r.mod] at fee

  have fly : 0 ≤ s.crit + (1:ℝ) • s.air := by rw [one_smul]; exact s.crit_fly
  have pay := Bid.zero_actor (h.lyric_sound s).toRegular (tack_nonneg ..) s.air_nn bid
    1 zero_le_one fly fee
  intro C A high
  refine (pay.bind ?_).mono (r.p.purse_price n s.h s.e.moment).le
  have pos := zero_lt_one.trans_le hu
  intro g disc
  have next := h.lyric_ward s car.spare (r.p.purse_pos n pos) (by linarith)
    ((r.p.purse_total n pos).trans high) (pr.act (Point.R.gen g)) disc
  apply next.imp
  intro g' ok
  rw [mul_smul]
  exact ok

theorem Scene.rule (h : Scene R W) (car : Carol W M z) :
    LyricRule R (natTint W M) car := by
  intro s T H hT hH l hl ι _ p a reply m u hu bd cancel C
  have T₀ := zero_le_one.trans hT
  have H₀ : 0 ≤ H := by linarith
  have u₀ := zero_le_one.trans hu
  refine (h.lyric_solve s car hT hH hl reply hu bd cancel _
    (half_le_self (by positivity))).imp ?_
  rintro g ⟨c,hc,low,ok⟩ base
  refine ⟨c,hc,?_,ok⟩
  change W.B.Gauge (bench s.box.1) _ c
  rwa [base.eq]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
