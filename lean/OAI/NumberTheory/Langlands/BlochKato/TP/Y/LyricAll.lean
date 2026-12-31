module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricSeat
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine.ShineVertical
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeAct

/-!
# Single global payment, then simultaneous local bridges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

private theorem rail_price {σ : Type} [Fintype σ] {C P m n u H : ℝ} {f : σ → ℝ}
    (hc : 8 ≤ C) (hp : 0 ≤ P) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hu : 0 ≤ u) (hh : 0 ≤ H) (hf : ∀ i, 0 ≤ f i) :
    8 * P * m * u + (∑ i, C * P * n * (f i/H)) ≤
      C * P * (m+n) * (u + (∑ i, f i)/H) := by
  rw [← Finset.mul_sum,← Finset.sum_div,mul_add (C*P*(m+n))]
  have c : 0 ≤ C := by linarith
  have fs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hf i)
  have m_le := le_add_of_nonneg_right (a := m) hn
  have n_le := le_add_of_nonneg_left (a := n) hm
  gcongr

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]
variable {W : World (Chart.little K) w χ.weight}
variable {ι : Type} [Fintype ι] (r : Roster ι χ.weight)
variable [RadAPI] [NeZero M]

theorem Scene.lyric_all (h : Scene R W) (L : Rail R w z) (car : Carol W M z)
    {low : Tint W M} (rule : LyricRule R low car)
    {u : ℝ} (hu : 0 ≤ u) (fit : Pitched r L.e u)
    {T H : ℝ} (hT : 1 ≤ T) (hH : 2 ≤ H)
    {l : dial W M} (hl : W.B.Bounded 0 T l.val)
    {σ : Type} [Fintype σ] (s : σ → Seat R w z) (rail : ∀ i, (s i).toRail = L) :
    let C := bridgeCost (Fintype.card ι)
    let A := T*r.r*H^C
    W.E.Force (C * (1+Real.log M) * (L.e.mass + L.e.moment) * (u + (∑ i, (s i).h)/H)) fun m =>
      ∃ g ∈ queue W M L.D, ∀ i, (s i).Remit low A (delta r (s i) car (m • l) - g) := by
  intro C A
  have hc : 8 ≤ C := lyricCost_large _
  have lg : 0 ≤ Real.log M :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ M from NeZero.pos M))
  refine ((h.lyric_global r L car hu fit l).bind ?_).mono (rail_price (by exact_mod_cast hc)
    (by positivity) (MeasureTheory.integral_nonneg L.e.nonneg)
    (Shine.moment_nn _) hu (by linarith) (fun i => (s i).h₀))
  rintro m ⟨G,solo⟩
  let g := railOffset r L car (m • l) G
  have mem : g ∈ queue W M L.D := railOffset_mem r L car _ solo.1
  have small : W.B.Bounded 0 T (m • l).val := hl.act W.E W.excellent.radial.closed m

  have one (i) : W.E.Force (C * (1+Real.log M) * L.e.moment * ((s i).h/H)) fun n =>
      (s i).Remit low A (delta r (s i) car (n • m • l) - n • g) := by
    unfold g
    rw [← rail i]
    rw [← rail i] at solo
    exact h.lyric_seat r (s i) car rule hT hH small solo
  apply (Point.Force.pi one).imp
  intro n ok
  rw [mul_smul]
  exact ⟨n • g,Submodule.smul_mem _ (Point.R.gen n) mem,ok⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
