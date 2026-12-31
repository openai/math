module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricRule
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LyricGlobal
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Scene.LyricReply

/-!
# Combine a global soloist and local replies to a single bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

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

def railOffset (L : Rail R w z) (car : Carol W M z) (l : dial W M) (G : Pulse W.B (J M)) :=
  r.f • (G-car.base l) -
    r.row (car.echo L.x r.p r.a l) (fun i => car.echo L.y (r.q i) r.a l)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem railOffset_mem (L : Rail R w z) (car : Carol W M z) (l) {G} (mem : G ∈ queue W M L.D) :
    railOffset r L car l G ∈ queue W M L.D := by
  have le : queue W M 0 ≤ queue W M L.D :=
    Budget.slot_mono W.excellent.radial.closed L.nn
  exact sub_mem (zsmul_mem (sub_mem mem (le (car.floor.mem l))) _)
    (le (sub_mem (zsmul_mem (car.echo_mem L.hx r.hp _ _) _)
      (Submodule.sum_mem _ (fun i _ => zsmul_mem (car.echo_mem L.hy (r.hq i) _ _) _))))

def delta (s : Seat R w z) (car : Carol W M z) (l : dial W M) :=
  r.row (car.Z s.x r.p r.a s.v s.h l) (fun i => car.Z s.y (r.q i) r.a s.v s.k l)

theorem delta_smul (s : Seat R w z) (car : Carol W M z) (m : W.E.R) (l : dial W M) :
    delta r s car (m • l) = m • delta r s car l := by
  simp only [delta,Roster.row,map_smul,smul_sub,Finset.smul_sum]
  simp_rw [smul_comm _ m]

private def verseRow (s : Seat R w z) (car : Carol W M z) (l) (G) :=
  Roster.table G
    (car.verse s.x (tone M r.p r.a) s.v s.h l)
    (fun i => car.verse s.y (tone M (r.q i) r.a) s.v s.k l)

private theorem verseRow_expand (s : Seat R w z) (car : Carol W M z) (l) (G) :
    (∑ j, r.coef j • (verseRow r s car l G j - car.base l)) =
    delta r s car l - railOffset r s.toRail car l G := by
  rw [r.expand,delta,railOffset]
  simp only [verseRow,Roster.table,Carol.Z,Carol.aria,LinearMap.sub_apply]
  rw [r.row_sub _ (car.echo s.x r.p r.a l), sub_sub_sub_cancel_right]

variable [NeZero M]

theorem Scene.lyric_seat (h : Scene R W) (s : Seat R w z) (car : Carol W M z)
    {low : Tint W M} (rule : LyricRule R low car)
    {T H : ℝ} (hT : 1 ≤ T) (hH : 2 ≤ H)
    {l : dial W M} (hl : W.B.Bounded 0 T l.val)
    {G} (solo : Soloist r s.toRail car l G) :
    let C := bridgeCost (Fintype.card ι)
    W.E.Force (C * (1+Real.log M) * s.e.moment * (s.h/H)) fun m =>
      s.Remit low (T*r.r*H^C)
        (delta r s car (m • l) - m • railOffset r s.toRail car l G) := by
  have replies (j) : s.Reply car (r.shifts M j) l (verseRow r s car l G j) := by
    rcases j with _|(_|i)
    · exact h.global_reply s car solo
    · exact h.root_reply s car _ _
    · exact h.leaf_reply s car _ _
  have pay := rule s hT hH hl replies r.hr r.bound (r.cancel M)
  rw [Fintype.card_option,Fintype.card_option,verseRow_expand] at pay
  intro C
  have H₀ : 0 ≤ H := by linarith
  have one : 1 ≤ 1+Real.log M := le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast (NeZero.pos M)))
  refine (pay.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) one) s.m₀)
      (div_nonneg s.h₀ H₀))).imp ?_
  intro m solved
  have step : delta r s car (m • l) = m • delta r s car l :=
    delta_smul r s car (Point.R.gen m) l
  rw [step,← smul_sub]
  exact solved

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
