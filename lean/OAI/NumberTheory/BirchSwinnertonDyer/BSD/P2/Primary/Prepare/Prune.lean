module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare.Costs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Finset Filter Real Showcase
open scoped Classical Topology

/-- Extend places in a finite list and carry the durations along. -/
private lemma liftList {E F : Level} (le : E ≤ F) (T : Finset (FPlace E))
    (c : FPlace E → ℝ) (hn : ∀ w ∈ T, 0 ≤ c w) :
    ∃ (U : Finset (FPlace F)) (d : FPlace F → ℝ), 0 ≤ d ∧
      (∀ v ∈ U, ∃ w ∈ T, Level.below le (.finite v) = .finite w ∧ v.p = w.p ∧ d v = c w) ∧
      ∑ v ∈ U, F.mass (.finite v) * d v = ∑ w ∈ T, E.mass (.finite w) * c w := by
  let : Algebra E F := (Level.incl le).toAlgebra
  let over (w : FPlace E) :=
    univ.map (Function.Embedding.subtype (fun v : FPlace F ↦ v.below E = w))
  have below (w : FPlace E) v (h : v ∈ over w) : v.below E = w := by
    obtain ⟨v,_,rfl⟩ := mem_map.mp h
    exact v.2
  let d (v : FPlace F) := max (c (v.below E)) 0
  have eq (w) (hw : w ∈ T) v (h : v ∈ over w) : d v = c w := by
    unfold d; rw [below _ _ h, max_eq_left (hn w hw)]
  refine ⟨T.biUnion over, d, fun _ ↦ le_max_right .., ?_, ?_⟩
  · intro v hv
    obtain ⟨w,hw,h⟩ := mem_biUnion.mp hv
    cases below w v h
    exact ⟨_,hw,rfl,(v.p_below E).symm,eq _ hw _ h⟩
  · rw [sum_biUnion (fun _ _ _ _ ne => disjoint_left.mpr (fun v h h' =>
      ne ((below _ v h).symm.trans (below _ v h'))))]
    refine sum_congr rfl (fun w hw => ?_)
    rw [sum_congr (g := fun v => F.mass (.finite v) * c w) rfl
      (fun v h => by rw [eq _ hw v h]), ← sum_mul, sum_map]
    apply congrArg (· * c w)
    change ∑ v : {v : FPlace F // v.below E = w},
      (v.1.localDegree : ℝ) / Module.finrank ℚ F =
      (w.localDegree : ℝ) / Module.finrank ℚ E
    rw [← sum_div, ← Nat.cast_sum, FPlace.sum_localDegree,
      ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

variable {ι : Type} [Fintype ι] [LinearOrder ι] {p : Problem ι} {A : Agenda p} {N : ℕ}
variable {s : Stock A N} {D : Stage s}
namespace Equipped
variable (q : Equipped D) {a : Blob D.ink}

private lemma risk_bound (hw : a.Wide p.W N) :
    (4 / tiny ι N ^ 2) * (a.B.bound .all A.r p.W / p.W) ≤ exp a.B.x * A.risk N := by
  have w := p.W_pos
  have hn : a.B.ν / p.W ≤ 2 * exp a.B.x := by
    rw [div_le_iff₀ w, mul_comm _ p.W]
    exact a.B.ν_le_μ_mul_exp.trans
      (mul_le_mul hw.usable a.B.exp_lt.le (exp_pos _).le w.le)
  have hp := a.B.pos
  have hl := a.B.len_pos
  have hr : 0 ≤ A.r none := A.tariff _
  rw [Agenda.risk, mul_left_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ((a.B.ν / ((1 : ℕ) : ℝ)) * (p.W + A.r none * a.B.h * a.B.len⁻¹)) / p.W ≤ _
  rw [Nat.cast_one, div_one, mul_div_right_comm, mul_assoc (A.r none), ← div_eq_mul_inv,
    ← mul_assoc (exp _), mul_comm (exp _) 2]
  exact mul_le_mul hn
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.wide_ratio hw) hr))
    (by positivity) (by positivity)

omit [LinearOrder ι] in
private lemma tolerate {x y lost m M : ℝ} (s : Stock A N)
    (hx : |x - m| ≤ s.fine * m) (hM : |m - M| ≤ s.ε * M)
    (nn : 0 ≤ lost) (bd : lost ≤ s.fine * m) (eq : y + lost = x) :
    |y - M| ≤ rel N (save ι A.k) * M := by
  have Mm : 0 ≤ M := (mul_nonneg_iff_of_pos_left s.εpos).mp ((abs_nonneg _).trans hM)
  have mn : 0 ≤ m := (mul_nonneg_iff_of_pos_left s.fine_pos).mp (nn.trans bd)
  have m2 : m ≤ 2*M := by
    linarith only [(abs_le.mp hM).2, mul_le_mul_of_nonneg_right s.εle Mm]
  have sm : s.fine * m ≤ s.ε * (2*M) := mul_le_mul (min_le_left ..) m2 mn s.εpos.le
  have r : 5*s.ε ≤ rel N (save ι A.k) := by linarith only [s.absorb,s.εpos]
  rw [abs_le] at hx hM ⊢
  constructor <;>
    linarith only [hx,hM,nn,bd,eq,sm,mul_le_mul_of_nonneg_right r Mm]

/-- Extend the list and discard large-deficit places.
`amount` is the raw target (jump durations divide through by `scale`);
`target` is the displayed target (possibly estimating the actual
left frequency by the zone frequency). -/
lemma prune (hw : a.Wide p.W N)
    {E} (le : E ≤ D.F) (resolved : D.μ.loom.Resolved le a)
    (T : Finset (FPlace E)) (c : FPlace E → ℝ)
    {scale amount target} (hs : 0 < scale)
    (total : |∑ w ∈ T, E.mass (.finite w) * c w - amount| ≤ s.fine * amount)
    (est : |scale * amount - target| ≤ s.ε * target)
    (risk : exp a.B.x * A.risk N ≤ s.fine * (scale * amount))
    {P : FPlace D.F → Blob D.ink → Prop}
    (moves : ∀ w ∈ T, 0 < c w ∧ E.Unram w.p ∧ w.p ∈ D.S ∧
      ∃ b : Blob D.ink, b.OK p.W ∧ b.k = a.k ∧ D.μ.loom.Resolved le b ∧
        D.μ.loom.Jump le w a b (scale * c w) ∧ ∀ v : FPlace D.F, v.p = w.p → P v b) :
    Echo q.g q.e N (save ι A.k) a target P := by
  obtain ⟨U,d,nn,info,sum⟩ := liftList le T (fun w ↦ scale * c w)
    (fun w h ↦ (mul_pos hs (moves w h).1).le)
  obtain ⟨r⟩ := q.thread.kernel hw.usable
  let keep v := 4 * r.κ v (d v) ≤ d v * tiny ι N ^ 2
  refine ⟨U.filter keep,d,?_,?_⟩
  · intro v hv
    obtain ⟨hu,hk⟩ := mem_filter.mp hv
    obtain ⟨w,h,below,pv,de⟩ := info v hu
    obtain ⟨pos,u,inS,b,hb,k,rb,jump,last⟩ := moves w h
    rw [← pv] at u inS
    rw [← de] at jump
    exact ⟨by rw [de]; exact mul_pos hs pos,b,last v pv,
      r.similar le v w below u (fun i ↦ (D.μ.d i).unimodular inS)
        hw.toOK hb k resolved rb jump rfl (tinypos ι N).le hk⟩
  simp_rw [q.disp.weight]
  refine tolerate s ?_ est ?_ ?_ (U.sum_filter_add_sum_filter_not keep _)
  · rw [sum]
    simp_rw [mul_left_comm (E.mass _) scale]
    rw [← mul_sum,← mul_sub,abs_mul,abs_of_pos hs,mul_left_comm s.fine]
    exact mul_le_mul_of_nonneg_left total hs.le
  · exact sum_nonneg (fun v _ ↦ mul_nonneg (D.F.mass_pos _).le (nn v))
  · refine le_trans ?_ ((risk_bound hw).trans risk)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (r.total (U.filter (¬ keep ·)) d nn)
      (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun v hv ↦ ?_
    rw [mul_left_comm (4 / _),div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_left _ (D.F.mass_pos _).le
    rw [le_div_iff₀ (pow_pos (tinypos _ _) 2)]
    exact le_of_not_ge (mem_filter.mp hv).2

end Equipped
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
