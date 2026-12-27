module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Recover.Landing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Fiber


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

namespace Slice
variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil}
    (S : Slice P)

def clip (d : ℕ∞) : ℝ :=
  if d = ⊤ then S.b else min S.b d.toNat

omit [Fintype K] [DecidableEq K] in
lemma clip_add (d e) : S.clip (d+e) ≤ S.clip d + S.clip e := by
  have := S.large
  induction d using ENat.recTopCoe <;>
    induction e using ENat.recTopCoe <;> simp [clip, ← Nat.cast_add]
  all_goals try linarith
  rw [Nat.cast_add]
  simp only [min_def]
  split_ifs <;> first | left; linarith | right; linarith

lemma quota_one : S.quota 1 = 0 := by
  have := zero_le_one.trans S.large
  simp [quota, ord, this]

lemma quota_mul (σ τ) : S.quota (σ*τ) ≤ S.quota σ + S.quota τ := by
  change S.clip _ ≤ S.clip _ + S.clip _
  simpa [ord] using S.clip_add (S.ord σ) (S.ord τ)

lemma quota_pow (σ) (n : ℕ) : S.quota (σ^n) ≤ n * S.quota σ := by
  induction n with
  | zero => simp [quota_one]
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (S.quota_mul _ _).trans (add_le_add ih le_rfl)

lemma quota_batch (t : Twist P) (m) (h : t.Good m) :
    S.quota (t.atIndex m) ≤ m * t.meter S.quota := by
  induction t using Twist.induction with
  | zero => simp [Twist.meter, quota_one]
  | step t σ a ih =>
    rw [Twist.good_add, Twist.good_twist] at h
    rw [Twist.atIndex_add, Twist.atIndex_twist, Twist.meter,
      Twist.total_add, Twist.total_twist, mul_add]
    refine (S.quota_mul _ _).trans (add_le_add (ih h.1) ((S.quota_pow ..).trans_eq ?_))
    rw [← mul_assoc, mul_comm (m:ℝ)]
    congr 1; exact_mod_cast h.2

lemma quota_min {σ} (o : ℕ) (small : o ≤ S.b) (h : o ≤ S.ord σ) :
    o ≤ S.quota σ := by
  unfold quota
  split
  · exact small
  · rename_i ne
    refine le_min small ?_
    exact_mod_cast (_root_.ENat.natCast_le_natCast.mp (h.trans_eq (_root_.ENat.natCast_toNat ne).symm))

end Slice

namespace Recover.Batch
open Mirage Function

variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil}
    {d : Stage P} (b : Batch d)

omit [Fintype K] [DecidableEq K] in
public lemma top_lt {q : ℚ≥0} (h : q < b.top) : (q : ℝ) < b.top := by exact_mod_cast h

lemma quota_le (S : Slice P) :
    b.top * S.quota b.σ ≤ d.t.meter S.quota := by
  have := b.pos
  simp [top, inv_mul_le_iff₀ (show (0:ℝ) < b.m by positivity)]
  exact S.quota_batch d.t b.m b.clears

variable [∀ i, (P i).IsArith]

lemma tilted_here (p : Pt P) (low : ∀ i, p i ∈ Low (P i)) (live : ptEval p b.σ.s ≠ 0)
    {a} (ha : a < b.top) (i) (z) (o : ℕ) (eqn : o = (lineThrough p i b.σ.s).zeros z)
    (pos : o ≠ 0) :
    ∀ᶠ r in d.evidence,
      high (update p i z) (tilt i o) r.s (takes a r.n * o) := by
  let S : Slice P := ⟨update p i z, i, fun j h => by simpa [h] using low j, o+1, by simp⟩
  have ko : o ≤ S.quota b.σ := by
    apply S.quota_min _ (by simp [S])
    have re : rest S.others S.x = rest S.others p :=
      rest_congr (fun j hj => update_of_ne (Finset.mem_erase.mp hj).1 ..)
    rw [Slice.ord, re, show S.x S.i = z by simp [S], eqn,
      (line_pure b.σ.pure p i).zeros_eq (line_live live i) z]
    exact (order_le_incl i _ z).trans_eq (congrArg (fun s => Sec.order s i z) (incl_line ..))
  have kt : a * o < d.t.meter S.quota :=
    (mul_lt_mul_of_pos_right (b.top_lt ha) (by positivity)).trans_le
      ((mul_le_mul_of_nonneg_left ko (by positivity)).trans (b.quota_le S))
  have ew j : S.wt j = tilt i o j := by simp [Slice.wt, S, tilt]
  filter_upwards [d.divisor S (sub_pos.mpr kt), d.index.eventually (takes_real a)] with r h k n hn
  apply h
  rw [sub_sub_cancel, ← mul_assoc, ←k]
  simp only [ew]
  exact_mod_cast hn

lemma tilted (p : Pt P) (low : ∀ i, p i ∈ Low (P i)) (live : ptEval p b.σ.s ≠ 0)
    {a} (ha : a < b.top) :
    ∀ᶠ r in d.evidence, Tilted b.σ.s r.s p (takes a r.n) := by
  apply eventually_all.mpr
  intro i
  let e := (lineThrough p i b.σ.s).zeros
  filter_upwards [(eventually_all_finset e.support).mpr
    (fun z hz => b.tilted_here p low live ha i z _ rfl (Finsupp.mem_support_iff.mp hz))]
    with r h z
  by_cases h' : e z = 0
  · change high _ _ _ (_ * e z)
    simp [h', high]
  · exact h z (Finsupp.mem_support_iff.mpr h')

public lemma ratio (full : ∀ i, (P i).IsFull)
    (hx : 0 ≤ d.X.2) (q) (hq : q < b.top) :
    ∀ᶠ r in d.evidence, ∃ f, b.Ratio q r f := by
  obtain ⟨a, hqa, ha⟩ := exists_between hq
  obtain ⟨D, hd⟩ := d.degree_bound hx
  obtain ⟨G, grid, h⟩ := transverse full b.σ.pure b.σ.ne D
    (show 0 < (a:ℝ)-q from sub_pos.mpr (by exact_mod_cast hqa))
  filter_upwards [d.bounds, d.scale.eventually h,
    (eventually_all_finset G).mpr (fun p hp => b.tilted p (grid p hp).1 (grid p hp).2 ha),
    d.index.eventually (hd.and ((b.degree hx hq.le).and ((takes_real q).and (takes_real a))))]
    with r bound h tests ready
  obtain ⟨hd, w, m, t⟩ := ready
  apply h _ _ _ _ _ (w ▸ bound.pure) (w ▸ hd) tests
  rw [t, m, mul_sub, add_sub_cancel]

end Recover.Batch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
