module
public import OAI.NumberTheory.HeckeWeil.G.Proto

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Amplified robustness from witnesses -/

open OAI.NumberTheory.HeckeWeil.AR Filter Finset
open scoped Topology

variable {P : Type} {ν : P → ℝ} {S : Bare ν}
variable {T : Tests S} {h : HeightFn S} {A : S.F}

namespace Tests
variable {m : S.X A} {z : ∀ v, S.Y v A}

lemma pow (hm : T.test m z) (n : ℕ) :
    T.test (powPt m n) (fun v => powPt (z v) n) := by
  induction n with
  | zero => exact T.zero _
  | succ n ih => exact T.ten hm ih

lemma fee_pow (hm : T.test m z) (s : Finset P) (x : S.X A) (n : ℕ) :
    S.fee s (powPt x n) (powPt m n) (fun v => powPt (z v) n) =
      n * S.fee s x m z := by
  induction n with
  | zero => rw [powPt_zero, S.fee_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    erw [S.fee_ten _ _ _ (T.length hm) (T.length (pow hm n)), ih, Nat.cast_succ]
    ring

end Tests

/-- A price stable under perturbation of iid powers and addition of padding. -/
def Durable (h : HeightFn S) (p : Packet S.X) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (pad : Packet S.X) {A} (x y : S.X A),
    packet x = n • p + pad →
    ((n * a - C * √n * dist y x : ℝ) : WithTop ℝ) ≤ h y

namespace Proto
variable (H : Proto T h)
include H

lemma durable_center_fee (x : S.X A) {s} (hs : T.must ⊆ s) {m z}
    (hm : T.test m z) (cm : Center m) (cz : ∀ v, Center (z v))
    {a : ℝ} (ha : a ≤ S.fee s x m z) :
    Durable h (packet x) a := by
  refine ⟨∑ v ∈ s, ν v * (size (z v) + size m),
    sum_nonneg (fun v _ => mul_nonneg (S.pos v).le
      (add_nonneg (size_nonneg _) (size_nonneg _))), ?_⟩
  intro n pad B r y er
  cases pad with
  | packet D d =>
    rw [← packet_powPt, ← packet_ten] at er
    obtain ⟨g, eg⟩ := packet_eq.mp er
    dsimp only
    rw [← H.act g, ← S.X.dist_act g, eg]
    refine le_trans ?_ (H.lower _ hs (T.ten (Tests.pow hm n) (T.zero D)))
    rw [WithTop.coe_le_coe, dist_comm]
    have h₁ := S.fee_sub_le s (powPt x n ⊗ᵍ d) (g ▷ᵍ y)
      (powPt m n ⊗ᵍ S.X.o D) (fun v => powPt (z v) n ⊗ᵍ (0 : ∀ v, S.Y v D) v)
    rw [S.fee_ten _ _ _ (T.length (Tests.pow hm n)) (T.length (T.zero D)),
      S.fee_ref_zero s d, add_zero, Tests.fee_pow hm] at h₁
    simp only [Pi.zero_apply, Web.size_ten_zero, cm.size_pow, fun v => (cz v).size_pow] at h₁
    rw [sub_le_comm]
    refine (sub_le_sub_right (mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ n)) _).trans
      (h₁.trans (le_of_eq ?_))
    congr 1
    rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring

lemma durable_fee (x : S.X A) {s} (hs : T.must ⊆ s) {m z} (hm : T.test m z)
    {a : ℝ} (ha : a ≤ S.fee s x m z) :
    Durable h (packet x) a :=
  H.durable_center_fee x hs (T.shift hm (-len m)) (center_dev m)
    (T.centered hm) (by rwa [S.fee_ref_shift])

variable {p : Packet S.X} {a : ℝ}

lemma residual (z : S.X A) {b : ℝ} (hz : h z = ↑b)
    (hd : Durable h (p + packet z) (a + b)) : Durable h p a := by
  obtain ⟨C, c, d⟩ := hd
  refine ⟨C, c, ?_⟩
  intro n pad B x y ex
  have t := d n pad (x ⊗ᵍ powPt z n) (y ⊗ᵍ powPt z n)
    (by rw [packet_ten, packet_powPt, ex, smul_add, add_right_comm])
  dsimp only at t
  rw [H.ten, H.pow, hz, ← WithTop.coe_mul, Web.dist_ten_r, mul_add, add_sub_right_comm,
    WithTop.coe_add, WithTop.add_le_add_iff_right WithTop.coe_ne_top] at t
  exact t

omit H in
private lemma dist_pow_le (x y : S.X A) (k : ℕ) :
    dist (powPt y k) (powPt x k) ≤ k * dist y x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ (dist y x)]
    exact (Web.dist_ten_le ..).trans (add_le_add le_rfl ih)

lemma root (k : ℕ) (hk : 0 < k)
    (hd : Durable h (k • p) (k * a)) : Durable h p a := by
  obtain ⟨C, c, d⟩ := hd
  refine ⟨C, c, ?_⟩
  intro n pad B x y ex
  have t := d n (k • pad) (powPt x k) (powPt y k)
    (by rw [packet_powPt, ex, smul_add, smul_comm k n])
  dsimp only at t
  rw [H.pow] at t
  apply (WT.mul_le_iff (Nat.cast_pos.mpr hk)).mp
  refine le_trans ?_ t
  rw [← WithTop.coe_mul, WithTop.coe_le_coe, mul_sub, mul_left_comm (k : ℝ) (n : ℝ),
    mul_left_comm (k : ℝ)]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (dist_pow_le ..) (by positivity))

lemma durable (ha : (a : WithTop ℝ) < H.price p) : Durable h p a := by
  cases p with
  | packet A x =>
    obtain ⟨k, hk, B, y, b, hy, s, hs, _, _, hm, hf⟩ := H.witness' x a ha
    refine H.root k hk (H.residual y hy ?_)
    rw [← packet_powPt, ← packet_ten]
    exact H.durable_fee _ hs hm hf.le

lemma lsc : LowerSemicontinuous (h (A := A)) := by
  intro x d hd
  obtain ⟨a, ha, hax⟩ := WT.between hd
  obtain ⟨C, -, hC⟩ := H.durable (p := packet x) hax
  have t : Tendsto (fun y => a - C * dist y x) (𝓝 x) (𝓝 a) := by
    simpa using (show Continuous (fun y => a - C * dist y x) from by fun_prop).tendsto x
  filter_upwards [t.wt.eventually_const_lt ha] with y hy
  refine hy.trans_le ?_
  simpa using hC 1 0 x y (by simp)

end Proto

lemma Witnessed.proto (R : Stage ν) (T : Tests R.toBare) (hw : Witnessed T R.h) :
    Proto T R.h where
  toWitnessed := hw
  ten := R.isHeight.h_ten
  act := R.isHeight.h_act
  zero_le _ := by simpa using (R.arith.anchor 0).le
  ticks_le := by
    intros; simp [R.isHeight.h_stack, R.arith.anchor]

lemma Witnessed.robust (R : Stage ν) (T : Tests R.toBare) (hw : Witnessed T R.h) :
    Robust R := by
  intro A x a ha
  obtain ⟨C, -, d⟩ := (hw.proto R T).durable (p := packet x) ha
  exact ⟨C, fun n y => d n 0 _ y (by simp)⟩

end OAI.NumberTheory.HeckeWeil.G
