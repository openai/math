module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template.Colors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Kick


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology NumberField
open Function Set

namespace BSDSpec.Trace.Template

open BSD BSD.P7
open scoped Abelian

variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]

structure Failure (T : Template ℓ Γ E) where
  hc : T.c ≠ 0
  u : ℕ
  hu : 0 < u
  a : ℝ
  ha : 0 < a
  ha' : a < 1
  za : T.Z * a < 1
  w : Fin u → ℝ
  s : Fin u → ℝ
  nonneg : ∀ i, 0 ≤ w i
  lt : ∀ i, T.d * w i < 1
  budget : T.Z * a < ∑ i, T.d * w i
  strong : ∀ i, 0 < w i → T.weight - 1/2 + a/2 + w i < s i
  C : ℝ
  hC : 1 ≤ C
  fail : ∀ δ : ℝ, 0 < δ → ∃ᶠ X : ℝ in atTop, ∃ r : Run (standard ℚ) T,
    r.cost ≤ X ^ δ ∧ Kicks T.real w s X (X ^ a) C (primeTest r.atPlace X)

namespace Failure

variable {T : Template ℓ Γ E} (f : Failure T)

section
omit [Places E]

instance : NeZero f.u := ⟨f.hu.ne'⟩

include f in
lemma runs : Nonempty (Run (standard ℚ) T) := by
  obtain ⟨_,r,_⟩ := (f.fail 1 one_pos).exists
  exact ⟨r⟩

def spend (x : ℝ) : ℝ := T.rank * (∑ j, j.mult * (f.a * T.α j + x))

/-- Select parameters θ and σ for the digit allocation. -/
structure Costs where
  σ : ℝ
  σ_pos : 0 < σ
  σ_lt : σ < 1
  σ_bound : ∀ i, T.d * f.w i ≤ σ
  σ_attained : ∃ i, T.d * f.w i = σ
  θ : ℝ
  θ_pos : 0 < θ
  θ_le : θ ≤ 1
  lt_one : f.spend θ < 1
  affordable : f.spend θ < ∑ i, T.d * f.w i

lemma costs_nonempty : Nonempty f.Costs := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => T.d * f.w i)
  have h : f.spend 0 = T.Z * f.a := by
    simp only [spend, Z, Template.A, add_zero]
    rw [mul_assoc (T.rank : ℝ), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have k : Tendsto f.spend (𝓝[>] 0) (𝓝 (T.Z * f.a)) :=
    h ▸ (show Continuous f.spend by unfold spend; fun_prop).continuousWithinAt
  obtain ⟨θ,⟨a,b⟩,u,v⟩ := (((k.eventually (gt_mem_nhds f.za)).and
    (k.eventually (gt_mem_nhds f.budget))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have pos : 0 < T.d * f.w i := by
    by_contra! hn
    apply b.not_ge
    have zz : 0 ≤ f.spend θ :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg f.ha.le (T.nonneg j)) u.le))
    exact le_trans (Finset.sum_nonpos fun j _ => (hi j).trans hn) zz
  exact ⟨⟨_,pos,f.lt i,hi,⟨i,rfl⟩,θ,u,v,a,b⟩⟩

lemma cost_nonneg (r : Run (standard ℚ) T) : 0 ≤ r.cost := by
  refine Finset.sum_nonneg (fun (p : Nat.Primes) _ => Real.log_nonneg ?_)
  change 1 ≤ (p : ℝ)
  exact_mod_cast p.property.one_lt.le

private lemma event {δ q : ℝ} (hδ : 0 < δ) (hq : 1 < q) :
    ∀ᶠ X : ℝ in atTop, q ≤ X ∧
      2 ≤ Real.log X / Real.log q ∧
      Real.log X / Real.log q + X ^ δ ≤ X ^ (2*δ) := by
  have hp := Real.log_pos hq
  filter_upwards [eventually_ge_atTop q,
    (Real.tendsto_log_atTop.atTop_div_const hp).eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_atTop hδ).def hp,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 2)] with X hx hs h hδ
  refine ⟨hx,hs,?_⟩
  rw [Real.norm_of_nonneg (Real.log_pos (hq.trans_le hx)).le,
     Real.norm_of_nonneg (by linarith : 0 ≤ X ^ δ)] at h
  rw [two_mul, Real.rpow_add (by linarith : 0 < X)]
  nlinarith [(div_le_iff₀' hp).mpr h]

end

structure Batch (v : FPlace E) extends f.Costs where
  X : ℕ → ℝ
  r : ℕ → Run (standard ℚ) T
  tests (n) : Kicks T.real f.w f.s (X n) ((X n)^f.a) f.C (primeTest (r n).atPlace (X n))
  X_ge (n) : v.rad.q ≤ X n
  X_tendsto : Tendsto X atTop atTop
  score_ge (n) : 2 ≤ Real.log (X n) / Real.log v.rad.q
  B_bound (n) : Real.log (X n) / Real.log v.rad.q + (r n).cost ≤
    X n ^ (2 * (1 / ((n:ℝ) + 1)))

lemma batch_nonempty (v : FPlace E) : Nonempty (f.Batch v) := by
  have h (n : ℕ) : 0 < 1 / ((n:ℝ) + 1) := by positivity
  choose X hX using fun n => ((f.fail _ (h n)).and_eventually
    ((event (h n) v.rad.one_lt_real).and (eventually_ge_atTop (n:ℝ)))).exists
  choose r hr using fun n => (hX n).1
  obtain ⟨c⟩ := f.costs_nonempty
  exact ⟨⟨c,X,r,fun n => (hr n).2,fun n => (hX n).2.1.1,
    tendsto_atTop_mono (fun n => (hX n).2.2) tendsto_natCast_atTop_atTop,
    fun n => (hX n).2.1.2.1, fun n =>
      (add_le_add le_rfl (hr n).1).trans (hX n).2.1.2.2⟩⟩

namespace Batch

variable {f} {v : FPlace E} (b : f.Batch v)

lemma one_lt (n) : 1 < b.X n := v.rad.one_lt_real.trans_le (b.X_ge n)

def score (n) := Real.log (b.X n) / Real.log v.rad.q

def B (n) := b.score n + (b.r n).cost

def e (n) (i) := ⌊T.d * f.w i * b.score n⌋₊

def margin := ∑ i, T.d * f.w i - f.spend b.θ

lemma score_pos (n) : 0 < b.score n := lt_of_lt_of_le (by norm_num) (b.score_ge n)

lemma score_le (n) : b.score n ≤ b.B n :=
  le_add_of_nonneg_right (cost_nonneg _)

lemma B_ge (n) : 2 ≤ b.B n := (b.score_ge n).trans (b.score_le n)

lemma slow : Tendsto (fun n => Real.log (b.B n) / Real.log (b.X n)) atTop (𝓝 0) := by
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.const_mul (2 : ℝ)
  rw [mul_zero] at t
  have hp (n) : 1 < b.B n := by linarith [b.B_ge n]
  refine squeeze_zero (fun n => div_nonneg (Real.log_pos (hp n)).le
    (Real.log_pos (b.one_lt n)).le) (fun n => ?_) t
  rw [div_le_iff₀ (Real.log_pos (b.one_lt n)), ← Real.log_rpow (zero_lt_one.trans (b.one_lt n))]
  exact Real.log_le_log (zero_lt_one.trans (hp n)) (b.B_bound n)

lemma budget (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (f.spend b.θ + b.margin - ε) * b.score n ≤ ∑ i, (b.e n i : ℝ) := by
  have t : Tendsto b.score atTop atTop :=
    (Real.tendsto_log_atTop.comp b.X_tendsto).atTop_div_const v.rad.log_pos
  have h : Tendsto (fun n => ∑ i, (b.e n i : ℝ) / b.score n) atTop (𝓝 (∑ i, T.d * f.w i)) :=
    tendsto_finsetSum _ fun i _ =>
      (tendsto_nat_floor_mul_div_atTop (mul_nonneg T.d_pos.le (f.nonneg i))).comp t
  rw [margin, add_sub_cancel]
  filter_upwards [h.eventually (le_mem_nhds (sub_lt_self _ he))] with n hn
  rw [← le_div_iff₀ (b.score_pos n), Finset.sum_div]
  exact hn

variable (d : T.Native v)

@[instance_reducible]
def plan : Plan where
  toRadix := v.rad
  r := T.rank
  u := f.u
  r_pos := T.rank_pos f.hc
  u_pos := f.hu
  loss := d.loss f.u
  star := T.star
  α := T.α
  α_nonneg := T.nonneg
  a := f.a
  θ := b.θ
  σ := b.σ
  a_pos := f.ha
  a_lt := f.ha'
  θ_pos := b.θ_pos
  θ_le := b.θ_le
  σ_pos := b.σ_pos
  σ_lt := b.σ_lt
  X := b.X
  B := b.B
  R := fun n => b.X n ^ f.a
  X_ge := b.X_ge
  X_tendsto := b.X_tendsto
  B_ge := b.B_ge
  slow := b.slow
  score_le' := b.score_le
  R_ge := fun n => Real.one_le_rpow (b.one_lt n).le f.ha.le
  R_tendsto := (tendsto_rpow_atTop f.ha).comp b.X_tendsto
  R_bound := ⟨1, le_rfl, fun _ => (one_mul _).symm.le⟩
  e := b.e
  e_le' := fun n i => Nat.floor_mono
    (mul_le_mul_of_nonneg_right (b.σ_bound i) (b.score_pos n).le)
  margin := b.margin
  margin_pos := sub_pos.mpr b.affordable
  budget' := b.budget

lemma alloc (n i) (h : 0 < b.e n i) :
    0 < f.w i ∧ (b.plan d).fee n i ≤ b.X n ^ f.w i := by
  have e : b.e n i ≤ T.d * f.w i * b.score n :=
    Nat.floor_le (mul_nonneg (mul_nonneg T.d_pos.le (f.nonneg _)) (b.score_pos n).le)
  have pos : (0:ℝ) < b.e n i := Nat.cast_pos.mpr h
  constructor
  · by_contra! hw
    rw [hw.antisymm (f.nonneg i), mul_zero, zero_mul] at e
    exact pos.not_ge e
  · have q := zero_lt_one.trans v.rad.one_lt_real
    have X := zero_lt_one.trans (b.one_lt n)
    change (v.rad.q : ℝ) ^ ((b.e n i : ℝ) / T.d) ≤ _
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos q _) (Real.rpow_pos_of_pos X _),
      Real.log_rpow q, Real.log_rpow X, div_mul_eq_mul_div, div_le_iff₀' T.d_pos,
      ← le_div_iff₀ v.rad.log_pos, ← mul_assoc, mul_div_assoc]
    exact e

end Batch
end Failure
end BSDSpec.Trace.Template

end OAI.NumberTheory.BirchSwinnertonDyer
