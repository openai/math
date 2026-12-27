module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.DiskRows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Height


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Function
variable {K : Type} [Fintype K] {P : K → Pencil}

section Gauge

variable (v : AbsPlace) (p : Pt P) (a : ℝ)

private inductive Offer : Sec P → ℝ → Prop
| basic (s : Sec P) (m) (h : deep p s m) :
    Offer s (norm v s * Real.exp (m*(-a)))
| add {s t : Sec P} {b c} :
    Offer s b → Offer t c → Offer (s+t) (b+c)

def gauge (s : Sec P) : ℝ := sInf {b | Offer v p a s b}

private theorem Offer.nn {s b} (h : Offer v p a s b) : 0 ≤ b := by
  induction h with
  | basic => exact mul_nonneg (norm_nonneg ..) (Real.exp_nonneg _)
  | add _ _ h k => exact add_nonneg h k

private theorem gauge_le {s b} (h : Offer v p a s b) : gauge v p a s ≤ b :=
  csInf_le ⟨0,fun _ h => Offer.nn v p a h⟩ h

open scoped Classical

private theorem lower {s b} (h : ∀ c, Offer v p a s c → b ≤ c) : b ≤ gauge v p a s :=
  le_csInf ⟨_, Offer.basic _ _ deep.zero⟩ h

theorem gauge_nonneg (s) : 0 ≤ gauge v p a s :=
  lower v p a fun _ h => Offer.nn v p a h

theorem gauge_cost {s m} (h : deep p s m) :
    gauge v p a s ≤ norm v s * Real.exp (m*(-a)) :=
  gauge_le v p a (.basic s m h)

theorem gauge_le_norm (s) : gauge v p a s ≤ norm v s := by
  simpa using gauge_cost v p a (s := s) deep.zero

@[simp] theorem gauge_zero : gauge v p a 0 = 0 := by
  simpa using le_antisymm ((gauge_le_norm v p a 0).trans_eq (norm_zero v))
    (gauge_nonneg v p a _)

theorem gauge_add (s t) :
    gauge v p a (s+t) ≤ gauge v p a s + gauge v p a t := by
  rw [← sub_le_iff_le_add']
  refine lower v p a fun b h => ?_
  rw [sub_le_comm]
  exact lower v p a fun c k => by linarith [gauge_le v p a (.add k h)]

theorem via_gauge (f : Sec P → ℝ) (add : ∀ s t, f (s+t) ≤ f s + f t)
    {b : ℝ} (hb : 0 ≤ b)
    (test : ∀ s m, deep p s m → f s ≤ norm v s * Real.exp (m*(-a)) * b)
    (s) :
    f s ≤ gauge v p a s * b := by
  rcases hb.eq_or_lt with h|h
  · simpa [← h] using test s 0 deep.zero
  rw [← div_le_iff₀ h]
  refine lower v p a fun c k => ?_
  rw [div_le_iff₀ h]
  induction k with
  | basic _ _ h => exact test _ _ h
  | add _ _ h k => rw [add_mul]; exact (add _ _).trans (add_le_add h k)

variable [DecidableEq K]

theorem gauge_mul (s t) :
    gauge v p a (s*t) ≤ gauge v p a s * gauge v p a t := by
  refine via_gauge v p a (fun s => gauge v p a (s*t))
    (by intro _ _; rw [add_mul]; exact gauge_add ..) (gauge_nonneg ..) (fun u m hu => ?_) s
  rw [mul_comm _ (gauge ..)]
  refine via_gauge v p a (fun t => gauge v p a (u*t))
    (by intro _ _; rw [mul_add]; exact gauge_add ..)
    (mul_nonneg (norm_nonneg ..) (Real.exp_nonneg _)) (fun r n hr => ?_) t
  apply (gauge_cost v p a (hu.mul hr)).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul ..) (Real.exp_nonneg _)).trans
  rw [Nat.cast_add,add_mul,Real.exp_add]
  exact le_of_eq (by ring)

private theorem gauge_smul_le (c : Qbar) (s) :
    gauge v p a (c • s) ≤ v.abs c * gauge v p a s := by
  rw [Algebra.smul_def,← norm_scalar (P := P)]
  exact (gauge_mul ..).trans
    (mul_le_mul_of_nonneg_right (gauge_le_norm ..) (gauge_nonneg ..))

theorem gauge_smul (c : Qbar) (s) :
    gauge v p a (c • s) = v.abs c * gauge v p a s := by
  by_cases hc : c = 0
  · simp [hc]
  refine le_antisymm (gauge_smul_le ..) ?_
  have h := gauge_smul_le v p a c⁻¹ (c • s)
  rwa [inv_smul_smul₀ hc,map_inv₀,le_inv_mul_iff₀ (v.abs.pos_iff.mpr hc)] at h


/-- Division estimate on a regular branch. -/
theorem gauge_divide (x : Sec P) {R : ℝ} (hR : 0 ≤ R)
    (safe : R + (v.abs (ptEval p x) + norm v x) * Real.exp (-a) ≤ v.abs (ptEval p x))
    (d : ℕ) (s : Sec P) :
    R^d * gauge v p a s ≤ gauge v p a (x^d * s) := by
  let r := ptEval p x
  let y := algebraMap Qbar (Sec P) r - x
  have cheap := gauge_cost v p a (s := y) (deep_one (by simp [y,r]))
  have cost : norm v y ≤ _ := norm_sub ..
  rw [norm_scalar] at cost
  rw [Nat.cast_one,one_mul] at cheap
  have sum : R + gauge v p a y ≤ v.abs r :=
    le_trans (add_le_add le_rfl
      (cheap.trans (mul_le_mul_of_nonneg_right cost (Real.exp_nonneg _)))) safe
  have step t : R * gauge v p a t ≤ gauge v p a (x*t) := by
    have h := mul_le_mul_of_nonneg_right sum (gauge_nonneg v p a t)
    rw [add_mul,← gauge_smul,Algebra.smul_def,show algebraMap Qbar (Sec P) r = x+y by
      unfold y; abel, add_mul] at h
    exact le_of_add_le_add_right ((h.trans (gauge_add ..)).trans (add_le_add le_rfl (gauge_mul ..)))
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hR).trans (step _)

end Gauge

variable [DecidableEq K]
variable {v : AbsPlace} {p : Pt P} {A : ℝ} {z : K → Qbar}

/-- Branch masks of weight 0 (match just values). -/
@[expose] def Badge (v : AbsPlace) (S : Finset (Pt P)) (A : ℝ) : Prop :=
  ∀ p ∈ S, ∃ e : Sec P, norm v e ≤ Real.exp A ∧
    ptEval p e = 1 ∧ ∀ q ∈ S, q ≠ p → ptEval q e = 0

theorem Badge.mono {S : Finset (Pt P)} (badge : Badge v S A) {B} (le : A ≤ B) :
    Badge v S B := by
  intro p hp
  obtain ⟨e,c,k⟩ := badge p hp
  exact ⟨e,c.trans (Real.exp_le_exp.mpr le),k⟩

omit [DecidableEq K] in
private theorem mask_cost {e : Sec P} (hA : 1 ≤ A) (c : norm v e ≤ Real.exp A)
    (N : ℕ) :
    norm v (e^N * stencil e 1 N N) ≤ Real.exp (5*N*A) := by
  have nn : 0 ≤ A := by linarith
  have h2 : 2 ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have delta : norm v (1-e) ≤ Real.exp (A+A) := by
    apply ((norm_sub ..).trans (add_le_add (norm_one _) c)).trans
    rw [Real.exp_add]
    nlinarith
  have key (d n : ℕ) : norm v (stencil e 1 d n) ≤ Real.exp ((d+3*(n:ℝ))*A) := by
    induction d,n using stencil_induction with
    | left n =>
      rw [stencil_zero_left,one_pow]
      exact (norm_one v).trans (Real.one_le_exp (by positivity))
    | right d =>
      rw [stencil_zero_right]
      exact (norm_one v).trans (Real.one_le_exp (by positivity))
    | step d n h k =>
      rw [stencil_succ]
      apply ((norm_add ..).trans (add_le_add h
        ((norm_mul ..).trans (mul_le_mul delta k (norm_nonneg ..) (Real.exp_nonneg _))))).trans
      rw [← Real.exp_add]
      push_cast
      rw [show A+A+(d+1+3*n)*A = (d+3*(n+1))*A by ring,← two_mul]
      apply (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans
      rw [← Real.exp_add]
      exact le_of_eq (congrArg _ (by ring))
  apply ((norm_mul ..).trans (mul_le_mul
    ((norm_pow ..).trans (pow_le_pow_left₀ (norm_nonneg ..) c _)) (key N N)
    (norm_nonneg ..) (by positivity))).trans
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact le_of_eq (congrArg _ (by ring))

private theorem mask {S : Finset (Pt P)}
    (badge : Badge v S A) (hA : 1 ≤ A)
    (hp : p ∈ S) (j : K → ℕ) :
    ∃ f : Sec P,
      norm v f ≤ Real.exp (5*((∑ i, (j i : ℝ))+1)*A) ∧
      through p j f = 1 ∧ ∀ q ∈ S, q ≠ p → through q j f = 0 := by
  obtain ⟨e,c,u,k⟩ := badge p hp
  let N := (∑ i, j i)+1
  refine ⟨e^N * stencil e 1 N N,?_,?_,fun q hq ne => ?_⟩
  · simpa [N] using mask_cost hA c N
  · have h : deep p (e-1) 1 := deep_one (by simp [u])
    have eq := map_dvd (through p j) (stencil_identity e 1 N N)
    rwa [(h.power N).box (Nat.lt_succ_self _), zero_dvd_iff,one_pow,map_sub,map_one,
      sub_eq_zero] at eq
  · have h := deep_one (k q hq ne)
    rw [map_mul,(h.power N).box (Nat.lt_succ_self _), zero_mul]

structure Splits (z : K → Qbar) (g : Gens P) (j : K → ℕ)
    (pieces : Pt P → Sec P →ₗ[Qbar] Qbar) : Prop where
  localizes (p : Pt P) : p ∈ peers P z → ∀ s, through p j s = 0 → pieces p s = 0
  total (s : Sec P) : ∑ p ∈ peers P z, pieces p s = diskData z g j s

/-- Taylor data of projection onto each branch, in each order and each
coordinate of the free module. Uniform exponential bounds on them
give analytic convergence on the branches of a disk. -/
theorem branch_disk
    (full : ∀ i, (P i).IsFull)
    (clean : ∀ i, (P i).Clean (z i))
    (inside : Interior v z A) (hA : 1 ≤ A) (badge : Badge v (peers P z) A)
    (g : Gens P) (j : K → ℕ) :
    ∃ pieces, Splits z g j pieces ∧ ∀ p ∈ peers P z, ∀ a : ℝ, 0 ≤ a → ∀ s,
      v.abs (pieces p s) ≤ gauge v p a s *
        Real.exp (5*A + (∑ i, (j i : ℝ))*(6*A+a)) := by
  classical
  choose! f c u k using fun p hp => mask badge hA (p := p) hp j
  let l p := (diskData z g j).comp (LinearMap.mulLeft Qbar (f p))
  have splits : Splits z g j l := by
    constructor
    · intro p hp s hs
      change diskData _ _ _ (f p * s) = 0
      apply fiber_zero full clean _ g
      intro q hq
      rw [map_mul]
      by_cases eq : q = p
      · subst q; rw [hs,mul_zero]
      rw [k p hp q hq eq,zero_mul]
    intro s
    change ∑ p ∈ _, diskData z g j (f p * s) = _
    rw [← map_sum,← sub_eq_zero,← map_sub]
    apply fiber_zero full clean _ g
    intro p hp
    rw [map_sub,map_sum,sum_eq_single_of_mem p hp,map_mul,u p hp,one_mul,sub_self]
    intro q hq ne
    rw [map_mul,k q hq p hp ne.symm,zero_mul]
  refine ⟨_,splits,fun p hp a ha s => via_gauge v p a (fun t => v.abs (l p t))
    (by intro _ _; rw [map_add]; exact v.abs.add_le ..) (Real.exp_nonneg _) ?_ s⟩
  intro t m ht
  rcases lt_or_ge (∑ i, j i) m with h|h
  · rw [splits.localizes p hp _ (ht.box h),map_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg ..) (Real.exp_nonneg _)) (Real.exp_nonneg _)
  apply (abs_disk inside g j (f p * t)).trans
  apply (mul_le_mul_of_nonneg_right ((norm_mul ..).trans
    (mul_le_mul_of_nonneg_right (c p hp) (norm_nonneg ..))) (Real.exp_nonneg _)).trans
  rw [mul_comm _ (norm v t),mul_assoc,mul_assoc (norm v t),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg ..)
  apply Real.exp_le_exp.mpr
  have : (m:ℝ) ≤ ∑ i, (j i : ℝ) := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right this ha]

abbrev sheets (P : K → Pencil) := ∏ i, (P i).deg

theorem peers_card (clean : ∀ i, (P i).Clean (z i)) : (peers P z).card = sheets P := by
  rw [Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => card_fiber (clean i)

theorem disk_bound (full : ∀ i, (P i).IsFull)
    (clean : ∀ i, (P i).Clean (z i))
    (inside : Interior v z A) (hA : 1 ≤ A) (badge : Badge v (peers P z) A)
    {a b : ℝ} (ha : 0 ≤ a)
    {s : Sec P} (h : ∀ p ∈ peers P z, gauge v p a s ≤ Real.exp b)
    (g : Gens P) (j : K → ℕ) :
    v.abs (diskData z g j s) ≤
      Real.exp (b + (sheets P+5*A) + (∑ i, (j i : ℝ))*(6*A+a)) := by
  obtain ⟨l,splits,bound⟩ := branch_disk full clean inside hA badge g j
  rw [← splits.total]
  apply ((v.abs.sum_le ..).trans (sum_le_card_nsmul _ _ _ (fun p hp =>
    (bound p hp a ha s).trans
      (mul_le_mul_of_nonneg_right (h p hp) (Real.exp_nonneg _))))).trans
  rw [peers_card clean,nsmul_eq_mul,← Real.exp_add]
  apply (mul_le_mul_of_nonneg_right
    (show (sheets P:ℝ) ≤ Real.exp (sheets P) by linarith [Real.add_one_le_exp (sheets P)])
      (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  exact le_of_eq (congrArg _ (by ring))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
