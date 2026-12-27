module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Adapt

/-!
# Construction of adapted bases from special-fibre section orders
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open Finset PowerSeries Real

variable {F : Level} {P : Pencil}

/-- Order axioms needed from the reduction. -/
structure Starter (S : Spot F) (P : Pencil) (x : P.Point) where
  level : P.AtLevel F
  tame : Tame S P x
  /-- Degrees starting with this one. -/
  start : ℕ
  orders : ℕ → Finset ℕ
  loss : ℕ
  big : loss < S.step
  count {n} : start ≤ n → (orders n).card = Fintype.card (P.HMon n)
  bound {n j} : start ≤ n → j ∈ orders n → j ≤ n * P.deg
  low {n j} : start ≤ n → j + loss ≤ n * P.deg → j ∈ orders n
  top (N) : ∃ d ≥ N, d * P.deg ∈ orders d
  strip {d n j} : start ≤ d → start ≤ n → d * P.deg ∈ orders d →
    d * P.deg + j ∈ orders (d+n) → j ∈ orders n
  attain {n j} : start ≤ n → j ∈ orders n →
    ∃ s : P.USec, Here S n s ∧
      S.abs (coeff j (P.uExpansion x s)) = 1 ∧
      ∀ i < j, S.abs (coeff i (P.uExpansion x s)) < 1

namespace Starter

variable {S : Spot F} {x : P.Point} (A : Starter S P x) {n j r : ℕ}

/-- Kill an initial segment without touching residue class. -/
private lemma lift (hn : A.start ≤ n) (low : ∀ i < r, i ∈ A.orders n)
    (hj : j ∈ A.orders n) (hrj : r ≤ j) :
    ∃ s : P.USec, Here S n s ∧
      S.abs (coeff j (P.uExpansion x s)) = 1 ∧
      (∀ i < j, S.abs (coeff i (P.uExpansion x s)) < 1) ∧
      ∀ i < r, coeff i (P.uExpansion x s) = 0 := by
  induction r generalizing j with
  | zero =>
    obtain ⟨s,hs,h₁,h₂⟩ := A.attain hn hj
    exact ⟨s,hs,h₁,h₂, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    have low' : ∀ i < r, i ∈ A.orders n := fun i hi ↦ low i (by omega)
    obtain ⟨s,hs,u,h,v⟩ := ih low' hj (by omega)
    obtain ⟨t,ht,u',-,v'⟩ := ih low' (low r (by omega)) le_rfl
    let a := coeff r (P.uExpansion x s)
    let b := coeff r (P.uExpansion x t)
    let c := a * -b⁻¹
    have sa := hs.expansion A.tame
    have tb := ht.expansion A.tame
    have hc : S.OK c := (sa r).mul ((tb r).inv u').neg
    change S.abs b = 1 at u'
    have small : S.abs c < 1 := by
      rw [show c = a * -b⁻¹ from rfl, map_mul, AbsoluteValue.map_neg, map_inv₀, u', inv_one, mul_one]
      exact h r hrj
    have tiny i : S.abs (c * coeff i (P.uExpansion x t)) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right (S.abs.nonneg _) (tb i).2).trans_lt small
    refine ⟨_, hs.add (ht.smul hc), ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [map_add, map_smul, map_add, map_smul, smul_eq_mul,
        S.ultra.add_eq_left_of_lt S.abs.map_neg ((tiny j).trans_eq u.symm), u]
    · rw [map_add, map_smul, map_add, map_smul]
      exact (S.ultra ..).trans_lt (max_lt (h i hi) (tiny i))
    · rw [map_add, map_smul, map_add, map_smul]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
      · rw [v _ lt, v' _ lt, smul_zero, add_zero]
      · rw [eq]
        have ne : b ≠ 0 := fun e ↦ by rw [e,map_zero] at u'; exact zero_ne_one u'
        change a + a * -b⁻¹ * b = 0
        rw [mul_neg, neg_mul, mul_assoc, inv_mul_cancel₀ ne, mul_one, add_neg_cancel]

private lemma spike (hn : A.start ≤ n) (hj : j ∈ A.orders n) :
    ∃ s : P.USec, Spike S x n s j := by
  have bound := A.bound hn hj
  obtain ⟨s,hs,u,h',v⟩ := A.lift hn
    (r := j - A.loss) (fun i hi ↦ A.low hn (by omega)) hj (Nat.sub_le ..)
  have ok := hs.expansion A.tame
  obtain ⟨a,h₁,ha⟩ := hs.clear S.digits
  refine ⟨_, ha, fun β h hβ ↦ ?_⟩
  rw [map_smul]
  constructor
  · rw [map_smul, smul_eq_mul, map_mul, h₁,u,one_mul,sub_self,exp_zero]
  intro i ne
  rw [map_smul, smul_eq_mul, map_mul, h₁,one_mul]
  rcases lt_or_gt_of_ne ne with lt|gt
  · by_cases hi : i < j - A.loss
    · rw [v i hi, map_zero]; exact exp_pos _
    refine (S.digits.jump (ok i).1 (h' i lt)).trans_lt (exp_lt_exp.mpr ?_)
    have gap : (j : ℝ) ≤ i + A.loss := by exact_mod_cast show j ≤ i+A.loss by omega
    linarith [mul_le_mul_of_nonneg_left gap h.le, A.big,
      mul_le_mul_of_nonneg_right hβ.le (Nat.cast_nonneg (α := ℝ) A.loss)]
  · refine (ok i).2.trans_lt (one_lt_exp_iff.mpr (sub_pos.mpr ?_))
    exact mul_lt_mul_of_pos_left (by exact_mod_cast gt) h

variable {d : ℕ} {u e : P.USec} {box : Finset P.USec}

private lemma basket (d : ℕ) : ∃ box : Finset P.USec, 1 ∈ box ∧
    ∀ n, A.start ≤ n → n ≤ 2*d → ∀ j ∈ A.orders n, ∃ s ∈ box, Spike S x n s j := by
  classical
  let I := (n : Icc A.start (2*d)) × ↥(A.orders n.val)
  have (i : I) := A.spike (mem_Icc.mp i.1.prop).1 i.2.prop
  choose f hf using this
  refine ⟨insert 1 (univ.image f), mem_insert_self .., fun n hn hn' j hj ↦ ?_⟩
  let i : I := ⟨⟨n, mem_Icc.mpr ⟨hn,hn'⟩⟩, ⟨j,hj⟩⟩
  exact ⟨_, mem_insert_of_mem (mem_image_of_mem f (mem_univ i)), hf i⟩

private lemma produce
    (hd : A.start ≤ d) (hl : A.loss ≤ d*P.deg) (htop : d*P.deg ∈ A.orders d)
    (hu : Spike S x d u (d*P.deg)) (he : Spike S x d e 0)
    (quick : ∀ n, A.start ≤ n → n ≤ 2*d → ∀ j ∈ A.orders n, ∃ s ∈ box, Spike S x n s j)
    (k : ℕ) (hj : j ∈ A.orders ((k+1)*d)) :
    ∃ s, Spike S x ((k+1)*d) s j ∧ Powered F d u e box ((k+1)*d) s j := by
  induction k generalizing j with
  | zero =>
    rw [zero_add, one_mul] at hj ⊢
    obtain ⟨s,hbox,hs⟩ := quick d hd (by omega) j hj
    exact ⟨_, hs, 0, 0, d, by simp, by omega, by simpa using A.bound hd hj,
      s, hbox, hs.toClean, by simp⟩
  | succ k ih =>
    rcases lt_or_ge j (d*P.deg) with low | high
    · obtain ⟨s,hbox,hs⟩ := quick (2*d) (by omega) le_rfl j
        (A.low (by omega) (by rw [mul_assoc]; omega))
      rw [show (k+1+1)*d = k*d + 2*d from add_mul k 2 d]
      have sp := (he.pow A.level k).mul A.level hs
      rw [mul_zero, zero_add] at sp
      exact ⟨_, sp, 0, k, 2*d, by simp, le_rfl,
        by rw [zero_mul, zero_add, mul_assoc]; omega, s, hbox, hs.toClean, by simp⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
      rw [Nat.succ_mul (k+1), add_comm _ d] at hj ⊢
      obtain ⟨s,hs,q,r,c,eq,hc,h,t,hbox,ht,rfl⟩ := ih (A.strip hd
        (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) htop hj)
      refine ⟨_, hu.mul A.level hs, q+1, r, c, ?_, hc, ?_, t, hbox, ht, ?_⟩
      · rw [Nat.succ_mul q]; omega
      · rw [Nat.succ_mul q, add_comm (q*d), add_assoc, add_mul d]; omega
      · rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]

include A in
/-- Construction of adapted bases with a finite residual basket. -/
theorem adapt : Nonempty (Adapt S P x) := by
  obtain ⟨d,h,htop⟩ := A.top (A.start + A.loss + 1)
  have hd : A.start ≤ d := by omega
  have hl : A.loss ≤ d*P.deg := le_trans (by omega) (Nat.le_mul_of_pos_right d P.deg_pos)
  obtain ⟨u,hu⟩ := A.spike hd htop
  obtain ⟨e,he⟩ := A.spike hd (A.low (j := 0) hd (by simpa))
  obtain ⟨box,one,quick⟩ := A.basket d
  suffices ∀ n, d ∣ n → Nonempty (SpikeBasis S x d u e box n) from
    ⟨⟨A.level, A.tame, d, by omega, u, e, hu, he, box, fun hn ↦ (this _ hn).some⟩⟩
  rintro n ⟨k,rfl⟩
  rw [mul_comm d]
  cases k with
  | zero =>
    rw [zero_mul]
    have sp := he.pow A.level 0
    rw [zero_mul, zero_mul, pow_zero] at sp
    refine ⟨⟨fun _ ↦ 1, fun _ ↦ 0, ?_, fun _ ↦ sp, fun _ ↦ ?_⟩⟩
    · exact fun i j _ ↦ Subtype.ext
        (((P.weight_eq_zero _).mp i.property).trans ((P.weight_eq_zero _).mp j.property).symm)
    · exact ⟨0, 0, 0, by simp, Nat.zero_le _, Nat.zero_le _, 1, one, sp.toClean, by simp⟩
  | succ k =>
    let f : P.HMon ((k+1)*d) ≃ ↥(A.orders ((k+1)*d)) := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, A.count (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))])
    choose s hs hp using fun i ↦ A.produce hd hl htop hu he quick k (f i).prop
    exact ⟨⟨s, Subtype.val ∘ f, Subtype.val_injective.comp f.injective, hs, hp⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Starter
