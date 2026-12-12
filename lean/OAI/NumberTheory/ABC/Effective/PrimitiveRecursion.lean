module

public import OAI.NumberTheory.ABC.Effective.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Primitive recursiveness of the finite search

With mathlib's product and list encodings, the threshold, maximizing list,
exact power and dyadic approximation are all primitive recursive.
We compute the radical by a bounded product over prime divisors.
-/

public section

namespace OAI.NumberTheory.ABC.Effective

open Primrec

/-! ## Arithmetic -/

private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma primrec_dvd : PrimrecRel ((· ∣ ·) : ℕ → ℕ → Prop) :=
  (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).of_eq
    (fun _ => Nat.dvd_iff_mod_eq_zero.symm)

/-- Primitive recursiveness by bounded search for the greatest common divisor. -/
lemma primrec_gcd : Primrec₂ Nat.gcd := by
  have h : PrimrecRel fun (x : ℕ × ℕ) k => k ∣ x.1 ∧ k ∣ x.2 :=
    (primrec_dvd.comp snd (fst.comp fst)).and (primrec_dvd.comp snd (snd.comp fst))
  refine Primrec₂.mk ((nat_findGreatest (nat_add.comp fst snd) h).of_eq ?_)
  rintro ⟨a, b⟩
  change Nat.findGreatest (fun k => k ∣ a ∧ k ∣ b) (a + b) = _
  by_cases ha : a = 0
  · subst a
    rw [zero_add, Nat.gcd_zero_left]
    exact Nat.findGreatest_eq ⟨dvd_zero _, dvd_rfl⟩
  have ha' := Nat.pos_of_ne_zero ha
  rw [Nat.findGreatest_eq_iff]
  exact ⟨(Nat.gcd_le_left b ha').trans (Nat.le_add_right ..),
    fun _ => ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩,
    fun _ hlt _ hk => hlt.not_ge
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha') (Nat.dvd_gcd hk.1 hk.2))⟩

private lemma primrec_coprime : PrimrecRel Nat.Coprime :=
  Primrec.eq.comp (primrec_gcd.comp fst snd) (const 1)

lemma primrec_prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun (m n : ℕ) => m ∣ n → m = 1 :=
    ((primrec_dvd.comp fst snd).not.or (Primrec.eq.comp fst (const 1))).of_eq
      (fun _ => imp_iff_not_or.symm)
  exact ((nat_le.comp (const 2) Primrec.id).and (h.forall_lt.comp Primrec.id Primrec.id)).of_eq
    (fun _ => Nat.prime_def_lt.symm)

private lemma primrec_prod : Primrec (List.prod : List ℕ → ℕ) := by
  have h : Primrec₂ fun (_ : List ℕ) (x : ℕ × ℕ) => x.1 * x.2 :=
    nat_mul.comp (fst.comp snd) (snd.comp snd)
  exact (list_foldr Primrec.id (const 1) h).of_eq (fun _ => List.prod_eq_foldr.symm)

/-- Primitive recursive by bounded enumeration of candidate prime factors. -/
theorem primrec_radical : Primrec radical := by
  have h : PrimrecRel fun p n : ℕ => p.Prime ∧ p ∣ n ∧ n ≠ 0 :=
    (primrec_prime.comp fst).and
      ((primrec_dvd.comp fst snd).and (Primrec.eq.comp snd (const 0)).not)
  refine (primrec_prod.comp (h.listFilter.comp (list_range.comp succ) Primrec.id)).of_eq ?_
  intro n
  let l := (List.range (n + 1)).filter fun p => decide (p.Prime ∧ p ∣ n ∧ n ≠ 0)
  change l.prod = radical n
  have hn : l.Nodup := List.nodup_range.filter _
  have he : n.primeFactors = l.toFinset := by
    ext p
    simp only [List.mem_toFinset, l, List.mem_filter, List.mem_range, decide_eq_true_eq,
      ← Nat.mem_primeFactors]
    exact ⟨fun hp => ⟨Nat.lt_succ_iff.mpr (Nat.le_of_mem_primeFactors hp), hp⟩, And.right⟩
  rw [radical, he, List.prod_toFinset _ hn, List.map_id]

/-- Primitive recursive by a bounded search characterizing `Nat.nthRoot`. -/
lemma primrec_nthRoot : Primrec₂ Nat.nthRoot := by
  have h : PrimrecRel fun (x : ℕ × ℕ) k => k ^ x.1 ≤ x.2 :=
    nat_le.comp (primrec_pow.comp snd (fst.comp fst)) (snd.comp fst)
  refine Primrec₂.mk ((Primrec.ite (Primrec.eq.comp fst (const 0))
    (const 1) (nat_findGreatest snd h)).of_eq ?_)
  rintro ⟨n, a⟩
  change (if n = 0 then 1 else Nat.findGreatest (fun k => k ^ n ≤ a) a) = Nat.nthRoot n a
  split
  · rename_i hn
    rw [hn, Nat.nthRoot_zero_left]
  · rename_i hn
    have hpow : Nat.nthRoot n a ^ n ≤ a := (Nat.le_nthRoot_iff hn).mp le_rfl
    exact Nat.findGreatest_eq_iff.mpr
      ⟨(Nat.le_pow (Nat.pos_of_ne_zero hn)).trans hpow, fun _ => hpow,
        fun _ hlt _ hk => hlt.not_ge ((Nat.le_nthRoot_iff hn).mpr hk)⟩

/-! ## Candidate list -/

theorem primrec_threshold : Primrec₂ threshold := by
  have hnum : Primrec fun x : ℕ × ℕ => 64000 * (x.2 + 2 * x.1) :=
    nat_mul.comp (const 64000) (nat_add.comp snd (nat_mul.comp (const 2) fst))
  have h : Primrec fun x : ℕ × ℕ => (64000 * (x.2 + 2 * x.1) + x.1 - 1) / x.1 :=
    nat_div.comp (nat_sub.comp (nat_add.comp hnum fst) (const 1)) fst
  have hs := primrec_pow.comp (const 2) h
  have hk := primrec_pow.comp (const 2) (primrec_pow.comp hs (const 50))
  have hh := primrec_pow.comp (const 2) (primrec_pow.comp hk (const 3))
  exact primrec_pow.comp (const 3) hh

lemma primrec_admissible : PrimrecPred Admissible := by
  refine (nat_lt.comp (const 0) fst).and ?_
  refine (nat_lt.comp (const 0) (fst.comp snd)).and ?_
  exact (Primrec.eq.comp (nat_add.comp fst (fst.comp snd)) (snd.comp snd)).and
    (primrec_coprime.comp fst (fst.comp snd))

lemma primrec_candidates : Primrec candidates := by
  have hcheck : PrimrecRel fun t n => Admissible t ∧ t.2.2 < n :=
    (primrec_admissible.comp fst).and (nat_lt.comp (snd.comp (snd.comp fst)) snd)
  have hmk : Primrec₂ fun x : ℕ × ℕ => fun b => (x.2, b, x.2 + b) :=
    (snd.comp fst).pair (snd.pair (nat_add.comp (snd.comp fst) snd))
  have hmap : Primrec₂ fun n a => (List.range n).map fun b => (a, b, a + b) :=
    list_map (list_range.comp fst) hmk
  exact hcheck.listFilter.comp (list_flatMap list_range hmap) Primrec.id

/-! ## Pairwise comparison and search -/

section

variable {α : Type} [Primcodable α]

lemma primrec_powerCode {p q : α → ℕ} {t : α → RawTriple}
    (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) :
    Primrec fun x => powerCode (p x) (q x) (t x) := by
  have hc := snd.comp (snd.comp ht)
  have hab := nat_mul.comp (fst.comp ht) (fst.comp (snd.comp ht))
  have hr := primrec_radical.comp (nat_mul.comp hab hc)
  exact (primrec_pow.comp hc hq).pair (primrec_pow.comp hr (nat_add.comp hp hq))

lemma primrec_compareLE {p q : α → ℕ} {t u : α → RawTriple}
    (hp : Primrec p) (hq : Primrec q) (ht : Primrec t) (hu : Primrec u) :
    Primrec fun i => compareLE (p i) (q i) (t i) (u i) := by
  have hx := primrec_powerCode hp hq ht
  have hy := primrec_powerCode hp hq hu
  exact (nat_le.comp (nat_mul.comp (fst.comp hx) (snd.comp hy))
    (nat_mul.comp (fst.comp hy) (snd.comp hx))).decide

/-- Filter a list to elements satisfying an all-pairs condition. -/
private lemma primrec_filter_all {β : Type} [Primcodable β] {cs : α → List β}
    {test : α → β → β → Bool} (hc : Primrec cs)
    (ht : Primrec fun z : β × (β × α) => test z.2.2 z.1 z.2.1) :
    Primrec fun x => (cs x).filter (fun t => (cs x).all (fun u => test x u t)) := by
  have h₁ : PrimrecRel fun u (y : β × α) => test y.2 u y.1 = true :=
    Primrec.eq.comp ht (const true)
  have h₂ : PrimrecRel fun t x => (cs x).all (fun u => test x u t) = true :=
    (h₁.forall_mem_list.comp (hc.comp snd) Primrec.id).of_eq
      (fun _ => List.all_eq_true.symm)
  simpa only [id_eq, Bool.decide_eq_true] using h₂.listFilter.comp hc Primrec.id

end

/-- Computability of the list of all winners. -/
theorem primrec_winners : Primrec₂ winners := by
  refine primrec_filter_all (test := fun x : ℕ × ℕ => compareLE x.1 x.2)
    (primrec_candidates.comp (primrec_threshold.comp fst snd)) ?_
  exact primrec_compareLE (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)) fst (fst.comp snd)

/-! ## Optimal value and decoder -/

theorem primrec_maximumPower : Primrec₂ maximumPower := by
  have hh : Primrec fun l : List RawTriple => l.headD (1, 1, 2) := by
    simp only [List.headD_eq_head?_getD]
    exact option_getD.comp list_head? (const _)
  exact primrec_powerCode fst snd (hh.comp (primrec_winners.comp fst snd))

theorem primrec_dyadic :
    Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2) := by
  have hu : Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => (2 ^ x.2.2) ^ x.1) :=
    primrec_pow.comp (primrec_pow.comp (const 2) (snd.comp snd)) fst
  exact primrec_nthRoot.comp fst (nat_div.comp
    (nat_mul.comp (fst.comp (fst.comp snd)) hu) (snd.comp (fst.comp snd)))

end OAI.NumberTheory.ABC.Effective
