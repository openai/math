module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Eliminate

/-!
# Divisibility ledger for twist ropes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial UniqueFactorizationMonoid

variable {μ : Type}

local instance barNormalize : StrongNormalizationMonoid (Poly μ) :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

open Classical

def Seed (q : Poly μ) := Prime q ∧ normalize q = q

def freq (q f : Poly μ) := (normalizedFactors f).count q

def density (q : Poly μ) (t : Tw μ) : ℝ := bill (fun f => freq q f) t

variable {q f g : Poly μ} {n : ℕ} {t : Tw μ}

lemma freq_pos : 0 < freq q f ↔ q ∈ normalizedFactors f :=
  Multiset.count_pos

lemma seed_of_pos (hm : 0 < freq q f) : Seed q :=
  ⟨prime_of_normalized_factor _ (freq_pos.mp hm),
    normalize_normalized_factor _ (freq_pos.mp hm)⟩

lemma freq_mul (q : Poly μ) (hf : f ≠ 0) (hg : g ≠ 0) :
    freq q (f*g) = freq q f + freq q g := by simp [freq,normalizedFactors_mul hf hg]

lemma freq_pow (q f : Poly μ) (n : ℕ) : freq q (f^n) = n * freq q f := by
  simp [freq,normalizedFactors_pow,Multiset.count_nsmul]

lemma dvd_freq (hf : f ≠ 0) (hg : g ≠ 0) :
    f ∣ g ↔ ∀ q, freq q f ≤ freq q g := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hf hg,Multiset.le_iff_count]; rfl

lemma Seed.self (h : Seed q) (p : Poly μ) : freq p q = if p = q then 1 else 0 := by
  rw [freq,normalizedFactors_irreducible h.1.irreducible,h.2]
  by_cases e : p = q <;> simp [e]

lemma Seed.pow_dvd (h : Seed q) (hf : f ≠ 0) (k : ℕ) :
    q ^ k ∣ f ↔ k ≤ freq q f := by
  rw [dvd_freq (pow_ne_zero _ h.1.ne_zero) hf]
  simp_rw [freq_pow,h.self]
  constructor
  · intro hn; simpa using hn q
  · intro hn p
    split
    · subst p; simpa
    · simp

lemma density_nonneg (q : Poly μ) (t : Tw μ) : 0 ≤ density q t :=
  bill_nonneg (fun _ => Nat.cast_nonneg _) _

lemma freq_rope (h : GoodIndex n t) (q : Poly μ) :
    (freq q (rope n t) : ℝ) = n.factorial * density q t := by
  unfold density
  induction t using Multiset.induction_on with
  | empty => rw [rope_zero,bill_zero]; simp [freq]
  | @cons g t ih =>
    rw [rope_cons,freq_mul q (pow_ne_zero _ g.good.2) (rope_ne _ _),freq_pow,
      Nat.cast_add,Nat.cast_mul,ih (fun f hf => h f (by simp [hf])),h g (by simp),bill_cons]
    ring

lemma freq_rope_pos (h : GoodIndex n t) :
    0 < freq q (rope n t) ↔ 0 < density q t := by
  rw [← Nat.cast_pos (α := ℝ),freq_rope h,
    mul_pos_iff_of_pos_left (by exact_mod_cast Nat.factorial_pos n)]

lemma density_seed (h : 0 < density q t) : Seed q := by
  obtain ⟨n,hn⟩ := (eventually_goodIndex t).exists
  exact seed_of_pos ((freq_rope_pos hn).mpr h)

lemma density_finite (t : Tw μ) : Set.Finite {q | 0 < density q t} := by
  obtain ⟨n,hn⟩ := (eventually_goodIndex t).exists
  refine (normalizedFactors (rope n t)).toFinset.finite_toSet.subset ?_
  exact fun q h => Multiset.mem_toFinset.mpr (freq_pos.mp ((freq_rope_pos hn).mpr h))

namespace Case

variable (C : Case μ)

lemma freq_M (q : Poly μ) (hn : GoodIndex n C.twistSmall) :
    (freq q (C.M n) : ℝ) = n.factorial * ((1-(C.l.r:ℝ)) * density q C.t) := by
  rw [M,freq_rope hn,density,twistSmall,bill_ease,density]

lemma factor_check
    (h : ∀ q, 0 < density q C.t →
      C.Checks (fun n f => q ^ freq q (C.M n) ∣ f)) :
    C.DivLock := by
  let := (density_finite C.t).fintype
  refine ((checks_all (fun q : {q | 0 < density q C.t} => h q q.2)).and
    (C.checks_eventually (eventually_goodIndex C.twistSmall))).mono ?_
  rintro n f ⟨hf,hn⟩
  by_cases nz : f = 0
  · simp [nz]
  rw [dvd_freq (show C.M n ≠ 0 from rope_ne _ _) nz]
  intro q
  rcases (density_nonneg q C.t).eq_or_lt with e|p
  · have := C.freq_M q hn
    rw [← e,mul_zero,mul_zero,Nat.cast_eq_zero] at this
    rw [this]; exact Nat.zero_le _
  · exact ((density_seed p).pow_dvd nz _).mp (hf ⟨q,p⟩)

end Case

variable [Fintype μ] {y : μ} {x : μ → K} {c : ℝ}

lemma Seed.axis (h : Seed q) : ∃ y, 0 < width q y := by
  by_contra! low
  have e : C (eval 0 q) = q := by
    rw [← patch_all]
    exact patch_eq_of_free _ (fun i _ => le_antisymm (low i) (width_nonneg _ _))
  have nz : eval 0 q ≠ 0 := by
    intro z; rw [z,map_zero] at e; exact h.1.ne_zero e.symm
  apply h.1.not_isUnit
  exact e ▸ ((isUnit_iff_ne_zero.mpr nz).map C)

lemma Puncture.claim (hx : Puncture x y q) (hq : Seed q)
    (hf : f ≠ 0) (h : width f y ≤ c) :
    freq q f * deep x (pointy y c) q ≤ - stinger x y c f := by
  let k := freq q f
  have d : q ^ k ∣ f := (hq.pow_dvd hf k).mpr le_rfl
  have hc := pointy_nonneg y ((width_nonneg f y).trans h)
  rw [stinger,neg_neg]
  apply le_min
  · refine (mul_le_mul_of_nonneg_left (hx.upper c) (Nat.cast_nonneg k)).trans ?_
    rw [← width_pow]
    exact (width_dvd hf d _).trans h
  · rw [← deep_pow _ _ hq.1.ne_zero,← high_iff hf]
    exact high_deep.of_dvd hc d

lemma Puncture.claim_total (hx : Puncture x y q) (hq : Seed q)
    (h : ∀ g ∈ t, width g.f y ≤ c) :
    density q t * deep x (pointy y c) q ≤ -bill (stinger x y c) t := by
  unfold density
  induction t using Multiset.induction_on with
  | empty => simp [bill_zero]
  | @cons g t ih =>
    rw [bill_cons,bill_cons,neg_add,add_mul,mul_assoc,← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.claim hq g.good.2 (h _ (by simp)))
      (ratio_nonneg g)) (ih (fun g' hg => h _ (by simp [hg])))

namespace Case

variable (C : Case μ)

lemma checks_target (pos : 0 < density q C.t)
    (hc : 1 ≤ c) (h : ∀ g ∈ C.t, width g.f y ≤ c)
    (hx : Target q y x) {η : ℝ} (hη : η < C.l.r * density q C.t) :
    C.Checks (fun n f => High x (pointy y c)
      (n.factorial * η + freq q (C.M n) * deep x (pointy y c) q) f) := by
  let a := η + (1-(C.l.r:ℝ)) * density q C.t * deep x (pointy y c) q
  have ha : a < -bill (stinger x y c) C.t := by
    refine lt_of_lt_of_le ?_ (hx.1.claim_total (density_seed pos) h)
    have surplus := le_mul_of_one_le_right (mul_nonneg C.l.rpos.le pos.le) (hx.1.lower hc)
    dsimp [a]; linarith
  refine ((C.checks_spear hx.2 (zero_le_one.trans hc) ha).and
    (C.checks_eventually (eventually_goodIndex C.twistSmall))).mono ?_
  rintro n f ⟨hf,hn⟩
  rw [C.freq_M q hn,mul_assoc,← mul_add]
  exact hf

theorem divLock : C.DivLock := by
  apply C.factor_check
  intro q pos
  have hq := density_seed pos
  obtain ⟨y,hy⟩ := hq.axis
  obtain ⟨η,hη,slack⟩ := exists_between (mul_pos C.l.rpos pos)
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => max (width q i) (C.a i))).bddAbove
  have bq : Small q B := fun i => (le_max_left ..).trans (hB (Set.mem_range_self i))
  have ba (i) : C.a i ≤ B := (le_max_right ..).trans (hB (Set.mem_range_self i))
  obtain ⟨b,hb⟩ := (C.t.toFinset.finite_toSet.image (fun g => width g.f y)).bddAbove
  obtain ⟨c,hc⟩ := exists_gt (max 1 (max B b))
  have highc := (le_max_left ..).trans hc.le
  have cq : width q y < c :=
    (bq y).trans_lt ((le_max_left ..).trans_lt ((le_max_right ..).trans_lt hc))
  have ct (g) (hg : g ∈ C.t) : width g.f y ≤ c :=
    (show _ ≤ b from hb ⟨g,Multiset.mem_toFinset.mpr hg,rfl⟩).trans
      ((le_max_right ..).trans ((le_max_right ..).trans hc.le))
  obtain ⟨s,hs,force⟩ := power_targets hq.1 hy bq cq highc hη
  refine ((checks_all (fun x : s =>
    C.checks_target pos highc ct (hs _ x.2) slack)).and checks_rect).mono ?_
  rintro n f ⟨hf,hr⟩
  by_cases nz : f = 0
  · simp [nz]
  have scale : (1:ℝ) ≤ n.factorial := by
    exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos _)
  refine force scale _ ?_ (fun x hx => hf ⟨x,hx⟩)
  intro i
  obtain ⟨e,he,eq⟩ := width_attain nz i
  rw [← eq]
  exact (hr _ he i).2.le.trans (mul_le_mul_of_nonneg_left (ba i) (Nat.cast_nonneg _))

end Case

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
