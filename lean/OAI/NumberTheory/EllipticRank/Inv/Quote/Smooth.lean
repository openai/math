module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
public import OAI.NumberTheory.EllipticRank.Inv.Pay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open scoped BigOperators

variable {P : Palette}

/-- Smoothing setup: cost function on bags (free commutative monoid),
with bounded increments in working range. Also a target workload: k copies of one bag. -/
structure Window (P : Palette) (ι : Type*) [Fintype ι] where
  cost : Multiset ι → ℝ
  zero : cost 0 = 0
  lip (s : Multiset ι) (i : ι) (size : s.card ≤ P.s.T ^ 60) :
    |cost (s + {i}) - cost s| ≤ (P.s.M : ℝ) ^ 24
  card : Fintype.card ι ≤ P.s.M ^ 3
  ray : Multiset ι
  size : ray.card ≤ 2 * P.s.T
  k : ℕ
  lo : P.s.T ^ 12 ≤ k
  hi : k ≤ P.s.T ^ 30

namespace Window

variable {ι : Type*} [Fintype ι]
variable (w : Window P ι)

def width (P : Palette) := P.s.T ^ 7

/-- Noise: multiplicity from 0 to width−1 per generator. -/
abbrev Box (P : Palette) (ι : Type*) := ι → Fin (width P)

instance : NeZero (width P) := ⟨(show 0 < width P by unfold width; pay).ne'⟩
instance : NeZero w.k := ⟨(show 0 < w.k by pay [w.lo]).ne'⟩

/-- Ray multiplicity 0 through k−1, and noise. -/
abbrev Spin := Fin w.k × Box P ι

def noise (b : Box P ι) : Multiset ι :=
  ∑ i, (b i).val • ({i} : Multiset ι)

theorem noise_count (b : Box P ι) :
    (noise b).card ≤ Fintype.card ι * width P := by
  simp [noise]

  exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (b i).isLt.le)).trans (by simp)

theorem noise_update [DecidableEq ι] (b : Box P ι) (i : ι) (j) :
    noise (Function.update b i j) = noise (Function.update b i 0) + j.val • ({i} : Multiset ι) := by
  unfold noise
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  conv => rhs; lhs; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self,Function.update_self,Fin.val_zero,zero_smul,add_zero]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun k h => by
    rw [Function.update_of_ne (Finset.mem_erase.mp h).1,Function.update_of_ne (Finset.mem_erase.mp h).1]))

include w in
theorem noise_bound (b : Box P ι) : (noise b).card ≤ P.s.T ^ 8 := by
  refine (noise_count b).trans ?_
  unfold width
  pay [w.card]

theorem ray_bound {m} (h : m ≤ w.k) :
    (m • w.ray).card ≤ P.s.T ^ 33 := by
  rw [Multiset.card_nsmul]
  pay (products := 2) [h.trans w.hi,w.size]

/-- Resulting background (warm-up) bag. -/
def back (t : w.Spin) : Multiset ι := noise t.2 + t.1.val • w.ray

theorem back_bound (t : w.Spin) : (w.back t).card ≤ P.s.T ^ 34 := by
  rw [back,Multiset.card_add]
  pay [w.noise_bound t.2,w.ray_bound t.1.isLt.le]

variable [DecidableEq ι]

/-- A bounded function's average over warmups changes little when
translating by a generator.
Resample one box coordinate and telescope there. -/
theorem shift (f : Multiset ι → ℝ)
    (hf : ∀ s, s.card ≤ P.s.T ^ 40 → |f s| ≤ (P.s.M : ℝ) ^ 24)
    (j : ι) :
    |𝔼 t, (f (w.back t + {j}) - f (w.back t))| ≤ 1 / (P.s.T : ℝ)^6 := by
  rw [expect_prod]
  apply abs_expect_bound; intro m
  rw [expect_update _ j]
  apply abs_expect_bound; intro b
  let s := w.back (m, Function.update b j 0)
  have e (a) : w.back (m, Function.update b j a) = s + a.val • ({j} : Multiset ι) := by
    dsimp [s,back]
    rw [noise_update b j a]; ac_rfl
  simp only [e,add_assoc, ← succ_nsmul]
  have step := expect_delta (width P) (fun n => f (s + n • {j}))
  have fs := w.back_bound (m,Function.update b j 0)
  have bound {n} (h : n ≤ width P) : |f (s + n • {j})| ≤ (P.s.M : ℝ) ^ 24 := by
    apply hf
    rw [Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,mul_one]
    change s.card ≤ _ at fs
    pay [fs,h] unfold [width]
  pay [step,bound (Nat.zero_le _),bound le_rfl] unfold [width]

/-- Average marginal cost. -/
def marg (s : Multiset ι) : ℝ :=
  𝔼 t, (w.cost (w.back t + s) - w.cost (w.back t))

theorem marg_zero : w.marg 0 = 0 := by simp [marg]

/-- Adding one generator to short bag: apply shift repeatedly on generator cost increment. -/
theorem step (i : ι) {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg (s + {i}) - w.marg s - w.marg {i}| ≤ s.card / (P.s.T : ℝ)^6 := by
  induction s using Multiset.induction with
  | empty => simp [w.marg_zero]
  | cons j s ih =>
    rw [Multiset.card_cons] at h ⊢
    have add (r : Multiset ι) :
        w.marg (r + {i}) - w.marg r =
          𝔼 t, (w.cost (w.back t + r + {i}) - w.cost (w.back t + r)) := by
      simp [marg, Finset.expect_sub_distrib, add_assoc]
    have hstep :
        |(w.marg (j ::ₘ s + {i}) - w.marg (j ::ₘ s)) -
          (w.marg (s + {i}) - w.marg s)| ≤ 1 / (P.s.T : ℝ)^6 := by
      rw [add,add, ← Finset.expect_sub_distrib, ← Multiset.singleton_add]
      simp only [← add_assoc]
      apply w.shift (fun r => w.cost (r + s + {i}) - w.cost (r + s))
      intro r hr
      apply w.lip
      rw [Multiset.card_add]
      pay [h,hr]
    pay [hstep,ih (by omega)]

theorem linearize {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg s - (s.map fun i => w.marg {i}).sum| ≤ s.card / (P.s.T : ℝ)^4 := by
  induction s using Multiset.induction with
  | empty => simp [w.marg_zero]
  | cons j s ih =>
    rw [Multiset.card_cons] at h ⊢

    rw [Multiset.map_cons,Multiset.sum_cons,← Multiset.singleton_add,add_comm _ s]
    have b : s.card ≤ 2 * P.s.T := by omega
    pay [b,ih b,w.step j b]

/-- Near additivity on short bags. -/
theorem additive {s : Multiset ι} (h : s.card ≤ 2 * P.s.T) :
    |w.marg s - (s.map fun i => w.marg {i}).sum| ≤ 2 / (P.s.T : ℝ)^3 :=
  (w.linearize h).trans (by pay [h])

omit [DecidableEq ι] in
theorem lip_many (s t : Multiset ι) (h : s.card + t.card ≤ P.s.T ^ 60) :
    |w.cost (s + t) - w.cost t| ≤ s.card * (P.s.M : ℝ)^24 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.card_cons] at h ⊢
    rw [← Multiset.singleton_add,add_assoc,add_comm _ (s+t)]
    pay [ih (by omega),w.lip (s+t) i (by rw [Multiset.card_add]; omega)]

omit [DecidableEq ι] in
theorem lip_noise (b : Box P ι) (t : Multiset ι) (ht : t.card ≤ P.s.T ^ 33) :
    |w.cost (noise b + t) - w.cost t| ≤ (P.s.T : ℝ)^9 :=
  (w.lip_many _ _ (by pay [ht,w.noise_bound b])).trans (by pay [w.noise_bound b])

/-- Telescope along ray; endpoint noise costs small compared with k. -/
theorem telescope :
    |w.k * w.marg w.ray - w.cost (w.k • w.ray)| ≤ 2 * (P.s.T : ℝ)^9 := by
  rw [marg,expect_prod,Finset.expect_comm,Finset.mul_expect,
    ← Finset.expect_const (s := Finset.univ (α := Box P ι)) Finset.univ_nonempty
      (w.cost (w.k • w.ray)), ← Finset.expect_sub_distrib]
  apply abs_expect_bound; intro b
  simp only [back,add_assoc,← succ_nsmul]
  rw [expect_delta _ (fun n => w.cost (noise b + n • w.ray)),zero_smul]
  pay [w.lip_noise b _ (w.ray_bound le_rfl),w.lip_noise b 0 (by simp),w.zero]

/-- The linear prediction over the full run. -/
theorem batch :
    |w.k * (w.ray.map fun i => w.marg {i}).sum - w.cost (w.k • w.ray)| ≤
      w.k / (P.s.T : ℝ)^2 := by
  pay (products := 2) [w.telescope,w.additive w.size,w.lo]

end Window
end OAI.NumberTheory.EllipticRank.Inv.Palette
