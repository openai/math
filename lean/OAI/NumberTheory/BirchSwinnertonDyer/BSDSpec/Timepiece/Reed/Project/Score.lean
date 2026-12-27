module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Border
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window

/-! Translating tube Gauss indexing to Reed tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Project

open BSD Common.Hodge P3 Jump Marker

variable {p : Nat.Primes} {ι M : Type}

def marks (κ : Marker → M) (a : ι → Ori) (i) := κ (a i).marker

lemma injective_marks {κ : Marker → M} (hκ : Function.Injective κ)
    {a : ι → Ori} (ha : Independent a) :
    Function.Injective (marks κ a) := hκ.comp ha

section
variable [Finite ι]

def score (κ : Marker → M) (a : ι → Ori) (g : Jump.Gauss p ι) :
    Test (Cp p) M where
  balls := Function.extend (marks κ a) (fun i => discBall (a i).rev (g.disc i))
    (fun _ => .unit)
  finite := (Set.finite_range (marks κ a)).subset (by
    intro μ h
    by_contra he
    exact h (Function.extend_apply' _ _ _ he))
  cost := g.b + ∑ᶠ i, (a i).aperture * (g.disc i).e

lemma score_on (κ : Marker → M) (a : ι → Ori) (g : Jump.Gauss p ι) :
    (score κ a g).On (marks κ a) := by
  intro μ h
  by_contra he
  apply h
  simp only [score, Function.extend_apply' _ _ _ he]

lemma score_ball {κ : Marker → M} {a : ι → Ori} (ha : Function.Injective (marks κ a))
    (g : Jump.Gauss p ι) (i) :
    (score κ a g).balls (marks κ a i) = discBall (a i).rev (g.disc i) :=
  by simp only [score, ha.extend_apply]

lemma score_off {κ : Marker → M} {a : ι → Ori} (g : Jump.Gauss p ι)
    {μ} (h : μ ∉ Set.range (marks κ a)) :
    (score κ a g).balls μ = .unit :=
  of_not_not fun h' => h (score_on κ a g h')

end

lemma price [Fintype ι] (κ : Marker → M) (a : ι → Ori) (g : Jump.Gauss p ι) :
    (score κ a g).cost = g.price a := by
  simp only [score, finsum_eq_sum_of_fintype, Jump.Gauss.price]

lemma test_ext {S T : Test (Cp p) M} (h : S.cost = T.cost)
    (e : ∀ μ, S.balls μ = T.balls μ) : S = T := by
  replace e := funext e
  cases S; cases T; simp_all

lemma score_eq [Fintype ι] {κ : Marker → M} {a : ι → Ori}
    (ha : Function.Injective (marks κ a))
    {g : Jump.Gauss p ι} {T : Test (Cp p) M} (h : g.price a = T.cost)
    (hT : T.On (marks κ a))
    (e : ∀ i, discBall (a i).rev (g.disc i) = T.balls (marks κ a i)) :
    score κ a g = T := by
  refine test_ext ((price ..).trans h) fun μ => ?_
  by_cases hx : μ ∈ Set.range (marks κ a)
  · obtain ⟨i, rfl⟩ := hx
    rw [score_ball ha, e]
  · rw [score_off _ hx]
    symm
    by_contra he
    exact hx (hT he)

lemma exact_width (u : Filter ℕ) (h : ∀ n : ℕ, 0 < n → ∀ᶠ k in u, n ∣ k)
    [Finite ι] (a : ι → Ori) :
    ∀ᶠ k : ℕ in u, ∀ i, (⌊(k : ℝ) * (a i).aperture⌋₊ : ℝ) = k * (a i).aperture := by
  refine eventually_all.mpr fun i => ?_
  let x := (a i).marker.width
  filter_upwards [h x.den x.den_pos]
  rintro _ ⟨k, rfl⟩
  have eq : (x.den : ℝ) * (a i).aperture = (x.num.toNat : ℝ) := by
    change (x.den : ℝ) * (x : ℝ) = _
    rw [← Int.cast_natCast x.num.toNat,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr (a i).marker.pos.le)]
    exact_mod_cast x.den_mul_eq_num
  rw [Nat.cast_mul, mul_comm _ (k : ℝ), mul_assoc, eq, ← Nat.cast_mul, Nat.floor_natCast]

section Disc

def lowerDisc (c : Cp p) (hc : ‖c‖ ≤ 1) (r : ℝ) (hr : 0 ≤ r) : Disc p :=
  ⟨false, c, r, 0, hc, hr, by simp, by simp⟩

def upperDisc (p : Nat.Primes) (r : ℝ) (hr : 0 < r) : Disc p :=
  ⟨true, 0, r, r, by simp, hr.le, by simp, fun _ => ⟨hr.le, Or.inr ⟨by simp, rfl⟩⟩⟩

theorem lower_region (c : Cp p) (hc r hr z) :
    z ∈ (lowerDisc c hc r hr).region ↔ ↑r ≤ valp p (z-c) := by
  simp [lowerDisc, Disc.region, Disc.den, Disc.num]

theorem upper_region (p : Nat.Primes) (r hr z) :
    z ∈ (upperDisc p r hr).region ↔ ↑(-r) ≤ valp p z := by
  simp [upperDisc, Disc.region, Disc.den, Disc.num]

theorem disc_nonempty (d : Disc p) : d.region.Nonempty := by
  cases h : d.rev with
  | false =>
    exact ⟨d.c, by simp [Disc.region, h, Disc.den, Disc.num, d.forward h]⟩
  | true =>
    rcases (d.backward h).2 with ⟨hv, _⟩ | ⟨_, he⟩
    · have hc : d.c ≠ 0 := by
        intro hz
        simp [hz] at hv
      refine ⟨d.c⁻¹, ?_⟩
      simp only [Disc.region, h, Disc.den, Disc.num, _root_.Set.mem_ofPred_eq, ↓reduceIte]
      constructor
      · rw [AddValuation.map_inv, hv]; exact le_rfl
      · simp [hc]
    · exact ⟨0, by simp [Disc.region, h, Disc.den, Disc.num, he]⟩

end Disc

def unitDisc (p : Nat.Primes) (u : Bool) : Disc p :=
  ⟨u, 0, 0, 0, by simp, le_rfl, fun _ => rfl,
    fun _ => ⟨le_rfl, Or.inr ⟨by simp, rfl⟩⟩⟩

theorem unit_region (p : Nat.Primes) (u z) :
    z ∈ (unitDisc p u).region ↔ ‖z‖ ≤ 1 := by
  cases u <;> simp [unitDisc, Disc.region, Disc.num, Disc.den, valp_nonneg]

lemma unit_ball (u : Bool) :
    discBall u (unitDisc p u) = .unit := by cases u <;> rfl

lemma score_unit [Finite ι] {κ : Marker → M} {a : ι → Ori}
    (ha : Function.Injective (marks κ a)) (d : ℝ) :
    ∃ g : Jump.Gauss p ι, g.q = ({x | ∀ i, ‖x i‖ ≤ 1}, d) ∧
      score κ a g = .tail d := by
  let := Fintype.ofFinite ι
  refine ⟨⟨fun i => unitDisc p (a i).rev, d⟩, ?_, score_eq ha ?_ ?_ ?_⟩
  · simp [Jump.Gauss.q, polydisc, unit_region]
  · simp [Jump.Gauss.price, Test.tail, unitDisc]
  · simp [Test.On, Test.tail]
  · intro i; exact unit_ball _

section Extend
variable {β : Type} (e : ι → β) (b : β → Ori)

def pad (g : Jump.Gauss p ι) : Jump.Gauss p β :=
  ⟨Function.extend e g.disc (fun j => unitDisc p (b j).rev), g.b⟩

variable (he : Function.Injective e)
include he

lemma pad_challenge (g : Jump.Gauss p ι) :
    (pad e b g).q = Challenge.extend e g.q := by
  refine Prod.ext ?_ rfl
  ext x
  simp only [pad, Jump.Gauss.q, polydisc, Challenge.extend, _root_.Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨fun i => ?_, fun j hj => ?_⟩, fun ⟨h, h'⟩ j => ?_⟩
  · simpa only [he.extend_apply, Function.comp_apply] using h (e i)
  · simpa only [Function.extend_apply' _ _ _ hj, unit_region] using h j
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [he.extend_apply]
      exact h i
    · rw [Function.extend_apply' _ _ _ hj, unit_region]
      exact h' j hj

theorem witness_pad {q : Challenge p ι} {g : Jump.Gauss p β}
    (h : g.q ≤ Challenge.extend e q) :
    ∃ g' : Jump.Gauss p ι, g'.q ≤ q ∧ g.q ≤ (pad e b g').q := by
  let g' : Jump.Gauss p ι := ⟨g.disc ∘ e, g.b⟩
  refine ⟨g', ⟨fun x hx => ?_, h.2⟩, ?_⟩
  · choose z hz using fun j => disc_nonempty (g.disc j)
    have hm : Function.extend e x z ∈ g.q.1 := by
      intro j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [he.extend_apply]; exact hx i
      · rw [Function.extend_apply' _ _ _ hj]; exact hz j
    have r : _ ∘ e ∈ q.1 := (h.1 hm).1
    simpa [Function.comp_def, he.extend_apply] using r
  · rw [pad_challenge e b he]
    exact ⟨fun x hx => ⟨fun i => hx (e i), (h.1 hx).2⟩, le_rfl⟩

lemma score_pad [Finite ι] [Finite β] {κ : Marker → M}
    (hb : Function.Injective (marks κ b)) (g : Jump.Gauss p ι) :
    score κ b (pad e b g) = score κ (b ∘ e) g := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite β
  apply score_eq hb
  · rw [price, Jump.Gauss.price, Jump.Gauss.price]
    simp only [pad]
    congr 1
    symm
    apply Fintype.sum_of_injective e he
    · intro j hj
      simp [Function.extend_apply' _ _ _ hj, unitDisc]
    · simp [he.extend_apply]
  · intro μ h
    obtain ⟨i, rfl⟩ := score_on _ _ _ h
    exact ⟨e i, rfl⟩
  · intro j
    simp only [pad]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [he.extend_apply]
      have ha : Function.Injective (marks κ (b ∘ e)) := hb.comp he
      exact (score_ball ha g i).symm
    · have h : marks κ b j ∉ Set.range (marks κ (b ∘ e)) := by
        rintro ⟨i, eq⟩
        exact hj ⟨i, hb eq⟩
      rw [Function.extend_apply' _ _ _ hj, unit_ball, score_off _ h]

end Extend

section spike
variable [DecidableEq ι] (a : ι → Ori) (i : ι) (d : Disc p)

def spike (b : ℝ) : Jump.Gauss p ι :=
  ⟨fun j => if j = i then d else unitDisc p (a j).rev, b⟩

theorem spike_q (b) :
    (spike a i d b).q = ({x | (∀ j ≠ i, ‖x j‖ ≤ 1) ∧ x i ∈ d.region}, b) := by
  refine Prod.ext ?_ rfl
  ext x
  simp only [Jump.Gauss.q, polydisc, spike, _root_.Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨fun j hj => ?_, ?_⟩, fun h j => ?_⟩
  · simpa [hj, unit_region] using h j
  · simpa using h i
  · split
    · subst j; exact h.2
    · rw [unit_region]; exact h.1 j ‹_›

lemma score_spike [Finite ι] {κ : Marker → M} (ha : Function.Injective (marks κ a))
    (b c : ℝ) (hc : b + (a i).aperture * d.e = c) :
    score κ a (spike a i d b) =
      oneTest (marks κ a i) (discBall (a i).rev d) c := by
  classical
  let := Fintype.ofFinite ι
  apply score_eq ha
  · rw [Jump.Gauss.price, Finset.sum_eq_single i]
    · simpa [spike, oneTest] using hc
    · intro j _ hj; simp [spike, hj, unitDisc]
    · simp
  · intro μ h
    by_contra h'
    apply h
    have : μ ≠ marks κ a i := by rintro rfl; exact h' ⟨_, rfl⟩
    simp [oneTest, this]
  · intro j
    by_cases hj : j = i
    · simp [spike, hj, oneTest]
    · simp [spike, hj, unit_ball, oneTest, ha.ne hj]

lemma lower_spike_q (c : Cp p) (hc : ‖c‖ ≤ 1) (s r : ℝ) (hr : 0 < r) :
    (spike a i (lowerDisc c hc r hr.le) (r*s)).q =
      ({x | (∀ j, ‖x j‖ ≤ 1) ∧ ↑r ≤ valp p (x i - c)}, r*s) := by
  rw [spike_q]; congr 1
  ext x
  simp only [_root_.Set.mem_ofPred_eq, lower_region]
  refine ⟨fun ⟨h, h'⟩ => ⟨fun j => ?_, h'⟩, fun h => ⟨fun j _ => h.1 j, h.2⟩⟩
  by_cases hj : j = i
  · subst j
    rw [← valp_nonneg p, ← sub_add_cancel (x i) c]
    exact (le_min ((WithTop.coe_le_coe.mpr hr.le).trans h') ((valp_nonneg p).mpr hc)).trans
      ((valp p).map_add _ _)
  · exact h j hj

end spike
end Project
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
