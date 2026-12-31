module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.VirtualCost

/-!
# Trains, dilution of defect cost, and a dual lower bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate



namespace SpecSky

open scoped Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] {x y : Virtual G}
variable {a b : ℝ}

def High (x : Virtual G) (a : ℝ) : Prop := ∀ d ∈ x.support, a ≤ d

lemma High.mono (hx : High x a) (le : b ≤ a) : High x b :=
  fun d hd ↦ le.trans (hx d hd)

lemma High.add (hx : High x a) (hy : High y a) : High (x+y) a := by
  intro d hd
  exact (Finset.mem_union.mp (Finsupp.support_add hd)).elim (hx d) (hy d)

def train (n : ℕ) (r : ℕ → ℝ) (f : Profile G) : Virtual G :=
  ∑ i ∈ Finset.range n, slot (r i) f

@[simp] lemma train_zero (r) (f : Profile G) : train 0 r f = 0 := by simp [train]

lemma train_succ (n r) (f : Profile G) :
    train (n+1) r f = train n r f + slot (r n) f := by
  simp [train, Finset.sum_range_succ]

variable {n : ℕ} {r : ℕ → ℝ} {f : Profile G}

lemma mem_train {d} (hd : d ∈ (train n r f).support) : ∃ i < n, d = r i := by
  induction n with
  | zero => simp at hd
  | succ n ih =>
    rw [train_succ] at hd
    rcases Finset.mem_union.mp (Finsupp.support_add hd) with h|h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨_, Nat.lt_succ_self _, (eq_of_mem_slot h).symm⟩

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}

lemma total_train (n r) (f : Profile G) : total (train n r f) = n • spec f := by
  simp [train]

lemma paid_slot_finite (s : SpecSky E S h) (d) (hf : E f ≠ ⊤) :
    s.Paid (slot d f) (E f).toReal := by
  rw [paid_slot]
  nth_rw 1 [← ENNReal.ofReal_toReal hf]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

variable [T2Space G] [SecondCountableTopology G]

lemma budget_train (s : SpecSky E S h) (n) (hr : Injective r)
    (hf : Bright f) (he : E f ≠ ⊤) :
    s.Budget (train n r f) (n * (E f).toReal) := by
  induction n with
  | zero => simpa using Budget.zero (s := s)
  | succ n ih =>
    rw [train_succ, Nat.cast_succ, add_mul, one_mul]
    refine ih.union ((s.paid_slot_finite _ he).budget (hf.slot_shiny _))
      (Finset.disjoint_left.mpr fun d hd h ↦ ?_)
    obtain ⟨i,hi,e⟩ := mem_train hd
    exact hi.ne' (hr ((eq_of_mem_slot h).trans e))

omit [T2Space G] in
lemma High.fused (hx : High x a) (hy : High y b) : High (fuse x y) (a+b) := by
  intro t ht
  obtain ⟨d,hd,e,he,rfl⟩ := fuse_support ht
  exact add_le_add (hx d hd) (hy e he)

omit [T2Space G] [SecondCountableTopology G] in
lemma Budget.mono (hx : s.Budget x a) (le : a ≤ b) : s.Budget x b :=
  ⟨hx.shiny,hx.paid.mono (by gcongr)⟩

/-- A fine finite-energy profile can be diluted to arbitrarily small defect cost
while preserving the total profile, avoiding any bounded set of slots. -/
lemma dilute (s : SpecSky E S h) (hf : Bright f) (he : E f ≠ ⊤)
    (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, High x b ∧ total x = spec f ∧ s.Budget x ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((E f).toReal / ε)
  have hp : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let r (i : ℕ) : ℝ := b+i
  have hr : Injective r := by intro; simp [r]
  let c : ℝ≥0 := (n:ℝ≥0)⁻¹
  have heq : E (c • f : Profile G) = (c:ℝ≥0∞)^2 * E f :=
    s.input.smul f.isSignal f.nonneg c
  refine ⟨train n r (c • f), ?_, ?_, (s.budget_train _ hr (hf.smul _)
    (by rw [heq]; exact ENNReal.mul_ne_top (by finiteness) he)).mono ?_⟩
  · intro d hd
    obtain ⟨i,_,rfl⟩ := mem_train hd
    exact le_add_of_nonneg_right (by positivity)
  · rw [total_train, spec_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul]
    simp [c, hp.ne']
  · rw [heq, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]
    simp only [c, NNReal.coe_inv, NNReal.coe_natCast]
    rw [div_lt_iff₀ hε] at hn
    field_simp
    linarith

/-- Variational bound against a fine finite-energy test, from nonnegativity. -/
lemma dual_profile (s : SpecSky E S h) (hf : E f ≠ ⊤) {g}
    (hg : Bright g) (he : E g ≠ ⊤) :
    0 ≤ (E f).toReal + s.q (spec g) + s.cross (spec f) (spec g) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨y,hy,ey,h⟩ := s.dilute hg he 1 hε
  have hd : Disjoint (slot 0 f).support y.support := by
    apply Finset.disjoint_left.mpr
    intro d hx h
    exact not_le.mpr zero_lt_one ((eq_of_mem_slot hx).symm ▸ hy d h)
  have h := ((s.paid_slot_finite _ hf).union h.paid h.shiny hd).nonneg
  rw [total_slot, ey] at h
  linarith

/-- Approximation property needed for erasure; will come from spectral selectors. -/
def Cancels (s : SpecSky E S h) : Prop :=
  ∀ f, Bright f → ∀ ε : ℝ, 0 < ε →
    ∃ g, Bright g ∧ E g ≠ ⊤ ∧ s.q (spec f + spec g) ≤ ε

/-- Append slots far to the right, to realize a defect bound as an energy bound. -/
lemma Cancels.erase (hc : s.Cancels) (hx : s.Budget x a) (b : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y, High y b ∧ Shiny (x+y) ∧ s.Paid (x+y) (a+ε) := by
  obtain ⟨g,hg,he,hq⟩ := hc _ (hx.shiny.realized 0) (ε/2) (by positivity)
  obtain ⟨b',hb⟩ := x.support.bddAbove
  obtain ⟨y,hy,ey,h⟩ := s.dilute hg he (max b (b'+1)) (half_pos hε)
  have hd : Disjoint x.support y.support := by
    exact Finset.disjoint_left.mpr fun d hx h ↦
      not_le.mpr (lt_add_one b') ((le_max_right _ _).trans ((hy d h).trans (hb hx)))
  have hz := hx.union h hd
  refine ⟨y,hy.mono (le_max_left ..),hz.shiny,hz.paid.mono ?_⟩
  rw [map_add, ey]
  change s.q (total x + spec g) ≤ ε/2 at hq
  linarith

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
