module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Near.Defs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy

open Obs P2 SharedCat
open scoped BigOperators

/-- Use a test law F of energy at most D/A² + error,
pairing at least D/A − error with E, to get energy at
least D − error for E (uniformly even for small D). -/
lemma via_test
    {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {h} (E : Ensemble L I h) (F : Ensemble L J h) {D A e e' : ℝ}
    (ha : 0 ≤ A) (hu : A ^ 2 * F.energy ≤ D + e)
    (hp : D - e' ≤ A * 𝔼 j, E.cross (F.f j)) :
    D - (e + 2 * e') ≤ E.energy := by
  have hi := hp.trans (mul_le_mul_of_nonneg_left (E.pair_energy F) ha)
  have b := sq_nonneg (√E.energy - A * √F.energy)
  have e₀ : 0 ≤ E.energy := by rw [E.energy_sq, ← Score.d₂_zero_sq]; positivity
  have e₁ : 0 ≤ F.energy := by rw [F.energy_sq, ← Score.d₂_zero_sq]; positivity
  rw [sub_sq, mul_pow, Real.sq_sqrt e₀, Real.sq_sqrt e₁] at b
  linarith only [hi, hu, b]

namespace Test

variable (p : Plan) (n : ℕ)

def omega := (p.b n : ℝ) / p.free n
def total := 1 + p.r * omega p n
def bound :=
  (p.T n - 2 * (p.b n : ℝ) + omega p n * p.b n) / p.score n

/-- Auxiliary indices: high words with spares, and row tests. -/
abbrev Aux := Option (Fin p.r)

/-- Uniform law of copies: full with multiplicity free − b,
each auxiliary with multiplicity b. -/
abbrev Draw := Fin (p.free n - p.b n) ⊕ (Aux p × Fin (p.b n))

/-- Which test? none for full active, some for auxiliary. -/
def pick : Draw p n → Option (Aux p) :=
  Sum.elim (fun _ => none) (fun x => some x.1)

lemma draw_nonempty (hb : 0 < p.b n) : Nonempty (Draw p n) :=
  ⟨.inr (none, ⟨0, hb⟩)⟩

lemma omega_nonneg : 0 ≤ omega p n := by unfold omega; positivity

lemma omega_le : omega p n ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast p.b_le_free n) (by positivity)

lemma total_pos : 0 < total p n := by
  unfold total
  have := omega_nonneg p n
  positivity

lemma total_le : total p n ≤ 1 + p.r :=
  add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (omega_le p n))

variable {p n} (hb : 0 < p.b n)
include hb

lemma balance : omega p n * p.free n = p.b n :=
  div_mul_cancel₀ _ (by exact_mod_cast (hb.trans_le (p.b_le_free n)).ne')

lemma mix (v : Option (Aux p) → ℝ) :
    total p n * (𝔼 d, v (pick p n d)) =
      (1 - omega p n) * v none + omega p n * ∑ j, v (some j) := by
  have card : (Fintype.card (Draw p n) : ℝ) = total p n * p.free n := by
    simp only [Draw, Aux, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_option, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_sub (p.b_le_free n), total, ← balance hb]
    ring
  rw [Finset.expect_eq_sum_div_card, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [pick, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [card, ← mul_div_assoc, mul_div_mul_left _ _ (total_pos _ _).ne', Nat.cast_sub (p.b_le_free n)]
  rw [div_eq_iff (by exact_mod_cast (hb.trans_le (p.b_le_free n)).ne'), ← balance hb]
  ring

variable {ι : Type} [Fintype ι] (s : Aux p → Finset ι)

def mask : Option (Aux p) → Finset ι
  | none => Finset.univ
  | some j => s j

def sizeTest (p : Plan) (n : ℕ) {ι : Type} (s : Aux p → Finset ι) :
    Option (Aux p) → ℝ
  | none => p.T n - (p.b n : ℝ)
  | some j => (s j).card

variable (card : Fintype.card ι = p.T n)
  (dis : Pairwise (fun i j => Disjoint (s i) (s j)))
  (sum : ∑ j, ((s j).card : ℝ) = p.T n - (p.free n : ℝ))

include sum

omit [Fintype ι] in
lemma mean_size : total p n * (𝔼 d, sizeTest p n s (pick p n d) / p.score n) =
    bound p n := by
  rw [← Finset.expect_div, ← mul_div_assoc, mix hb, bound]
  simp only [sizeTest, sum]
  congr 1
  linarith only [balance hb]

include card dis

/-- The weighted number of positions also selected is T−b on
the full mask, and is the size on each auxiliary mask. -/
lemma mean_overlap [DecidableEq ι] (a) :
    total p n * (𝔼 d, ((mask s a ∩ mask s (pick p n d)).card : ℝ)) =
      sizeTest p n s a := by
  rw [mix hb (fun b => (mask s a ∩ mask s b).card)]
  cases a with
  | none =>
    simp only [mask, Finset.univ_inter, Finset.card_univ, card, sum, sizeTest]
    linarith only [balance hb]
  | some i =>
    simp only [mask, sizeTest, Finset.inter_univ]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Finset.inter_self]
      ring
    · intro j _ h
      simp [Finset.disjoint_iff_inter_eq_empty.mp (dis h.symm)]

lemma overlap [DecidableEq ι] :
    total p n ^ 2 * (𝔼 x, 𝔼 y,
      (mask s (pick p n x) ∩ mask s (pick p n y)).card / p.score n) =
      bound p n := by
  rw [sq, mul_assoc]
  conv_lhs =>
    rhs
    rw [Finset.mul_expect]
  simp_rw [← Finset.expect_div, ← mul_div_assoc, mean_overlap hb s card dis sum]
  exact mean_size hb s sum

end Test

def preErr (p : Plan) (n : ℕ) (V h : ℝ) := prefixError V (5 * p.nearErr n) h

def agreeErr (p : Plan) (n : ℕ) (V h : ℝ) :=
  pairError V (p.nearErr n) h (charge p.q (p.score n) (p.cap n))

def initErr (p : Plan) (n : ℕ) (V h : ℝ) :=
  Test.total p n ^ 2 * preErr p n V h + 2 * (Test.total p n * agreeErr p n V h)

def idealBound (p : Plan) (n : ℕ) :=
  (p.T n - 2 * (p.short n : ℝ) + p.short n / p.N) / p.score n

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]

abbrev Stage (X : Type*) [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    (p : Plan) (n : ℕ) (V : ℝ) :=
  Session X (p.Active n) (p.W (p.s n)) p.q (p.score n) V

namespace Stage

open Test

variable {p : Plan} {n : ℕ}
variable {Y Z : Type} [Fintype Y] [Fintype Z]
    {S : Source p n Y}
    {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
variable {V h : ℝ}
    (R : Stage X p n V) (D : Diagram g X)

/-! ## Initial test -/

section
variable (aux : Obs (p.Active n)) (row : Fin p.r × Z → Obs (p.Active n))

def test (h : ℝ) : Option (Aux p) → Score R.Z
  | none => R.solo h full
  | some none => R.solo h aux
  | some (some j) => R.target D h j fun b => row (j, b)

def lawTest (hh : 0 < h) : Ensemble R.Z (Draw p n) h where
  f d := R.test D aux row h (pick p n d)
  box d := by
    rcases pick p n d with _ | (_ | j)
    · exact R.solo_box hh _
    · exact R.solo_box hh _
    · exact R.target_box D hh j _
  nonneg := hh.le

variable {ι : Type} [Fintype ι] (base : DigitCode (p.Active n) ι p.q) (time : ι → ℕ)
    (s : Aux p → Finset ι)
    (ha : DigitEncoded base time aux (s none))
    (hr : ∀ z, DigitEncoded base time (row z) (s (some z.1)))
    (la : ∀ y, aux.ListBound (S.initial y) 1)
    (lr : ∀ y z, 0 < g.f y z → (row z).ListBound (S.initial y) (p.cap n))

include ha hr

lemma test_emits (a) :
    R.Emits base time (5 * p.nearErr n) h (mask s a) (R.test D aux row h a) := by
  have hδ := (p.nearErr_pos n).le
  have h5 : 0 ≤ 5 * p.nearErr n := by positivity
  rcases a with _ | (_ | j)
  · exact R.solo_emits base time h5 (digitEncoded_full _ _)
  · exact R.solo_emits base time h5 ha
  · exact R.target_emits D base time hδ j _ fun b => hr (j, b)

include la lr

omit [Fintype ι] in
/-- Agreement: pairings with all tests. -/
lemma test_pairs (hh : 0 < h) (he : p.nearErr n < 1 / 2) (i) (a) :
    |((R.source D hh S.initial).f i).inner (R.test D aux row h a) -
      sizeTest p n s a / p.score n| ≤ agreeErr p n V h := by
  have cap : 1 ≤ p.cap n := p.cap_pos n
  rcases a with _ | (_ | j)
  · refine R.pair_solo D i hh he S.initial full fun y => Or.inl ⟨?_, ?_⟩
    · apply ListBound.mono _ cap
      exact listBound_of_forall _ _ (by rintro x _ rfl; exact Obs.refl ..)
    · rw [sizeTest, R.var_digits (S.initial_digits _).fst, Nat.cast_sub (p.b_le_T n)]
  · refine R.pair_solo D i hh he S.initial aux fun y =>
      Or.inr ⟨(la _).mono cap, R.var_digits ha.digits.fst⟩
  · exact R.pair D i j hh he S.initial (fun b => row (j, b)) fun y b hyb =>
      Or.inr ⟨lr _ _ hyb, R.var_digits (hr (j, b)).digits.fst⟩

end

/-- Lower energy at the initial end. -/
theorem initial {G : Near S g} (hc : G.InitialCert)
    (hh : 0 < h) (he : p.nearErr n < 1 / 2) (hb : 0 < p.b n) :
    bound p n - initErr p n V h ≤ (R.source D hh S.initial).energy := by
  obtain ⟨ι, _, _, base, time, s, aux, row, card, dis, counts, counts',
    ha, hr, la, lr⟩ := hc
  have sum : ∑ j, ((s j).card : ℝ) = p.T n - (p.free n : ℝ) := by
    rw [eq_sub_iff_add_eq, Fintype.sum_option]
    simp_rw [counts, counts', Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [add_comm]
    exact_mod_cast p.free_aux n
  have := draw_nonempty p n hb
  refine via_test _ (R.lawTest D aux row hh) (total_pos p n).le ?_ ?_
  · have hu := R.prefix_bound hh (R.lawTest D aux row hh) _ (fun d =>
      R.test_emits D aux row base time s ha hr (pick p n d))
    apply (mul_le_mul_of_nonneg_left hu (sq_nonneg (total p n))).trans_eq
    rw [mul_add, overlap hb s card dis sum]
    rfl
  · rw [← mean_size hb s sum, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (total_pos p n).le
    have comm {x y z : ℝ} : x - y ≤ z ↔ x - z ≤ y := by constructor <;> intro <;> linarith
    rw [comm, ← Finset.expect_sub_distrib]
    refine Finset.expect_le Finset.univ_nonempty fun d _ => comm.mp ?_
    refine Finset.le_expect Finset.univ_nonempty fun i _ => comm.mp ?_
    exact (abs_sub_le_iff.mp (R.test_pairs D aux row base time s ha hr la lr hh he i _)).2

/-! ## Final bound after idealization -/

private lemma ideal_overlap {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Fin p.N → Finset ι) (card : Fintype.card ι = p.T n)
    (dis : Pairwise fun i j => Disjoint (s i) (s j))
    (counts : ∀ i, (s i).card = p.short n) (i) :
    (𝔼 j, ((s i)ᶜ ∩ (s j)ᶜ).card / p.score n) = idealBound p n := by
  have eq (j) : (((s i)ᶜ ∩ (s j)ᶜ).card : ℝ) =
      p.T n - 2 * (p.short n : ℝ) + if i = j then (p.short n : ℝ) else 0 := by
    rw [← Finset.compl_union, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _), card]
    by_cases he : i = j
    · subst j
      rw [Finset.union_idempotent, counts, _root_.ite_eq_left rfl]
      ring
    · rw [Finset.card_union_of_disjoint (dis he), counts, counts, _root_.ite_eq_right he, Nat.cast_add]
      ring
  rw [← Finset.expect_div]
  simp_rw [eq]
  rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_eq_sum_div_card]
  simp [idealBound]

theorem ideal {G : Near S g} (hc : G.IdealCert) (hh : 0 < h) :
    (R.refined D hh 0 G.ideal).energy ≤ idealBound p n + preErr p n V h := by
  obtain ⟨ι, _, _, base, time, s, card, dis, counts, pick⟩ := hc
  apply (R.prefix_bound hh _ (fun i => (s i)ᶜ) fun i =>
    R.refined_emits D base time hh 0 G.ideal i (fun y => pick (i, y))).trans_eq
  simp_rw [ideal_overlap s card dis counts, Fintype.expect_const]
  rfl

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
