module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Stack

/-! Rooted support, and evaluation of discrete columns. -/

@[expose] public section
noncomputable section
-- Assume ambient compact group.
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open TimeGroup _root_.MeasureTheory Profile Set

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {p : Nat.Primes} {L : ℝ}
variable {u : G} {N M : ℕ} {f g : Profile G} {U V W : Cell G}

def year (p : Nat.Primes) : Stride p := ⟨1, Nat.one_pos⟩

def annual (p : Nat.Primes) (u : G) : TimeGroup G := (Multiplicative.ofAdd (logPrime p),u)

lemma year_step (p) (u : G) : (year p).step u = annual p u := by
  simp [year,Stride.step,hop,annual]

lemma annual_time (p) (u : G) (z : TimeGroup G) (i : ℕ) :
    (z * annual p u ^ i).1.toAdd = z.1.toAdd + i*logPrime p := by
  simp [annual]

lemma Pitched.out (pit : Pitched p U) {z : TimeGroup G} (hz : z ∈ U) (u : G)
    {i : ℕ} (hi : 0 < i) : z * annual p u ^ i ∉ U := by
  intro hz'
  obtain ⟨x,h⟩ := pit
  have lo : x < z.1.toAdd := (h hz).1
  have hi' : (z * annual p u ^ i).1.toAdd ≤ x + logPrime p := (h hz').2
  rw [annual_time] at hi'
  linarith [le_mul_of_one_le_left (logPrime_pos p).le
    (show (1:ℝ) ≤ i by exact_mod_cast hi)]

lemma Pitched.unique (pit : Pitched p U) {y z : TimeGroup G} {i j : ℕ} (hy : y ∈ U)
    (hz : z ∈ U) (e : y * annual p u ^ i = z * annual p u ^ j) : i = j ∧ y = z := by
  wlog hij : i ≤ j generalizing i j y z
  · obtain ⟨rfl,rfl⟩ := this hz hy e.symm (le_of_not_ge hij)
    exact ⟨rfl,rfl⟩
  obtain eq|lt := hij.eq_or_lt
  · subst j; exact ⟨rfl,mul_right_cancel e⟩
  · rw [show j = j-i+i by omega,pow_add,← mul_assoc] at e
    rw [mul_right_cancel e] at hy
    exact (pit.out hz u (by omega) hy).elim

/-- Supported on years 0 through N. -/
def Based (p : Nat.Primes) (u : G) (U : Cell G) (N : ℕ) (f : Profile G) : Prop :=
  ∀ ⦃z⦄, f z ≠ 0 → ∃ i ≤ N, ∃ y ∈ U, z = y * annual p u ^ i

namespace Based

lemma down (h : Based p u U N f) (le : g ≤ f) : Based p u U N g :=
  fun z hz => h (((g.nonneg z).lt_of_ne hz.symm).trans_le (le z)).ne'

lemma up (h : Based p u U N f) (le : U ≤ V) : Based p u V N f := by
  intro z hz
  obtain ⟨i,hi,y,hy,rfl⟩ := h hz
  exact ⟨i,hi,y,le hy,rfl⟩

lemma sup (hf : Based p u U N f) (hg : Based p u U N g) : Based p u U N (f ⊔ g) := by
  intro z h
  rcases max_choice (f z) (g z) with e|e
  · exact hf (e.symm.trans_ne h)
  · exact hg (e.symm.trans_ne h)

lemma layer {a} : Based p u U N (U.layer a) := by
  intro z hz
  exact ⟨0,Nat.zero_le _,z,by_contra fun h => hz (Cell.layer_notMem h _),by simp⟩

lemma tail_loc (hf : Based p u (U.right (annual p u)) N f) {z} (nz : f z ≠ 0) :
    ∃ i ≤ N, ∃ y ∈ U, z = y * annual p u ^ (i+1) := by
  obtain ⟨i,hi,w,hw,rfl⟩ := hf nz
  rw [Cell.mem_right] at hw
  refine ⟨i,hi,_,hw,?_⟩
  rw [pow_succ',← mul_assoc,inv_mul_cancel_right]

lemma tail_up (hf : Based p u (U.right (annual p u)) N f) : Based p u U (N+1) f := by
  intro z nz
  obtain ⟨i,hi,loc⟩ := hf.tail_loc nz
  exact ⟨i+1,Nat.succ_le_succ hi,loc⟩

lemma tail_zero (hf : Based p u (U.right (annual p u)) N f) (pit : Pitched p U)
    {z} (hz : z ∈ U) : f z = 0 := by
  by_contra nz
  obtain ⟨i,_,y,hy,rfl⟩ := hf.tail_loc nz
  exact pit.out hy u (Nat.succ_pos i) hz

lemma le (hf : Based p u U N f) (h : ∀ z ∈ U, ∀ i ≤ N,
    f (z * annual p u ^ i) ≤ g (z * annual p u ^ i)) : f ≤ g := by
  intro z
  by_cases e : f z = 0
  · rw [e]
    exact g.nonneg z
  obtain ⟨i,hi,y,hy,rfl⟩ := hf e
  exact h _ hy _ hi

end Based

abbrev years (p : Nat.Primes) (u : G) := (year p).stack u

lemma years_succ (p) (u : G) (U : Cell G) (a) (N) :
    years p u U a (N+1) = U.layer (a.col 0) ⊔ years p u (U.right (annual p u)) a.tail N := by
  rw [years,Stride.stack_succ,year_step]

lemma based_years (p) (u : G) (U : Cell G) (a) (N) :
    Based p u U N (years p u U a N) := by
  induction N generalizing U a with
  | zero => exact .layer
  | succ N ih =>
    rw [years_succ]
    exact Based.layer.sup (ih _ _).tail_up

lemma years_eval (u : G) (pit : Pitched p U) (a : Ages) {i} (hi : i ≤ N)
    {z} (hz : z ∈ U) : years p u U a N (z * annual p u ^ i) = a.col i := by
  induction N generalizing U a i z with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [years,Stride.stack_zero,pow_zero,mul_one,Cell.layer_mem hz,max_eq_left (a.nn 0)]
  | succ N ih =>
    rw [years_succ,sup_apply]
    cases i with
    | zero =>
      rw [pow_zero,mul_one,Cell.layer_mem hz,max_eq_left (a.nn 0),
        (based_years ..).tail_zero pit hz,max_eq_left (a.nn 0)]
    | succ i =>
      rw [Cell.layer_notMem (pit.out hz u (Nat.succ_pos i)),pow_succ',← mul_assoc]
      have hz' : z * annual p u ∈ U.right (annual p u) := by simpa [Cell.mem_right]
      rw [ih (pit.right _) _ (Nat.le_of_succ_le_succ hi) hz', max_eq_right (a.tail.nn i)]
      rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
