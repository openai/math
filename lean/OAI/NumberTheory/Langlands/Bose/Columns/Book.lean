module

public import OAI.NumberTheory.Langlands.Bose.Columns.Statement
public import OAI.NumberTheory.Langlands.Bose.Extra

/-!
# Sweeping a list of measurements

Compare `cost` to integral `value` for arbitrary subsets `s` of this list.
Here: integrability of `potential` via a coordinate-wise majorant.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Bose.Columns

structure Book (E K I J : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] [Fintype I] [DecidableEq I] [Fintype J] where
  σ : Stage E K
  R : Roots E I
  a : J → AffineEnd E
  L : J → I → K
  euc : σ.Euclidean
  cut : CutOK K R.q
  gap : R.q = 0 → ∀ j i, L j i ≠ 0 → (a j).2 < (R.o i).2
  units : ∀ D ∈ bases L, σ.τ.abs (matrix L D).det = 1

end OAI.NumberTheory.Langlands.Bose.Columns

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Columns.Book

open _root_.MeasureTheory Tensor

variable {E K I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] [Fintype I] [DecidableEq I] [Fintype J] (B : Book E K I J)

def pt := Sum.elim B.R.o B.a

def vec := Sum.elim coord B.L

def back := B.R.base K B.σ.b

def form {I K : Type} [Field K] [Fintype I] : (I → K) →ₗ[K] MvPolynomial I K where
  toFun v := ∑ i, v i • MvPolynomial.X i
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum, mul_smul]

theorem form_coord (i : I) :
    form (coord i) = (MvPolynomial.X i : MvPolynomial I K) := by
  simp [form, coord]

def probe (s : Finset J) := ∏ j ∈ s, tap B.σ.b (B.a j) (form (B.L j))

def cost (s : Finset J) := bill B.σ.p B.back (B.probe s)

omit [Fintype I] [DecidableEq I] [Fintype J] in
def enabled (s : Finset J) : I ⊕ J → Prop := Sum.elim (fun _ => True) (· ∈ s)

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem enable {s t : Finset J} (st : s ⊆ t) {c : I ⊕ J} : enabled s c → enabled t c := by
  cases c
  · exact id
  · exact fun h => st h

theorem taps (s : Finset J) {c} (hc : enabled s c) :
    Taps B.σ B.back (B.probe s) (form (B.vec c)) (B.pt c) := by
  cases c with
  | inl i =>
    rw [show B.vec (.inl i) = coord i from rfl, form_coord]
    exact B.R.base_taps B.σ _ _
  | inr j => exact Free.of_mem hc (B.σ.tap_self _ _ _)

theorem hidden (v) : Roots.Hidden B.R.q B.back (form v) :=
  .sum B.cut fun i => (B.R.base_hidden K _ i).smul _

open Classical in
def lists (s : Finset J) :=
  (bases B.L).filter fun D => ∀ i, enabled s (D i)

variable {s t : Finset J} {D : I → I ⊕ J}

theorem lists_iff : D ∈ B.lists s ↔ (matrix B.L D).det ≠ 0 ∧ ∀ i, enabled s (D i) := by
  simp [lists, mem_bases]

theorem matrix_inl : matrix B.L Sum.inl = 1 := by
  ext k i; simp [matrix, coord, Matrix.one_apply]

theorem inl : Sum.inl ∈ B.lists s :=
  B.lists_iff.mpr ⟨by simp [matrix_inl], fun _ => trivial⟩

instance (s) : Nonempty ↥(B.lists s) := ⟨⟨_, B.inl⟩⟩

def weight (D : I → I ⊕ J) (z : E) :=
  (∑ i, aff (B.pt (D i)) z) - ∑ i, aff (B.R.o i) z

def potential (s : Finset J) (z : E) :=
  (B.lists s).sup' ⟨_, B.inl⟩ fun D => B.weight D z

theorem upper (h : D ∈ B.lists s) (z) : B.weight D z ≤ B.potential s z :=
  Finset.le_sup' (fun D => B.weight D z) h

theorem best (s z) : ∃ D ∈ B.lists s, B.potential s z = B.weight D z :=
  Finset.exists_mem_eq_sup' _ _

theorem mono (st : s ⊆ t) (z) : B.potential s z ≤ B.potential t z := by
  obtain ⟨D,h,e⟩ := B.best s z
  rw [e]
  obtain ⟨nz,hen⟩ := B.lists_iff.mp h
  exact B.upper (B.lists_iff.mpr ⟨nz, fun i => enable st (hen i)⟩) z

theorem nonneg (s z) : 0 ≤ B.potential s z := by
  simpa [weight, pt] using B.upper (s := s) B.inl z

open Classical in
def row (i : I) : Fan E :=
  ⟨Option {j // B.L j i ≠ 0}, fun c => c.elim (B.R.o i) (fun j => B.a j)⟩

theorem member (i) : B.R.o i ∈ B.row i := ⟨none, rfl⟩

theorem peak (i) (hq : B.R.q = 0) : (B.row i).Peak (B.R.o i) := by
  refine ⟨B.member i, ?_⟩
  rintro _ ⟨c, rfl⟩
  cases c with
  | none => exact .inl rfl
  | some j => exact .inr (B.gap hq _ i j.2)

private theorem incident (i c) (h : B.vec c i ≠ 0) : B.pt c ∈ B.row i := by
  cases c with
  | inl k =>
    have e : i = k := by simpa [vec, coord] using h
    subst k
    exact B.member i
  | inr j => exact ⟨some ⟨j,h⟩, rfl⟩

def ceiling (z : E) := ∑ i, ((B.row i).prof z - aff (B.R.o i) z)

theorem le_ceiling (s z) : B.potential s z ≤ B.ceiling z := by
  obtain ⟨D,h,e⟩ := B.best s z
  rw [e, weight, ceiling, Finset.sum_sub_distrib]
  have nz := (B.lists_iff.mp h).1
  rw [Matrix.det_apply'] at nz
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  refine sub_le_sub ?_ le_rfl
  rw [← Equiv.sum_comp u (fun i => (B.row i).prof z)]
  have ne := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hu)
  exact Finset.sum_le_sum fun i hi => Fan.le_prof (B.incident (u i) (D i) (ne i hi)) z

private theorem cont [FiniteDimensional ℝ E] (s) : Continuous (B.potential s) := by
  refine Continuous.finset_sup'_apply _ fun D _ => ?_
  exact Continuous.sub (continuous_finsetSum _ fun _ _ => (IsPL.aff _).continuous)
    (continuous_finsetSum _ fun _ _ => (IsPL.aff _).continuous)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def μ := cutNu E B.σ.b B.R.q

theorem int_row (i) :
    Integrable (fun z => (B.row i).prof z - aff (B.R.o i) z) B.μ :=
  integrable_fan B.σ.pos (B.peak i)

theorem int_ceiling : Integrable B.ceiling B.μ :=
  integrable_finsetSum _ fun i _ => B.int_row i

theorem integrable (s) : Integrable (B.potential s) B.μ :=
  B.int_ceiling.mono' (B.cont s).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (B.nonneg s z)] using B.le_ceiling s z)

def value (s : Finset J) := ∫ z, B.potential s z ∂B.μ

end OAI.NumberTheory.Langlands.Bose.Columns.Book
