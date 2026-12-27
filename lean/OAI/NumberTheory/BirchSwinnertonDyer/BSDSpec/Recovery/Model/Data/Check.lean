module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Equations

/-! # Elementary model operations, especially for local calculation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open scoped Classical
open Abelian

variable (M : Data)

abbrev K := AlgebraicClosure ℚ

/-! ### Group law calculations -/

def Align {R : Type} [CommRing R] (x y : M.Tuple R) : Prop :=
  ∀ i j, x i * y j = y i * x j

def ValidTuple (x : M.Tuple K) : Prop :=
  x ≠ 0 ∧ M.Lies x

def diff (x y : M.Tuple K) : M.Tuple K :=
  (((M.charts.map fun c => M.run c x y).filter (· ≠ 0)).getD 0 0)

def opp (x : M.Tuple K) := M.diff M.base x

def plus (x y : M.Tuple K) := M.diff x (M.opp y)

def multiple (x : M.Tuple K) (m : ℕ) : M.Tuple K :=
  (fun t => M.plus t x)^[m] M.base

variable {M}

/-! ### Elementary coordination with the specification -/

lemma span_coords_iff {R : Type} [Field R] {x : M.Tuple R} :
    Ideal.span (Set.range x) = ⊤ ↔ x ≠ 0 := by
  constructor
  · rintro h rfl
    have g : Ideal.span (Set.range (0 : M.Tuple R)) ≤ ⊥ :=
      Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (⊥ : Ideal R).zero_mem)
    rw [h] at g
    exact top_ne_bot (le_bot_iff.mp g)
  · intro hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i))
      (isUnit_iff_ne_zero.mpr hi)

lemma align_of_smul {R : Type} [CommRing R] (a : R) (y : M.Tuple R) :
    M.Align (a • y) y := fun i j => by simp; ring

lemma align_iff {R : Type} [Field R] {x y : M.Tuple R} (hy : y ≠ 0) :
    M.Align x y ↔ ∃ a : R, x = a • y := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    have hj' : y j ≠ 0 := hj
    refine ⟨x j / y j, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hj', h i j, mul_comm]
  · rintro ⟨a,rfl⟩; exact align_of_smul _ _

lemma align_units {R : Type} [Field R] {x y : M.Tuple R} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.Align x y ↔ ∃ a : Rˣ, x = (a:R) • y := by
  rw [align_iff hy]
  constructor
  · rintro ⟨a,rfl⟩
    have : a ≠ 0 := by rintro rfl; simp at hx
    exact ⟨Units.mk0 _ this, rfl⟩
  · rintro ⟨a,rfl⟩; exact ⟨_,rfl⟩

lemma diff_spec (x y : M.Tuple K) :
    (M.diff x y = 0 ∧ ∀ c ∈ M.charts, M.run c x y = 0) ∨
    ∃ c ∈ M.charts, M.run c x y ≠ 0 ∧ M.diff x y = M.run c x y := by
  unfold diff
  generalize e : List.filter _ _ = l
  cases l with
  | nil =>
    left
    refine ⟨rfl, ?_⟩
    simpa using List.filter_eq_nil_iff.mp e
  | cons a t =>
    right
    have p : a ∈ _ := e.symm ▸ List.mem_cons_self
    simp at p
    obtain ⟨⟨c,hc,rfl⟩,hne⟩ := p
    exact ⟨c,hc,hne,rfl⟩

namespace Display

variable {A : Points ℚ} (D : M.Display A)
variable {a b : A.pts K} {x y : M.Tuple K}

lemma exists_coords : (∃ a, D.coords a x) ↔ M.ValidTuple x := by
  rw [D.image x, span_coords_iff]; rfl

lemma valid (h : D.coords a x) : M.ValidTuple x := D.exists_coords.mp ⟨_,h⟩

lemma same (hx : D.coords a x) (hy : D.coords b y) : M.Align x y ↔ a = b :=
  (align_units (D.valid hx).1 (D.valid hy).1).trans (D.separates hx hy).symm

lemma coords_diff (hx : D.coords a x) (hy : D.coords b y) :
    D.coords (a-b) (M.diff x y) := by
  rcases diff_spec x y with ⟨-,h⟩ | ⟨c,hc,hr,e⟩
  · obtain ⟨c,hc,hn⟩ := (D.subtract hx hy).1
    exact (hn (h c hc)).elim
  · rw [e]
    exact (D.subtract hx hy).2 c hc hr

lemma coords_opp (hx : D.coords a x) : D.coords (-a) (M.opp x) := by
  simpa [opp] using D.coords_diff D.zero hx

lemma coords_plus (hx : D.coords a x) (hy : D.coords b y) :
    D.coords (a+b) (M.plus x y) := by
  simpa [plus] using D.coords_diff hx (D.coords_opp hy)

lemma coords_multiple (hx : D.coords a x) (m : ℕ) :
    D.coords (m • a) (M.multiple x m) := by
  unfold multiple
  induction m with
  | zero => rw [zero_smul]; exact D.zero
  | succ m h => rw [add_smul, one_smul, Function.iterate_succ_apply']; exact D.coords_plus h hx

end Display
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
