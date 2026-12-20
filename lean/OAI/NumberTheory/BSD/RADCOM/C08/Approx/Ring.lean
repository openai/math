module
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

/-- Local operator rank and finite colors of support. -/
class Lab (R : Type*) [Ring R] where
  rk : R → ℝ
  rk_nn (f) : 0 ≤ rk f
  rk_zero : rk 0 = 0
  rk_one : rk 1 = 1
  add_le (f g) : rk (f + g) ≤ rk f + rk g
  mul_le_l (f g) : rk (f * g) ≤ rk f
  mul_le_r (f g) : rk (f * g) ≤ rk g
  ker_le (f g x) : g * (f * x) = 0 → rk (g * f) + rk (f * x) ≤ rk f

  /-- Locality. -/
  On : Set ℕ → R → Prop
  on_univ (f) : On Set.univ f
  on_zero (s) : On s 0
  on_one (s) : On s 1
  on_sub {s f g} : On s f → On s g → On s (f - g)
  on_mul {s f g} : On s f → On s g → On s (f * g)
  on_mono {s t f} : On s f → s ⊆ t → On t f
  shrink {s f} : On s f → ∃ t ⊆ s, t.Finite ∧ On t f
  pinv {s f} : On s f → s.Nonempty → ∃ y, On s y ∧ f * y * f = f
  commute {s t f g} : On s f → On t g → Disjoint s t → Commute f g
  independent {s t f g} : On s f → On t g → Disjoint s t →
    rk (f * g) = rk f * rk g

  /-- Renaming. -/
  ren : Equiv.Perm ℕ → R ≃+* R
  rk_ren (σ f) : rk (ren σ f) = rk f
  on_ren {s f} (σ : Equiv.Perm ℕ) : On s f → On (σ '' s) (ren σ f)
  ren_eq {s f} {σ τ : Equiv.Perm ℕ} : On s f → Set.EqOn σ τ s → ren σ f = ren τ f
  ren_refl (f) : ren (Equiv.refl _) f = f
  ren_trans (σ τ : Equiv.Perm ℕ) (f) : ren (σ.trans τ) f = ren τ (ren σ f)

export Lab (rk On ren)

attribute [simp] Lab.rk_zero Lab.rk_one Lab.rk_ren

variable {R : Type*} [Ring R] [Lab R]

/-- Equal pieces on a single color. -/
structure Cells (R : Type*) [Ring R] [Lab R] (I : Type*) [Fintype I] (i : ℕ) where
  cell : I → R
  meas : CompleteOrthogonalIdempotents cell
  loc (j) : On {i} (cell j)
  mass (j) : rk (cell j) = (Fintype.card I : ℝ)⁻¹

/-- MDS (“any b rows suffice”) code. -/
structure Code (R : Type*) [Ring R] [Lab R] (t b i : ℕ) extends Cells R (Fin t) i where
  code : R
  code_loc : On {i} code
  code_idem : IsIdempotentElem code
  code_mass : rk code = b / (t : ℝ)
  mds (s : Finset (Fin t)) (hs : b ≤ s.card) (f : R)
    (hf : code * f = f) (hk : ∀ j ∈ s, cell j * f = 0) : f = 0

/-- Enough cells and codes. -/
class HasCodes (R : Type*) [Ring R] [Lab R] : Prop where
  cells (I : Type) [Fintype I] [Nonempty I] (i : ℕ) : Nonempty (Cells R I i)
  code {t b : ℕ} (i : ℕ) : 0 < t → b ≤ t → Nonempty (Code R t b i)

variable {s t : Set ℕ} {f g : R}

namespace Lab.On

theorem mono (hf : On s f) (h : s ⊆ t) : On t f := on_mono hf h

theorem sub (hf : On s f) (hg : On s g) : On s (f - g) := on_sub hf hg

theorem mul (hf : On s f) (hg : On s g) : On s (f * g) := on_mul hf hg

theorem neg (hf : On s f) : On s (-f) := by
  simpa using on_sub (on_zero _) hf

theorem add (hf : On s f) (hg : On s g) : On s (f + g) := by
  simpa using hf.sub hg.neg

theorem comm (hf : On s f) (hg : On t g) (hd : Disjoint s t) : Commute f g :=
  commute hf hg hd

theorem rk_mul (hf : On s f) (hg : On t g) (hd : Disjoint s t) :
    rk (f * g) = rk f * rk g := independent hf hg hd

theorem pinv (hf : On s f) (hs : s.Nonempty) :
    ∃ y, On s y ∧ f * y * f = f := Lab.pinv hf hs

theorem rename (hf : On s f) (σ : Equiv.Perm ℕ) : On (σ '' s) (ren σ f) :=
  on_ren _ hf

theorem move (hf : On s f) {σ : Equiv.Perm ℕ} (h : Set.MapsTo σ s t) :
    On t (ren σ f) := (hf.rename σ).mono h.image_subset

theorem fixed (hf : On s f) {σ : Equiv.Perm ℕ} (h : Set.EqOn σ id s) : ren σ f = f :=
  (ren_eq hf (τ := Equiv.refl _) h).trans (ren_refl _)

end Lab.On

namespace Lab

theorem on_sum {I : Type*} {w : Finset I} {a : I → R}
    (h : ∀ i ∈ w, On s (a i)) : On s (∑ i ∈ w, a i) :=
  Finset.sum_induction a (On s) (fun _ _ => On.add) (on_zero _) h

theorem on_natCast (s : Set ℕ) (n : ℕ) : On s (n : R) := by
  induction n with
  | zero => simpa using (on_zero (R := R) s)
  | succ n ih => rw [Nat.cast_succ]; exact ih.add (on_one _)

theorem finite_on (f : R) : ∃ t : Set ℕ, t.Finite ∧ On t f := by
  obtain ⟨t, _, h⟩ := shrink (on_univ f)
  exact ⟨t, h⟩

@[simp] theorem symm_ren (σ : Equiv.Perm ℕ) (f : R) : ren σ.symm (ren σ f) = f := by
  rw [← ren_trans, Equiv.self_trans_symm, ren_refl]

@[simp] theorem ren_symm (σ : Equiv.Perm ℕ) (f : R) : ren σ (ren σ.symm f) = f := by
  rw [← ren_trans, Equiv.symm_trans_self, ren_refl]

end Lab

theorem pinv (f : R) : ∃ y, f * y * f = f :=
  let ⟨y, _, h⟩ := (Lab.on_univ f).pinv Set.univ_nonempty
  ⟨y, h⟩

theorem rk_le_one (f : R) : rk f ≤ 1 := by
  simpa using Lab.mul_le_l 1 f

@[simp] theorem rk_neg (f : R) : rk (-f) = rk f := by
  apply le_antisymm
  · simpa using Lab.mul_le_r (-1) f
  · simpa using Lab.mul_le_r (-1) (-f)

theorem rk_sub_comm (f g : R) : rk (f - g) = rk (g - f) := by
  rw [← rk_neg, neg_sub]

theorem rk_sub_le (f g : R) : rk (f - g) ≤ rk f + rk g := by
  simpa [sub_eq_add_neg] using Lab.add_le f (-g)

theorem rk_triangle (f g h : R) : rk (f - h) ≤ rk (f - g) + rk (g - h) := by
  simpa using Lab.add_le (f - g) (g - h)

theorem rk_sum_le {I : Type*} (w : Finset I) (a : I → R) :
    rk (∑ i ∈ w, a i) ≤ ∑ i ∈ w, rk (a i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Lab.add_le _ _).trans (by gcongr)

/-! ### Utilities for ring equations with a right factor attached -/

omit [Lab R] in
theorem tail {a b c : R} (h : a * b = c) (d : R) : a * (b * d) = c * d := by
  rw [← mul_assoc, h]

omit [Lab R] in
theorem tail_zero {a b : R} (h : a * b = 0) (d : R) : a * (b * d) = 0 := by
  rw [tail h, zero_mul]

omit [Lab R] in
theorem cross {a b : R} (h : Commute a b) (d : R) : a * (b * d) = b * (a * d) := by
  rw [tail h.eq, mul_assoc]

omit [Lab R] in
theorem one_sub_zero {a b : R} : (1 - a) * b = 0 ↔ a * b = b := by
  rw [sub_mul, one_mul, sub_eq_zero, eq_comm]

omit [Lab R] in
theorem commute_idem {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hc : Commute a b) : IsIdempotentElem (a * b) := by
  unfold IsIdempotentElem
  rw [mul_assoc, cross hc.symm, tail ha, hb.eq]

/-- Rank additivity on block-diagonal operators, two blocks. -/
theorem rk_add_split (f g l r : R) (lf : l * f = f) (lg : l * g = 0)
    (fr : f * r = f) (gr : g * r = 0) :
    rk (f + g) = rk f + rk g := by
  have h₁ : l * (f + g) = f := by rw [mul_add, lf, lg, add_zero]
  have h₂ : (f + g) * (1 - r) = g := by
    rw [mul_sub, mul_one, add_mul, fr, gr, add_zero, add_sub_cancel_left]
  apply le_antisymm (Lab.add_le _ _)
  simpa only [h₁, h₂] using Lab.ker_le (f + g) l (1 - r) (by rw [h₂, lg])

section
variable {I : Type*} {c : I → R}

theorem rk_sum_split (w : Finset I) (f c : I → R)
    (lf : ∀ i, c i * f i = f i)
    (lg : ∀ ⦃i j⦄, i ≠ j → c i * f j = 0)
    (fr : ∀ i, f i * c i = f i)
    (gr : ∀ ⦃i j⦄, i ≠ j → f i * c j = 0) :
    rk (∑ i ∈ w, f i) = ∑ i ∈ w, rk (f i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    apply rk_add_split _ _ (c i) (c i) (lf i) _ (fr i)
    all_goals first | rw [Finset.sum_mul] | rw [Finset.mul_sum]
    · exact Finset.sum_eq_zero fun j hj => gr (by rintro rfl; contradiction)
    · exact Finset.sum_eq_zero fun j hj => lg (by rintro rfl; contradiction)

theorem rk_sum_blocks (w : Finset I) (hc : OrthogonalIdempotents c)
    (f : I → R) (h : ∀ i, Commute (c i) (f i)) :
    rk (∑ i ∈ w, c i * f i) = ∑ i ∈ w, rk (c i * f i) := by
  apply rk_sum_split _ _ c
  · exact fun i => tail (hc.idem i) _
  · exact fun _ _ ne => tail_zero (hc.ortho ne) _
  · intro i; rw [(h i).eq, mul_assoc, (hc.idem i).eq]
  · intro i j ne; rw [(h i).eq, mul_assoc, hc.ortho ne, mul_zero]

variable [Fintype I]

theorem rk_le_cells (hc : CompleteOrthogonalIdempotents c) (f : R) :
    rk f ≤ ∑ i, rk (c i * f) := by
  simpa [← Finset.sum_mul, hc.complete] using rk_sum_le Finset.univ (fun i => c i * f)

omit [Lab R] in
theorem cell_sum (hc : CompleteOrthogonalIdempotents c) (f : I → R) (i : I) :
    c i * (∑ j, c j * f j) = c i * f i := by
  rw [Finset.mul_sum, Fintype.sum_eq_single i]
  · exact tail (hc.idem i) _
  · exact fun j ne => tail_zero (hc.ortho ne.symm) _

/-- Computing a block on one cell via a proxy value. -/
structure As (cell f v : R) : Prop where
  eq : cell * f = cell * v
  comm : Commute cell v

omit [Lab R] in
theorem as_sum (hc : CompleteOrthogonalIdempotents c)
    (f : I → R) (i : I) (h : Commute (c i) (f i)) :
    As (c i) (∑ j, c j * f j) (f i) :=
  ⟨cell_sum hc f i, h⟩

omit [Lab R] in
theorem sum_of_as (hc : CompleteOrthogonalIdempotents c)
    (v : I → R) (h : ∀ i, As (c i) f (v i)) :
    ∑ i, c i * v i = f :=
  calc
    _ = ∑ i, c i * f := Finset.sum_congr rfl fun i _ => (h i).eq.symm
    _ = _ := by rw [← Finset.sum_mul, hc.complete, one_mul]

theorem rk_of_as (hc : CompleteOrthogonalIdempotents c)
    (v : I → R) (h : ∀ i, As (c i) f (v i)) :
    rk f = ∑ i, rk (c i * v i) := by
  rw [← sum_of_as hc v h]
  exact rk_sum_blocks _ hc.toOrthogonalIdempotents _ (fun i => (h i).comm)

end

namespace As
variable {p v w : R}
omit [Lab R]

theorem refl (h : Commute p f) : As p f f := ⟨rfl, h⟩

theorem mul (hf : As p f v) (hg : As p g w) : As p (f * g) (v * w) := by
  refine ⟨?_, hf.comm.mul_right hg.comm⟩
  rw [tail hf.eq, hf.comm.eq, mul_assoc, hg.eq, cross hf.comm]

theorem sub (hf : As p f v) (hg : As p g w) : As p (f - g) (v - w) := by
  refine ⟨?_, hf.comm.sub_right hg.comm⟩
  rw [mul_sub, mul_sub, hf.eq, hg.eq]

end As

/-- Uniform random selector formula. -/
theorem Cells.rk_of_as {I : Type*} [Fintype I] {j : ℕ} (C : Cells R I j)
    (v : I → R) (h : ∀ i, As (C.cell i) f (v i)) (hv : ∀ i, On {j}ᶜ (v i)) :
    rk f = (Fintype.card I : ℝ)⁻¹ * ∑ i, rk (v i) := by
  rw [Approx.rk_of_as C.meas v h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(C.loc i).rk_mul (hv i) disjoint_compl_right, C.mass]

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
