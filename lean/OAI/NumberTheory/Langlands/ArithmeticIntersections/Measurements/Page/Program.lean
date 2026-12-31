module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cells
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda

/-!
# Upgrade programs for cell patches

Invert the ghost polynomial system recursively, feeding parameters for one
stage of Witt coefficients. Each solution polynomial is supported on a
dilated cell, so we get programs usable for vertical upgrades.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open MeasureTheory
open scoped ENNReal

variable (p : ℕ)

def rate (h i : ℕ) : ℝ := (p : ℝ) ^ ((i : ℤ) - h)

def panel (c : Chart) (h i : ℕ) := c.cell.dilate (rate p h i)

lemma panel_away (c : Chart) (h i) : ¬ (panel p c h i).IsCentral := by
  simpa [panel] using c.away

variable [Fact p.Prime]

lemma rate_pos (h i) : 0 < rate p h i :=
  zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

lemma panel_dilate (c : Chart) (h i j) (hji : j ≤ i) :
    (panel p c h j).dilate ((p ^ (i-j) : ℕ) : ℝ) = panel p c h i := by
  unfold panel rate
  rw [← Cell.dilate_mul, Nat.cast_pow, ← zpow_natCast,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
  congr 2
  omega

lemma panel_compact (c : Chart) (h i) : (panel p c h i).CompactVert := by
  obtain ⟨b,hb⟩ := c.compact
  refine ⟨rate p h i * b, fun z hz => ?_⟩
  have hr := rate_pos p h i
  have g := hb _ (Cell.mem_dilate.mp hz)
  rwa [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr] at g

lemma panel_mass (c : Chart) (h i) :
    ENNReal.ofReal (rate p h i) * Λ Plane (panel p c h i) = Λ Plane c.cell := by
  have hr := rate_pos p h i
  have e := map_smul_Λ (E := Plane) hr.ne'
  rw [abs_of_pos hr] at e
  change (ENNReal.ofReal _ • Λ Plane) _ = _
  rw [← e, Measure.map_apply (by fun_prop) (panel p c h i).isOpen.measurableSet]
  congr 1
  ext
  exact Cell.smul_mem_dilate hr.ne'

section
variable {X : Type} {k : ℕ} {A : Type*}

def pad [Zero A] (v : Fin k × X → A) (i : ℕ) (x : X) :=
  if h : i < k then v (⟨i,h⟩,x) else 0

variable [CommRing A]

def moments (i : ℕ) (z : ℕ → A) :=
  ∑ j ∈ Finset.range (i+1), (p : A)^j * z j ^ (p ^ (i-j))

def input (x r : Fin k × X → A) (i : ℕ) :=
  ∑ᶠ u, moments p i (fun j => pad r j u) * pad x i u

variable [Algebra (QpBar p) A]

def solve (x r : Fin k × X → A) (i : ℕ) : A :=
  ((p : QpBar p)^i)⁻¹ • (input p x r i -
    ∑ j ∈ Finset.range i, (p : A)^j * (if _h : j < i then solve x r j else 0) ^ (p ^ (i-j)))

variable (x r : Fin k × X → A)

lemma solve_step (i) :
    solve p x r i = ((p : QpBar p)^i)⁻¹ • (input p x r i -
      ∑ j ∈ Finset.range i, (p : A)^j * solve p x r j ^ (p ^ (i-j))) := by
  rw [solve]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [dite_eq_left (Finset.mem_range.mp hj)]

lemma moments_solve (i) : moments p i (solve p x r) = input p x r i := by
  have hp : (p : QpBar p)^i ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have e := congrArg ((p : QpBar p)^i • ·) (solve_step p x r i)
  rw [smul_inv_smul₀ hp,Algebra.smul_def,map_pow,map_natCast] at e
  rw [moments, Finset.sum_range_succ, Nat.sub_self,pow_zero,pow_one,e,
    add_sub_cancel]

variable {B : Type*} [CommRing B] [Algebra (QpBar p) B] [Finite X]

lemma map_input (f : A →ₐ[QpBar p] B) (i) :
    f (input p x r i) = input p (f ∘ x) (f ∘ r) i := by
  have eq (u : Fin k × X → A) j a : f (pad u j a) = pad (f ∘ u) j a := by
    unfold pad; split <;> simp
  let := Fintype.ofFinite X
  simp [input,finsum_eq_sum_of_fintype,moments,eq]

lemma map_solve (f : A →ₐ[QpBar p] B) (i) :
    f (solve p x r i) = solve p (f ∘ x) (f ∘ r) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [solve_step,solve_step p (f ∘ x) _ i,map_smul,map_sub,map_input,map_sum]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by
      rw [map_mul,map_pow,map_pow,map_natCast,ih j (Finset.mem_range.mp hj)]

lemma on_solve (c : Chart) (h : ℕ) (P : CellCuts Plane A)
    (hx : ∀ v, P.On (panel p c h v.1) (x v))
    (hr : ∀ d y, P.On d y → ∀ v, P.On d (r v * y))
    (hb : ∀ d y, P.On d y → ∀ z : QpBar p, P.On d (z • y))
    (i) : P.On (panel p c h i) (solve p x r i) := by
  have hp {d y} (hy : P.On d y) n : P.On d ((p : A)^n * y) := by
    simpa [Algebra.smul_def] using hb d y hy ((p : QpBar p)^n)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [solve_step]; apply hb; apply CellCuts.On.sub
    · let := Fintype.ofFinite X
      rw [input,finsum_eq_sum_of_fintype]
      apply CellCuts.on_sum; intro u _
      rw [moments,Finset.sum_mul]
      apply CellCuts.on_sum; intro j _
      rw [mul_assoc]; apply hp
      generalize p ^ (i-j) = n
      induction n with
      | zero =>
        rw [pow_zero,one_mul,pad]
        split
        · exact hx (⟨_,_⟩,u)
        · exact P.on_zero _
      | succ n hn =>
        rw [pow_succ', mul_assoc]
        generalize hxy : pad r j u ^ n * pad x i u = y at *
        rw [pad]; split
        · exact hr _ _ hn _
        · simp
    · apply CellCuts.on_sum; intro j hj; apply hp
      have := Finset.mem_range.mp hj
      rw [← panel_dilate p c h i j this.le]
      exact (ih j this).pow_dilate (pow_pos (Fact.out : p.Prime).pos _)

end

variable (X : Type)

def polynomial (k i : ℕ) :
    MvPolynomial ((Fin k × X) ⊕ (Fin k × X)) (QpBar p) :=
  solve p (MvPolynomial.X ∘ Sum.inl) (MvPolynomial.X ∘ Sum.inr) i

variable [Finite X]

lemma aeval_polynomial {A : Type*} [CommRing A] [Algebra (QpBar p) A]
    (k i) (x r : Fin k × X → A) :
    MvPolynomial.aeval (Sum.elim x r) (polynomial p X k i) = solve p x r i := by
  rw [polynomial, map_solve]
  congr 1 <;> ext <;> simp

@[instance_reducible] def program (c : Chart) (h k i : ℕ) : UpgradeProgram p X where
  V := Fin k × X
  R := Fin k × X
  bit v := {v.2}
  cut v := panel p c h v.1
  compact _ := panel_compact ..
  polynomial := polynomial p X k i
  target := panel p c h i
  noncentral := panel_away p c h i
  supported P x r hx _ _ hr hb := by
    rw [aeval_polynomial]
    exact on_solve p x r c h P hx hr hb i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
