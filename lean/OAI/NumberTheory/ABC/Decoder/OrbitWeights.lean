module

public import OAI.NumberTheory.ABC.Decoder.OrbitNormal
public import OAI.NumberTheory.ABC.Witt.Ops

/-!
# Weight estimates for the normal form

Entries lie in the Witt ring of a polynomial ring in auxiliary variables
of assigned weights. We need estimates of two kinds (cf. "Normal form" of §6):

* upper bounds (Carnot degree), depending on the step;
* lower bounds (small weight), independent of step; preserved even by
  conjugation with arbitrary matrices, assuming nonnegative weights.

Both estimates for the normal form follow from a single recursion in
the step, allowing signed weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder.NormalForm

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R : Type*} [CommRing R]
variable {p s : ℕ} [Fact p.Prime]

/-- In step `n`, slot `j`: degree ≤ `n p^j`. -/
def HasDegree (w : σ → ℝ) (g : G s (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root s, WDeg w r.step (entry g r)

/-- In each step, slot `j`: every monomial has weight ≥ `p^j`.
The matrix acts as an infinitesimal increment. -/
def IsSmall (w : σ → ℝ) (g : G s (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root s, WLow w 1 (entry g r)

variable {w : σ → ℝ} {g h : G s (W p s (MvPolynomial σ R))}

/-- Normalizing preserves upper degree bounds superadditive on roots. -/
theorem degree_N {d : Root s → ℝ}
    (hg : ∀ r, WDeg w (d r) (entry g r))
    (hd : ∀ (r : Root s) k, d (r.left k) + d (r.right k) ≤ d r) :
    ∀ r, WDeg w (d r) (entry (N g) r) := by
  have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
    intro j; rw [slot_lo]
    split
    · exact hx j
    · exact Deg.zero
  have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
    intro j; rw [slot_hi]
    split
    · exact Deg.zero
    · exact hx j
  have bound (r) : WDeg w (d r) (splice g r) := by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq]
      refine (hg r).sub (WDeg.sum fun k _ => ?_)
      exact ((hlo (ih _ (r.step_left_lt k)) _).mul
        (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
  intro r
  rw [entry_N]
  exact hlo (bound r) _

theorem HasDegree.normal (hg : HasDegree w g) : HasDegree w (N g) := by
  apply degree_N hg
  intro r k
  rw [← Nat.cast_add, r.step_add]

theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N g) := by
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num

variable {x : Slot s → MvPolynomial σ R}

/-! ## Carnot degree -/

theorem HasDegree.mul (hg : HasDegree w g) (hh : HasDegree w h) :
    HasDegree w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
  rw [← r.step_add k, Nat.cast_add]
  exact (hg _).mul (hh _)

theorem HasDegree.onSlot (hg : HasDegree w g) (v : Slot s) :
    Deg w (carnot p v) (coords g v) :=
  hg v.root v.idx

theorem hasDegree_cell (hx : ∀ v, Deg w (carnot p v) (x v)) :
    HasDegree w (cell p x) := by
  intro r j
  rw [slot_cell]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Deg.zero

theorem hasDegree_simple (i : Fin s) {y : W p s (MvPolynomial σ R)}
    (hy : WDeg w 1 y) : HasDegree w (simple i y) := by
  intro r
  rw [entry_simple]
  split
  next e => rwa [← e, Root.step_simple, Nat.cast_one]
  · exact WDeg.zero

/-! ## Small weight -/

theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
  exact ((hg _).mul (hh _)).mono (by norm_num)

theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot s) :
    Low w (smallWt p v) (coords g v) := by
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx

theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero

theorem isSmall_simple (i : Fin s) {y : W p s (MvPolynomial σ R)}
    (hy : WLow w 1 y) : IsSmall w (simple i y) := by
  intro r
  rw [entry_simple]
  split
  · exact hy
  · exact WLow.zero

/-- Small increments are precisely the matrices trivial modulo a certain
ideal, so remain small under conjugation. -/
theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : G s (W p s (MvPolynomial σ R))) :
    IsSmall w (h * g * h⁻¹) := by
  let I : Ideal (W p s (MvPolynomial σ R)) := {
    carrier := {y | WLow w 1 y}
    add_mem' := WLow.add
    zero_mem' := WLow.zero
    smul_mem' := by
      intro x y hy
      change WLow w 1 (x * y)
      rw [← zero_add (1 : ℝ)]
      exact (WLow.any hw).mul hy
  }
  have criterion (a) : IsSmall w a ↔ Unitriangular.map (Ideal.Quotient.mk I) a = 1 := by
    constructor
    · intro ha
      apply entry_ext
      intro r
      rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
      exact ha r
    · intro ha r
      change entry a r ∈ I
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]
  rw [criterion, map_mul, map_mul, map_inv, (criterion g).mp hg, mul_one, mul_inv_cancel]

end OAI.NumberTheory.ABC.Decoder.NormalForm
