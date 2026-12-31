module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Word
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Abstract model identity test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M : Type} {L : Type}

open Assembly Model

namespace Focus

variable {d : Data p N L} {w v : d.W} {t : ℝ}
variable {I : Type} [Fintype I] {x : L → I} {y : I → Cp p}
variable {a : Apt N} {C : Cell Plane}

/-- Central projection of a linear combination of bits. -/
def trial (U : Model d) (w : d.W) (t : ℝ) (a : Apt N) (C : Cell Plane)
    (x : L → I) (y : I → Cp p) : U.A w t :=
  (U.cuts w t a).proj C (∑ i, algebraMap _ _ (y i) * U.bit w t (x ⁻¹' {i}))

/-- In a model, we ask for vanishing of the trial, with some context
facts (holdings and live bit on the event not equal to k). -/
structure Test (U : Model d) (w : d.W) (t : ℝ) (a : Apt N) (C : Cell Plane)
    (x : L → I) (y : I → Cp p) (k : I) : Prop where
  holds (B) : d.Holds w (0, t) (x ⁻¹' B)
  live : d.Live w t (d.bit (x ⁻¹' {k}ᶜ))
  vanishes : trial U w t a C x y = 0

variable [Law d] {U : Model d} [Good U] {k : I}

lemma Test.extend (h : Test U w t a C x y k) (hw : w ≤ v) :
    Test U v t a C x y k where
  holds B := Law.holds_ext hw (h.holds B)
  live := h.live.extend hw
  vanishes := by
    have e : U.map hw (trial U w t a C x y) = trial U v t a C x y := by
      unfold trial
      rw [Good.map_cuts, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by
        rw [map_mul, AlgHom.commutes, Good.map_bit _ (h.holds _)]
    rw [← e, h.vanishes, map_zero]

/-- If the outside bit has infinite readings, k is the contributing
scalar. So if y k ≠ 0, even the unit has infinite readings. -/
lemma Test.unit (h : Test U w t a C x y k)
    (one : (U.cuts w t a).On C 1)
    (r : ∀ n : ℕ, d.Read w (0, t) (d.bit (x ⁻¹' {k}ᶜ)) n)
    (ne : y k ≠ 0) (b : ℝ) :
    d.Read w (0, t) 1 b := by
  have z : U.bit w t (x ⁻¹' {k}ᶜ) = 0 := by
    refine eq_zero_of_grade (fun b => (Word.bit (h.holds _) h.live).grade.mpr ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact Data.Val.mono ⟨h.live, r n⟩ hn.le
  have e : U.bit w t (x ⁻¹' {k}) = 1 := by
    rw [eq_comm, ← sub_eq_zero,
      ← SpectrumLaw.bit_compl (h.holds _)]
    exact z
  have f (j) (hj : j ≠ k) : U.bit w t (x ⁻¹' {j}) = 0 := by
    have i : x ⁻¹' {j} ∩ x ⁻¹' {k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨r, s⟩ =>
        hj ((Set.mem_singleton_iff.mp r).symm.trans (Set.mem_singleton_iff.mp s))
    rw [← mul_one (U.bit w t _), ← e,
      ← SpectrumLaw.bit_inter (h.holds _) (h.holds _), i, SpectrumLaw.bit_empty]
  have g : algebraMap _ (U.A w t) (y k) = 0 := by
    rw [← h.vanishes, trial, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · rw [e, mul_one, Algebra.algebraMap_eq_smul_one, SpectrumLaw.proj_smul, one.proj_eq]
    · intro j _ hj; rw [f j hj, mul_zero]
  have n : (algebraMap (Cp p) (U.A w t)) 1 = 0 := by
    rw [← mul_inv_cancel₀ ne, map_mul, g, zero_mul]
  have h : Grade (algebraMap (Cp p) (U.A w t) 1) b := by rw [n]; simp
  rw [← BaseLaw.sc_one (d := d)]
  exact ((Word.sc 1).grade.mp h).2

end Focus

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
