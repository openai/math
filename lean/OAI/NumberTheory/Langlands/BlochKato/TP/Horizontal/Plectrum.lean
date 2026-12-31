module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Choir.ChoirRotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.MarkerPass.Verse

/-!
# The charged markers and their heights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open ED

variable {K d J : Type} [DecidableEq d]
variable {C : Choir K d J} {χ : Chime K d}

/-- Marker used for the given row, valued in Gaussian rationals. -/
def pick (C : Choir K d J) (b : C.B) (k : Fin (C.copies b)) (i : Fin (C.wide b)) :
    d → GaussRat :=
  Pi.single (C.mark b k i) 1

private lemma mark_sum {ι : Type} [Fintype ι] (f : ι → d) (x : ι → ℚ) :
    GaussRat.toComplex ∘ (∑ i, x i • Pi.single (f i) 1) =
    ∑ i, Pi.single (f i) ((x i : ℝ) : ℂ) := by
  ext j : 1
  simp only [Function.comp_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, apply_ite GaussRat.toComplex]

variable [Group K] [Fintype d] [Fintype J] {p : ℕ} [Fact p.Prime] {r : Rotor K p J}

lemma pick_first (hc : C.Sound χ r.U) (b : C.B) (x : Fin (C.copies b) → ℚ) :
    χ.wt (GaussRat.toComplex ∘ (∑ k, x k • pick C b k (C.first b))) =
      ∑ k, (x k : ℝ) ^ 2 := by
  unfold pick
  rw [mark_sum (fun k => C.mark b k (C.first b)), hc.wt_first]

lemma pick_one (hc : C.Sound χ r.U) (b : C.B) (k : Fin (C.copies b)) (i : Fin (C.wide b)) :
    χ.wt (GaussRat.toComplex ∘ pick C b k i) = 1 := by
  have t : ∀ x : Fin (C.wide b) → ℚ,
      χ.wt (GaussRat.toComplex ∘ (∑ i, x i • pick C b k i)) = ∑ i, (x i : ℝ)^2 := by
    intro x
    unfold pick
    rw [mark_sum, hc.wt]
  simpa [ite_smul, apply_ite ((↑) : ℚ → ℝ), ite_pow] using t (fun j => if j = i then 1 else 0)

lemma pick_pair (hc : C.Sound χ r.U)
    (b : C.B) (k : Fin (C.copies b)) (i : Fin (C.wide b))
    (a : ℕ) (s : ℤ) (c : Fin (C.wide b) → ℤ) (z : TimeGroup K) :
    χ.pair (GaussRat.toComplex ∘ (a • s • pick C b k i))
      (GaussRat.toComplex ∘ (-(a • ∑ j, c j • pick C b k j))) z =
    ∑ j, ((a : ℝ) * (s * (C.rotor p b).X z i j - c j)) ^ 2 := by
  have hx :
      GaussRat.toComplex ∘ (a • s • pick C b k i) =
      Pi.single (C.mark b k i) (((a : ℝ) * s : ℝ) : ℂ) := by
    ext j : 1
    simp [pick, Pi.single_apply, apply_ite GaussRat.toComplex]
  have hy :
      GaussRat.toComplex ∘ (-(a • ∑ j, c j • pick C b k j)) =
      ∑ j, Pi.single (C.mark b k j) ((-((a : ℝ) * c j) : ℝ) : ℂ) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    ext i' : 1
    simp only [Function.comp_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i' = C.mark b k j <;> simp [pick, h]
  rw [hx, hy, hc.pair b k i _ (fun j => (a : ℝ) * c j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Choir.rotor, Matrix.smul_apply, smul_eq_mul]
  ring

lemma pick_pass (hc : C.Sound χ r.U) (b : C.B) (k : Fin (C.copies b)) :
    MarkerPass χ (C.rotor p b).X (pick C b k) :=
  ⟨pick_one hc b k,pick_pair hc b k⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
