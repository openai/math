module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts.Support
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Product estimates with polyhedral guards

To reach a depth just below b at q, cut the second factor into layers
based on values of its guard g, with level spacing δ much smaller
than the target error. In each layer from t to t+δ (allowing overhead
to cut), only terms of the first factor coming from frequencies z
with g(q−z) ≤ t+3δ can contribute, up to another δ. Thus we gain
at least b−t−4δ from that factor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open DigitRing MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace PolyGuard

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : E → ℝ}

lemma reflect (hg : PolyGuard g) (q : E) : PolyGuard (fun z => g (q-z)) := by
  classical
  obtain ⟨s,hs,h⟩ := hg
  let f (x : E × ℝ) := (-x.1, ⟪x.1,q⟫ + x.2)
  refine ⟨s.image f, hs.image _, fun z => ?_⟩
  dsimp only
  rw [h, Finset.sup'_image]
  refine Finset.sup'_congr _ rfl (fun x _ => ?_)
  dsimp [f]
  rw [inner_sub_right, inner_neg_left]
  abel

lemma cut (hg : PolyGuard g) {a b : ℝ} (hab : a < b) :
    ∃ c : Cell E, (∀ z ∈ c, g z ≤ b) ∧ ∀ z ∉ c, a ≤ g z := by
  obtain ⟨s,hs,h⟩ := hg
  have chooseR (x : E × ℝ) : ∃ r, a - x.2 ≤ r ∧ r ≤ b - x.2 ∧ r ≠ 0 := by
    have hlt := sub_lt_sub_right hab x.2
    by_cases h0 : a - x.2 = 0
    · exact ⟨_, hlt.le, le_rfl, (h0 ▸ hlt).ne'⟩
    · exact ⟨_, le_rfl, hlt.le, h0⟩
  choose r hl hu ne using chooseR
  refine ⟨s.inf (fun x => Cell.halfCell x.1 (r x) (ne x)), ?_, ?_⟩
  · intro z hz
    rw [h]
    exact Finset.sup'_le _ _ fun x hx => add_le_of_le_sub_right <|
      (Cell.mem_halfCell.mp (Cell.mem_Finset_inf.mp hz x hx)).le.trans (hu x)
  · intro z hz
    by_contra! hlt
    refine hz (Cell.mem_Finset_inf.mpr (fun x hx => Cell.mem_halfCell.mpr ?_))
    exact (lt_sub_iff_add_lt.mpr ((Finset.le_sup' (fun y => ⟪y.1,z⟫ + y.2) hx).trans_lt ((h z).symm.trans_lt hlt))).trans_le
      (hl x)

/-- If a sum lands in this cell around q, shifting to q changes
guard values by very little (one-sided). -/
lemma shift (hg : PolyGuard g) (q : E) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : Cell E, q ∈ c ∧
      ∀ z w, z+w ∈ c → g (q-z) < g w + δ := by
  obtain ⟨s,hs,h⟩ := hg
  -- Rather than a metric bound, cut in finitely many directions.
  have aux (x : E × ℝ) : ∃ d : Cell E, q ∈ d ∧ ∀ u ∈ d, ⟪x.1,q⟫ < ⟪x.1,u⟫ + δ := by
    obtain ⟨d, hd₁, hd₂⟩ := (linear (-x.1)).cut
      (a := -⟪x.1,q⟫ + δ/3) (b := -⟪x.1,q⟫ + δ/2) (by linarith)
    simp only [inner_neg_left] at hd₁ hd₂
    exact ⟨d, by_contra fun nh => by linarith [hd₂ q nh],
      fun u hu => by linarith [hd₁ u hu]⟩
  choose d dm dd using aux
  refine ⟨s.inf d, Cell.mem_Finset_inf.mpr (fun x _ => dm x), fun z w hz => ?_⟩
  rw [h,h]
  apply (Finset.sup'_lt_iff hs).mpr
  intro x hx
  have hi := dd x (z+w) (Cell.mem_Finset_inf.mp hz x hx)
  rw [inner_add_right] at hi
  rw [inner_sub_right]
  linarith [Finset.le_sup' (fun y : E × ℝ => ⟪y.1,w⟫ + y.2) hx]

end PolyGuard

namespace DigitCutData

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)
local notation "R" => DigitRing p A
local notation "P" => S.digitCuts
variable [DigitRing.Laws p A] [S.CutsLaws]

/-- Prove profile bounds on a cell by cutting the right factor. -/
lemma profile_cut {x y : R} {k : ℕ} {q : E} {B : ℝ≥0∞}
    {c : Cell E} (d : Cell E)
    (h : ∀ e ≤ c, e ≤ d ∨ Disjoint e d →
      B ≤ S.digitProfile k (x * (P).proj e y) q) :
    B ≤ S.digitProfile k (x * (P).proj c y) q := by
  obtain ⟨s,hs,hd⟩ := c.exists_isSubdivision_decide {d}
  rw [← (P).sum_proj hs, Finset.mul_sum]
  exact S.le_digitProfile_sum k fun e he => h e (hs.le e he) (hd e he d (by simp))

variable [S.LocalLaws]
variable {x y : DigitRing p A} {k : ℕ} {q : E} {b δ : ℝ} {g : E → ℝ}

private lemma layer_bound (hg : PolyGuard g)
    (hx : ∀ z, ENNReal.ofReal (b - g (q-z)) ≤ S.digitProfile k x z)
    (hd : 0 < δ) {t : ℝ} {c : Cell E} (hc : ∀ w ∈ c, g w ≤ t + 2*δ)
    (hy : (P).On c y) (ht : ENNReal.ofReal t ≤ depth k y) :
    ENNReal.ofReal (b - 4*δ) ≤ S.digitProfile k (x*y) q := by
  obtain ⟨d,din,dout⟩ := (hg.reflect q).cut (a := t + 3*δ) (b := t + 4*δ) (by linarith)
  rw [mul_comm x, ← (P).proj_top x]
  refine S.profile_cut d ?_
  rintro e _ (he | he) <;> rw [mul_comm y]
  · have ex : ENNReal.ofReal (b - 4*δ - t) ≤ depth k ((P).proj e x) := by
      apply S.le_depth_proj_of_forall
      intro z hz
      have : g (q-z) ≤ t + 4*δ := din z (he hz)
      exact (ENNReal.ofReal_le_ofReal (show _ ≤ b - g (q-z) by linarith)).trans (hx z)
    exact (((show ENNReal.ofReal (b - 4*δ) ≤
        ENNReal.ofReal (b-4*δ-t) + ENNReal.ofReal t from by
          simpa using @ENNReal.ofReal_add_le (b-4*δ-t) t).trans (add_le_add ex ht)).trans
        (depth_mul ..)).trans (S.depth_le_digitProfile_self ..)
  · obtain ⟨u,hu,gu⟩ := hg.shift q hd
    rw [S.digitProfile_top_of_proj_zero k _ hu]
    · exact le_top
    refine CellCuts.mul_disjoint_aux ((P).on_proj ..) hy (fun z hz w hw hzw => ?_)
    have hnot : z ∉ d := Cell.disjoint_iff_notMem.mp he hz
    have : t + 3*δ ≤ g (q-z) := dout z hnot
    linarith [gu z w hzw, hc w hw]

private lemma layers (hg : PolyGuard g)
    (hx : ∀ z, ENNReal.ofReal (b - g (q-z)) ≤ S.digitProfile k x z)
    (hy : ∀ z, ENNReal.ofReal (min b (g z)) ≤ S.digitProfile k y z)
    (hd : 0 < δ) (n : ℕ) {t : ℝ} {c : Cell E}
    (hn : b - 4*δ ≤ t + n*δ)
    (ht : ENNReal.ofReal t ≤ depth k ((P).proj c y)) :
    ENNReal.ofReal (b - 4*δ) ≤ S.digitProfile k (x * (P).proj c y) q := by
  induction n generalizing t c with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hn
    exact ((ENNReal.ofReal_le_ofReal hn).trans ht).trans
      ((depth_mono_dvd k (dvd_mul_left ..)).trans (S.depth_le_digitProfile_self ..))
  | succ n ih =>
    by_cases hi : b - 4*δ ≤ t
    · exact ((ENNReal.ofReal_le_ofReal hi).trans ht).trans
        ((depth_mono_dvd k (dvd_mul_left ..)).trans (S.depth_le_digitProfile_self ..))
    obtain ⟨d,din,dout⟩ := hg.cut (a := t+δ) (b := t+2*δ) (by linarith)
    refine S.profile_cut d ?_
    rintro e ec (he | he)
    · exact S.layer_bound hg hx hd (fun w hw => din w (he hw))
        ((P).on_proj ..) (ht.trans (S.depth_digitProj_mono k ec y))
    · refine ih (t := t+δ) ?_ (S.le_depth_proj_of_forall (fun z hz => ?_))
      · rw [Nat.cast_succ, add_mul] at hn
        linarith
      · exact (ENNReal.ofReal_le_ofReal (le_min (by linarith)
          (dout z (Cell.disjoint_iff_notMem.mp he hz)))).trans (hy z)

theorem prove_guard : S.GuardLaw where
  guard_mul {k x y q b g} hg hx hy := by
    refine ofReal_le_by_lt fun r _ hr => ?_
    let δ := (b-r)/4
    have hd : 0 < δ := by unfold δ; linarith
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-4*δ)/δ)
    rw [show r = b-4*δ by unfold δ; ring, ← (P).proj_top y]
    exact S.layers hg hx hy hd n (t := 0)
      (by rw [zero_add]; exact ((div_lt_iff₀ hd).mp hn).le)
      (by simp)

end DigitCutData
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
