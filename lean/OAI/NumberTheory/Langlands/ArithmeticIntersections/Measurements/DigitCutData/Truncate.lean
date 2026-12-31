module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.Surplus

/-!
# Truncation and residue detection

Core of residue activation. Work along direction `s` (scaled to absorb tube
width). `v` is the displacement of one joint record; `v-s` of the other.
Evaluate lifted letter values in x; assume have a surplus for x on direction
shell. Obtain a surplus on an octave for any indicator, presented here as
E P(x), for a side-fiber indicator E and an interpolation polynomial P.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace DigitCutData

open DigitRing Polynomial
open scoped RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {S : DigitCutData p Plane A}
local notation "W" => DigitRing p A

open Cell
variable [DigitLaws]

/-- Bounds on truncation from shell surplus. -/
lemma truncation
    {v s : Plane} {a b : ℝ} (ha : 0 < a)
    {x : W} (hv : S.Bonus v 0 x) (hs : S.Bonus (v-s) 0 x)
    (h : ∀ q, a ≤ ⟪s,q⟫ → ⟪s,q⟫ < b →
      ENNReal.ofReal (⟪v,q⟫ + b) ≤ S.digitProfile 1 x q) :
    ∃ z : W, S.Bonus v 0 z ∧ S.Bonus (v-s) 0 z ∧
      S.Bonus (v+s) (-a) z ∧ S.Bonus (v-s) b (z-x) := by
  let c := halfCell s a ha.ne'
  let z := S.digitCuts.proj c x
  refine ⟨z, fun q => (hv q).trans (S.digitProfile_le_proj ..),
    fun q => (hs q).trans (S.digitProfile_le_proj ..), ?_, ?_⟩
  · intro q
    rcases le_or_gt ⟪s,q⟫ a with hq | hq
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ((hv q).trans (S.digitProfile_le_proj ..))
      rw [inner_add_left]; linarith only [hq]
    let d := halfCell (-s) (-a) (neg_ne_zero.mpr ha.ne')
    have hm : q ∈ d := by rw [mem_halfCell, inner_neg_left, neg_lt_neg_iff]; exact hq
    rw [S.digitProfile_top_of_proj_zero _ _ hm]
    · exact le_top
    · have hz := S.digitCuts.proj_half_add s ha.ne' z
      have he : S.digitCuts.proj c z = z := (S.digitCuts.on_proj ..)
      rwa [he, add_eq_left] at hz
  · intro q
    rcases lt_or_ge ⟪s,q⟫ a with hq | hq
    · have hm : q ∈ c := by rwa [mem_halfCell]
      have hz : S.digitCuts.proj c z = z := (S.digitCuts.on_proj ..)
      have hz' : S.digitCuts.proj c (z-x) = 0 := by rw [map_sub, hz]; exact sub_self _
      rw [S.digitProfile_top_of_proj_zero _ hz' hm]
      exact le_top
    apply le_trans _ (show S.digitProfile 1 x q ≤ _ from
      (le_min (S.digitProfile_le_proj ..) le_rfl).trans (S.digitProfile_sub ..))
    rw [inner_sub_left]
    rcases lt_or_ge ⟪s,q⟫ b with hq' | hq'
    · exact (ENNReal.ofReal_le_ofReal (by linarith only [ha,hq])).trans (h q hq hq')
    · exact (ENNReal.ofReal_le_ofReal (by linarith only [hq'])).trans (hv q)

/-- Lagrange detection. The data on P and u arise when building the indicator
of one of the letters on the side fiber: P takes value 1 at that letter's
value u and `Q(X) = P(X) (X-u)` vanishes on the fiber. -/
lemma detect
    {v s : Plane} {a t d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    {x : W} (hv : S.Bonus v 0 x) (hs : S.Bonus (v-s) 0 x)
    (h : ∀ q, a ≤ ⟪s,q⟫ → ⟪s,q⟫ < t+d →
      ENNReal.ofReal (⟪v,q⟫ + (t+d)) ≤ S.digitProfile 1 x q)
    {e : W} (heid : IsIdempotentElem e) (hev : S.Bonus v 0 e)
    (hem : S.Bonus (v-s) 0 e) (hep : S.Bonus (v+s) 0 e)
    {M : ℕ} (ht : M*a ≤ t-d)
    {P : (AinfC p)[X]} (hP : P.natDegree < M)
    {u : AinfC p} (hu : aeval u P = 1)
    (hroot : e * (aeval x) (P * (X - C u)) = 0)
    {q} (hqt : ⟪s,q⟫ ∈ Set.Icc (t/p) t) :
    ENNReal.ofReal (⟪v,q⟫ + d/p) ≤ S.digitProfile 1 (e * aeval x P) q := by
  obtain ⟨z,hz,hzm,hzp,hsub⟩ := truncation ha hv hs h
  have low (Q : (AinfC p)[X]) (r : Plane) (hr : ⟪s,r⟫ ≤ t) :
      ENNReal.ofReal (⟪v,r⟫ + d) ≤ S.digitProfile 1 (e * aeval z Q - e * aeval x Q) r := by
    rw [← mul_sub]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (((hsub.mul_left hem).eval_sub hzm hs Q) r)
    rw [inner_sub_left]
    linarith only [hr]
  have high (Q : (AinfC p)[X]) (hQ : Q.natDegree ≤ M)
      (r : Plane) (hr : t ≤ ⟪s,r⟫) :
      ENNReal.ofReal (⟪v,r⟫ + d) ≤ S.digitProfile 1 (e * aeval z Q) r := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (((hzp.eval_degree (neg_nonpos.mpr ha.le) Q hQ).mul_left hep) r)
    rw [inner_add_left]
    linarith only [ht,hr]

  let L := e * aeval z P
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp : 0 < (p : ℝ) := zero_lt_one.trans hp₁
  let u' := algebraMap _ W u
  have hue : aeval u' P = 1 := by
    unfold u'
    rw [aeval_algebraMap_apply, hu, map_one]
  have hroot' : S.Bonus v d (L * (z - u')) := by
    have hr : L * (z - u') = e * aeval z (P * (X - C u)) := by
      rw [map_mul, map_sub, aeval_X, aeval_C, ← mul_assoc]
    rw [hr]
    intro r
    rcases le_total ⟪s,r⟫ t with hr|hr
    · have hq := low (P * (X - C u)) r hr
      rwa [hroot,sub_zero] at hq
    · refine high _ (natDegree_mul_le.trans ?_) r hr
      rw [natDegree_X_sub_C]
      exact hP
  have hL : S.Bonus v d (L * (L-1)) := by
    have hLe : L * e = L := by
      unfold L
      rw [mul_right_comm, heid]
    have hr : L * (L-1) = L * (aeval z P - 1) := by
      rw [mul_sub, mul_sub,
        show L * L = L * aeval z P from by
          calc
            _ = (L * e) * aeval z P := (mul_assoc ..).symm
            _ = _ := by rw [hLe]]
    rw [hr, ← hue]
    exact hroot'.eval_sub hz (Bonus.scalar u) P

  have ht' : t ≤ ⟪s,(p : ℝ) • q⟫ := by
    rw [real_inner_smul_right]
    exact (div_le_iff₀' hp).mp hqt.1
  have hx := hL.back ((hz.eval P).mul_left hev) (high P hP.le _ ht')
  have hy := low P q hqt.2
  have hlt := div_le_self hd hp₁.le
  have hfinal := (le_min hx
    ((ENNReal.ofReal_le_ofReal (add_le_add le_rfl hlt)).trans hy)).trans
      (S.digitProfile_sub ..)
  rwa [sub_sub_cancel] at hfinal

end DigitCutData
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
