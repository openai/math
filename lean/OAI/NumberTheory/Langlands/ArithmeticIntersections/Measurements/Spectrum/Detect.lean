module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.Truncate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
# Letter detection in a spectrum
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Spectrum

open Polynomial DigitRing
open scoped RealInnerProductSpace

section Interpolation

/-- Simple polynomial indicator on a finite set of letters. -/
private lemma point_polynomial {R : Type*} [CommRing R] {X : Type}
    (w : X → R) (i : X) (s : Finset X)
    (h : ∀ j ∈ s, IsUnit (w i - w j)) :
    ∃ P : R[X], P.natDegree ≤ s.card ∧ aeval (w i) P = 1 ∧
      ∀ j ∈ s, aeval (w j) P = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨P,hP,hi,hs⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (h j (Finset.mem_insert_self ..))
    refine ⟨P * ((Polynomial.X - C (w j)) * C u), ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hj]
      exact natDegree_mul_le.trans (add_le_add hP
        ((natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)))
    · rw [map_mul, hi, one_mul, map_mul, map_sub, aeval_X, aeval_C, aeval_C]
      exact hu
    · intro k hk
      rw [map_mul]
      rcases Finset.mem_insert.mp hk with rfl|hk
      · simp
      · rw [hs k hk, zero_mul]



private lemma fiber_polynomial {R : Type*} [CommRing R] {X : Type} [Finite X]
    (w : X → R) (i : X) (fiber : Set X) (hi : i ∈ fiber)
    (h : ∀ j ∈ fiber, i ≠ j → IsUnit (w i - w j)) :
    ∃ P : R[X], P.natDegree < Nat.card fiber ∧ aeval (w i) P = 1 ∧
      fiber.indicator 1 * aeval w P = ({i} : Set X).indicator 1 ∧
      fiber.indicator 1 * aeval w (P * (Polynomial.X - C (w i))) = 0 := by
  classical
  let s := fiber.toFinite.toFinset
  have hs (j) : j ∈ s ↔ j ∈ fiber := by simp [s]
  obtain ⟨P,hP,he,hn⟩ := point_polynomial w i (s.erase i)
    (fun j hj => h j ((hs j).mp (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1.symm)
  have evalAt (j : X) (Q : R[X]) : aeval w Q j = aeval (w j) Q :=
    (aeval_algHom_apply (Pi.evalAlgHom R (fun _ : X => R) j) w Q).symm
  have hid : fiber.indicator 1 * aeval w P = ({i} : Set X).indicator 1 := by
    funext j
    rw [Pi.mul_apply, evalAt]
    by_cases hji : j = i
    · simp [hji,hi,he]
    rw [Set.indicator_of_notMem (show j ∉ ({i} : Set X) from hji)]
    by_cases hj : j ∈ fiber
    · rw [hn j (Finset.mem_erase.mpr ⟨hji,(hs j).mpr hj⟩), mul_zero]
    · rw [Set.indicator_of_notMem hj, zero_mul]
  refine ⟨P, ?_, he, hid, ?_⟩
  · have hsc : Nat.card fiber = s.card := by
      exact (Nat.card_coe_set_eq fiber).trans (Set.ncard_eq_toFinset_card fiber)
    rw [hsc]
    exact hP.trans_lt (Finset.card_erase_lt_of_mem ((hs i).mpr hi))
  · rw [map_mul, ← mul_assoc, hid]
    funext j
    rw [Pi.mul_apply, evalAt, Pi.zero_apply]
    by_cases hji : j = i
    · simp [hji]
    · rw [Set.indicator_of_notMem (show j ∉ ({i} : Set X) from hji), zero_mul]

end Interpolation

open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {N L X : Type} [Finite X]
variable {holds : Book N → Set L → Prop} (S : Spectrum p holds) [ProfileAPI]
variable {t : ℝ} {a : Apt N} {x : L → X} {v : Plane}

private lemma eval_poly (hx : Bits holds (0,t) x) (w z : X → AinfC p)
    (P : (AinfC p)[X]) :
    S.evalDigit t x z * aeval (S.evalDigit t x w) P = S.evalDigit t x (z * aeval w P) := by
  let f : (X → AinfC p) →ₐ[AinfC p] DigitRing p (S.A t) :=
    { S.evalDigit t x with
      map_zero' := map_zero (S.evalDigit t x)
      map_one' := (S.evalDigit_const hx 1).trans (map_one _)
      map_mul' := S.evalDigit_mul hx
      commutes' := fun c => S.evalDigit_const hx c }
  change f z * aeval (f w) P = f (z * aeval w P)
  rw [aeval_algHom_apply, map_mul]

private lemma joint_bound (hx : Bits holds (0,t) x)
    (hv : Bits holds (a.atTime t v) x)
    (w : X → AinfC p) (k) (q) :
    ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile a k (S.evalDigit t x w) q := by
  rw [← S.profile_digit]
  exact (S.baseline hx hv q).le_depth (Reading.valid_digit k w)

variable [DigitLaws]

private lemma point_gain (hx : Bits holds (0,t) x)
    (hv : Bits holds (a.atTime t v) x)
    {w : X → AinfC p} {y : X → unitBall (Cp p)}
    (hwy : ∀ i, Ainf.theta p (Cp p) (w i) = y i) {b : ℝ} (hb : b ≤ Real.log p)
    {q} (hg : ENNReal.ofReal (⟪v,q⟫ + b) ≤ S.profile a t x (.physical y) q) :
    ENNReal.ofReal (⟪v,q⟫ + b) ≤ S.digitProfile a 1 (S.evalDigit t x w) q := by
  apply DigitRing.ofReal_le_by_lt
  intro c hc hc'
  have hl : ENNReal.ofReal c < S.profile a t x (.physical y) q :=
    ofReal_lt_by_le hc.le hc' hg
  have he₁ : ∀ᶠ r in 𝓝 q, ENNReal.ofReal c < S.profile a t x (.physical y) r :=
    S.profile_lsc a t x (Reading.valid_physical y) q _ hl
  have he₂ : ∀ᶠ r in 𝓝 q, c - Real.log p < ⟪v,r⟫ :=
    (show Continuous (fun r => ⟪v,r⟫) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by linarith only [hc',hb]))
  obtain ⟨cell,hq,hcell⟩ := Cell.exists_mem_subset (he₁.and he₂)
  apply (S.cutData t a).profile_gain hq
  · have hh : theta (S.evalDigit t x w) = S.signal t x (fun i => y i) := by
      rw [← ghost_zero, S.evalDigit_ghost hx, Ainf.thetaIterate_zero]
      simp only [hwy]
    rw [hh]
    exact (S.physical_cell hx a y cell c).mpr fun r hr => (hcell hr).1.le
  · exact fun k r hr => (ENNReal.ofReal_le_ofReal (hcell hr).2.le).trans
      (S.joint_bound hx hv _ k r)

/-- Gain for one joint letter indicator on an octave. Inputs: current
tube records, a side record further out, and physical reading bound. -/
lemma detect (hx : Bits holds (0,t) x) {s : Plane}
    (hv : Bits holds (a.atTime t v) x)
    (hs : Bits holds (a.atTime t (v-s)) x)
    {C : Type} [Finite C] {side : X → C}
    (hside : Bits holds (a.atTime t (v+s)) (side ∘ x))
    {w : X → AinfC p} {y : X → unitBall (Cp p)}
    (hwy : ∀ i, Ainf.theta p (Cp p) (w i) = y i)
    {M : ℕ} (hcard : ∀ c, Nat.card {i // side i = c} ≤ M)
    (hsep : ∀ i j, side i = side j → i ≠ j → IsUnit (w i - w j))
    {r T d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (ht : M*r ≤ T-d)
    (hb : T+d ≤ Real.log p)
    (h : ∀ q, r ≤ ⟪s,q⟫ → ⟪s,q⟫ < T+d →
      ENNReal.ofReal (⟪v,q⟫ + (T+d)) ≤ S.profile a t x (.physical y) q)
    (i : X)
    {q} (hqt : ⟪s,q⟫ ∈ Set.Icc (T/p) T) :
    ENNReal.ofReal (⟪v,q⟫ + d/p) ≤
      S.profile a t x (.digit 1 (({i} : Set X).indicator 1)) q := by
  let f : Set X := side ⁻¹' {side i}
  obtain ⟨P,hP,hu,hL,hQ⟩ :=
    fiber_polynomial w i f rfl (fun j hj => hsep i j (Eq.symm hj))
  have hPM : P.natDegree < M := hP.trans_le (hcard (side i))
  rw [S.profile_digit, ← hL, ← S.eval_poly hx]
  have bon (z : X → AinfC p) {v : Plane} (hv : Bits holds (a.atTime t v) x) :
      (S.cutData t a).Bonus v 0 (S.evalDigit t x z) :=
    fun q => by rw [add_zero]; exact S.joint_bound hx hv z 1 q
  refine DigitCutData.detect hr hd (bon w hv) (bon w hs)
    (fun q hq hq' => S.point_gain hx hv hwy hb (h q hq hq')) ?_
    (bon _ hv) (bon _ hs) ?_ ht hPM hu ?_ hqt
  · rw [S.evalDigit_indicator hx]
    exact S.digitBit_isIdempotentElem (hx f)
  · intro q
    rw [add_zero,S.evalDigit_indicator hx]
    exact (S.digit_copy _ _ (hx f)).mp (hside {side i}) q
  · rw [S.eval_poly hx, hQ, map_zero]

end Spectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
