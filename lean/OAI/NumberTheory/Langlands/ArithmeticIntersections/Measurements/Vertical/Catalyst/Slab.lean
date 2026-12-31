module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.Bose.NuAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.Bin

/-!
# Cheap polynomial offers away from center

Use the scalar increment, with old requests at center and high/low vertical extremes. In the long-span limit their envelope blocks everything outside a slab; inside, room created by score slack makes the contribution small.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Catalyst

noncomputable section

open Bose _root_.MeasureTheory Filter Topology
open scoped RealInnerProductSpace

@[expose] def rate (z : Plane) (W : ℝ) : ℝ := 4 * ‖z‖^2 * W + 1

private def loss (a s : ℝ) (p : Plane) :=
  max 0 (max (s*(⟪Complex.I,p⟫-a)) (s*(-⟪Complex.I,p⟫-a)))

private def error (z : Plane) (a δ s : ℝ) (p : Plane) :=
  max (⟪z,p⟫ - δ - loss a s p) 0

private def slab (a : ℝ) : Set Plane := {p | |⟪Complex.I,p⟫| ≤ a}

private theorem loss_eventually (z : Plane) (a δ : ℝ) (p : Plane) :
    ∀ᶠ s in atTop, error z a δ s p =
      (slab a).indicator (fun q ↦ max (⟪z,q⟫-δ) 0) p := by
  simp only [error, loss]
  by_cases h : p ∈ slab a
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    obtain ⟨lo,hi⟩ := abs_le.mp (show |⟪Complex.I,p⟫| ≤ a from h)
    rw [Set.indicator_of_mem h, max_eq_left (max_le
      (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hi))
      (mul_nonpos_of_nonneg_of_nonpos hs (by linarith))), sub_zero]
  · simp only [Set.indicator_of_notMem h]
    change ¬ |⟪Complex.I,p⟫| ≤ a at h
    rcases lt_abs.mp (lt_of_not_ge h) with h' | h'
    · filter_upwards [eventually_ge_atTop ((⟪z,p⟫-δ)/(⟪Complex.I,p⟫-a))] with s hs
      rw [div_le_iff₀ (sub_pos.mpr h')] at hs
      exact max_eq_right (sub_nonpos.mpr (le_max_of_le_right (le_max_of_le_left hs)))
    · filter_upwards [eventually_ge_atTop ((⟪z,p⟫-δ)/(-⟪Complex.I,p⟫-a))] with s hs
      rw [div_le_iff₀ (sub_pos.mpr h')] at hs
      exact max_eq_right (sub_nonpos.mpr (le_max_of_le_right (le_max_of_le_right hs)))

private theorem tendsto_slab [NuAPI] (z : Plane) (a : ℝ) {δ} (hδ : 0 < δ) :
    Tendsto (fun s ↦ ∫ p, error z a δ s p ∂(nu Plane 1)) atTop
      (𝓝 (∫ p in slab a, max (⟪z,p⟫-δ) 0 ∂(nu Plane 1))) := by
  rw [← integral_indicator
    (show MeasurableSet (slab a) from measurableSet_le (by fun_prop) measurable_const)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((NuAPI.law Plane).integrable_call 1 z hδ) ?_
  · exact .of_forall fun s ↦ (show Continuous (error z a δ s) from by
      unfold error loss; fun_prop).aestronglyMeasurable
  · refine .of_forall fun s ↦ .of_forall fun p ↦ ?_
    rw [error, Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (le_max_left ..)) le_rfl
  · exact .of_forall fun p ↦ tendsto_const_nhds.congr' (EventuallyEq.symm (loss_eventually z a δ p))

private theorem eventually_error [NuAPI] [SlabAPI] (z : Plane) {m W δ : ℝ}
    (hm : 0 < m) (hW : 0 < W) (hδ : 0 < δ) :
    ∀ᶠ s in atTop, (∫ p, error z (m*W) δ s p ∂(nu Plane 1)) ≤ rate z W * m / δ := by
  apply (tendsto_slab z (m*W) hδ).eventually_le_const
  have l := SlabAPI.law Complex.I_ne_zero
  calc
    _ ≤ (∫ p in slab (m*W), max (⟪z,p⟫-δ) 0 ∂(Λ Plane)) :=
      integral_mono_measure (Measure.restrict_mono (Set.Subset.refl _) ((NuAPI.law Plane).le 1))
        (.of_forall fun _ ↦ le_max_right ..) (l.integrable_call z _ hδ)
    _ ≤ 4 * ‖z‖^2 * (m*W) / δ := l.call_le Complex.norm_I z (by positivity) hδ
    _ < _ := by
      rw [rate, div_lt_div_iff_of_pos_right hδ]
      nlinarith only [hm]

def center (m d t : ℝ) : AffineEnd Plane := (t • Complex.I, m*d)

def side (m d t s W : ℝ) (i : Bool) : AffineEnd Plane :=
  center m (d - s*W) (if i then t - s else t + s)

def away (m d t : ℝ) (z : Plane) (δ : ℝ) : AffineEnd Plane :=
  (z + t • Complex.I, m*d - δ)

private theorem price (m d t s W : ℝ) (z : Plane) (δ : ℝ) :
    incrementPrice 1 (center m d t) (side m d t s W) (away m d t z δ) =
      ∫ p, error z (m*W) δ s p ∂(nu Plane 1) := by
  apply integral_congr_ae; refine .of_forall fun p ↦ ?_
  have h : Bose.Scalar.peak (center m d t) (side m d t s W) p =
      t * ⟪Complex.I,p⟫ + m*d + loss (m*W) s p := by
    refine eq_of_forall_ge_iff fun q ↦ ?_
    rw [Bose.Scalar.peak_le_iff, loss, add_max, add_max, add_zero]
    simp only [Bool.forall_bool, side, center, Bool.false_eq_true, ite_false, ite_true, aff,
      real_inner_smul_left, max_le_iff]
    ring_nf
  dsimp only
  rw [h, error, aff, away]
  simp only [inner_add_left, real_inner_smul_left]
  ring_nf

structure Sale (z : Plane) (W s m δ : ℝ) : Prop where
  span : 0 < s
  width : 0 < W
  degree : 0 < m
  positive : 0 < δ
  bound : ∀ (d t : ℝ),
    incrementPrice 1 (center m d t) (side m d t s W) (away m d t z δ)
      ≤ rate z W * m / δ

theorem eventually_sale [NuAPI] [SlabAPI] (z : Plane) {m W δ : ℝ}
    (hm : 0 < m) (hW : 0 < W) (hδ : 0 < δ) :
    ∀ᶠ s in atTop, Sale z W s m δ := by
  filter_upwards [eventually_error z hm hW hδ, eventually_gt_atTop 0]
    with s h hs using ⟨hs,hW,hm,hδ,fun d t ↦ price m d t s W z δ ▸ h⟩

open Oscillator
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {z : Plane} {m d t s W δ : ℝ}

abbrev dest (a : Apt N) (t : ℝ) (z : Plane) : Book N := ((a.site z).1, z.im + t)

private theorem Sale.price [IncrementAPI] (sale : Sale z W s m δ)
    (a : Apt N) {u : Waves c.s p L}
    (h : Available c P K ⟨(0,t), m*d, u⟩)
    (hl : Available c P K ⟨(0,t-s), m*(d-s*W), u⟩)
    (hr : Available c P K ⟨(0,t+s), m*(d-s*W), u⟩) :
    Charge c P K {⟨dest a t z, m*d-δ, u⟩} (rate z W * m / δ) := by
  have M := sale.degree
  have W₀ := sale.width
  have s₀ := sale.span
  have e := IncrementAPI.increment a u zero_lt_one (P := P) (K := K)
    (center m d t) (side m d t s W) (away m d t z δ)
    (fun i ↦ mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) M.le)
    (sub_lt_self _ sale.positive)
    (by simpa [Offer.affine, center, Apt.site])
    (by intro i; cases i <;> simpa [Offer.affine, side, center, Apt.site])
  simpa [dest, Offer.affine, away, Apt.site] using e.mono (sale.bound d t)

open MvPolynomial

variable {J : Type}

variable (c) in
/-- Formal homogeneity certificate, at most the indicated normalized length. -/
@[expose] def Fits (m : ℝ) (F : c.s.ι → Poly p J) : Prop :=
  ∀ᶠ i in c.s.U, ∀ C : Colors (Poly p J), (∀ j, C.has (X j) 1) →
    ∃ n : ℕ, (n : ℝ) ≤ m * c.frame.k i ∧ C.has (F i) n

variable {F : c.s.ι → Poly p J} {V : J → Signal p L}

theorem Fits.gauss (h : Fits c m F) {d : ℝ} (hd : d ≤ 0) :
    ∀ᶠ i in c.s.U, Gauss (fun _ ↦ d) (F i) (m * d * c.frame.k i) := by
  let C : Colors (Poly p J) :=
    { has := fun P n ↦ Gauss (fun _ ↦ d) P (n * d)
      zero := fun _ ↦ gauss_zero
      one := by simpa using (gauss_one (p := p) (b := fun _ : J ↦ d))
      add := Gauss.add
      neg := Gauss.neg
      mul := fun a b ↦ by rw [Nat.cast_add, add_mul]; exact a.mul b }
  filter_upwards [h] with i hi
  obtain ⟨n,hn,g⟩ := hi C fun j ↦ by
    change Gauss _ _ _; rw [Nat.cast_one, one_mul]; exact gauss_X _
  rw [mul_right_comm]
  exact Gauss.mono g (mul_le_mul_of_nonpos_right hn hd)

theorem Fits.tame (h : Fits c m F) : Tame c.s (fun i ↦ {F i}) where
  degree := by
    let C : Colors (Poly p J) :=
      { has := fun P n ↦ P.totalDegree ≤ n
        zero := by simp
        one := by simp
        add := fun a b ↦ (totalDegree_add ..).trans (max_le a b)
        neg := fun a ↦ by simpa
        mul := fun a b ↦ (totalDegree_mul ..).trans (add_le_add a b) }
    obtain ⟨D,hD⟩ := exists_nat_gt m
    refine ⟨D, ?_⟩
    filter_upwards [h] with i hi P hP
    obtain ⟨n,hn,g⟩ := hi C fun j ↦ by change (X j).totalDegree ≤ 1; simp
    rw [Set.mem_singleton_iff.mp hP]
    apply le_trans g
    have t : (n : ℝ) ≤ D * (c.s.K i : ℝ) :=
      hn.trans ((mul_le_mul_of_nonneg_right hD.le (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast c.frame.k_le i) (by positivity)))
    exact_mod_cast t
  grade := by
    refine ⟨0, ?_⟩
    filter_upwards [h.gauss le_rfl] with i hi
    simp at hi ⊢; exact hi
  defined := .of_forall fun E ↦ by
    let C : Colors (Poly p J) :=
      ⟨fun P _ ↦ Defined E P, fun _ ↦ defined_zero, defined_one,
        Defined.add, Defined.neg, Defined.mul⟩
    filter_upwards [h] with i hi P hP
    rw [Set.mem_singleton_iff.mp hP]
    exact (hi C fun _ ↦ defined_X).choose_spec.2

variable [Finite J]

abbrev ink {s : OC.Scale} (F : s.ι → Poly p J) (V : J → Signal p L) : Waves s p L :=
  fun l i ↦ bind₁ (fun j ↦ V j l) (F i)

omit [Finite L] in
theorem Fits.proper (h : Fits c m F) (l : ∀ j, K.Live t (V j)) :
    Proper K.osc (ink F V) := by
  intro u
  refine Osc.legal_here (t := t) (fun i ↦ Osc.here_bind _ (fun j ↦ (l j).here u)) ?_
  simpa only [ink, Set.image_singleton] using h.tame.bind (fun j ↦ V j u)

variable (c P K) in
@[expose] def Bank (t d : ℝ) (X : Signal p L) : Prop :=
  K.Live t X ∧ Supply c P K (0,t) X d

variable (c P K) in
structure Wide (t s d W : ℝ) (X : Signal p L) : Prop where
  center : Bank c P K t d X
  left : Bank c P K (t-s) (d-s*W) X
  right : Bank c P K (t+s) (d-s*W) X

variable [GateAPI] [Nontrivial N]

theorem Fits.available (h : Fits c m F) (hk : K.Good) (hd : d ≤ 0)
    (l : ∀ j, Bank c P K t d (V j)) {b} (hb : b ≤ m*d) :
    Available c P K ⟨(0,t), b, ink F V⟩ := by
  apply (GateAPI.law c P K).available_poly hk (fun j ↦ (l j).1) (fun j ↦ (l j).2)
    (Q := fun _ ↦ F) (fun _ _ _ ↦ rfl) (fun _ ↦ h.tame)
  intro _ a ha
  filter_upwards [h.gauss hd] with i hi
  exact hi.mono (mul_le_mul_of_nonneg_right (ha.le.trans hb) (by positivity))

theorem Fits.charge [IncrementAPI] (h : Fits c m F) (sale : Sale z W s m δ)
    (hk : K.Good) (hd : d ≤ 0) (l : ∀ j, Wide c P K t s d W (V j))
    (a : Apt N) {b} (hb : b ≤ m*d - δ) :
    Charge c P K {⟨dest a t z, b, ink F V⟩} (rate z W * m / δ) := by
  let d' := (b+δ) / m
  have e : m*d' = b+δ := mul_div_cancel₀ _ sale.degree.ne'
  have le : m*d' ≤ m*d := by rw [e]; linarith
  have lo : m*(d'-s*W) ≤ m*(d-s*W) := by linarith
  have n : d-s*W ≤ 0 := sub_nonpos.mpr (hd.trans (mul_pos sale.span sale.width).le)
  rw [show b = m*d'-δ by rw [e]; ring]
  exact sale.price a (h.available hk hd (fun j ↦ (l j).center) le)
    (h.available hk n (fun j ↦ (l j).left) lo)
    (h.available hk n (fun j ↦ (l j).right) lo)

end

end Catalyst
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
