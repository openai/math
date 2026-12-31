module

public import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.NI

/-!
# Hyperfinite arrays of Col points

With `ι : ℕ → Type`, `Ultra ι` denotes sequences of indices `j : ∀ i, ι i`
modulo eventual equality. Use `Ultra ι` particularly when the index types are always
nonempty (so eventual indices can be extended to total sequences).

`ColArray ι E` (for finite index types) models arrays with values in `DCol E`.
`cget` indexes into an array at a point of `Ultra ι`. For always nonempty index
types, arrays are extensional, max-normed, and correspond exactly to nearly-internal
functions.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Filter

section

section Ultra

variable {ι κ : ℕ → Type}

def ultraSetoid (ι : ℕ → Type) : Setoid (∀ i, ι i) where
  r x y := Ev i, x i = y i
  iseqv := {
    refl _ := Eventually.of_forall fun _ => rfl
    symm h := h.mono fun _ => Eq.symm
    trans h k := (h.and k).mono fun _ p => p.1.trans p.2
  }

/-- Dependent ultraproduct. -/
def Ultra (ι : ℕ → Type) := Quotient (ultraSetoid ι)

namespace Ultra

def mk (x : ∀ i, ι i) : Ultra ι := Quotient.mk _ x

theorem mk_eq_mk {x y : ∀ i, ι i} : mk x = mk y ↔ Ev i, x i = y i :=
  Quotient.eq

@[elab_as_elim]
theorem inductionOn {motive : Ultra ι → Prop} (z : Ultra ι)
    (h : ∀ x, motive (mk x)) : motive z :=
  Quotient.inductionOn z h

instance [∀ i, Nonempty (ι i)] : Nonempty (Ultra ι) :=
  ⟨mk (fun _ => Classical.ofNonempty)⟩

instance : Model (Ultra ι) ι where
  rel x z := mk x = z
  sound' hx hy := hx.symm.trans hy
  exists' z := inductionOn z fun x => ⟨x, rfl⟩

theorem represents_mk (x : ∀ i, ι i) : Represents x (mk x) := rfl

theorem mk_reprSeq (z : Ultra ι) : mk (reprSeq z) = z := represents_reprSeq z

theorem represents_iff {x : ∀ i, ι i} {z : Ultra ι} : Represents x z ↔ mk x = z := .rfl

theorem ev_eq {x y : ∀ i, ι i} {z : Ultra ι} (hx : Represents x z) (hy : Represents y z) :
    Ev i, x i = y i :=
  mk_eq_mk.mp ((represents_iff.mp hx).trans (represents_iff.mp hy).symm)

def map (f : ∀ i, ι i → κ i) : Ultra ι → Ultra κ :=
  Quotient.map (fun x i => f i (x i)) (fun _ _ h => h.mono fun _ => congrArg _)

@[simp]
theorem map_mk (f : ∀ i, ι i → κ i) (x : ∀ i, ι i) :
    map f (mk x) = mk (fun i => f i (x i)) := rfl

theorem represents_map (f : ∀ i, ι i → κ i) {x : ∀ i, ι i} {z : Ultra ι} (hx : Represents x z) :
    Represents (fun i => f i (x i)) (map f z) := by
  rw [← represents_iff.mp hx]; exact represents_mk _

theorem ni_map (f : ∀ i, ι i → κ i) : NearlyInternal (map f) :=
  ⟨f, fun _ _ _ => represents_map _⟩

end Ultra
end Ultra

variable [Scale]

abbrev ColArray (ι E : ℕ → Type) [∀ i, Fintype (ι i)] [∀ i, SeminormedAddCommGroup (E i)] :=
  DCol (fun i => ι i → E i)

variable {ι E : ℕ → Type} [∀ i, Fintype (ι i)] [∀ i, SeminormedAddCommGroup (E i)]

def cget (a : ColArray ι E) (j : Ultra ι) : DCol E :=
  DCol.lift fun i => reprSeq a i (reprSeq j i)

variable [∀ i, NormedSpace ℝ (E i)]

theorem Represents.cget {x : ∀ i, ι i → E i} {a : ColArray ι E} (hx : Represents x a)
    {j : ∀ i, ι i} {k : Ultra ι} (hj : Represents j k) :
    Represents (fun i => x i (j i)) (cget a k) := by
  let x₀ := reprSeq a
  let j₀ := reprSeq k
  have hx₀ : Represents x₀ a := represents_reprSeq a
  have hj₀ : Represents j₀ k := represents_reprSeq k
  have h : Represents (fun i => x₀ i (j₀ i)) (AsymptoticField.cget a k) :=
    DCol.represents_lift (hx₀.poly.mono (Eventually.of_forall fun i => norm_le_pi_norm ..))
  refine h.congr_rapid (((hx.eq_iff hx₀).mp rfl).mono ?_)
  refine (Ultra.ev_eq hj hj₀).mono fun i hi => ?_
  change ‖x i (j i) - x₀ i (j₀ i)‖ ≤ ‖x i - x₀ i‖
  rw [hi]
  exact norm_le_pi_norm (x i - x₀ i) (j₀ i)

theorem ni_cget : NearlyInternal (fun p : ColArray ι E × Ultra ι => cget p.1 p.2) :=
  ⟨fun _ p => p.1 p.2, fun _ _ _ h => h.fst.cget h.snd⟩

theorem norm_cget_le (a : ColArray ι E) (k : Ultra ι) : ‖cget a k‖ ≤ ‖a‖ :=
  ((represents_reprSeq a).cget (represents_reprSeq k)).norm_le_norm_of_ev (represents_reprSeq a)
    (Eventually.of_forall fun _ => norm_le_pi_norm ..)

@[simp]
theorem cget_zero (k : Ultra ι) : cget (0 : ColArray ι E) k = 0 :=
  (Represents.zero.cget (represents_reprSeq k)).eq Represents.zero

@[simp]
theorem cget_neg (a : ColArray ι E) (k : Ultra ι) : cget (-a) k = -cget a k :=
  ((represents_reprSeq a).neg.cget (represents_reprSeq k)).eq
    ((represents_reprSeq a).cget (represents_reprSeq k)).neg

@[simp]
theorem cget_add (a b : ColArray ι E) (k : Ultra ι) :
    cget (a + b) k = cget a k + cget b k := by
  have ha := represents_reprSeq a
  have hb := represents_reprSeq b
  have hk := represents_reprSeq k
  exact ((ha.add hb).cget hk).eq ((ha.cget hk).add (hb.cget hk))

@[simp]
theorem cget_sub (a b : ColArray ι E) (k : Ultra ι) :
    cget (a - b) k = cget a k - cget b k := by
  simp only [sub_eq_add_neg, cget_add, cget_neg]

@[simp]
theorem cget_smul (r : 𝓡) (a : ColArray ι E) (k : Ultra ι) :
    cget (r • a) k = r • cget a k := by
  have ha := represents_reprSeq a
  have hr := represents_reprSeq r
  have hk := represents_reprSeq k
  exact ((hr.smul ha).cget hk).eq (hr.smul (ha.cget hk))

def cgetL (k : Ultra ι) : ColArray ι E →L[𝓡] DCol E :=
  let f : ColArray ι E →ₗ[𝓡] DCol E :=
    { toFun := fun a => cget a k
      map_add' := fun _ _ => cget_add ..
      map_smul' := fun _ _ => cget_smul .. }
  f.mkContinuous 1 (fun a => (norm_cget_le _ _).trans_eq (one_mul ‖a‖).symm)

@[simp]
theorem cgetL_apply (k : Ultra ι) (a : ColArray ι E) : cgetL k a = cget a k := rfl

variable [∀ i, Nonempty (ι i)]

omit [Scale] [∀ i, NormedSpace ℝ (E i)] in
private theorem exists_array_argmax (x : ∀ i, ι i → E i) :
    ∃ j : ∀ i, ι i, ∀ i, ‖x i‖ ≤ ‖x i (j i)‖ := by
  choose j hj using fun i => Finite.exists_max (fun k => ‖x i k‖)
  exact ⟨j, fun i => (pi_norm_le_iff_of_nonempty _).mpr (hj i)⟩

namespace ColArray

theorem exists_norm_cget_eq (a : ColArray ι E) : ∃ k, ‖cget a k‖ = ‖a‖ := by
  obtain ⟨j, hj⟩ := exists_array_argmax (reprSeq a)
  refine ⟨Ultra.mk j, le_antisymm (norm_cget_le ..) ?_⟩
  have ha := represents_reprSeq a
  exact ha.norm_le_norm_of_ev (ha.cget (Ultra.represents_mk j)) (Eventually.of_forall hj)

theorem norm_le_iff {a : ColArray ι E} {r : ℝ} :
    ‖a‖ ≤ r ↔ ∀ k, ‖cget a k‖ ≤ r := by
  refine ⟨fun h k => (norm_cget_le ..).trans h, fun h => ?_⟩
  obtain ⟨k, hk⟩ := a.exists_norm_cget_eq
  exact hk.symm.trans_le (h k)

theorem ext {a b : ColArray ι E} (h : ∀ k, cget a k = cget b k) : a = b := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (norm_le_iff.mpr fun k => ?_))
  rw [cget_sub, h, sub_self, norm_zero]

theorem represents_iff {x : ∀ i, ι i → E i} {a : ColArray ι E} :
    Represents x a ↔ ∀ j : ∀ i, ι i, Represents (fun i => x i (j i)) (cget a (Ultra.mk j)) := by
  refine ⟨fun hx j => hx.cget (Ultra.represents_mk j), fun h => ?_⟩
  obtain ⟨j, hj⟩ := exists_array_argmax (x - reprSeq a)
  have h₀ := represents_reprSeq a
  exact h₀.congr_rapid ((((h j).eq_iff (h₀.cget (Ultra.represents_mk j))).mp rfl).mono
    (Eventually.of_forall hj))

theorem exists_of_ni {f : Ultra ι → DCol E} (hf : NearlyInternal f) :
    ∃ a : ColArray ι E, cget a = f := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨j, hj⟩ := exists_array_argmax x
  have hpg : PolyGrowth x :=
    (hx (Set.mem_univ _) (Ultra.represents_mk j)).poly.mono (Eventually.of_forall hj)
  refine ⟨DCol.lift x, funext fun k => ?_⟩
  have hk := represents_reprSeq k
  exact ((DCol.represents_lift hpg).cget hk).eq (hx (Set.mem_univ _) hk)

def ofFn (f : Ultra ι → DCol E) : ColArray ι E :=
  Classical.epsilon fun a => cget a = f

theorem cget_ofFn {f : Ultra ι → DCol E} (hf : NearlyInternal f) : cget (ofFn f) = f :=
  Classical.epsilon_spec (exists_of_ni hf)

omit [∀ i, Nonempty (ι i)] in
theorem ni (a : ColArray ι E) : NearlyInternal (cget a) :=
  ⟨reprSeq a, fun _ _ _ => (represents_reprSeq a).cget⟩

@[simp]
theorem ofFn_cget (a : ColArray ι E) : ofFn (cget a) = a :=
  ext (congrFun (cget_ofFn a.ni))

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

theorem niOn_iff {f : X → ColArray ι E} :
    NearlyInternalOn f S ↔ NearlyInternalOn
      (fun p : X × Ultra ι => cget (f p.1) p.2) (S ×ˢ Set.univ) := by
  constructor
  · exact fun h => ni_cget.after (h.liftLeft.prod NearlyInternalOn.id.snd)
  · rintro ⟨g, hg⟩
    refine ⟨fun i x j => g i (x, j), fun _ z hm h => represents_iff.mpr fun j => ?_⟩
    exact @hg _ (z, Ultra.mk j) ⟨hm, Set.mem_univ _⟩ (h.prod (Ultra.represents_mk j))

theorem niOn_ofFn {f : X → Ultra ι → DCol E}
    (hf : NearlyInternalOn (Function.uncurry f) (S ×ˢ Set.univ)) :
    NearlyInternalOn (fun x => ofFn (f x)) S := by
  exact niOn_iff.mpr (hf.congr fun _ hz => congrFun (cget_ofFn (hf.holdLeft hz.1)) _)

end ColArray

end

/-!
## Coordinate tests on hyperfinite boxes

For polynomial dimension, two nearly-internal linear maps on a Col array of scalars are
equal as soon as they agree on the coordinate vectors, even though these "basis" vectors
need not span. Moreover the map has honest linear representatives.

Used in GL (real finite-dimensional factorization) and at replay (monitor a
hyperfinite list of probes for each impulse).
-/

open scoped Classical

variable [Scale] {ι : ℕ → Type} [∀ i, Fintype (ι i)]

/-- The coordinate unit vector. -/
def cbasis (k : Ultra ι) : ColArray ι (fun _ => ℝ) :=
  DCol.lift fun i => Pi.single (reprSeq k i) 1

theorem Represents.cbasis {j : ∀ i, ι i} {k : Ultra ι}
    (h : Represents j k) :
    Represents (fun i => Pi.single (j i) 1) (cbasis k) := by
  unfold AsymptoticField.cbasis
  refine (DCol.represents_lift ((PolyGrowth.const (1 : ℝ)).mono ?_)).congr ?_
  · exact Eventually.of_forall fun _ => by rw [Pi.norm_single]
  filter_upwards [Ultra.ev_eq (represents_reprSeq k) h] with i hi
  ext y; simp [Pi.single_apply, hi]

theorem ni_cbasis : NearlyInternal (cbasis (ι := ι)) :=
  ⟨fun _ j => Pi.single j 1, fun _ _ _ h => h.cbasis⟩

@[simp]
theorem norm_cbasis (k : Ultra ι) : ‖cbasis k‖ = 1 := by
  rw [← norm_one (α := 𝓡)]
  exact (represents_reprSeq k).cbasis.norm_eq_norm_of_ev Represents.one
    (.of_forall fun _ => Pi.norm_single _)

/-! ### Hyperfinite summation -/

open Finset

omit [Scale] in
/-- Elementary telescoping estimate: compare a sum to a function of a sum, by testing
the worst error in the one-term increment. -/
private theorem sum_gap {A B I : Type} [AddCommMonoid A] [SeminormedAddCommGroup B]
    [Fintype I] [Nonempty I] (g : A → B) (u : I → A) (v : I → B) :
    ∃ j : I, ∃ s : Finset I,
      ‖(∑ k, v k) - (g (∑ k, u k) - g 0)‖ ≤ (Fintype.card I : ℝ) *
        ‖v j - (g (u j + ∑ k ∈ s, u k) - g (∑ k ∈ s, u k))‖ := by
  let d (p : I × Finset I) :=
    v p.1 - (g (u p.1 + ∑ k ∈ p.2, u k) - g (∑ k ∈ p.2, u k))
  obtain ⟨⟨j, s⟩, h⟩ := Finite.exists_max (fun p => ‖d p‖)
  let gap (t : Finset I) := (∑ k ∈ t, v k) - (g (∑ k ∈ t, u k) - g 0)
  suffices ∀ t, ‖gap t‖ ≤ (t.card : ℝ) * ‖d (j, s)‖ from ⟨j, s, this univ⟩
  intro t
  induction t using Finset.induction_on with
  | empty => simp [gap]
  | @insert i t hi ih =>
    have : gap (insert i t) = gap t + d (i, t) := by
      simp only [gap, d, sum_insert hi]
      abel
    rw [this, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (norm_add_le ..).trans (add_le_add ih (h _))

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

section
variable [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]
variable [∀ i, SeminormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]

/-- Nearly-internal linear maps commute with internal sums over sets of
polynomially bounded cardinality. -/
theorem NearlyInternalOn.represents_map_sum [∀ i, Nonempty (ι i)]
    {f : X →L[𝓡] Y} (hf : NearlyInternal f)
    (hι : PolyGrowth (fun i => (Fintype.card (ι i) : ℝ)))
    {u : ∀ i, ι i → X₀ i} {v : ∀ i, ι i → Y₀ i}
    (huv : ∀ j : ∀ i, ι i, ∃ x : X, Represents (fun i => u i (j i)) x ∧
      Represents (fun i => v i (j i)) (f x))
    {x : X} (hx : Represents (fun i => ∑ k, u i k) x) :
    Represents (fun i => ∑ k, v i k) (f x) := by
  obtain ⟨g, hg⟩ := hf
  have hrep : Represents (fun i => g i (∑ k, u i k) - g i 0) (f x) := by
    simpa using (hg (Set.mem_univ _) hx).sub (hg (Set.mem_univ 0) Represents.zero)
  refine hrep.congr_rapid ?_
  choose j s hs using fun i => sum_gap (g i) (u i) (v i)
  let w i := ∑ k ∈ s i, u i k
  obtain ⟨y, hw⟩ : ∃ y : X, Represents w y := by
    refine poly_iff_represents.mp ?_
    choose jm hm using fun i => Finite.exists_max (fun k => ‖u i k‖)
    obtain ⟨xm, hm', _⟩ := huv jm
    refine hι.mul_bound hm'.poly (Eventually.of_forall fun i => ?_)
    rw [Real.norm_eq_abs, Nat.abs_cast]
    refine (norm_sum_le_of_le (s i) (fun k _ => hm i k)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (norm_nonneg _)
  obtain ⟨z, hu, hv⟩ := huv j
  have herr := (hv.eq_iff ((hg (Set.mem_univ _) (hu.add hw)).sub
    (hg (Set.mem_univ _) hw))).mp (by rw [map_add, add_sub_cancel_right])
  refine hι.mul_bound_rapid herr (Eventually.of_forall fun i => ?_)
  rw [Real.norm_eq_abs, Nat.abs_cast]
  exact hs i

end

theorem NearlyInternalOn.ext_cbasis [ModelVectorSpace Y Y₀] [∀ i, Nonempty (ι i)]
    {f g : ColArray ι (fun _ => ℝ) →L[𝓡] Y}
    (hf : NearlyInternal f) (hg : NearlyInternal g)
    (hι : PolyGrowth (fun i => (Fintype.card (ι i) : ℝ)))
    (h : ∀ k, f (cbasis k) = g (cbasis k)) : f = g := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := Y) (Z₀ := Y₀)
  refine ContinuousLinearMap.ext fun x => ?_
  have hn : NearlyInternal ⇑(f - g) := hf.sub hg
  let u i k := reprSeq x i k • (Pi.single k 1 : ι i → ℝ)
  have hx : Represents (fun i => ∑ k, u i k) x :=
    (represents_reprSeq x).congr (Eventually.of_forall fun i => by
      ext k; simp [u, Finset.sum_apply, Pi.single_apply])
  apply sub_eq_zero.mp
  apply Represents.eq _ Represents.zero
  simpa only [sum_const_zero, sub_apply] using hn.represents_map_sum (v := fun _ _ => 0) hι (fun j =>
    ⟨_, ((represents_reprSeq x).cget (Ultra.represents_mk j)).smul (Ultra.represents_mk j).cbasis,
      by rw [sub_apply, map_smul, map_smul, h, sub_self]; exact Represents.zero⟩) hx

/-! ### Existence of linear representatives -/

open Module

omit [Scale] in
/-- Every finite-dimensional real normed space has an Auerbach basis:
maximize volume of the simplex based at zero in the unit ball. -/
theorem auerbach (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ j, ‖b j‖ ≤ 1) ∧
      ∀ j x, ‖b.coord j x‖ ≤ ‖x‖ := by
  let a := finBasis ℝ E
  have ha : Continuous fun v => ‖a.det v‖ := by
    simp only [Basis.det_apply]
    refine ((continuous_matrix fun i j => ?_).matrix_det).norm
    simp only [Basis.toMatrix_apply, ← Basis.coord_apply]
    exact (a.coord i).toContinuousLinearMap.continuous.comp (continuous_apply j)
  obtain ⟨v, hv, hm⟩ := (isCompact_closedBall 0 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) ha.continuousOn
  have hp : 0 < ‖a.det v‖ := by
    let r := ‖⇑a‖ + 1
    have hr : 0 < r := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
    have h : r⁻¹ • ⇑a ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_iff₀ hr, mul_one]
      exact le_add_of_nonneg_right zero_le_one
    refine lt_of_lt_of_le ?_ (hm h)
    change 0 < ‖a.det (fun i => r⁻¹ • a i)‖
    rw [a.det.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one, prod_const]
    exact norm_pos_iff.mpr (pow_ne_zero _ (inv_ne_zero hr.ne'))
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hv
  obtain ⟨hi, hs⟩ := a.is_basis_iff_det.mpr (norm_pos_iff.mp hp).isUnit
  let b := Basis.mk hi hs.ge
  refine ⟨b, by simpa [b] using hv, fun j => ?_⟩
  have h : ‖(b.coord j).toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
    have hm' : Function.update v j x ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      by_cases hk : k = j
      · rw [hk, Function.update_self, hx]
      · rw [Function.update_of_ne hk]
        exact hv k
    rw [← mul_le_mul_iff_right₀ hp, mul_one, ← norm_smul]
    change ‖(a.det v • (Basis.mk hi hs.ge).coord j) x‖ ≤ _
    rw [a.det_smul_mk_coord_eq_det_update]
    exact hm hm'
  intro x
  simpa using ((b.coord j).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

-- Include a zero term to keep the index type inhabited in dimension zero.
omit [Scale] in
private theorem padded_frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (v : Option (Fin (finrank ℝ E)) → E)
      (l : Option (Fin (finrank ℝ E)) → (E →L[ℝ] ℝ)),
      (∀ j, ‖v j‖ ≤ 1) ∧ (∀ j x, ‖l j x‖ ≤ ‖x‖) ∧ ∀ x, ∑ j, l j x • v j = x := by
  obtain ⟨b, hb, h⟩ := auerbach E
  refine ⟨(·.elim 0 b), (·.elim 0 (fun j => (b.coord j).toContinuousLinearMap)), ?_, ?_, ?_⟩
  · rintro (_ | j)
    · simp
    · exact hb j
  · rintro (_ | j)
    · simp
    · exact h j
  · intro x; simp [Fintype.sum_option, Basis.coord_apply, b.sum_repr]

variable [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]
variable [∀ i, SeminormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
variable [∀ i, FiniteDimensional ℝ (X₀ i)]

/-- Linear lift from a polynomial-dimensional source. -/
theorem NearlyInternalOn.exists_linear_rep {f : X →L[𝓡] Y} (hf : NearlyInternal f)
    (hd : PolyGrowth (fun i => (finrank ℝ (X₀ i) : ℝ))) :
    ∃ g : ∀ i, X₀ i →L[ℝ] Y₀ i, RepOn (fun i => g i) f Set.univ := by
  choose v l hv hl hs using fun i => padded_frame (X₀ i)
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun i => ∑ j, (l i j).smulRight (g i (v i j)), ?_⟩
  intro x z _ hx
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  refine NearlyInternalOn.represents_map_sum ⟨_, hg⟩ ?_ ?_ (u := fun i j => l i j (x i) • v i j) ?_
  · simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact hd.add (PolyGrowth.const 1)
  · intro j
    obtain ⟨a, ha⟩ : ∃ a : X, Represents (fun i => v i (j i)) a :=
      poly_iff_represents.mp ((PolyGrowth.const (1 : ℝ)).mono
        (Eventually.of_forall fun i => (hv i _).trans_eq norm_one.symm))
    obtain ⟨b, hb⟩ : ∃ b : 𝓡, Represents (fun i => l i (j i) (x i)) b :=
      poly_iff_represents.mp (hx.poly.mono (Eventually.of_forall fun i => hl i _ _))
    refine ⟨_, hb.smul ha, ?_⟩
    rw [map_smul]
    exact hb.smul (hg (Set.mem_univ _) ha)
  · simpa only [hs] using hx

end AsymptoticField

end

end OAI.Analysis
