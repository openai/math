module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Paired
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Charge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Exp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftBasic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic

/-!
# Separating phases

In the paired system we can replace

    e(S^(a+b) x y) e(-uv)

with

    e(-uv) e(S^a x v) e(S^b y u)

without changing pressure, if the row translations are available:
taps of `x` at u's pairs and `y` at v's pair, with intercepts
improved by `a β` and `b β`, respectively.

First scale u by `S^a` and v by `S^b` (in the weights) and do
the corresponding intercept adjustments, increasing intercepts by
`a β` and `b β` for thermal, zero for cold.

Now translate the scaled u by `-x` and v by `-y` in the first
scaled expression to obtain the second. This translation is with
integral signals, and preserves pressure thanks to the taps.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K] [CharZero K]
  {p : ℕ} (D : LocalData R K p)

omit [CharZero K] in
private lemma Signal.Vanishes.map {x : Signal R L X} (h : x.Vanishes) (φ : R →+* K) :
    (Signal.map φ x).Vanishes :=
  fun _ => by simp [Signal.map_apply, h _]

namespace LocalData

private lemma rescale_phase (c : X → K) (n m : ℕ) {x : Signal R L X} (hx : x.Vanishes)
    (h : ∀ l, MvPowerSeries.rescale c (D.image l x) = D.s ^ m • D.image l x) :
    BoseWeight.rescale c (D.phase n x) = D.phase (n + m) x := by
  funext l
  rw [BoseWeight.rescale_apply, MvPowerSeries.rescale_eq_subst,
    D.subst_phase n hx _ (.smul_X _), ← MvPowerSeries.rescale_eq_subst, h l, exp,
    subst_rescale _ ((D.hasSubst_image hx l).smul' _), smul_smul, mul_assoc,
    D.phase_eq_exp _ hx, pow_add]

private lemma shift_phase {Y : Type} [Finite X] [Finite Y] {z : Y → Signal R L X}
    (hz : ∀ i, (z i).Vanishes) (n : ℕ) {x : Signal R L (X ⊕ Y)} (hx : x.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (z i)) (D.phase n x) =
      D.phase n (Signal.shift z x) := by
  funext l
  rw [BoseWeight.shift_apply,
    D.subst_phase n hx _ (Signal.hasSubst_shiftVar (fun i => (hz i).map _) _),
    image_apply, Signal.subst_shiftVar, ← Signal.map_shift, phase_apply, image_apply]

open PairedTranslation

variable [Finite X] (w : BoseWeight K L X) (a b : ℕ)

local notation "U" => Signal.var (Sum.inr false)
local notation "V" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl

/-- Weight with two separated phases. -/
@[expose]
public def separated (x y : Signal R L X) : BoseWeight K L (X ⊕ Bool) :=
  D.pairedWeight w * D.phase a (ι x * V) * D.phase b (ι y * U)

variable {x y : Signal R L X}

private def offset (x y : Signal R L X) (i : Bool) : Signal R L X :=
  cond i (-y) (-x)

omit [Finite X] in
private lemma offset_vanishes (hx : x.Vanishes) (hy : y.Vanishes) (i) :
    (offset x y i).Vanishes := by
  cases i
  · exact hx.neg
  · exact hy.neg

/-- The translation identity in scaled coordinates. -/
private lemma conjugate (hx : x.Vanishes) (hy : y.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (offset x y i))
        (BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b))
          (D.pairedWeight (w * D.phase (a + b) (x * y)))) =
      BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b)) (D.separated w a b x y) := by
  have hu : (U : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have hv : (V : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have huv := hv.mul_left (-U)
  have hxv := hv.mul_left (ι x)
  have hyu := hu.mul_left (ι y)
  -- Rescale to the common tag a+b using the three eigenrelations.
  unfold separated pairedWeight
  simp only [map_mul (BoseWeight.rescale _), rescale_rename]
  rw [D.rescale_phase _ 0 (a + b) huv, zero_add, D.rescale_phase _ a b hxv,
    D.rescale_phase _ b a hyu, add_comm b a]
  · -- Shifting only affects the -uv phase; conclude by a polynomial identity.
    have hz := offset_vanishes hx hy
    have hz' := fun i => (hz i).map D.φ
    rw [BoseWeight.shift_mul hz', BoseWeight.shift_rename hz', map_mul,
      D.rename_phase _ (hx.mul_right y), map_mul, D.shift_phase hz _ huv]
    simp only [map_mul, map_neg, Signal.shift_var, Signal.shiftVar, Sum.elim_inr, offset,
      Bool.cond_false, Bool.cond_true, mul_assoc]
    rw [← D.phase_add _ hxv hyu, ← D.phase_add _ huv (hxv.add hyu),
      ← D.phase_add _ ((hx.rename _).mul_right _) ((hv.add (hy.rename _).neg).mul_left _)]
    congr 2
    ring
  rotate_right
  · intro l
    rw [map_mul, map_neg, image_var, image_var, map_mul, map_neg, rescale_X, rescale_X,
      ← smul_neg, smul_mul_smul_comm, pow_add]
    rfl
  all_goals
    intro l
    rw [map_mul, image_rename, image_var, map_mul, rescale_factors_rename, rescale_X,
      mul_smul_comm]
    rfl

section

variable [Fact p.Prime] [Finite L] [Bose.Law] {D w a b} {T : Bose R L X} {A J B : Pair}
  (hx : x.Vanishes) (hy : y.Vanishes)
  (hA : T.Taps x ⟨A.site, A.b + a * D.beta⟩)
  (hJ : T.Taps x ⟨J.site, J.b + a * D.beta⟩)
  (hB : T.Taps y ⟨B.site, B.b + b * D.beta⟩)

include hx hy hA hJ hB

private lemma press_separated {P : Pricing R K} {t : ℝ} (ht : 0 < t) (hm : P.map = D.φ)
    (hs : Real.log (P.v D.s) * t ≤ D.beta) :
    (T.paired A J B).press P t (D.pairedWeight (w * D.phase (a + b) (x * y))) =
      (T.paired A J B).press P t (D.separated w a b x y) := by
  have ha := pow_ne_zero a D.s_ne_zero
  have hb := pow_ne_zero b D.s_ne_zero
  have h {z : Signal R L X} {n : ℕ} {C : Pair} (hz : T.Taps z ⟨C.site, C.b + n * D.beta⟩) :
      T.Taps (-z) (P.adjust t (D.s ^ n) C) := by
    unfold Pricing.adjust
    rw [map_pow, Real.log_pow, mul_assoc]
    exact hz.neg.lower (add_le_add_right (mul_le_mul_of_nonneg_left hs n.cast_nonneg) _)
  conv_lhs =>
    rw [← press_rescale P ht.ne' ha hb,
      ← press_shift P (z := offset x y) ht (h hA) (h hJ) (h hB) (offset_vanishes hx hy)]
  rw [hm, D.conjugate w a b hx hy, press_rescale P ht.ne' ha hb]

/-- Can prove a comparison by separating the product phase. -/
public lemma balanced_of_separated (h : D.Balanced (T.paired A J B) (D.separated w a b x y)) :
    D.Balanced (T.paired A J B) (D.pairedWeight (w * D.phase (a + b) (x * y))) := by
  refine Rel.mono h (fun _ _ _ ha => ?_) (fun _ _ _ ha => ?_)
  · refine (press_separated hx hy hA hJ hB ha.pos ha.hot_map ?_).le
    rw [ha.hot_s, div_mul_cancel₀ _ ha.pos.ne']
  · refine (press_separated hx hy hA hJ hB ha.pos ha.cold_map ?_).ge
    rw [ha.cold, zero_mul]
    exact D.beta_pos.le

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
