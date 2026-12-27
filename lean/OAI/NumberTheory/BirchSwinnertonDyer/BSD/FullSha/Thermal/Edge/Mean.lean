module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge.Numbers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge.Left
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Teleport

/-!
Scale window mean of HN. Intertwines tensor and equivariant operations.
Formed with actual HN; quantization before mixing allowed via `Z_shadow`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge

open SharedCat P2 P2.H Score _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped SimpleScore

variable {k : Knob} (s : Stage k)
variable {A : Arith} {V W : A.C} {ι : Type*} [Fintype ι] (R : Region A ι)

def leaf (t : ℝ) (f : ι → SimpleScore (Cut V)) : Score (Cut V) :=
  (R.hn (fun v => (f v).scale t)).scale t⁻¹

def Z (f : ι → SimpleScore (Cut V)) : Score (Cut V) :=
  center (fun j => leaf R (ratio s ^ j) f) (spanN s)

variable [Neutral V] [Neutral W] {f g : ι → SimpleScore (Cut V)}


theorem bounded_leaf (hf : ∀ v, (f v).Rational) (t) : (leaf R t f).Bounded :=
  (R.bounded_hn (fun v => (hf v).scale t)).scale _

theorem leaf_mono (hf : ∀ v, (f v).Rational) (hg : ∀ v, (g v).Rational)
    (h : ∀ v, f v ≤ g v) (t) : leaf R t f ≤ leaf R t g :=
  scale_mono _ (R.hn_mono (fun v => (hf v).scale t) (fun v => (hg v).scale t)
    (fun v => SimpleScore.scale_mono _ (h v)))

theorem bounded_Z (hf : ∀ v, (f v).Rational) : (Z s R f).Bounded :=
  bounded_center (fun _ => bounded_leaf R hf _) (spanN_pos s)

theorem Z_mono (hf : ∀ v, (f v).Rational) (hg : ∀ v, (g v).Rational)
    (h : ∀ v, f v ≤ g v) : Z s R f ≤ Z s R g :=
  center_mono (fun _ => leaf_mono R hf hg h _) _

theorem Z_shadow (hf : ∀ v, (f v).Rational)
    (S : SimpleScore (Cut V) → Prop)
    (cv : ∀ {x y}, S x → S y → ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
      S (x.scale a + y.scale b))
    {ε : ℝ} (h : ∀ t, 0 < t → ∃ x, S x ∧ (leaf R t f).d₁ x.toScore ≤ ε) :
    ∃ x, S x ∧ (Z s R f).d₁ x.toScore ≤ ε :=
  shadow_center S cv (fun _ => bounded_leaf R hf _)
    (fun _ => h _ (pow_pos (ratio_pos s) _)) (spanN_pos s)

theorem Z_slideIso (e : V ≅ W) (hf : ∀ v, (f v).Rational) :
    Z s R (fun v => e ▶ₐ f v) = e ▶ₛ Z s R f := by
  have h (t) : leaf R t (fun v => e ▶ₐ f v) = e ▶ₛ leaf R t f := by
    simp only [leaf, ← SimpleScore.slideIso_scale, R.hn_slide (fun v => (hf v).scale t) e,
      slideIso_scale]
  unfold Z center
  rw [slideIso_scale]
  congr 1
  induction spanN s with
  | zero => simp [total]
  | succ _ ih => rw [total,total,h,ih,slideIso_add]

theorem Z_tensor [TensorSlope A] {p : ι → SimpleScore (Cut W)}
    (hf : ∀ v, (f v).Rational) (hp : ∀ v, (p v).Rational) :
    Z s R (fun v => f v ⊠ₐ p v) = Z s R f ⊠ₛ Z s R p := by
  have h (t) : leaf R t (fun v => f v ⊠ₐ p v) = leaf R t f ⊠ₛ leaf R t p := by
    simp only [leaf, SimpleScore.scale_tensor]
    rw [R.hn_tensor (fun v => (hf v).scale t) (fun v => (hp v).scale t), scale_boxtimes]
  unfold Z center
  rw [← scale_boxtimes]
  congr 1
  induction spanN s with
  | zero => simp [total, boxtimes]
  | succ _ ih => rw [total,total,total,h,ih,boxtimes_add_add]

theorem trace_leaf (hf : ∀ v, (f v).Rational) {t} (ht : 0 < t) :
    (leaf R t f).trace = ∑ v, R.weight v * (f v).trace := by
  rw [leaf, trace_scale _ (by positivity), R.trace_hn (fun v => (hf v).scale t),
    Neutral.deg_zero, zero_add, Finset.mul_sum]
  congr 1
  ext v
  rw [SimpleScore.trace_scale _ ht.le]
  field_simp

theorem trace_Z (hf : ∀ v, (f v).Rational) :
    (Z s R f).trace = ∑ v, R.weight v * (f v).trace :=
  trace_center (fun _ => bounded_leaf R hf _)
    (fun _ => trace_leaf R hf (pow_pos (ratio_pos s) _)) (spanN_pos s)

theorem d₁_Z (hf : ∀ v, (f v).Rational) (hg : ∀ v, (g v).Rational) :
    (Z s R f).d₁ (Z s R g) ≤ ∑ v, R.weight v * (f v).d₁ (g v) := by
  have hu := fun v => (hf v).sup (hg v)
  have hi := fun v => (hf v).inf (hg v)
  have lf := (bounded_Z s R hf).l1
  have lg := (bounded_Z s R hg).l1
  rw [d₁_trace lf lg]
  refine (sub_le_sub (trace_mono (lf.sup lg) (bounded_Z s R hu).l1
    (sup_le (Z_mono s R hf hu (fun _ => le_sup_left))
      (Z_mono s R hg hu (fun _ => le_sup_right))))
    (trace_mono (bounded_Z s R hi).l1 (lf.inf lg)
      (le_inf (Z_mono s R hi hf (fun _ => inf_le_left))
        (Z_mono s R hi hg (fun _ => inf_le_right))))).trans ?_
  simp only [trace_Z s R hu, trace_Z s R hi, SimpleScore.d₁_trace,
    mul_sub,Finset.sum_sub_distrib,le_refl]


section Simple
variable {L : Type*} [CompleteLattice L]

theorem step_rescale (x : SimpleScore L) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (x.scale a).scale b = x.scale (b*a) :=
  SimpleScore.toScore_injective (by
    simp only [SimpleScore.toScore_scale, scale_scale _ ha hb])

theorem step_translate (x : SimpleScore L) (a) {b} (hb : 0 ≤ b) :
    (x.shift a).scale b = (x.scale b).shift (b*a) :=
  SimpleScore.toScore_injective (by
    simp only [SimpleScore.toScore_scale, SimpleScore.toScore_shift, scale_shift _ _ hb])

end Simple

section Normalized
variable (hw : ∑ v, R.weight v = 1)
include hw

theorem leaf_diag {x : SimpleScore (Cut V)} (hx : x.Clear) {t} (ht : 0 < t) :
    leaf R t (fun _ => x) = x.toScore := by
  rw [leaf, R.hn_static hw (hx.scale t), SimpleScore.toScore_scale,
    scale_scale _ ht.le (by positivity), inv_mul_cancel₀ ht.ne', scale_one]

theorem Z_diag {x : SimpleScore (Cut V)} (hx : x.Clear) :
    Z s R (fun _ => x) = x.toScore := by
  simp only [Z, leaf_diag R hw hx (pow_pos (ratio_pos s) _)]
  exact center_same _ (spanN_pos s)

theorem Z_const (a) :
    Z s R (V := V) (fun _ => SimpleScore.const a) = Score.const a :=
  Z_diag s R hw (SimpleScore.clear_const a)

theorem Z_shift (hf : ∀ v, (f v).Rational) (a) :
    Z s R (fun v => (f v).shift a) = (Z s R f).shift a := by
  have h (t) (ht : 0 < t) :
      leaf R t (fun v => (f v).shift a) = (leaf R t f).shift a := by
    simp only [leaf, step_translate _ _ ht.le]
    rw [R.hn_shift (fun v => (hf v).scale t) (fun _ => t*a), ← Finset.sum_mul, hw,
      one_mul, scale_shift _ _ (by positivity), inv_mul_cancel_left₀ ht.ne']
  simp only [Z, h _ (pow_pos (ratio_pos s) _)]
  exact center_shift _ _ (spanN_pos s)

theorem d₁_Z_le (hf : ∀ v, (f v).Rational) (hg : ∀ v, (g v).Rational)
    {ε : ℝ} (h : ∀ v, (f v).d₁ (g v) ≤ ε) :
    (Z s R f).d₁ (Z s R g) ≤ ε := by
  refine (d₁_Z s R hf hg).trans ?_
  calc
    _ ≤ ∑ v, R.weight v * ε := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (h v) (R.shift v).weight_pos.le
    _ = ε := by rw [← Finset.sum_mul,hw,one_mul]

end Normalized

section Response

/-- Scaled conjugate. Used at board scale inverse temperature,
and at move scale one of the short sequence of powers of ratio. -/
def response (c : ℝ) (f : ι → SimpleScore (Cut V)) : Score (Cut V) :=
  (Z s R (fun v => (f v).scale c)).scale c⁻¹

theorem bounded_response (hf : ∀ v, (f v).Rational) (c) :
    (response s R c f).Bounded :=
  (bounded_Z s R (fun v => (hf v).scale c)).scale _

theorem response_mono (hf : ∀ v, (f v).Rational) (hg : ∀ v, (g v).Rational)
    (h : ∀ v, f v ≤ g v) (c) : response s R c f ≤ response s R c g :=
  scale_mono _ (Z_mono s R (fun v => (hf v).scale c) (fun v => (hg v).scale c)
    (fun v => SimpleScore.scale_mono _ (h v)))

theorem response_tensor [TensorSlope A] {p : ι → SimpleScore (Cut W)}
    (hf : ∀ v, (f v).Rational) (hp : ∀ v, (p v).Rational) (c) :
    response s R c (fun v => f v ⊠ₐ p v) = response s R c f ⊠ₛ response s R c p := by
  simp only [response,SimpleScore.scale_tensor]
  rw [Z_tensor s R (fun v => (hf v).scale c) (fun v => (hp v).scale c), scale_boxtimes]


variable {c : ℝ}

theorem trace_response (hf : ∀ v, (f v).Rational) (hc : 0 < c) :
    (response s R c f).trace = ∑ v, R.weight v * (f v).trace := by
  rw [response, trace_scale _ (by positivity), trace_Z s R (fun v => (hf v).scale c),
    Finset.mul_sum]
  congr 1; ext v
  rw [SimpleScore.trace_scale _ hc.le]
  field_simp

omit [Neutral V] in
theorem response_scaled {t : ℝ} (ht : 0 < t) (hc : 0 < c) :
    response s R t⁻¹ (fun v => (f v).scale (t*c)) =
      (response s R c f).scale (t*c) := by
  simp only [response, step_rescale _ (mul_nonneg ht.le hc.le) (inv_nonneg.mpr ht.le),
    inv_mul_cancel_left₀ ht.ne', inv_inv]
  rw [scale_scale _ (by positivity) (by positivity), mul_inv_cancel_right₀ hc.ne']

variable (hw : ∑ v, R.weight v = 1)
include hw

theorem response_zero (c) : response s R c (V := V) (fun _ => 0) = 0 := by
  have h : Z s R (V := V) (fun _ => 0) = 0 := Z_const s R hw 0
  simp [response,h]

theorem response_shift (hf : ∀ v, (f v).Rational) (a) (hc : 0 < c) :
    response s R c (fun v => (f v).shift a) = (response s R c f).shift a := by
  simp only [response, step_translate _ _ hc.le]
  rw [Z_shift s R hw (fun v => (hf v).scale c), scale_shift _ _ (by positivity),
    inv_mul_cancel_left₀ hc.ne']

end Response

/-! ## Interface for collision -/

/-- One leg's inputs. -/
structure Clean (f : ι → SimpleScore (Cut V)) : Prop where
  rational (v) : (f v).Rational
  lo (v) : SimpleScore.const (-s.P) ≤ f v
  hi (v) : f v ≤ SimpleScore.const s.P
  trace (v) : (f v).trace = 0

/-- Family of inputs related by translation gates. -/
structure Good (tag : (Fin s.m → ℤ) → ι → SimpleScore (Cut V))
    (root : ι → SimpleScore (Cut V)) : Prop where
  tag_clean (e) : Clean s (tag e)
  root_clean : Clean s root
  distinct (v) : ∃ S : Finset (SimpleScore (Cut V)),
    S.card ≤ Real.exp s.P ∧ ∀ e, tag e v ∈ S
  gate (d : Fin s.m → ℤ) (hd : ∀ j, |d j| ≤ 1) :
    ∃ u : V ≅ V,
      (∀ e v, (u ▶ₐ tag e v).d₁ (tag (e+d) v) ≤ tiny s) ∧
      (∀ v, (u ▶ₐ root v).d₁ (root v) ≤ tiny s)
  unit_local (v) :
    |(tag 0 v).toScore.d₂ (root v).toScore - 1| ≤ tiny s
  unit_Z :
    |(Z s R (tag 0)).d₂ (Z s R root) - 1| ≤ tiny s

def Hit (tag : (Fin s.m → ℤ) → ι → SimpleScore (Cut V)) : Prop :=
  ∃ e, e ≠ 0 ∧ (∀ j, |e j| ≤ 1) ∧ ∀ c : ℕ, c ≤ s.P →
    (Z s R (tag (c • e))).d₁ (Z s R (tag 0)) ≤ s.P ^ (-7:ℝ)

namespace Clean

variable {s}

theorem bounded (hf : Clean s f) : (Z s R f).Bounded :=
  bounded_Z s R hf.rational

theorem trace_Z_eq (hf : Clean s f) : (Z s R f).trace = 0 := by
  rw [trace_Z s R hf.rational]
  simp [hf.trace]

theorem trace_response_eq (hf : Clean s f) {c : ℝ} (hc : 0 < c) :
    (response s R c f).trace = 0 := by
  rw [trace_response s R hf.rational hc]
  simp [hf.trace]

omit [Neutral V] [Fintype ι] in
theorem near (hf : Clean s f) (v) : Near (f v).toScore 0 s.P :=
  Near.zero_iff.mpr ⟨hf.lo v, hf.hi v⟩

variable (hw : ∑ v, R.weight v = 1)
include hw

theorem near_leaf (hf : Clean s f) {t} (ht : 0 < t) : Near (leaf R t f) 0 s.P := by
  have h (a) : leaf R t (V := V) (fun _ => SimpleScore.const a) = Score.const a :=
    leaf_diag R hw (SimpleScore.clear_const a) ht
  rw [Near.zero_iff, ← h, ← h s.P]
  exact ⟨leaf_mono R (fun _ => SimpleScore.rational_const _) hf.rational hf.lo t,
    leaf_mono R hf.rational (fun _ => SimpleScore.rational_const _) hf.hi t⟩

theorem near_Z (hf : Clean s f) : Near (Z s R f) 0 s.P := by
  rw [Near.zero_iff, ← Z_const s R hw, ← Z_const s R hw s.P]
  exact ⟨Z_mono s R (fun _ => SimpleScore.rational_const _) hf.rational hf.lo,
    Z_mono s R hf.rational (fun _ => SimpleScore.rational_const _) hf.hi⟩

/-- Near-homogeneity on the scale grid. -/
theorem align (hf : Clean s f) {j} (hj : j ≤ steps s) :
    Near (Z s R f) (response s R (ratio s^j) f) (ρ s/4) := by
  have he (i) :
      (leaf R (ratio s ^ i) (fun v => (f v).scale (ratio s^j))).scale ((ratio s^j)⁻¹)
        = leaf R (ratio s ^ (i+j)) f := by
    have hp := ratio_pos s
    simp only [leaf, step_rescale _ (pow_nonneg hp.le j) (pow_nonneg hp.le i)]
    rw [scale_scale _ (by positivity) (by positivity), pow_add, mul_inv_rev]
  rw [response]
  unfold Z
  rw [← center_scale _ _ (inv_nonneg.mpr (pow_nonneg (ratio_pos s).le j))]
  simp only [he]
  exact (center_slide (fun i => hf.near_leaf R hw (pow_pos (ratio_pos s) _))
    (spanN s) j).mono (slide_error s hj)

end Clean

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge
