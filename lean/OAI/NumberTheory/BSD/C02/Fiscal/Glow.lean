module
import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.BSD.C02.Rot.Prices

/-!
# Scalar and dimensional conveniences for archimedean prices

Includes the filter for our limits, sensor cutoff and temperature
(divisibly tending to infinity inside cutoff).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun

open HeckeWeil.T Rot Filter
open scoped Classical Topology

variable {X Y : Type}

section
variable (t : ℕ+)

/-- Log dimension at this temperature. -/
def vol (X : Type) := Real.log (Nat.card X) / (t : ℝ)

lemma vol_nonneg (X : Type) : 0 ≤ vol t X := by
  unfold vol
  refine div_nonneg ?_ (by positivity)
  rcases (Nat.card X).eq_zero_or_pos with h|h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

lemma vol_prod_le (X Y : Type) : vol t (X × Y) ≤ vol t X + vol t Y := by
  rcases (Nat.card X).eq_zero_or_pos with h|h
  · simpa [vol, h] using vol_nonneg t Y
  rcases (Nat.card Y).eq_zero_or_pos with g|g
  · simpa [vol, g] using vol_nonneg t X
  unfold vol
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

lemma vol_pow (X : Type) [Finite X] (n : ℕ) :
    vol t (Fin n → X) = n * vol t X := by
  simp [vol, Nat.card_fun, Real.log_pow, mul_div_assoc]

lemma width_error (X : Type) :
    (tariff t).c * Real.log (Nat.card X) ≤ vol t X := by
  have : (tariff t).c * Real.log (Nat.card X) = vol t X / 2 := by
    rw [tariff_c, vol]; ring
  exact this.trans_le (half_le_self (vol_nonneg t X))

def glow (a : ℝ) : ℂ := Real.exp (t*a)

@[simp] lemma glow_zero : glow t 0 = 1 := by simp [glow]

@[simp] lemma norm_glow (a) : ‖glow t a‖ = Real.exp (t*a) := by
  rw [glow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

@[simp] lemma glow_ne (a) : glow t a ≠ 0 := by simp [glow]

lemma glow_add (a b) : glow t (a+b) = glow t a * glow t b := by
  simp [glow, mul_add, Real.exp_add]

lemma glow_sum (s : Finset X) (f : X → ℝ) :
    glow t (∑ x ∈ s, f x) = ∏ x ∈ s, glow t (f x) := by
  simp [glow, Finset.mul_sum, Real.exp_sum]

def light (w : X → ℝ) (T : X → ℂ) : X → ℂ := fun x => glow t (w x) * T x

@[simp] lemma light_zero (T : X → ℂ) : light t (fun _ => 0) T = T := by
  ext; simp [light]

@[simp] lemma light_apply_eq_zero {w : X → ℝ} {T} {x} :
    light t w T x = 0 ↔ T x = 0 := by simp [light]

@[simp] lemma light_eq_zero {w : X → ℝ} {T} :
    light t w T = 0 ↔ T = 0 := by simp [funext_iff]

lemma uncharge (a : ℝ) : (tariff t).uncharge a = Real.exp (t*a) := by
  simp only [Tariff.uncharge, tariff, inv_inv, ExtendedRiemannHypothesis.scaleBot_coe, ExtendedRiemannHypothesis.expBot_coe]

@[simp] lemma scalar_glow (a) : (tariff t).scalar (glow t a) = a := by
  apply (tariff t).uncharge_strictMono.injective
  rw [Tariff.uncharge_scalar, uncharge]
  exact norm_glow ..

/-- A real upper bound on scalar cost. -/
def Spot (z : ℂ) (a : ℝ) : Prop := (tariff t).scalar z ≤ a

lemma spot_glow (a) : Spot t (glow t a) a := (scalar_glow t a).le

lemma spot_zero (a) : Spot t 0 a := by simp [Spot]

lemma spot_one : Spot t 1 0 := by simp [Spot]

variable {t} {z z' : ℂ} {a b : ℝ}

lemma spot_iff : Spot t z a ↔ ‖z‖ ≤ Real.exp (t*a) := by
  rw [Spot, ← (tariff t).uncharge_strictMono.le_iff_le, Tariff.uncharge_scalar, uncharge]
  rfl

lemma Spot.le (h : Spot t z a) : (tariff t).scalar z ≤ a := h

lemma Spot.mono (h : Spot t z a) (he : a ≤ b) : Spot t z b :=
  h.le.trans (WithBot.coe_le_coe.mpr he)

lemma Spot.mul (h : Spot t z a) (h' : Spot t z' b) : Spot t (z*z') (a+b) := by
  rw [Spot, Tariff.scalar_mul, WithBot.coe_add]; exact add_le_add h h'

lemma spot_sum [Fintype X] {z : X → ℂ} (h : ∀ x, Spot t (z x) a) :
    Spot t (∑ x, z x) (a + vol t X) := by
  apply ((tariff t).scalar_sum z).trans
  have hc := (tariff t).c_nonneg
  apply (ExtendedRiemannHypothesis.soft_le_add_log_card (add_nonneg hc hc) h).trans
  rw [tariff_c, add_halves, inv_mul_eq_div, vol, Nat.card_eq_fintype_card, WithBot.coe_add]

lemma spot_finsum [Finite X] {z : X → ℂ} (h : ∀ x, Spot t (z x) a) :
    Spot t (∑ᶠ x, z x) (a + vol t X) := by
  let := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype]
  exact spot_sum h

lemma spot_prod [Fintype X] {z : X → ℂ} {a : X → ℝ} (h : ∀ x, Spot t (z x) (a x)) :
    Spot t (∏ x, z x) (∑ x, a x) := by
  rw [Spot, Tariff.scalar_prod, WithBot.coe_sum]
  exact Finset.sum_le_sum fun x _ => h x

lemma mass_le [Finite X] {T : X → ℂ} (h : ∀ x, Spot t (T x) a) :
    (tariff t).mass T ≤ (↑(a + vol t X) : WithBot ℝ) := by
  let := Fintype.ofFinite X
  rw [Tariff.mass_eq]
  apply (ExtendedRiemannHypothesis.soft_le_add_log_card (tariff t).c_nonneg h).trans
  rw [← Nat.card_eq_fintype_card, WithBot.coe_add]
  exact add_le_add le_rfl (WithBot.coe_le_coe.mpr (width_error ..))

lemma feeOp_le [Finite X] [Finite Y] {A : Matrix Y X ℂ} (h : ∀ y x, Spot t (A y x) a) :
    (tariff t).feeOp A ≤ (↑(a + vol t (Y × X)) : WithBot ℝ) :=
  ((tariff t).feeOp_bound A).trans (mass_le fun _ => h _ _)

end

/-- Limit index. -/
structure Ix where
  M : ℕ+
  t : ℕ+

def tailUF : Ultrafilter Ix := divUF.bind fun M => divUF.map (Ix.mk M)
abbrev tailF : Filter Ix := tailUF

lemma eventually_iff {p : Ix → Prop} :
    (∀ᶠ d in tailF, p d) ↔ ∀ᶠ M in divF, ∀ᶠ t in divF, p ⟨M,t⟩ := Iff.rfl

lemma eventually_of {p : Ix → Prop}
    (h : ∀ᶠ M in atTop, ∀ᶠ t in divF, p ⟨M,t⟩) :
    ∀ᶠ d in tailF, p d :=
  eventually_iff.mpr (h.filter_mono divF_le_atTop)

lemma tendsto_t : Tendsto Ix.t tailF divF := fun _ h =>
  eventually_iff.mpr (.of_forall fun _ => h)

lemma tendsto_cast_t : Tendsto (fun d => (d.t : ℝ)) tailF atTop :=
  tendsto_real.comp tendsto_t

/-- Asymptotic inequality up to o(1), even between unbounded costs. -/
def Under (x y : Ix → ℝ) : Prop := ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, x d ≤ y d + ε

namespace Under

variable {x y z u v : Ix → ℝ} {a b : ℝ}

lemma of_eventually (h : ∀ᶠ d in tailF, x d ≤ y d) : Under x y :=
  fun _ hε => h.mono fun _ he => he.trans (le_add_of_nonneg_right hε.le)

lemma refl (x) : Under x x := of_eventually (.of_forall fun _ => le_rfl)

lemma const_iff : Under (fun _ => a) (fun _ => b) ↔ a ≤ b :=
  ⟨fun h => le_of_forall_pos_le_add fun _ hε => (h hε).exists.choose_spec,
    fun h => of_eventually (.of_forall fun _ => h)⟩

lemma of_limit (h : Tendsto x tailF (𝓝 a)) : Under x (fun _ => a) :=
  fun _ hε => h.eventually_le_const ((lt_add_iff_pos_right _).mpr hε)

lemma of_limit' (h : Tendsto x tailF (𝓝 a)) : Under (fun _ => a) x :=
  fun _ hε => (h.eventually_const_le ((sub_lt_self_iff _).mpr hε)).mono
    fun _ he => sub_le_iff_le_add.mp he

lemma trans (h : Under x y) (g : Under y z) : Under x z := by
  intro ε hε
  filter_upwards [h (half_pos hε), g (half_pos hε)] with d hx hy
  apply hx.trans
  grw [hy]
  rw [add_assoc, add_halves]

lemma add (h : Under x y) (g : Under u v) :
    Under (fun d => x d + u d) (fun d => y d + v d) := by
  intro ε hε
  filter_upwards [h (half_pos hε), g (half_pos hε)] with d hx hy
  apply (add_le_add hx hy).trans
  rw [add_add_add_comm, add_halves]

lemma const_mul (h : Under x y) (ha : 0 ≤ a) :
    Under (fun d => a * x d) (fun d => a * y d) := by
  rcases ha.eq_or_lt with rfl|ha
  · simpa using refl (fun _ => 0)
  intro ε hε
  filter_upwards [h (div_pos hε ha)] with d hx
  apply (mul_le_mul_of_nonneg_left hx ha.le).trans
  rw [mul_add, mul_div_cancel₀ _ ha.ne']

lemma neg (h : Under x y) : Under (fun d => -y d) (fun d => -x d) := by
  intro ε hε
  filter_upwards [h hε] with d hx
  rw [neg_add_eq_sub, le_sub_iff_add_le, neg_add_eq_sub, sub_le_iff_le_add']
  exact hx

lemma sub (h : Under x y) (g : Under v u) :
    Under (fun d => x d - u d) (fun d => y d - v d) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma add_error (h : Under x y) (g : Under z (fun _ => 0)) :
    Under (fun d => x d + z d) y := by simpa using h.add g

lemma sum {x y : X → Ix → ℝ} {s : Finset X} (h : ∀ i ∈ s, Under (x i) (y i)) :
    Under (fun d => ∑ i ∈ s, x i d) (fun d => ∑ i ∈ s, y i d) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact refl _
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

lemma exists_limit (lo : Under (fun _ => a) x) (hi : Under x (fun _ => b)) :
    ∃ c, Tendsto x tailF (𝓝 c) := by
  have he : ∀ᶠ d in tailF, x d ∈ Set.Icc (a-1) (b+1) := by
    filter_upwards [lo zero_lt_one, hi zero_lt_one] with d l h using ⟨sub_le_iff_le_add.mpr l,h⟩
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds (tailUF.map x)
    (s := Set.Icc (a-1) (b+1)) (le_principal_iff.mpr he)
  exact ⟨c,hc⟩

end Under

/-- Log dimension sublinear. -/
def Thin (X : Ix → Type) := Under (fun d => vol d.t (X d)) (fun _ => 0)

lemma Thin.under {X : Ix → Type} (h : Thin X) :
    Under (fun d => vol d.t (X d)) (fun _ => 0) := h

lemma Thin.bound {X : Ix → Type} (h : Thin X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in tailF, vol d.t (X d) ≤ ε := by simpa using h hε

lemma Thin.const (X : Type) : Thin (fun _ => X) :=
  Under.of_limit (tendsto_const_nhds.div_atTop tendsto_cast_t)

lemma Thin.prod {X Y : Ix → Type} (hx : Thin X) (hy : Thin Y) :
    Thin (fun d => X d × Y d) :=
  (Under.of_eventually (.of_forall fun d => vol_prod_le d.t _ _)).trans (hx.under.add_error hy)


section

open ExtendedRiemannHypothesis (soft)

variable [Fintype X]

/-- Real soft maximum, used to price wires at nominal width. -/
def pool (w : ℝ) (x : X → ℝ) : ℝ :=
  (soft w (fun i => x i)).unbotD 0

variable [Nonempty X] {w : ℝ}

lemma pool_coe (hw : 0 ≤ w) (x : X → ℝ) :
    (pool w x : WithBot ℝ) = soft w (fun i => x i) := by
  have h := ExtendedRiemannHypothesis.le_soft hw (fun i => ↑(x i)) (Classical.arbitrary X)
  unfold pool
  generalize soft w (fun i => ↑(x i)) = c at *
  cases c
  · exact False.elim (WithBot.coe_ne_bot (le_bot_iff.mp h))
  · rfl

lemma pool_pos_width (hw : 0 < w) (x : X → ℝ) :
    pool w x = w * Real.log (∑ i, Real.exp (x i / w)) := by
  rw [← WithBot.coe_eq_coe, pool_coe hw.le, ExtendedRiemannHypothesis.soft, ite_eq_right hw.ne']
  simp only [ExtendedRiemannHypothesis.scaleBot_coe, ExtendedRiemannHypothesis.expBot_coe, div_eq_inv_mul]
  rw [ExtendedRiemannHypothesis.logBot, ite_eq_right (by positivity), ExtendedRiemannHypothesis.scaleBot_coe]

lemma le_pool (hw : 0 ≤ w) (x : X → ℝ) (i) : x i ≤ pool w x := by
  rw [← WithBot.coe_le_coe, pool_coe hw]
  exact ExtendedRiemannHypothesis.le_soft hw (fun i => ↑(x i)) i

lemma pool_const (hw : 0 ≤ w) (a : ℝ) :
    pool w (fun _ : X => a) = a + w * Real.log (Nat.card X) := by
  rw [← WithBot.coe_eq_coe, pool_coe hw, ExtendedRiemannHypothesis.soft_const,
    Nat.card_eq_fintype_card, WithBot.coe_add]

lemma soft_pool_le (hw : 0 ≤ w) (x : X → ℝ) (t) :
    (pool w x : WithBot ℝ) ≤ soft (w + (tariff t).c) (fun i => x i) := by
  rw [pool_coe hw]
  exact soft_mono_width hw (le_add_of_nonneg_right (tariff t).c_nonneg) _

lemma soft_pool_ge (hw : 0 ≤ w) (x : X → ℝ) (t) :
    soft (w + (tariff t).c) (fun i => x i) ≤ (↑(pool w x + vol t X) : WithBot ℝ) := by
  have h := soft_subadditive hw (tariff t).c_nonneg (fun i => ↑(x i)) (fun _ => 0)
  simp only [add_zero, ExtendedRiemannHypothesis.soft_const, zero_add, ← Nat.card_eq_fintype_card] at h
  rw [WithBot.coe_add, pool_coe hw]
  exact h.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (width_error ..)))

lemma pool_scale {s : ℝ} (hs : 0 < s) (hw : 0 < w) (x : X → ℝ) :
    pool (s*w) (fun i => s * x i) = s * pool w x := by
  rw [pool_pos_width (mul_pos hs hw), pool_pos_width hw]
  simp only [mul_div_mul_left _ _ hs.ne', mul_assoc]

lemma pool_le_of_sum (hw : 0 < w) {x y : X → ℝ}
    (h : ∑ i, Real.exp (x i / w) * x i ≤ ∑ i, Real.exp (x i / w) * y i) :
    pool w x ≤ pool w y := by
  rw [pool_pos_width hw, pool_pos_width hw]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hw.le
  apply le_trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h) hw.le))
  rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, mul_div_assoc, ← mul_one_add, add_comm 1]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← add_div, add_sub_cancel]

lemma pool_ge_const (hw : 0 ≤ w) {x : X → ℝ} {a : ℝ} (h : ∑ _ : X, a ≤ ∑ i, x i) :
    a + w * Real.log (Nat.card X) ≤ pool w x := by
  rcases hw.eq_or_lt with rfl|hw
  · rw [zero_mul, add_zero]
    by_contra! hc
    exact h.not_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun i _ => (le_pool le_rfl _ i).trans_lt hc)
  · rw [← pool_const hw.le]
    apply pool_le_of_sum hw
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

lemma pool_taylor (hw : 0 < w) (x : X → ℝ) {δ β : ℝ} {z : X → ℝ}
    (hβ : β ≤ 1) (hz : ∀ i, |δ * z i| ≤ β * w) :
    pool w (fun i => x i + δ * z i) - pool w x ≤
      δ * ((∑ i, Real.exp (x i / w) * z i) / ∑ i, Real.exp (x i / w)) + β^2 * w := by
  have hk (i : X) :
      w * Real.exp ((x i + δ * z i) / w) ≤
        w * Real.exp (x i / w) + δ * (Real.exp (x i / w) * z i)
          + β^2 * w * Real.exp (x i / w) := by
    have hb : |δ * z i / w| ≤ β := by
      rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact hz i
    have h := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le (hb.trans hβ))
    rw [add_div, Real.exp_add]
    have hsq := h.trans (sq_le_sq.mpr (hb.trans (le_abs_self _)))
    cash [mul_le_mul_of_nonneg_left hsq hw.le, Real.exp_pos (x i / w)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hk i
  simp only [Finset.sum_add_distrib] at hs
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [pool_pos_width hw, pool_pos_width hw]
  have hx : 0 < ∑ i, Real.exp (x i / w) := by positivity
  have hy : 0 < ∑ i, Real.exp ((x i + δ * z i) / w) := by positivity
  rw [← mul_sub, ← Real.log_div hy.ne' hx.ne']
  cash [Real.log_le_sub_one_of_pos (div_pos hy hx)]

end
end OAI.NumberTheory.BSD.C02.Mill.Sun
