module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeVapor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinPlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Site distance

Toolkit for localization, including the borderline harmonic-sum estimate:
a summand bounded in price *after* multiplication by one plus distance
yields a sum bounded at the same price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section
open scoped KArith

section
namespace Wave
open ZoomCalc

section
variable [Zoom]
variable {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

section
variable {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite] [μ.Pos]
  {f : X → A} [GenericTheory] {p q : ℝ}

/-- Pricing via a nonnegative weight of known integral cost. -/
theorem price_integralZ_weight {w : X → K}
    (hw : LiftsOn w μ.set) (hn : ∀ x ∈ μ.set, 0 ≤ w x) (hp : Price p (integralZ μ w))
    (hf : LiftsOn f μ.set) (h : ∀ x ∈ μ.set, ∃ y, Price q y ∧ f x = w x • y) :
    Price (p+q) (integralZ μ f) := by
  apply Cart.price_size.mp
  refine Price.close fun r hr => ?_
  have pw : Price r (∫ᶻ x, w x * mon (r-p) ∂μ) := by
    rw [integralZ_mul_const]
    simpa only [add_sub_cancel] using hp.mul (.mon (r-p))
  apply pw.of_le (Cart.size_nonneg _)
  refine (size_integralZ_le_integralZ_size hf.integrableZ).trans ?_
  refine integralZ_mono (hf.post Cart.lifts_size).integrableZ (hw.mul (.const _)).integrableZ
    (fun x hx => ?_)
  obtain ⟨y, hy, e⟩ := h x hx
  rw [e, Cart.size_smul, abs_of_nonneg (hn _ hx)]
  apply mul_le_mul_of_nonneg_left _ (hn _ hx)
  exact (le_abs_self _).trans (price_mon_all_iff.mp (Cart.price_size.mpr hy) _ (by karith [hr])).le

theorem price_integralZ_harmonic {w : X → K}
    (hw : LiftsOn w μ.set) (hn : ∀ x ∈ μ.set, 0 < w x)
    (hw' : Price 0 (∫ᶻ x, (w x)⁻¹ ∂μ))
    (hf : LiftsOn f μ.set) (h : ∀ x ∈ μ.set, Price p (w x • f x)) :
    Price p (integralZ μ f) := by
  rw [← zero_add p]
  refine price_integralZ_weight (hw.inv fun _ hx => (hn _ hx).ne')
    (fun _ hx => (inv_pos.mpr (hn _ hx)).le) hw' hf (fun x hx => ?_)
  exact ⟨_, h x hx, (inv_smul_smul₀ (hn x hx).ne' _).symm⟩

private theorem price_inv_sum_aux {r w : X → K}
    (hr : LiftsOn r μ.set) (hn : ∀ x ∈ μ.set, 0 < r x)
    (hw : LiftsOn w μ.set) (hle : ∀ x ∈ μ.set, (r x)⁻¹ ≤ w x)
    (hp : Price p (integralZ μ w)) :
    Price p (∫ᶻ x, (r x)⁻¹ ∂μ) := by
  have g := (hr.inv fun _ hx => (hn _ hx).ne').integrableZ
  exact hp.of_le (integralZ_nonneg g fun _ hx => (inv_pos.mpr (hn _ hx)).le)
    (integralZ_mono g hw.integrableZ hle)

end

/-! ### Harmonic estimate -/

private def ladder (x : K) := K.log (max (1/2) x) - K.log (max (1/2) (1 - x))

private theorem root_pos (x : K) : 0 < max (1/2) x :=
  lt_of_lt_of_le (by karith) (le_max_left _ _)

private theorem ladder_price (x : K) : Price 0 (ladder x) :=
  (Price.log _).sub (.log _)

private theorem ladder_lifts : Lifts ladder :=
  .sub (.log (.max (.const _) .id) (fun _ _ => (root_pos _).ne'))
    (.log (.max (.const _) (.sub (.const _) .id)) (fun _ _ => (root_pos _).ne'))

private theorem ladder_step_aux {x y d : K} (hx : 0 < x) (h : x ≤ y) (hd : y ≤ d) :
    (y-x)/d ≤ y.log - x.log := by
  have hy := hx.trans_le h
  apply le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hy hd)
  have g := K.add_one_le_exp (.log (x/y))
  rw [K.exp_log (div_pos hx hy), K.log_div hx.ne' hy.ne'] at g
  rw [sub_div, div_self hy.ne']
  karith [g]

private theorem ladder_cancel (x : K) : max (1/2) x = x - 1/2 + max (1/2) (1-x) := by
  rw [add_max, sub_add_cancel, show x-1/2+(1-x)=1/2 by karith, max_comm]

private theorem ladder_step (x : K) :
    (|x|+1)⁻¹ ≤ ladder (x+1) - ladder x := by
  have e : max (1/2) (x+1) - max (1/2) x +
      (max (1/2) (1-x) - max (1/2) (1-(x+1))) = 1 := by
    karith [ladder_cancel x, ladder_cancel (x+1)]
  have r : 1/2 ≤ |x|+1 := by karith [abs_nonneg x]
  rw [ladder, ladder, sub_sub_sub_comm, sub_eq_add_neg, neg_sub, ← one_div]
  conv_lhs => lhs; rw [← e]
  rw [add_div]
  exact add_le_add
    (ladder_step_aux (root_pos _) (max_le_max_left _ (lt_add_one _).le)
      (max_le r (by karith [le_abs_self x])))
    (ladder_step_aux (root_pos _) (max_le_max_left _ (by karith))
      (max_le r (by karith [neg_le_abs x])))

private theorem step_lifts (c : K) : Lifts (fun x => ladder (x+1-c) - ladder (x-c)) :=
  .sub (.post (.sub (.add .id (.const _)) (.const _)) ladder_lifts)
    (.post (.sub .id (.const _)) ladder_lifts)

private theorem step_le (x c : K) :
    (|x-c|+1)⁻¹ ≤ ladder (x+1-c) - ladder (x-c) := by
  rw [add_sub_right_comm]; exact ladder_step _

private theorem weight_lifts (c : K) : Lifts (fun x => |x-c|+1) :=
  .add (.abs (.sub .id (.const _))) (.const _)

private theorem weight_pos (x : K) : 0 < |x|+1 :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos

variable [GenericTheory] [IntegrationTheory]

theorem price_gridBoxZ_harmonic_weight {a b : K}
    (ha : IntK a) (hb : IntK b) (h : a ≤ b) (c : K) :
    Price 0 (∫ᶻ x, (|x-c|+1)⁻¹ ∂gridBoxZ a b) := by
  refine price_inv_sum_aux ((weight_lifts c).restrict _) (fun _ _ => weight_pos _)
    ((step_lifts c).restrict _) (fun _ _ => step_le _ _) ?_
  have e := gridBoxZ_telescope (f := fun x => ladder (x-c)) ha (hb.add .one)
    (h.trans (lt_add_one _).le) (.post (.sub .id (.const _)) ladder_lifts)
  rw [add_sub_cancel_right] at e
  rw [e]
  exact (ladder_price _).sub (ladder_price _)

end

section
variable [Zoom] {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite] [μ.Pos] [GenericTheory]
variable {r s : X → K} {p : ℝ}

/-- Combine harmonic weights. -/
theorem price_inv_min_integralZ (hr : LiftsOn r μ.set) (hs : LiftsOn s μ.set)
    (pr : ∀ x ∈ μ.set, 0 < r x) (ps : ∀ x ∈ μ.set, 0 < s x)
    (ar : Price p (∫ᶻ x, (r x)⁻¹ ∂μ)) (as' : Price p (∫ᶻ x, (s x)⁻¹ ∂μ)) :
    Price p (∫ᶻ x, (min (r x) (s x))⁻¹ ∂μ) := by
  refine price_inv_sum_aux (hr.min hs) (fun _ hx => lt_min (pr _ hx) (ps _ hx))
    ((hr.inv fun _ hx => (pr _ hx).ne').add (hs.inv fun _ hx => (ps _ hx).ne'))
    (fun x hx => ?_) ?_
  · rcases le_total (r x) (s x) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (inv_pos.mpr (ps _ hx)).le
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (inv_pos.mpr (pr _ hx)).le
  · rw [integralZ_add]
    exact ar.add as'

end

variable [Request] [Design] [Block] [Loom]

section
variable [GenericTheory] [SiteTheory]

theorem price_siteZ_harmonic_weight (c : K) :
    Price 0 (∫ᶻ i, (|(i : Site) - c|+1)⁻¹ ∂siteZ) := by
  refine price_inv_sum_aux ((Site.lifts_val.post (weight_lifts c)).restrict _)
    (fun _ _ => weight_pos _)
    ((Site.lifts_val.post (step_lifts c)).restrict _) (fun _ _ => step_le _ _) ?_
  rw [siteZ_tel (a := fun i => ladder ((i : K)-c)) (b := fun i => ladder ((i : K)+1-c))
    (.post (.sub Site.lifts_val (.const _)) ladder_lifts) (fun i j h => by rw [h])]
  exact (ladder_price _).sub (ladder_price _)

end

/-! ## Steps -/

namespace Site

variable {i j k : Site}

theorem steps_comm (i j : Site) : i.steps j = j.steps i := by
  rw [steps, steps, abs_sub_comm]

theorem abs_sub_le_N (i j : Site) : |(i : K) - j| ≤ Loom.N :=
  abs_sub_le_iff.mpr ⟨(sub_le_self _ j.nonneg).trans i.le_N, (sub_le_self _ i.nonneg).trans j.le_N⟩

private theorem one_le_wrap (i j : Site) : 1 ≤ Loom.N + 1 - |(i : K) - j| := by
  rw [le_sub_iff_add_le', add_le_add_iff_right]
  exact abs_sub_le_N i j

theorem steps_nonneg (i j : Site) : 0 ≤ i.steps j :=
  le_min (abs_nonneg _) (zero_le_one.trans (one_le_wrap _ _))

theorem steps_le_abs (i j : Site) : i.steps j ≤ |(i : K) - j| :=
  min_le_left ..

@[simp] theorem steps_self (i : Site) : i.steps i = 0 :=
  le_antisymm ((steps_le_abs _ _).trans (by simp)) (steps_nonneg _ _)

theorem steps_pos (h : i ≠ j) : 0 < i.steps j :=
  lt_min (abs_pos.mpr (sub_ne_zero.mpr (coe_injective.ne h))) (one_pos.trans_le (one_le_wrap _ _))

theorem steps_int (i j : Site) : IntK (i.steps j) := by
  have h : IntK |(i : K)-j| := max_rec' _ (i.int.sub j.int) (i.int.sub j.int).neg
  exact min_rec' _ h ((Loom.N_int.add .one).sub h)

theorem one_le_steps (h : i ≠ j) : 1 ≤ i.steps j := by
  simpa only [zero_add] using IntK.zero.add_one_le (steps_int _ _) (steps_pos h)

theorem low_steps (h : i ≠ j) : Low 0 (i.steps j) :=
  ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact (one_le_steps h).trans (le_abs_self _))

private theorem wrap_wrap (i j k : Site) : (i : K)-k ≤
    (Loom.N+1-|(i : K)-j|) + (Loom.N+1-|(j : K)-k|) := by
  have h₁ : |(i : K)-j| ≤ (Loom.N-i)+(Loom.N-j) :=
    abs_sub_le_iff.mpr ⟨by karith [i.le_N], by karith [j.le_N]⟩
  have h₂ : |(j : K)-k| ≤ (j : K)+k :=
    abs_sub_le_iff.mpr ⟨by karith [k.nonneg], by karith [j.nonneg]⟩
  karith [h₁, h₂]

theorem steps_triangle (i j k : Site) : i.steps k ≤ i.steps j + j.steps k := by
  unfold steps
  rw [min_add, add_min, add_min]
  refine le_min (le_min (min_le_of_left_le (abs_sub_le ..)) (min_le_of_right_le ?_))
    (le_min (min_le_of_right_le ?_) (min_le_of_left_le ?_))
  · rw [abs_sub_comm (i : K) j]
    karith [abs_sub_le (j : K) i k]
  · rw [abs_sub_comm (j : K) k]
    karith [abs_sub_le (i : K) k j]
  · refine abs_sub_le_iff.mpr ⟨wrap_wrap .., ?_⟩
    rw [add_comm, abs_sub_comm (i : K) j, abs_sub_comm (j : K) k]
    exact wrap_wrap ..

theorem lifts_steps : Lifts (fun p : Site × Site => p.1.steps p.2) := by
  have h : Lifts (fun p : Site × Site => |(p.1 : K)-p.2|) :=
    .abs (.sub (.post (.fst .id) lifts_val) (.post (.snd .id) lifts_val))
  exact h.min (.sub (.const _) h)

theorem lifts_steps_left (i : Site) : Lifts (i.steps) :=
  (LiftsOn.pair (.const i) .id).post lifts_steps

theorem steps_zero (i : Site) : i.steps 0 = min (i : K) (Loom.N+1-i) := by
  rw [steps, coe_zero, sub_zero, abs_of_nonneg i.nonneg]

/-- Unwrapped at interior points. -/
theorem steps_eq_abs (h : i.steps j < i.steps 0) : i.steps j = |(i : K)-j| := by
  have g : |(i : K)-j| ≤ Loom.N+1 - i.steps 0 := by
    rw [steps_zero]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · karith [min_le_right (i : K) (Loom.N+1-i), j.nonneg]
    · karith [min_le_left (i : K) (Loom.N+1-i), j.le_N]
  apply min_eq_left
  have hv := h.trans_le (le_sub_comm.mp g)
  exact ((min_lt_iff.mp hv).resolve_right (lt_irrefl _)).le

/-! ### Play windows -/

/-- Same halo at clock p, in circular distance. -/
abbrev Touch (p : ℝ) (i j : Site) : Prop := High (-p) (i.steps j)

/-- Interior at clock p (halo disjoint from primary). -/
abbrev Inner (p : ℝ) (i : Site) : Prop := Low (-p) (i.steps 0)

variable {p q : ℝ}

theorem touch_self (p : ℝ) (i : Site) : Touch p i i := by
  rw [Touch, steps_self]; exact .zero

theorem Touch.symm (h : Touch p i j) : Touch p j i := by
  rw [Touch, steps_comm]; exact h

theorem Touch.trans (h : Touch p i j) (g : Touch p j k) : Touch p i k :=
  (h.add g).of_abs_le (by
    rw [abs_of_nonneg (steps_nonneg _ _)]
    exact (steps_triangle ..).trans (le_abs_self _))

theorem Touch.weaken (h : Touch p i j) (hp : p ≤ q) : Touch q i j :=
  h.mono (neg_le_neg hp)

theorem touch_of_high (h : High (-p) ((j : K)-i)) : Touch p i j :=
  h.of_abs_le (by rw [abs_of_nonneg (steps_nonneg _ _), steps_comm]; exact steps_le_abs _ _)

theorem inner_of_le (h : mon (-p) ≤ i.steps 0) : Inner p i :=
  (ExactPrice.mon _).low.of_abs_le
    ((abs_of_pos (mon_pos _)).trans_le (h.trans (le_abs_self _)))

namespace Inner

theorem ne (h : Inner p i) : i ≠ 0 := by
  rintro rfl
  exact h (touch_self ..)

theorem touch (h : Inner p i) (t : Touch p i j) : Inner p j :=
  fun g => h (t.trans g)

theorem weaken (h : Inner p i) (hp : q ≤ p) : Inner q i :=
  h.mono (neg_le_neg hp)

theorem lt (h : Inner p i) {a : K} (ha : High (-p) a) : |a| < i.steps 0 :=
  (ha.abs_lt h).trans_eq (abs_of_nonneg (steps_nonneg _ _))

theorem eq (h : Inner p i) (t : Touch p i j) : i.steps j = |(j : K)-i| :=
  (steps_eq_abs ((le_abs_self _).trans_lt (h.lt t))).trans (abs_sub_comm ..)

theorem high (h : Inner p i) (t : Touch p i j) : High (-p) ((j : K)-i) :=
  high_abs_iff.mp ((h.eq t) ▸ (show High (-p) (i.steps j) from t))

theorem price_sub (h : Inner p i) (t : Touch p i j)
    (hq : Price q (i.steps j)) : Price q ((j : K)-i) :=
  price_abs_iff.mp ((h.eq t) ▸ hq)

variable {n : K}

theorem offset (h : Inner p i) (hn : IntK n) (hh : High (-p) n) :
    (i.offset n : K) = i + n := by
  have l := h.lt hh
  rw [steps_zero, lt_min_iff, abs_lt, abs_lt] at l
  refine offset_coe_ok hn (by karith [l.1.1]) (le_of_not_gt fun g => ?_)
  karith [Loom.N_int.add_one_le (i.int.add hn) g, l.2.2]

theorem touch_offset (h : Inner p i) (hn : IntK n) (hh : High (-p) n) :
    Touch p i (i.offset n) :=
  touch_of_high (by simpa only [h.offset hn hh, add_sub_cancel_left])

theorem steps_offset (h : Inner p i) (hn : IntK n) (hh : High (-p) n) :
    i.steps (i.offset n) = |n| := by
  rw [h.eq (h.touch_offset hn hh), h.offset hn hh, add_sub_cancel_left]

end Inner

end Site

namespace PlaysAt

variable {E : Type} [Arcs E] {p q r : ℝ} {i j k : Site} {f : Site → E}

theorem congr_touch {g : Site → E} (hf : PlaysAt p i f) (hi : Site.Inner p i)
    (h : ∀ j, Site.Touch p i j → f j = g j) : PlaysAt p i g :=
  hf.congr fun _ hn hh => h _ (hi.touch_offset hn hh)

variable [ArcTheory] [PlayLaw] [AddCommGroup E] [Module K E] [Prices E] [Gauze E]

theorem price_touch (hf : PlaysAt p i f) (hp : 0 < p) (hi : Site.Inner p i)
    (hr : ∀ j, Site.Touch p i j → Price r (f j))
    (tj : Site.Touch p i j) (tk : Site.Touch p i k)
    (hq : Price q (j.steps k)) :
    Price (r + (p+q)) (f j - f k) := by
  have d := (hi.touch tj).price_sub (tj.symm.trans tk) hq
  have g := hf.price_sub hp (fun _ hn hh => hr _ (hi.touch_offset hn hh))
    (j.int.sub i.int) (hi.high tj) (k.int.sub i.int) (hi.high tk)
    (by rw [sub_sub_sub_cancel_right]; exact d.sub_symm)
  simpa only [Site.offset_sub] using g

end PlaysAt

/-! ### Harmonic weight with circular distance -/

omit [Loom] in
private theorem wrap_min (a b d : K) (h : |a-b| ≤ d) :
    d - |a-b| = min |a-(b-d)| |a-(b+d)| := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  rw [abs_of_nonneg (show 0 ≤ a-(b-d) from by karith [hl]),
    abs_of_nonpos (show a-(b+d) ≤ 0 from by karith [hu])]
  rw [abs_eq_max_neg, sub_sup, min_comm]
  congr 1 <;> karith

variable [GenericTheory] [SiteTheory]

theorem price_siteZ_steps_weight (i : Site) :
    Price 0 (∫ᶻ j, (i.steps j + 1)⁻¹ ∂siteZ) := by
  let r (c : K) (j : Site) := |(j : K)-c|+1
  let a : K := i
  let b := a - (Loom.N+1)
  let c := a + (Loom.N+1)
  have e (j) : i.steps j + 1 = min (r a j) (min (r b j) (r c j)) := by
    rw [Site.steps_comm, Site.steps, wrap_min _ _ _ ((j.abs_sub_le_N i).trans (lt_add_one _).le),
      min_add, min_add]
  have h (x) : LiftsOn (r x) siteZ.set := (Site.lifts_val.post (weight_lifts x)).restrict _
  have p (x) : ∀ j ∈ siteZ.set, 0 < r x j := fun _ _ => weight_pos _
  simp only [e]
  apply price_inv_min_integralZ (h a) ((h b).min (h c)) (p a)
    (fun _ hj => lt_min (p _ _ hj) (p _ _ hj)) (price_siteZ_harmonic_weight _)
  exact price_inv_min_integralZ (h b) (h c) (p b) (p c)
    (price_siteZ_harmonic_weight b) (price_siteZ_harmonic_weight c)

variable {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S] {f : Site → A} {p : ℝ}

theorem price_siteZ_steps_add (i : Site)
    (hf : Lifts f) (h : ∀ j, Price p ((i.steps j + 1) • f j)) :
    Price p (integralZ siteZ f) :=
  price_integralZ_harmonic (((Site.lifts_steps_left i).add (.const _)).restrict _)
    (fun _ _ => add_pos_of_nonneg_of_pos (Site.steps_nonneg _ _) one_pos)
    (price_siteZ_steps_weight i) (hf.restrict _) (fun j _ => h j)

theorem price_siteZ_steps (i : Site)
    (hf : Lifts f) (self : Price p (f i)) (h : ∀ j, i ≠ j → Price p (i.steps j • f j)) :
    Price p (integralZ siteZ f) := by
  refine price_siteZ_steps_add i hf fun j => ?_
  by_cases e : i = j
  · simpa [←e] using self
  rw [add_smul, one_smul]
  refine (h j e).add ?_
  have l := Site.low_steps e
  simpa only [inv_smul_smul₀ l.ne_zero, neg_zero, zero_add] using l.inv.smul (h j e)

end Wave
end

/-! ## Liftable comparisons for integers and sites -/

section
namespace ZoomCalc.LiftsOn

open Wave

variable {X R : Type} [Reps X R] {U : Set X}

section
variable [Zoom] {f g : X → K}

theorem int_le (hf : LiftsOn f U) (hg : LiftsOn g U)
    (hi : ∀ x ∈ U, IntK (f x)) (hj : ∀ x ∈ U, IntK (g x)) :
    LiftsOn (fun x => f x ≤ g x) U :=
  ⟨fun x => round (hf.model x) ≤ round (hg.model x), fun a ha _ hx => reads_prop_iff.mpr <|
    (round_reads (hi a ha) (hf.models ha hx)).le_int_iff
      (round_reads (hj a ha) (hg.models ha hx))⟩

theorem int_lt (hf : LiftsOn f U) (hg : LiftsOn g U)
    (hi : ∀ x ∈ U, IntK (f x)) (hj : ∀ x ∈ U, IntK (g x)) :
    LiftsOn (fun x => f x < g x) U :=
  (hg.int_le hf hj hi).not.congr fun _ _ => propext not_le

theorem int_eq (hf : LiftsOn f U) (hg : LiftsOn g U)
    (hi : ∀ x ∈ U, IntK (f x)) (hj : ∀ x ∈ U, IntK (g x)) :
    LiftsOn (fun x => f x = g x) U :=
  ((hf.int_le hg hi hj).and (hg.int_le hf hj hi)).congr fun _ _ => propext le_antisymm_iff.symm

theorem int_le_const (hf : LiftsOn f U) (hi : ∀ x ∈ U, IntK (f x)) (b : K) :
    LiftsOn (fun x => f x ≤ b) U :=
  (hf.int_le (.const b.floor) hi (fun _ _ => .floor _)).congr fun x hx =>
    propext (hi x hx).le_floor_iff

end

section
variable [Request] [Design] [Block] [Loom]
variable {i j : X → Site}

theorem site_val (h : LiftsOn i U) : LiftsOn (fun x => (i x : K)) U :=
  h.post Site.lifts_val

theorem site_steps (hi : LiftsOn i U) (hj : LiftsOn j U) :
    LiftsOn (fun x => (i x).steps (j x)) U :=
  (hi.pair hj).post Site.lifts_steps

theorem site_le (hi : LiftsOn i U) (hj : LiftsOn j U) : LiftsOn (fun x => i x ≤ j x) U :=
  hi.site_val.int_le hj.site_val (fun _ _ => Site.int _) (fun _ _ => Site.int _)

theorem site_lt (hi : LiftsOn i U) (hj : LiftsOn j U) : LiftsOn (fun x => i x < j x) U :=
  hi.site_val.int_lt hj.site_val (fun _ _ => Site.int _) (fun _ _ => Site.int _)

theorem site_eq (hi : LiftsOn i U) (hj : LiftsOn j U) : LiftsOn (fun x => i x = j x) U :=
  ((hi.site_le hj).and (hj.site_le hi)).congr fun _ _ => propext le_antisymm_iff.symm

theorem site_ne (hi : LiftsOn i U) (hj : LiftsOn j U) : LiftsOn (fun x => i x ≠ j x) U :=
  (hi.site_eq hj).not

end

end ZoomCalc.LiftsOn
end

/-! ## Reflection about zero -/

namespace Wave

open ZoomCalc
variable [Request] [Design] [Block] [Loom]

namespace Site

variable {i j : Site}

theorem coe_ge_one (h : i ≠ 0) : 1 ≤ (i : K) := by
  have g := one_le_steps h
  rw [steps_zero] at g
  exact (le_min_iff.mp g).1

@[simp] theorem flip_zero : flip 0 = 0 := ite_eq_left rfl

theorem flip_val (h : i ≠ 0) : (i.flip : K) = Loom.N + 1 - i := by
  rw [flip, ite_eq_right h]
  exact pick_coe_ok ((Loom.N_int.add .one).sub i.int) (by karith [i.le_N])
    (by karith [coe_ge_one h])

theorem flip_ne (h : i ≠ 0) : i.flip ≠ 0 := by
  apply ne_of_apply_ne val
  rw [flip_val h, coe_zero]
  exact (sub_pos.mpr (i.le_N.trans_lt (lt_add_one _))).ne'

@[simp] theorem flip_flip (i : Site) : i.flip.flip = i := by
  by_cases h : i = 0
  · rw [h, flip_zero, flip_zero]
  · apply coe_injective; rw [flip_val (flip_ne h), flip_val h, sub_sub_cancel]

@[simp] theorem flip_eq_zero : i.flip = 0 ↔ i = 0 :=
  ⟨fun h => (flip_flip i).symm.trans ((congrArg flip h).trans flip_zero),
   fun h => h.symm ▸ flip_zero⟩

theorem flip_eq_iff : i.flip = j ↔ i = j.flip :=
  ⟨fun h => (flip_flip i).symm.trans (congrArg flip h), fun h => h.symm ▸ flip_flip j⟩

theorem steps_flip_zero (i : Site) : i.flip.steps 0 = i.steps 0 := by
  by_cases h : i = 0
  · rw [h, flip_zero]
  · rw [steps_zero, steps_zero, flip_val h, sub_sub_cancel, min_comm]

@[simp] theorem steps_flip (i j : Site) : i.flip.steps j.flip = i.steps j := by
  by_cases hj : j = 0
  · rw [hj, flip_zero, steps_flip_zero]
  by_cases hi : i = 0
  · rw [hi, flip_zero, steps_comm, steps_flip_zero, steps_comm]
  rw [steps, steps, flip_val hi, flip_val hj, sub_sub_sub_cancel_left, abs_sub_comm]

theorem lifts_flip : Lifts flip := by
  refine (LiftsOn.site_eq .id (.const 0)).if_then_else .id ?_
  exact liftsOn_pick.comp (.sub (.const _) lifts_val)
    (fun i _ => (Loom.N_int.add .one).sub i.int)

@[expose] def flipPerm : Equiv.Perm Site := ⟨flip, flip, flip_flip, flip_flip⟩

end Site

theorem siteZ_flip [GenericTheory] [SiteTheory]
    {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {f : Site → A} (hf : Lifts f) :
    ∫ᶻ i, f i.flip ∂siteZ = integralZ siteZ f :=
  integral_siteZ_reindex f Site.flipPerm hf Site.lifts_flip

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
