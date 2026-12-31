module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell.ODE
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Tail estimates and total integration functional

`Cost k f B` means `|f x| ≤ B (1+|x|)^(-k)`.
For linearly confining potentials, apply unit-box maximum principle
iteratively to gain any prescribed powers on bounded solutions.
`money` is an arbitrary total linear functional extending FTC. This
is convenient for algebra in integrated identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

open MeasureTheory

def w (x : ℝ) := 1 + |x|

theorem w_one (x) : 1 ≤ w x := le_add_of_nonneg_right (abs_nonneg _)

theorem wp (x) : 0 < w x := zero_lt_one.trans_le (w_one x)

theorem abs_le_w (x) : |x| ≤ w x := le_add_of_nonneg_left zero_le_one

theorem wk_pos (k : ℤ) (x : ℝ) : 0 < w x ^ k := zpow_pos (wp x) _

theorem continuous_w : Continuous w := continuous_const.add continuous_id.abs

theorem continuous_wk (k : ℤ) : Continuous (fun x => w x ^ k) :=
  continuous_w.zpow₀ k fun _ => .inl (wp _).ne'

theorem wk_integrable : Integrable (fun x => w x ^ (-2 : ℤ)) := by
  have h : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(2:ℝ))) :=
    integrable_one_add_norm (by simp)
  convert h using 1
  ext x
  rw [Real.norm_eq_abs, ← Real.rpow_intCast]
  norm_num [w]

def Cost (k : ℤ) (f : Line) (B : ℝ) : Prop :=
  ∀ x, |f x| * w x ^ k ≤ B

structure Tame (k : ℤ) (f : Line) : Prop where
  ct : Continuous f
  bound : ∃ B, Cost k f B

variable {k j : ℤ} {f g : Line} {B C : ℝ}

namespace Cost

theorem nonneg (h : Cost k f B) : 0 ≤ B :=
  (mul_nonneg (abs_nonneg _) (wk_pos _ _).le).trans (h 0)

theorem le (h : Cost k f B) (e : B ≤ C) : Cost k f C := fun x => (h x).trans e

theorem mono (h : Cost k f B) (e : j ≤ k) : Cost j f B :=
  fun x => (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (w_one x) e) (abs_nonneg _)).trans (h x)

theorem decay (h : Cost k f B) (x : ℝ) : |f x| ≤ B * w x ^ (-k) := by
  rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (wk_pos _ _)]
  exact h x

theorem of_decay (h : ∀ x, |f x| ≤ B * w x ^ (-k)) : Cost k f B := by
  intro x
  rw [← le_div_iff₀ (wk_pos _ _), div_eq_mul_inv, ← zpow_neg]
  exact h x

theorem tame (h : Cost k f B) (c : Continuous f) : Tame k f := ⟨c,_,h⟩

theorem bounded (h : Cost 0 f B) (x : ℝ) : |f x| ≤ B := by simpa using h x

theorem of_bounded (h : ∀ x, |f x| ≤ B) : Cost 0 f B := fun x => by simpa using h x

theorem smaller (h : Cost k f B) (e : ∀ x, |g x| ≤ |f x|) : Cost k g B :=
  fun x => (mul_le_mul_of_nonneg_right (e x) (wk_pos _ _).le).trans (h x)

theorem const (a : ℝ) : Cost 0 (fun _ => a) |a| :=
  of_bounded fun _ => le_rfl

theorem zero (k : ℤ) : Cost k 0 0 := fun _ => by simp

theorem neg (h : Cost k f B) : Cost k (fun x => - f x) B :=
  h.smaller fun _ => (abs_neg _).le

theorem abs (h : Cost k f B) : Cost k (fun x => |f x|) B :=
  h.smaller fun _ => (abs_abs _).le

theorem add (h : Cost k f B) (e : Cost k g C) :
    Cost k (fun x => f x + g x) (B+C) := by
  intro x
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) (wk_pos _ _).le).trans ?_
  rw [add_mul]; exact add_le_add (h x) (e x)

theorem sub (h : Cost k f B) (e : Cost k g C) :
    Cost k (fun x => f x - g x) (B+C) := h.add e.neg

theorem mul (h : Cost k f B) (e : Cost j g C) :
    Cost (k+j) (fun x => f x * g x) (B*C) := by
  intro x
  rw [abs_mul, zpow_add₀ (wp _).ne', mul_mul_mul_comm]
  exact mul_le_mul (h x) (e x) (mul_nonneg (abs_nonneg _) (wk_pos _ _).le) h.nonneg

theorem scale (h : Cost k f B) (a : ℝ) :
    Cost k (fun x => a * f x) (|a| * B) := by
  simpa using (const a).mul h

theorem weight (k : ℤ) : Cost k (fun x => w x ^ (-k)) 1 :=
  of_decay fun _ => by rw [one_mul, abs_of_pos (wk_pos _ _)]

theorem w_cost : Cost (-1) w 1 := by simpa using weight (-1)

theorem arg : Cost (-1) (fun x => x) 1 :=
  w_cost.smaller fun x => (abs_le_w x).trans (le_abs_self _)

theorem integral (h : Cost k f B) (c : Continuous f) (e : 2 ≤ k := by decide) :
    Integrable f :=
  (wk_integrable.const_mul B).mono' c.aestronglyMeasurable
    (Eventually.of_forall fun x => (h.mono e).decay x)

end Cost

def bulk : ℝ := ∫ x, w x ^ (-2 : ℤ)

theorem bulk_nonneg : 0 ≤ bulk := integral_nonneg fun _ => (wk_pos _ _).le

theorem Cost.price (h : Cost k f B) (e : 2 ≤ k := by decide) :
    |∫ x, f x| ≤ B * bulk := by
  rw [bulk, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (wk_integrable.const_mul B)
    (Eventually.of_forall fun x => (h.mono e).decay x)

namespace Tame

theorem mono (h : Tame k f) (e : j ≤ k) : Tame j f := by
  obtain ⟨_,g⟩ := h.bound
  exact (g.mono e).tame h.ct

theorem integrable (h : Tame k f) (e : 2 ≤ k := by decide) : Integrable f :=
  let ⟨_,g⟩ := h.bound
  g.integral h.ct e

theorem zero (k) : Tame k 0 := (Cost.zero k).tame continuous_const

theorem const (a) : Tame 0 (fun _ => a) := (Cost.const a).tame continuous_const

theorem arg : Tame (-1) (fun x => x) := Cost.arg.tame continuous_id

theorem neg (h : Tame k f) : Tame k (fun x => - f x) :=
  let ⟨_,g⟩ := h.bound
  g.neg.tame h.ct.neg

theorem add (h : Tame k f) (e : Tame k g) : Tame k (fun x => f x + g x) :=
  let ⟨_,a⟩ := h.bound
  let ⟨_,b⟩ := e.bound
  (a.add b).tame (h.ct.add e.ct)

theorem sub (h : Tame k f) (e : Tame k g) : Tame k (fun x => f x - g x) := h.add e.neg

theorem mul (h : Tame k f) (e : Tame j g) : Tame (k+j) (fun x => f x * g x) :=
  let ⟨_,a⟩ := h.bound
  let ⟨_,b⟩ := e.bound
  (a.mul b).tame (h.ct.mul e.ct)

theorem scale (h : Tame k f) (a : ℝ) : Tame k (fun x => a * f x) := by
  simpa using (const a).mul h

theorem mul_const (h : Tame k f) (a : ℝ) : Tame k (fun x => f x * a) := by
  simpa using h.mul (const a)

theorem div_const (h : Tame k f) (a : ℝ) : Tame k (fun x => f x / a) := by
  simpa only [div_eq_mul_inv] using h.mul_const a⁻¹

theorem sq (h : Tame k f) : Tame (k+k) (fun x => f x ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem change (h : Tame k f) (e : ∀ x, f x = g x) : Tame k g := funext e ▸ h

theorem vanishes (h : Tame k f) {l : Filter ℝ} (t : Tendsto w l atTop)
    (e : 1 ≤ k := by decide) : Tendsto f l (𝓝 0) := by
  obtain ⟨B,g⟩ := (h.mono e).bound
  refine squeeze_zero_norm (a := fun x => B * (w x)⁻¹) ?_ ?_
  · intro x; simpa using g.decay x
  · simpa using t.inv_tendsto_atTop.const_mul B

theorem left (h : Tame k f) (e : 1 ≤ k := by decide) :
    Tendsto f atBot (𝓝 0) :=
  h.vanishes (tendsto_atTop_mono (fun x => (neg_le_abs x).trans (abs_le_w x))
    tendsto_neg_atBot_atTop) e

theorem right (h : Tame k f) (e : 1 ≤ k := by decide) :
    Tendsto f atTop (𝓝 0) :=
  h.vanishes (tendsto_atTop_mono (fun x => (le_abs_self x).trans (abs_le_w x))
    tendsto_id) e

theorem max_left (a : ℝ) : Tame (-1) (fun x => max a x) := by
  have c : Cost (-1) (fun x => |a| + |x|) _ :=
    ((Cost.const _).mono (by decide)).add Cost.arg.abs
  refine (c.smaller ?_).tame (continuous_const.max continuous_id)
  intro x
  rw [abs_of_nonneg (by positivity : 0 ≤ |a| + |x|)]
  rcases le_total a x with g | g
  · rw [max_eq_right g]; exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [max_eq_left g]; exact le_add_of_nonneg_right (abs_nonneg _)

end Tame

theorem Cost.other (h : Cost k f B) (kn : 0 ≤ k) {x y D : ℝ}
    (e : w x ≤ D * w y) :
    |f y| * w x ^ k ≤ B * D ^ k := by
  have d : 0 < D := pos_of_mul_pos_left ((wp x).trans_le e) (wp y).le
  calc
    _ ≤ |f y| * (D * w y)^k :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_left₀ kn (wp x).le e) (abs_nonneg _)
    _ = |f y| * w y ^ k * D ^ k := by rw [mul_zpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h y) (zpow_pos d _).le

theorem Tame.pull (h : Tame k f) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (kn : 0 ≤ k := by decide) : Tame k (fun x => f (a*x+b)) := by
  refine ⟨h.ct.comp (by fun_prop), ?_⟩
  obtain ⟨B,g⟩ := h.bound
  refine ⟨_, fun x => g.other kn (D := (a+1+|b|)/a) ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  have n : a * |x| ≤ |a*x+b| + |b| := by
    simpa [abs_mul, abs_of_pos ha] using abs_sub (a*x+b) b
  unfold w
  nlinarith [abs_nonneg (a*x+b), abs_nonneg b]

/-- Rapid decay of values only. -/
def Fleeting (f : Line) : Prop := ∀ k, Tame k f

namespace Fleeting

theorem zero : Fleeting 0 := Tame.zero

theorem change (h : Fleeting f) (e : ∀ x, f x = g x) : Fleeting g := funext e ▸ h

theorem scale (h : Fleeting f) (a : ℝ) : Fleeting (fun x => a * f x) :=
  fun k => (h k).scale _

theorem add (h : Fleeting f) (e : Fleeting g) : Fleeting (fun x => f x + g x) :=
  fun k => (h k).add (e k)

theorem sub (h : Fleeting f) (e : Fleeting g) : Fleeting (fun x => f x - g x) :=
  fun k => (h k).sub (e k)

theorem left_mul (h : Fleeting f) (e : Tame k g) : Fleeting (fun x => g x * f x) :=
  fun j => (e.mul (h (j-k))).mono (by omega)

theorem right_mul (h : Fleeting f) (e : Tame k g) : Fleeting (fun x => f x * g x) :=
  fun j => ((h (j-k)).mul e).mono (by omega)

theorem pull (h : Fleeting f) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Fleeting (fun x => f (a*x+b)) :=
  fun k => ((h (max k 0)).pull ha b (le_max_right ..)).mono (le_max_left ..)

end Fleeting

/-! ## Gain of powers -/

def Grows (W : Line) : Prop := ∃ a > 0, ∃ b, ∀ x, a * w x - b ≤ W x

theorem Grows.scale {W : Line} (g : Grows W) {c : ℝ} (p : 0 < c) :
    Grows (fun x => c * W x) := by
  obtain ⟨a,A,b,h⟩ := g
  refine ⟨c*a,mul_pos p A,c*b,fun x => ?_⟩
  rw [mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left (h x) p.le

theorem w_near {x u : ℝ} (d : |u-x| ≤ 1) : w x ≤ 2 * w u := by
  have g := abs_sub u (u-x)
  rw [sub_sub_cancel] at g
  unfold w
  linarith [abs_nonneg u]

theorem Grows.gain {W : Line} (g : Grows W) (k : ℤ) (kn : 0 ≤ k) (B : ℝ) :
    ∃ C, ∀ {y F}, Sol W y F → Cost k F B → Cost k y B → Cost (k+1) y C := by
  obtain ⟨a,p,b,h⟩ := g
  let D := B * 2^k
  refine ⟨max (B * (4*b/a)) (12*D/a), ?_⟩
  intro y F eq f r x
  rw [zpow_add₀ (wp x).ne', zpow_one, ← mul_assoc]
  rcases le_total (w x) (4*b/a) with s | s
  · exact (mul_le_mul (r x) s (wp x).le f.nonneg).trans (le_max_left ..)
  · have w0 : 0 < a * w x / 4 := div_pos (mul_pos p (wp x)) (by norm_num)
    have j : |y x| ≤ 3 * (D / w x ^ k) / (a * w x / 4) := by
      apply sol_local eq x w0
      · intro u d
        refine le_trans ?_ (h u)
        linarith [mul_le_mul_of_nonneg_left (w_near d) p.le, (div_le_iff₀ p).mp s]
      · intro u d
        exact (le_div_iff₀ (wk_pos k x)).mpr (f.other kn (w_near d))
      · intro u d
        exact (le_div_iff₀ (wk_pos k x)).mpr (r.other kn (w_near d))
    rw [le_div_iff₀ w0, ← mul_div_assoc 3, le_div_iff₀ (wk_pos k x)] at j
    exact le_trans ((le_div_iff₀ p).mpr (by linarith)) (le_max_right ..)

theorem Grows.advance {W : Line} (g : Grows W) (n : ℕ) (B : ℝ) :
    ∃ C, ∀ {y F}, Sol W y F → Cost n F B → Cost 0 y B → Cost (n+1) y C := by
  induction n with
  | zero => exact g.gain _ (by simp) B
  | succ n ih =>
    obtain ⟨C,h⟩ := ih
    obtain ⟨E,j⟩ := g.gain (n+1) (by omega) (max B C)
    rw [Nat.cast_succ]
    exact ⟨E,fun eq f r => j eq (f.le (le_max_left ..))
      ((h eq (f.mono (by omega)) r).le (le_max_right ..))⟩

variable {y W F : Line}

theorem Grows.tame (g : Grows W) (n : ℕ) (h : Sol W y F)
    (f : Tame n F) (b : Tame 0 y) : Tame (n+1) y := by
  obtain ⟨B,r⟩ := f.bound
  obtain ⟨C,s⟩ := b.bound
  obtain ⟨E,t⟩ := g.advance n (max B C)
  exact ⟨b.ct,E,t h (r.le (le_max_left ..)) (s.le (le_max_right ..))⟩

theorem Grows.fleeting (g : Grows W) (h : Sol W y F)
    (f : Fleeting F) (b : Tame 0 y) : Fleeting y :=
  fun k => (g.tame k.toNat h (f _) b).mono (by omega)

theorem Grows.hom_fleeting (g : Grows W) (h : Hom W y)
    (b : Tame 0 y) : Fleeting y :=
  g.fleeting (hom_iff.mp h) .zero b

theorem Bend.cost_d (h : Bend y f) (kn : 0 ≤ k) (r : Cost k y B) (s : Cost k f C) :
    Cost k (deriv y) (2*(B * 2^k) + C * 2^k) := by
  intro x
  have e u (hu : u ∈ Icc x (x+1)) : w x ≤ 2 * w u := by
    apply w_near
    obtain ⟨l,r⟩ := hu
    rw [abs_le]
    constructor <;> linarith
  rw [← le_div_iff₀ (wk_pos _ _), add_div, mul_div_assoc 2]
  exact h.d_bound
    (fun u hu => (le_div_iff₀ (wk_pos _ _)).mpr (r.other kn (e u hu)))
    (fun u hu => (le_div_iff₀ (wk_pos _ _)).mpr (s.other kn (e u hu)))

theorem Bend.tame_d (h : Bend y f) (r : Tame k y) (s : Tame k f)
    (kn : 0 ≤ k := by decide) : Tame k (deriv y) :=
  let ⟨_,a⟩ := r.bound
  let ⟨_,b⟩ := s.bound
  (h.cost_d kn a b).tame h.ct'

theorem Bend.fleeting_d (h : Bend y f) (r : Fleeting y) (s : Fleeting f) :
    Fleeting (deriv y) :=
  fun k => (h.tame_d (r _) (s _) (le_max_right k 0)).mono (le_max_left ..)

theorem Hom.fleeting_d (h : Hom W y) (v : Tame k W) (r : Fleeting y) :
    Fleeting (deriv y) :=
  Bend.fleeting_d h r (r.left_mul v)

/-! ## Integration -/

def Fee (f : Line) (a : ℝ) : Prop :=
  ∃ y : Line, (∀ x, HasDerivAt y (f x) x) ∧
    Tendsto y atBot (𝓝 0) ∧ Tendsto y atTop (𝓝 a)

private theorem Fee.unique {s t} (a : Fee f s) (b : Fee f t) : s = t := by
  obtain ⟨y,d,l,r⟩ := a
  obtain ⟨z,e,m,n⟩ := b
  have h (x) : HasDerivAt (fun x => y x - z x) 0 x := by
    simpa using! (d x).sub (e x)
  have c := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) 0
  have a := tendsto_nhds_unique (tendsto_const_nhds.congr c) (l.sub m)
  have b := tendsto_nhds_unique (tendsto_const_nhds.congr c) (r.sub n)
  linarith

private theorem Fee.add {s t} (a : Fee f s) (b : Fee g t) : Fee (f+g) (s+t) := by
  obtain ⟨y,d,l,r⟩ := a
  obtain ⟨z,e,m,n⟩ := b
  exact ⟨fun x => y x + z x, fun x => (d x).add (e x), by simpa using l.add m, r.add n⟩

private theorem Fee.scale {s} (a : Fee f s) (c : ℝ) : Fee (c • f) (c*s) := by
  obtain ⟨y,d,l,r⟩ := a
  exact ⟨fun x => c * y x, fun x => (d x).const_mul c,
    by simpa using l.const_mul c, r.const_mul c⟩

theorem money_ex : ∃ L : Line →ₗ[ℝ] ℝ, ∀ f s, Fee f s → L f = s := by
  let D : Submodule ℝ Line := {
    carrier := {f | ∃ s, Fee f s}
    zero_mem' := ⟨0, 0, fun x => hasDerivAt_const x 0, tendsto_const_nhds, tendsto_const_nhds⟩
    add_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_,a.add b⟩
    smul_mem' := by rintro c _ ⟨_,a⟩; exact ⟨_,a.scale c⟩
  }
  choose L h using show ∀ f : D, ∃ s, Fee f s from fun f => f.property
  let M : D →ₗ[ℝ] ℝ :=
    ⟨⟨L,fun f g => (h (f+g)).unique ((h f).add (h g))⟩,
      fun c f => (h (c • f)).unique ((h f).scale c)⟩
  obtain ⟨E,e⟩ := M.exists_extend
  refine ⟨E,fun f s a => ?_⟩
  let x : D := ⟨f,s,a⟩
  exact (DFunLike.congr_fun e x).trans ((h x).unique a)

/-- Total integration. -/
def money (f : Line) := money_ex.choose f

theorem money_add (f g : Line) :
    money (fun x => f x + g x) = money f + money g :=
  map_add money_ex.choose f g

theorem money_scale (c : ℝ) (f : Line) :
    money (fun x => c * f x) = c * money f :=
  money_ex.choose.map_smul c f

theorem money_sub (f g : Line) :
    money (fun x => f x - g x) = money f - money g :=
  map_sub money_ex.choose f g

theorem money_neg (f : Line) :
    money (fun x => -f x) = -money f := map_neg money_ex.choose f

theorem money_mul (f : Line) (c : ℝ) :
    money (fun x => f x * c) = money f * c := by
  simpa only [mul_comm c] using money_scale c f

theorem money_div (f : Line) (c : ℝ) :
    money (fun x => f x / c) = money f / c := by
  simp only [div_eq_mul_inv, money_mul]

theorem money_zero : money (fun _ => 0) = 0 := map_zero money_ex.choose

theorem money_congr (h : ∀ x, f x = g x) : money f = money g :=
  funext h ▸ rfl

theorem money_d {s t : ℝ} (d : ∀ x, HasDerivAt y (f x) x)
    (l : Tendsto y atBot (𝓝 s)) (r : Tendsto y atTop (𝓝 t)) :
    money f = t - s :=
  money_ex.choose_spec _ _ ⟨fun x => y x - s, fun x => (d x).sub_const s,
    by simpa using l.sub_const s, r.sub_const s⟩

def cumul (f : Line) (x : ℝ) := ∫ t in Iic x, f t

theorem cumul_d (c : Continuous f) (i : Integrable f) (x : ℝ) :
    HasDerivAt (cumul f) (f x) x := by
  have e : cumul f = fun x => (∫ t in (0:ℝ)..x, f t) + cumul f 0 := by
    funext x
    exact sub_eq_iff_eq_add.mp
      (intervalIntegral.integral_Iic_sub_Iic i.integrableOn i.integrableOn)
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt).add_const _

theorem cumul_left (f : Line) : Tendsto (cumul f) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

theorem cumul_right (i : Integrable f) :
    Tendsto (cumul f) atTop (𝓝 (∫ x, f x)) := by
  have h : Tendsto (fun x => ∫ t in Ioi x, f t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  rw [← sub_zero (∫ x, f x)]
  refine (h.const_sub _).congr fun x => ?_
  exact (eq_sub_iff_add_eq.mpr
    (intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn)).symm

theorem money_eq (c : Continuous f) (i : Integrable f) : money f = ∫ x, f x := by
  simpa using money_d (cumul_d c i) (cumul_left f) (cumul_right i)

theorem Tame.money_eq (h : Tame k f) (e : 2 ≤ k := by decide) :
    money f = ∫ x, f x :=
  Cell.money_eq h.ct (h.integrable e)

theorem integral_pull (f : Line) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x, f (a*x+b)) = a⁻¹ * ∫ x, f x := by
  simpa only [abs_of_pos (inv_pos.mpr ha), integral_add_right_eq_self, smul_eq_mul]
    using Measure.integral_comp_mul_left (fun x => f (x+b)) a

theorem Tame.money_pull (h : Tame k f) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (e : 2 ≤ k := by decide) :
    money (fun x => f (a*x+b)) = a⁻¹ * money f := by
  rw [(h.pull ha b (by omega)).money_eq e, h.money_eq e]
  exact integral_pull f ha b

theorem Tame.money_pos (h : Tame k f) (p : ∀ x, 0 ≤ f x) (ne : f ≠ 0)
    (e : 2 ≤ k := by decide) : 0 < money f := by
  rw [h.money_eq e]
  obtain ⟨x,g⟩ := Function.ne_iff.mp ne
  exact integral_pos_of_integrable_nonneg_nonzero h.ct (h.integrable e) p g

theorem Tame.money_nonneg (h : Tame k f) (p : ∀ x, 0 ≤ f x)
    (e : 2 ≤ k := by decide) : 0 ≤ money f := by
  rw [h.money_eq e]
  exact integral_nonneg p

theorem Tame.money_sq_pos (h : Tame k f) (ne : f ≠ 0) (e : 1 ≤ k := by decide) :
    0 < money (fun x => f x ^ 2) :=
  let ⟨x,g⟩ := Function.ne_iff.mp ne
  h.sq.money_pos (fun _ => sq_nonneg _) (Function.ne_iff.mpr ⟨x,pow_ne_zero _ g⟩) (by omega)

theorem Tame.money_d (h : Tame k y) (d : ∀ x, HasDerivAt y (f x) x)
    (e : 1 ≤ k := by decide) : money f = 0 :=
  (Cell.money_d d (h.left e) (h.right e)).trans (sub_self _)

/-! ## Max interaction -/

/-- Use `money` to simplify algebra. -/
def pit (f : Line) (x : ℝ) := money fun t => max x t * f t

theorem pit_add (f g : Line) (x : ℝ) :
    pit (fun t => f t + g t) x = pit f x + pit g x := by
  simp [pit, mul_add, money_add]

theorem pit_scale (f : Line) (a x : ℝ) :
    pit (fun t => a * f t) x = a * pit f x := by
  simp only [pit, ← money_scale]
  exact money_congr fun _ => by ring

theorem pit_pull (h : Tame k f) {a : ℝ} (ha : 0 < a) (b x : ℝ)
    (e : 3 ≤ k := by decide) :
    pit (fun t => a * f (a*t+b)) x = (pit f (a*x+b) - b * money f) / a := by
  unfold pit
  rw [← money_scale b, ← money_sub, div_eq_inv_mul]
  have p := ((Tame.max_left (a*x+b)).mul h).sub
    ((h.scale b).mono (j := -1+k) (by omega))
  rw [← p.money_pull ha b (by omega)]
  refine money_congr fun t => ?_
  rw [max_add_add_right, ← mul_max_of_nonneg _ _ ha.le]
  ring

theorem Tame.pit_eq (h : Tame k f) (x) (e : 3 ≤ k := by decide) :
    pit f x = ∫ t, max x t * f t :=
  ((Tame.max_left x).mul h).money_eq (by omega)

theorem Tame.pit_formula (h : Tame k f) (x) (e : 3 ≤ k := by decide) :
    pit f x = x * cumul f x + (money (fun t => t*f t) - cumul (fun t => t*f t) x) := by
  have i := ((Tame.max_left x).mul h).integrable (by omega)
  have u := Tame.arg.mul h
  have j := u.integrable (by omega)
  rw [h.pit_eq _ e,
      ← intervalIntegral.integral_Iic_add_Ioi (b := x) i.integrableOn i.integrableOn,
      u.money_eq (by omega),
      ← intervalIntegral.integral_Iic_add_Ioi (b := x) j.integrableOn j.integrableOn]
  unfold cumul
  rw [add_sub_cancel_left, ← integral_const_mul]
  exact congrArg₂ (· + ·)
    (setIntegral_congr_fun measurableSet_Iic (fun _ hx => by rw [max_eq_left hx]))
    (setIntegral_congr_fun measurableSet_Ioi (fun _ hx => by rw [max_eq_right (le_of_lt hx)]))

theorem Tame.cumul_d (h : Tame k f) (x) (e : 2 ≤ k := by decide) :
    HasDerivAt (cumul f) (f x) x := Cell.cumul_d h.ct (h.integrable e) _

theorem Tame.pit_d (h : Tame k f) (x) (e : 3 ≤ k := by decide) :
    HasDerivAt (pit f) (cumul f x) x := by
  rw [funext fun x => h.pit_formula x e]
  simpa using! ((hasDerivAt_id' x).mul (h.cumul_d x (by omega))).add
    (((Tame.arg.mul h).cumul_d x (by omega)).const_sub (money _))

theorem Tame.pit_bend (h : Tame k f) (e : 3 ≤ k := by decide) :
    Bend (pit f) f :=
  .of (fun x => h.pit_d x e) (fun x => h.cumul_d x (by omega))

theorem Tame.cumul_right (h : Tame k f) (e : 2 ≤ k := by decide) :
    Tendsto (cumul f) atTop (𝓝 (money f)) := by
  rw [h.money_eq e]
  exact Cell.cumul_right (h.integrable e)

theorem Cost.cash (h : Cost k f B) (c : Continuous f) (e : 2 ≤ k := by decide) :
    |money f| ≤ B * bulk := by
  rw [(h.tame c).money_eq e]
  exact h.price e

theorem Cost.cumul_le (h : Cost k f B) (x) (e : 2 ≤ k := by decide) :
    |cumul f x| ≤ B * bulk := by
  unfold cumul
  rw [← integral_indicator measurableSet_Iic]
  refine (h.smaller ?_).price e
  intro t
  by_cases g : t ∈ Iic x
  · rw [indicator_of_mem g]
  · rw [indicator_of_notMem g, abs_zero]; exact abs_nonneg _

theorem Cost.pit_asym (h : Cost k f B) (c : Continuous f) (x : ℝ)
    (e : 3 ≤ k := by decide) :
    |pit f x - max x 0 * money f| ≤ B * bulk := by
  have a : Cost (-1) (fun t => max x t - max x 0) 1 :=
    Cost.arg.smaller fun t => by simpa [max_comm _ x] using abs_max_sub_max_le_abs t 0 x
  unfold pit
  rw [← money_scale, ← money_sub]
  simp only [← sub_mul]
  simpa only [one_mul] using (a.mul h).cash (((continuous_const.max continuous_id).sub continuous_const).mul c) (by omega)

theorem Cost.pit_cost (h : Cost k f B) (c : Continuous f) (e : 3 ≤ k := by decide) :
    Cost (-1) (pit f) (B * bulk) := by
  refine Cost.of_decay fun x => ?_
  simp only [neg_neg, zpow_one]
  calc
    _ ≤ |pit f x - max x 0 * money f| + |max x 0 * money f| :=
        by simpa using abs_add_le (pit f x - max x 0 * money f) (max x 0 * money f)
    _ ≤ B * bulk + |x| * (B * bulk) := by
      rw [abs_mul, abs_of_nonneg (le_max_right x _)]
      exact add_le_add (h.pit_asym c x e)
        (mul_le_mul (max_le (le_abs_self x) (abs_nonneg x))
          (h.cash c (by omega)) (abs_nonneg _) (abs_nonneg _))
    _ = _ := by unfold w; ring

theorem Tame.cumul_tame (h : Tame k f) (e : 2 ≤ k := by decide) : Tame 0 (cumul f) := by
  obtain ⟨_,g⟩ := h.bound
  exact (Cost.of_bounded (fun x => g.cumul_le x e)).tame
    (continuous_iff_continuousAt.mpr fun x => (h.cumul_d x e).continuousAt)

theorem Tame.pit_tame (h : Tame k f) (e : 3 ≤ k := by decide) : Tame (-1) (pit f) :=
  let ⟨_,g⟩ := h.bound
  (g.pit_cost h.ct e).tame (h.pit_bend e).ct

theorem cumul_add (f' : Integrable f) (g' : Integrable g) (x) :
    cumul (fun t => f t + g t) x = cumul f x + cumul g x :=
  integral_add f'.integrableOn g'.integrableOn

theorem cumul_scale (f : Line) (a x) :
    cumul (fun t => a * f t) x = a * cumul f x :=
  integral_const_mul _ _

theorem ward (a : Tame k f) (b : Tame j g)
    (e : 2 ≤ k := by decide) (d : 2 ≤ j := by decide) :
    money (fun x => f x * cumul g x) + money (fun x => g x * cumul f x) = money f * money g := by
  rw [← money_add, ← sub_zero (money f * money g)]
  apply money_d _ _ ((a.cumul_right e).mul (b.cumul_right d))
  · intro x
    rw [mul_comm (g x)]
    exact (a.cumul_d x e).mul (b.cumul_d x d)
  · simpa using (cumul_left f).mul (cumul_left g)

/-! ## Consequences -/

theorem Bend.wr_tame {z : Line} (h : Bend y f) (p : Bend z g)
    (a : Tame k y) (b : Tame j z) (u : Tame k f) (v : Tame j g)
    (kn : 0 ≤ k := by decide) (jn : 0 ≤ j := by decide) :
    Tame (k+j) (wr y z) :=
  ((h.tame_d a u kn).mul b).sub (a.mul (p.tame_d b v jn))

theorem Bend.exchange {z : Line} (h : Bend y f) (p : Bend z g)
    (a : Tame k (wr y z)) (kn : 1 ≤ k := by decide) :
    money (fun x => f x * z x) = money (fun x => y x * g x) := by
  rw [← sub_eq_zero, ← money_sub]
  exact a.money_d (h.wr_d p) kn

theorem Hom.wr_tail {z V : Line} (h : Hom W y) (p : Hom V z)
    (a : Fleeting y) (b : Fleeting z) (v : Tame k W) (r : Tame j V) :
    Tame 2 (wr y z) :=
  h.wr_tame p (a 1) (b 1) (a.left_mul v 1) (b.left_mul r 1)

theorem Hom.energy (h : Hom W y) (v : Tame k W) (a : Fleeting y) :
    money (fun x => deriv y x ^ 2) + money (fun x => W x * y x ^ 2) = 0 := by
  rw [← money_add]
  apply ((a 1).mul (Hom.fleeting_d h v a 1)).money_d
  intro x
  convert (h.d x).mul (h.sec x) using 1; first | rfl | ring

theorem w_cocompact : Tendsto w (cocompact ℝ) atTop :=
  tendsto_atTop_mono (fun x => show ‖x‖ ≤ w x from abs_le_w x) tendsto_norm_cocompact_atTop

theorem Hom.le_of_core (h : Hom W y) (a : Tame k y)
    (b : 0 ≤ B) (core : ∀ t, W t ≤ 0 → y t ≤ B) (x : ℝ)
    (e : 1 ≤ k := by decide) : y x ≤ B := by
  by_contra! p
  obtain ⟨t,m⟩ := h.ct.exists_forall_ge' x
    (((a.vanishes w_cocompact e).eventually (eventually_lt_nhds (b.trans_lt p))).mono
      fun _ h => h.le)
  have n := h.vmax (x := t) (Eventually.of_forall m)
  have v := p.trans_le (m x)
  have w : W t ≤ 0 := by
    by_contra! r
    exact (mul_pos r (b.trans_lt v)).not_ge n
  exact v.not_ge (core t w)

theorem Hom.ge_of_core (h : Hom W y) (a : Tame k y)
    (b : B ≤ 0) (core : ∀ t, W t ≤ 0 → B ≤ y t) (x : ℝ)
    (e : 1 ≤ k := by decide) : B ≤ y x := by
  have g : Hom W (fun t => -y t) := h.neg.change fun _ => by ring
  exact neg_le_neg_iff.mp (g.le_of_core a.neg (neg_nonneg.mpr b)
    (fun t ht => neg_le_neg (core t ht)) x e)

theorem Hom.abs_of_core (h : Hom W y) (a : Tame k y)
    (b : 0 ≤ B) (core : ∀ t, W t ≤ 0 → |y t| ≤ B) (x : ℝ)
    (e : 1 ≤ k := by decide) : |y x| ≤ B :=
  _root_.abs_le.mpr
    ⟨h.ge_of_core a (neg_nonpos.mpr b) (fun t ht => (_root_.abs_le.mp (core t ht)).1) x e,
      h.le_of_core a b (fun t ht => (_root_.abs_le.mp (core t ht)).2) x e⟩

theorem positive_unique {z : Line} (w : ∀ x, 0 < W x)
    (h : Sol W y F) (p : Sol W z F) (a : Tame 1 y) (b : Tame 1 z) :
    y = z := by
  funext x
  have v := (h.diff_hom p).abs_of_core (a.sub b) (le_refl 0)
    (fun t ht => ((w t).not_ge ht).elim) x
  simpa [sub_eq_zero] using v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell
