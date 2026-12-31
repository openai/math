module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus.Model
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Coordinates at the final focus

`Zoom` is data of a single tuned long passage in its station coordinates
(called **raw** here; they will already include a small parameter-dependent
translation and rotation). This file:

* sets up and constructs the sequences of scales (weights);
* records the tuning identities and asymptotic hypotheses in `ZoomLimit`;
* defines the chart K from model-style coordinates to raw coordinates;
* describes the link in relative coordinates;
* propagates access when these relative links pass certain tests.

We distinguish three levels of coordinates:

* raw (near contact)
* model-style (arrival, as in `Model`): K maps these to raw
* relative: divide model positions by `W,V`, momenta by `W²,V`.
  Growth rectangles use these coordinates with position centered
  (and one extra factor of √2, see `rect`).

The same coordinates serve both compacta in the model (unit scale) and
the growth steps (admissible scales).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
open scoped FastNormed FastBox
open Symp Filter Set
open scoped ContDiff Topology

/-!
## Weights in the final growth segment

One step takes model position widths `(W,V)` to `(V,W²)`.
We use variables `s,t` with `W=st, V=s²t`: then advancement is
just `(s,t) ↦ (t,s²)`, and the admissible range is

* `s,t` large
* `rs, rt` small

(in the paper `r` is the scale of the mixed block of the tuned link).
This file also constructs the sequence of weights hitting a prescribed
final position scale pair **exactly**, using exponential asymptotics
to match initial model widths.

`Tiny` describes limits used for the blow-up; `Admiss` the intermediate
inequalities. The fixed weight `s=t=1` is also treated with `Tiny`:
this gives the model without having to redo the estimates.
-/

structure Scale where
  s : ℝ
  t : ℝ
  s_pos : 0 < s
  t_pos : 0 < t

namespace Scale
variable (X : Scale)

def next : Scale :=
  ⟨X.t, X.s ^ 2, X.t_pos, pow_pos X.s_pos _⟩

def prev : Scale :=
  ⟨√X.t, X.s, Real.sqrt_pos_of_pos X.t_pos, X.s_pos⟩

def unit : Scale := ⟨1, 1, one_pos, one_pos⟩

def W : ℝ := X.s * X.t

def V : ℝ := X.s ^ 2 * X.t

def κ : ℝ := X.W⁻¹

def a (r : ℝ) : ℝ := r * X.s
def b (r : ℝ) : ℝ := r * X.t

/-- Physical soft width. -/
def D (r : ℝ) : ℝ := r ^ 2 * X.W

/-- Physical stiff width. -/
def E (r : ℝ) : ℝ := r ^ 3 * X.V

/-! ### Algebra -/

private theorem ext {X Y : Scale} (hs : X.s = Y.s) (ht : X.t = Y.t) : X = Y := by
  cases X; cases Y; congr

theorem next_prev : X.prev.next = X :=
  ext rfl (Real.sq_sqrt X.t_pos.le)

theorem W_pos : 0 < X.W := mul_pos X.s_pos X.t_pos

theorem V_pos : 0 < X.V := mul_pos (pow_pos X.s_pos _) X.t_pos

theorem κ_mul : X.κ * X.W = 1 := inv_mul_cancel₀ X.W_pos.ne'

theorem W_next : X.next.W = X.V := mul_comm _ _

theorem V_next : X.next.V = X.W ^ 2 :=
  (mul_comm _ _).trans (mul_pow X.s X.t _).symm

variable {r : ℝ}

theorem D_pos (hr : 0 < r) : 0 < X.D r :=
  mul_pos (pow_pos hr _) X.W_pos

theorem E_pos (hr : 0 < r) : 0 < X.E r :=
  mul_pos (pow_pos hr _) X.V_pos

section
variable (r)

theorem ab : X.a r * X.b r = X.D r := by
  unfold a b D W
  est

theorem aD : X.a r * X.D r = X.E r := by
  unfold a D W E V
  est

theorem bE : X.b r * X.E r = X.D r ^ 2 := by
  rw [← X.aD, ← mul_assoc, mul_comm (X.b r), X.ab, pow_two]

theorem κD : X.κ * X.D r = r ^ 2 := by
  rw [D, mul_left_comm, X.κ_mul, mul_one]

theorem D_shrink : X.next.D r * X.s⁻¹ = X.D r := by
  rw [D, X.W_next, mul_assoc, V, mul_right_comm, sq X.s, mul_assoc X.s,
    mul_inv_cancel₀ X.s_pos.ne', mul_one]; rfl

theorem E_shrink : X.next.E r * X.t⁻¹ = X.E r := by
  rw [E, X.V_next, mul_assoc, W, mul_pow, mul_assoc, sq X.t, mul_assoc X.t,
    mul_inv_cancel₀ X.t_pos.ne', mul_one]; rfl

theorem rD_next : r * X.next.D r = X.E r := by
  rw [D, X.W_next, ← mul_assoc, ← pow_succ']
  rfl

theorem rE_next : r * X.next.E r = X.D r ^ 2 := by
  rw [E, X.V_next, ← mul_assoc, ← pow_succ', D, mul_pow, ← pow_mul]

end

@[simp] theorem next_unit : unit.next = unit := ext rfl (one_pow _)
@[simp] theorem unit_s : unit.s = 1 := rfl
@[simp] theorem unit_t : unit.t = 1 := rfl
@[simp] theorem unit_W : unit.W = 1 := one_mul _
@[simp] theorem unit_V : unit.V = 1 := by simp [V]
@[simp] theorem unit_κ : unit.κ = 1 := by simp [κ]
@[simp] theorem unit_D : unit.D r = r ^ 2 := by simp [D]
@[simp] theorem unit_E : unit.E r = r ^ 3 := by simp [E]

/-- Smallness conditions for the growth step, at threshold `η`. -/
structure Admiss (r η : ℝ) : Prop where
  inv_s : X.s⁻¹ < η
  inv_t : X.t⁻¹ < η
  small_a : X.a r < η
  small_b : X.b r < η

end Scale

namespace Scale

/-! ### Limits -/

section
variable {ι : Type*}

structure Tiny (l : Filter ι) (X : ι → Scale) (r : ι → ℝ) (σ : ℝ) : Prop where
  inv_s : Tendsto (fun i => (X i).s⁻¹) l (𝓝 σ)
  inv_t : Tendsto (fun i => (X i).t⁻¹) l (𝓝 σ)
  a : Tendsto (fun i => (X i).a (r i)) l (𝓝 0)
  b : Tendsto (fun i => (X i).b (r i)) l (𝓝 0)

variable {l : Filter ι} {X : ι → Scale} {r : ι → ℝ} {σ : ℝ}

theorem Tiny.D (h : Tiny l X r σ) :
    Tendsto (fun i => (X i).D (r i)) l (𝓝 0) := by
  simpa only [ab, mul_zero] using h.a.mul h.b

theorem Tiny.E (h : Tiny l X r σ) :
    Tendsto (fun i => (X i).E (r i)) l (𝓝 0) := by
  simpa only [aD, mul_zero] using h.a.mul h.D

protected theorem Tiny.κ (h : Tiny l X r σ) :
    Tendsto (fun i => (X i).κ) l (𝓝 (σ ^ 2)) := by
  simp only [κ, W, mul_inv, pow_two]
  exact h.inv_s.mul h.inv_t

theorem tiny_unit (hr : Tendsto r l (𝓝 0)) :
    Tiny l (fun _ => unit) r 1 := by
  constructor
  · simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := l))
  · simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := l))
  · simpa [a] using hr
  · simpa [b] using hr

theorem tiny_admiss {η : ι → ℝ} (hr : ∀ i, 0 < r i) (hη : Tendsto η l (𝓝 0))
    (h : ∀ᶠ i in l, (X i).Admiss (r i) (η i)) :
    Tiny l X r 0 := by
  constructor
  · exact squeeze_zero'
      (.of_forall fun i => (inv_pos.mpr (X i).s_pos).le) (h.mono fun _ hi => hi.inv_s.le) hη
  · exact squeeze_zero'
      (.of_forall fun i => (inv_pos.mpr (X i).t_pos).le) (h.mono fun _ hi => hi.inv_t.le) hη
  · exact squeeze_zero'
      (.of_forall fun i => (mul_pos (hr i) (X i).s_pos).le) (h.mono fun _ hi => hi.small_a.le) hη
  · exact squeeze_zero'
      (.of_forall fun i => (mul_pos (hr i) (X i).t_pos).le) (h.mono fun _ hi => hi.small_b.le) hη

end

/-! ### Backward construction -/

private theorem intermediate_admiss {X : ℕ → Scale} {N : ℕ} {r η : ℝ}
    (hη : η ≤ 1) (hx : ∀ j, (X (j + 1)).next = X j)
    (ha : (X 0).a r < η) (hb : (X 0).b r < η)
    (hs : (X N).s⁻¹ < η) (ht : (X N).t⁻¹ < η) :
    ∀ j ≤ N, (X j).Admiss r η := by
  have hlow : ∀ j ≤ N, (X j).s⁻¹ < η ∧ (X j).t⁻¹ < η := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨hs, ht⟩
    | of_succ j _ ih =>
      rw [← hx]
      refine ⟨ih.2, ?_⟩
      change ((X (j + 1)).s ^ 2)⁻¹ < η
      rw [← inv_pow]
      est [inv_pos.mpr (X (j + 1)).s_pos, ih.1, hη]
  intro j hj
  induction j with
  | zero => exact ⟨(hlow _ hj).1, (hlow _ hj).2, ha, hb⟩
  | succ j ih =>
    obtain ⟨hs', ht'⟩ := hlow _ hj
    have hj' := ih (Nat.le_of_succ_le hj)
    rw [← hx] at hj'
    refine ⟨hs', ht', ?_, hj'.small_a⟩
    have H := hj'.small_b
    change r * (X (j + 1)).s ^ 2 < η at H
    change r * (X (j + 1)).s < η
    est [H, hs', hη, (X (j + 1)).s_pos]

private theorem log_steps {X : ℕ → Scale} (hx : ∀ j, (X (j + 1)).next = X j) (p : ℕ) :
    Real.log (X (2 * p)).s = Real.log (X 0).s / 2 ^ p ∧
    Real.log (X (2 * p)).t = Real.log (X 0).t / 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← hx (2 * p), ← hx (2 * p + 1)] at ih
    change Real.log ((X (2 * p + 2)).s ^ 2) = _ ∧ Real.log ((X (2 * p + 2)).t ^ 2) = _ at ih
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at ih
    rw [Nat.mul_succ, pow_succ, ← div_div, ← div_div (Real.log (X 0).t), ← ih.1, ← ih.2]
    simp

private theorem two_pow_top : Tendsto (fun p : ℕ => (2 : ℝ) ^ p) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private theorem tendsto_width {r s : ℕ → ℝ} {c u : ℝ}
    (hr : ∀ p, 0 < r p)
    (hr' : Tendsto (fun p => Real.log (r p) / 2 ^ p) atTop (𝓝 (-Real.log u)))
    (hu : 0 < u) (hc : 0 < c) (hs : ∀ p, 0 < s p)
    (he : ∀ p, Real.log (s p) = Real.log (c / r p) / 2 ^ p) :
    Tendsto s atTop (𝓝 u) := by
  have h : Tendsto (fun p => Real.log (s p)) atTop (𝓝 (Real.log u)) := by
    have hz : Tendsto (fun p : ℕ => Real.log c / 2 ^ p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop two_pow_top
    simp only [he, Real.log_div hc.ne' (hr _).ne', sub_div]
    simpa using hz.sub hr'
  simpa only [Function.comp_def, Real.exp_log hu, Real.exp_log (hs _)] using
    Real.continuous_exp.continuousAt.tendsto.comp h

private theorem choose_rate {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun p => (n p : ℝ) / 2 ^ p) atTop (𝓝 c) := by
  let n (p : ℕ) := ⌈c * 2 ^ p⌉₊
  have hl (p) : c * 2 ^ p ≤ (n p : ℝ) := Nat.le_ceil _
  refine ⟨n, tendsto_natCast_atTop_iff.mp
    (tendsto_atTop_mono hl (two_pow_top.const_mul_atTop hc)), ?_⟩
  have huz : Tendsto (fun p : ℕ => c + 1 / 2 ^ p) atTop (𝓝 c) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.div_atTop two_pow_top (a := 1)).const_add c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds huz
    (fun p => (le_div_iff₀ (by positivity)).mpr (hl p)) fun p => ?_
  have hp : 0 < (2 : ℝ) ^ p := by positivity
  have hh : (n p : ℝ) < c * 2 ^ p + 1 := Nat.ceil_lt_add_one (by positivity)
  est [hh, hp]

private theorem choose_dwell {r : ℕ → ℝ} {θ u : ℝ}
    (hθ : θ < 0) (hu : 1 < u)
    (hr : Tendsto (fun n => Real.log (r n) / n) atTop (𝓝 θ)) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      Tendsto (fun p => Real.log (r (n p)) / 2 ^ p) atTop (𝓝 (-Real.log u)) := by
  obtain ⟨n, hn, h⟩ := choose_rate
    (div_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.log_pos hu)) hθ)
  refine ⟨n, hn, ?_⟩
  have h' := (hr.comp hn).mul h
  rw [mul_div_cancel₀ _ hθ.ne] at h'
  refine h'.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with p hp
  have hp' : (n p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  rw [Function.comp_apply, ← mul_div_assoc, div_mul_cancel₀ _ hp']

/-- Match initial to final scales with admissible intermediate steps.
`j` indices run **backwards** along each growth segment of length `2 * p`. -/
structure Growth (r : ℕ → ℝ) (u d e η : ℝ) (X : ℕ → ℕ → Scale) : Prop where
  next : ∀ p j, (X p (j + 1)).next = X p j
  admiss : ∀ᶠ p in atTop, ∀ j ≤ 2 * p, (X p j).Admiss (r p) η
  final_D : ∀ p, (X p 0).D (r p) = d
  final_E : ∀ p, (X p 0).E (r p) = e
  initial_W : Tendsto (fun p => (X p (2 * p)).W) atTop (𝓝 (u ^ 2))
  initial_V : Tendsto (fun p => (X p (2 * p)).V) atTop (𝓝 (u ^ 3))
  pen_D : Tendsto (fun p => (X p 1).D (r p)) atTop (𝓝 0)
  pen_E : Tendsto (fun p => (X p 1).E (r p)) atTop (𝓝 0)

private theorem growth_aux {r : ℕ → ℝ} {u d e η : ℝ}
    (hr : ∀ p, 0 < r p) (hr0 : Tendsto r atTop (𝓝 0))
    (hr' : Tendsto (fun p => Real.log (r p) / 2 ^ p) atTop (𝓝 (-Real.log u)))
    (hη : η ≤ 1) (hu : 0 < u) (hu' : u⁻¹ < η)
    (hd : 0 < d) (he : 0 < e) (ha : e / d < η) (hb : d ^ 2 / e < η) :
    ∃ X, Growth r u d e η X := by
  let α := e / d
  let β := d ^ 2 / e
  have hα : 0 < α := div_pos he hd
  have hβ : 0 < β := div_pos (pow_pos hd _) he
  let X (p j : ℕ) := prev^[j] ⟨α / r p, β / r p, div_pos hα (hr p), div_pos hβ (hr p)⟩
  have hx (p j) : (X p (j + 1)).next = X p j := by
    dsimp only [X]
    rw [Function.iterate_succ_apply', next_prev]
  -- Exact endpoint
  have hxa (p) : (X p 0).a (r p) = α := mul_div_cancel₀ _ (hr p).ne'
  have hxb (p) : (X p 0).b (r p) = β := mul_div_cancel₀ _ (hr p).ne'
  have hd' (p) : (X p 0).D (r p) = d := by
    rw [← ab, hxa, hxb]
    est +zeta [hd, he]
  have he' (p) : (X p 0).E (r p) = e := by
    rw [← aD, hxa, hd']
    exact div_mul_cancel₀ _ hd.ne'
  -- Initial scale
  have hs : Tendsto (fun p => (X p (2 * p)).s) atTop (𝓝 u) :=
    tendsto_width hr hr' hu hα (fun _ => s_pos _) (fun p => (log_steps (hx p) p).1)
  have ht : Tendsto (fun p => (X p (2 * p)).t) atTop (𝓝 u) :=
    tendsto_width hr hr' hu hβ (fun _ => t_pos _) (fun p => (log_steps (hx p) p).2)
  refine ⟨X, hx, ?_, hd', he', ?_, ?_, ?_, ?_⟩
  · filter_upwards [(hs.inv₀ hu.ne').eventually (gt_mem_nhds hu'),
      (ht.inv₀ hu.ne').eventually (gt_mem_nhds hu')] with p hp hp'
    exact intermediate_admiss hη (hx p) (by rw [hxa]; exact ha) (by rw [hxb]; exact hb) hp hp'
  · rw [sq]
    exact hs.mul ht
  · rw [show u ^ 3 = u ^ 2 * u from pow_succ u 2]
    exact (hs.pow 2).mul ht
  · have h := (hr0.mul_const e).sqrt
    rw [zero_mul, Real.sqrt_zero] at h
    refine h.congr fun p => ?_
    rw [← he' p, ← hx p 0, rE_next, Real.sqrt_sq (D_pos _ (hr p)).le]
  · have h := hr0.mul_const d
    rw [zero_mul] at h
    refine h.congr fun p => ?_
    rw [← hd' p, ← hx p 0, rD_next]

/-- The radius decays exponentially in dwell time. We can choose dwell times
to match the initial model rectangle asymptotically and the final rectangle exactly. -/
theorem growth {r : ℕ → ℝ} {θ u d e η : ℝ}
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (hr' : Tendsto (fun n => Real.log (r n) / n) atTop (𝓝 θ))
    (hθ : θ < 0)
    (hη : η ≤ 1) (hu : 1 < u) (hu' : u⁻¹ < η)
    (hd : 0 < d) (he : 0 < e) (ha : e / d < η) (hb : d ^ 2 / e < η) :
    ∃ (n : ℕ → ℕ) (X : ℕ → ℕ → Scale),
      Tendsto n atTop atTop ∧ Growth (fun p => r (n p)) u d e η X := by
  obtain ⟨n, hn, h⟩ := choose_dwell hθ hu hr'
  obtain ⟨X, hX⟩ := growth_aux (fun p => hr (n p)) (hr0.comp hn) h hη (one_pos.trans hu)
    hu' hd he ha hb
  exact ⟨n, X, hn, hX⟩

end Scale

/-! ## Plane notation -/

def e₀ := pair 1 0
def e₁ := pair 0 1

theorem pair_eq (a b : ℝ) : pair a b = a • e₀ + b • e₁ := by
  apply Stage.ext₂ <;>
    simp only [add_apply, smul_apply, e₀, e₁, pair₀, pair₁, mul_zero, mul_one, add_zero, zero_add]

def diag (a b : ℝ) (x : Q) := pair (a * x 0) (b * x 1)

section

variable (a b c d : ℝ) (x y : Q)

open Stage (ext₂)

theorem diag₀ : diag a b x 0 = a * x 0 := rfl
theorem diag₁ : diag a b x 1 = b * x 1 := rfl

theorem diag_diag : diag a b (diag c d x) = diag (a * c) (b * d) x :=
  ext₂ (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm

theorem diag_add : diag a b (x + y) = diag a b x + diag a b y :=
  ext₂ (mul_add _ _ _) (mul_add _ _ _)

theorem diag_sub : diag a b (x - y) = diag a b x - diag a b y :=
  ext₂ (mul_sub _ _ _) (mul_sub _ _ _)

theorem diag_smul : diag a b (c • x) = c • diag a b x :=
  ext₂ (mul_left_comm _ _ _) (mul_left_comm _ _ _)

theorem smul_diag : c • diag a b x = diag (c * a) (c * b) x :=
  ext₂ (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm

theorem diag_neg : diag a b (-x) = -diag a b x :=
  ext₂ (mul_neg _ _) (mul_neg _ _)

@[simp] theorem diag_one : diag 1 1 x = x := ext₂ (one_mul _) (one_mul _)

@[simp] theorem diag_null : diag 0 0 x = 0 := ext₂ (zero_mul _) (zero_mul _)

@[simp] theorem diag_zero : diag a b 0 = 0 := ext₂ (mul_zero _) (mul_zero _)

variable {a b}

def diagEquiv (ha : a ≠ 0) (hb : b ≠ 0) : Q ≃ Q where
  toFun := diag a b
  invFun := diag a⁻¹ b⁻¹
  left_inv _ := by rw [diag_diag, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, diag_one]
  right_inv _ := by rw [diag_diag, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, diag_one]

end

theorem cv_diag {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ∞ω} {l : Filter ι} {x : E} {f : ι → E → Q} {p : E → Q} {a b : ι → ℝ} {c d : ℝ}
    (ha : Tendsto a l (𝓝 c)) (hb : Tendsto b l (𝓝 d)) (hf : CConv k l x f p) :
    CConv k l x (fun i y => diag (a i) (b i) (f i y)) (fun y => diag c d (p y)) :=
  cv_pair ((cConv_const ha).mul (cv_proj hf 0)) ((cConv_const hb).mul (cv_proj hf 1))

/-! ## One link and tuning hypothesis -/

structure Zoom where
  A : ℝ
  B : ℝ
  r : ℝ
  pos : 0 < r
  /-- Raw return. -/
  T : P4 → P4
  /-- Initial momentum as function of initial and final position. -/
  L : P4 → Q

namespace Zoom
variable (Z : Zoom)

/-- Twice link momentum with the far position frozen at zero. -/
def G (x : Q) : Q := (2 : ℝ) • Z.L (x, 0)

/-- Interaction (link momentum with the frozen term subtracted; normalized). -/
def I (z : P4) : Q := Z.r⁻¹ • (Z.L z - Z.L (z.1, 0))

theorem I_zero (x : Q) : Z.I (x, 0) = 0 := by rw [I, sub_self, smul_zero]

theorem L_eq (x y : Q) :
    Z.L (x, y) = (1 / 2 : ℝ) • Z.G x + Z.r • Z.I (x, y) := by
  rw [G, smul_smul, one_div_mul_cancel (by norm_num), one_smul,
    I, smul_inv_smul₀ Z.pos.ne', add_sub_cancel]

structure Tuned : Prop where
  gap : Z.G 0 = pair (-Z.A * Z.r ^ 4) 0
  soft : fderiv ℝ Z.G 0 e₀ = pair (-2 * Z.r ^ 2) 0
  stiff : fderiv ℝ Z.G 0 e₁ 0 = 0
  mix : fderiv ℝ Z.I 0 (0, e₀) 0 = Z.B * Z.r

def Link (x y : Q) : Prop :=
  Z.T (x, Z.L (x, y)) = (y, -Z.L (y, x))

end Zoom

/-- Hypotheses to see `H A B` as the step in the limit, and take
admissible growth steps from there. -/
structure ZoomLimit {ι : Type*} (l : Filter ι) (Z : ι → Zoom) (A B : ℝ) : Prop where
  a : Tendsto (fun i => (Z i).A) l (𝓝 A)
  b : Tendsto (fun i => (Z i).B) l (𝓝 B)
  r : Tendsto (fun i => (Z i).r) l (𝓝 0)
  tuned : ∀ᶠ i in l, (Z i).Tuned
  links : ∀ᶠ z in l ×ˢ 𝓝 (0 : P4), (Z z.1).Link z.2.1 z.2.2
  gap : ∃ g, CConv ω l 0 (fun i => (Z i).G) g ∧
    fderiv ℝ g 0 e₁ 1 = -1 ∧ (fderiv ℝ (fderiv ℝ g) 0 e₀ e₀) 0 = 2
  interaction : ∃ j, CConv ω l 0 (fun i => (Z i).I) j ∧
    fderiv ℝ j 0 (0, e₀) 1 = 1 ∧ fderiv ℝ j 0 (0, e₁) 0 = 1

/-! ## Chart -/

namespace Zoom
variable (Z : Zoom)

def dil : P4 ≃ P4 :=
  Equiv.prodCongr
    (diagEquiv (pow_ne_zero 2 Z.pos.ne') (pow_ne_zero 3 Z.pos.ne'))
    (diagEquiv (pow_ne_zero 4 Z.pos.ne') (pow_ne_zero 3 Z.pos.ne'))

theorem dil_apply (z : P4) :
    Z.dil z = (diag (Z.r ^ 2) (Z.r ^ 3) z.1, diag (Z.r ^ 4) (Z.r ^ 3) z.2) := rfl

def K : P4 ≃ P4 := (gauge Z.A).symm.trans Z.dil

theorem K_apply (z : P4) :
    Z.K z = (diag (Z.r ^ 2) (Z.r ^ 3) z.1,
      diag (Z.r ^ 4) (Z.r ^ 3) (z.2 - (1 / 2 : ℝ) • site Z.A z.1)) := rfl

private theorem flip_half (x p : Q) :
    x - p - (1 / 2 : ℝ) • x = -(p - (1 / 2 : ℝ) • x) := by
  rw [sub_right_comm, neg_sub]
  congr 1
  rw [sub_eq_iff_eq_add, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

theorem K_rev (z : P4) :
    Z.K (rev Z.A z) = ((Z.K z).1, -(Z.K z).2) := by
  simp only [K_apply, rev, flip_half, diag_neg]

theorem K_chart : IsChart (canon Q) (canon Q) Z.K (Z.r ^ 6) := by
  have hd : IsChart (canon Q) (canon Q) Z.dil (Z.r ^ 6) := by
    refine Stage.isChart_of_pairs (isSymp_canon Q) (pow_ne_zero _ Z.pos.ne') fun z w => ?_
    simp only [canon_apply, Stage.innerQ, dil_apply, diag₀, diag₁]
    est
  simpa only [K, inv_one, one_mul] using ((gauge_chart Z.A).symm (isSymp_canon Q)).trans hd

/-- Return in model-style coordinates. -/
irreducible_def M : P4 → P4 := Z.K.symm ∘ Z.T ∘ Z.K

theorem K_M (z : P4) : Z.K (Z.M z) = Z.T (Z.K z) := by
  rw [M_def, Function.comp_apply, Equiv.apply_symm_apply, Function.comp_apply]

end Zoom

/-! ## Relative coordinates -/

def grad (A k : ℝ) (x : Q) :=
  pair (x 0 ^ 2 - A * k ^ 2 - 2 * k * x 0) (-x 1)

theorem grad_one (A : ℝ) : grad A 1 = site A := by
  ext x; simp only [grad, site, one_pow, mul_one]

namespace Scale
variable (X : Scale)

/-- Relative to model-style. -/
def put (x p : Q) : P4 := (diag X.W X.V x, diag (X.W ^ 2) X.V p)

theorem put_unit (x p : Q) : unit.put x p = (x, p) := by simp [put]

theorem site_diag (A : ℝ) (x : Q) :
    site A (diag X.W X.V x) = diag (X.W ^ 2) X.V (grad A X.κ x) := by
  refine Stage.ext₂ ?_ ?_
  · simp only [site, grad, diag₀, pair₀]
    est [X.κ_mul]
  · exact (mul_neg _ _).symm

def shrink := diag X.s⁻¹ X.t⁻¹

def shrinkP := diag (X.s⁻¹ ^ 2) X.t⁻¹

end Scale

namespace Zoom
variable (Z : Zoom) (X : Scale)

/-- Relative to raw position. -/
def position := diag (X.D Z.r) (X.E Z.r)

def scaleP := diag (X.D Z.r ^ 2) (X.E Z.r)

def unscaleP := diag (X.D Z.r ^ 2)⁻¹ (X.E Z.r)⁻¹

@[simp] theorem scale_unscale (p : Q) : Z.scaleP X (Z.unscaleP X p) = p :=
  (diagEquiv (pow_ne_zero 2 (X.D_pos Z.pos).ne') (X.E_pos Z.pos).ne').right_inv p

@[simp] theorem unscale_scale (p : Q) : Z.unscaleP X (Z.scaleP X p) = p :=
  (diagEquiv (pow_ne_zero 2 (X.D_pos Z.pos).ne') (X.E_pos Z.pos).ne').left_inv p

theorem K_put (x p : Q) :
    Z.K (X.put x p) =
    (Z.position X x, Z.scaleP X (p - (1 / 2 : ℝ) • grad Z.A X.κ x)) := by
  simp only [K_apply, Scale.put, X.site_diag, ← diag_smul, ← diag_sub, diag_diag]
  rw [scaleP, Scale.D, mul_pow, ← pow_mul]
  rfl

theorem position_shrink (x : Q) : Z.position X.next (X.shrink x) = Z.position X x := by
  rw [position, Scale.shrink, diag_diag, X.D_shrink, X.E_shrink]
  rfl

theorem scaleP_shrink (p : Q) : Z.scaleP X.next (X.shrinkP p) = Z.scaleP X p := by
  rw [scaleP, Scale.shrinkP, diag_diag, ← mul_pow, X.D_shrink, X.E_shrink]
  rfl

/-- Incoming momentum of the link, in relative coordinates. -/
def incoming (x y : Q) :=
  (1 / 2 : ℝ) • grad Z.A X.κ x +
    Z.unscaleP X (Z.L (Z.position X x, Z.position X.next y))

/-- Outgoing momentum of the link, in relative coordinates. -/
def outgoing (x y : Q) :=
  (1 / 2 : ℝ) • grad Z.A X.next.κ y -
    Z.unscaleP X.next (Z.L (Z.position X.next y, Z.position X x))

def Spans (x y : Q) : Prop :=
  Z.Link (Z.position X x) (Z.position X.next y)

variable {Z X} {x y : Q}

theorem Spans.raw (h : Z.Spans X x y) :
    Z.K (Z.M (X.put x (Z.incoming X x y))) =
    (Z.position X.next y, -Z.L (Z.position X.next y, Z.position X x)) := by
  rw [Z.K_M, Z.K_put, incoming, add_sub_cancel_left, scale_unscale]
  exact h

theorem Spans.rule (h : Z.Spans X x y) :
    Z.M (X.put x (Z.incoming X x y)) = X.next.put y (Z.outgoing X x y) := by
  apply Z.K.injective
  rw [h.raw, Z.K_put, outgoing, sub_right_comm, sub_self, zero_sub]
  rw [scaleP, diag_neg, ← scaleP, scale_unscale]

theorem Spans.unit_rule (h : Z.Spans Scale.unit x y) :
    Z.M (x, Z.incoming Scale.unit x y) = (y, Z.outgoing Scale.unit x y) := by
  simpa only [Scale.next_unit, Scale.put_unit] using h.rule

/-! ### Splitting the momentum calculation -/

variable (Z X)

/-- `G` scaled to X. -/
def F (x : Q) := Z.unscaleP X (Z.G (Z.position X x))

/-- Remainder, *both* positions at the next scale,
but using the X momentum normalization. -/
def J (x y : Q) :=
  Z.unscaleP X (Z.r • Z.I (Z.position X.next x, Z.position X.next y))

theorem unscaleP_add (p q : Q) :
    Z.unscaleP X (p + q) = Z.unscaleP X p + Z.unscaleP X q :=
  diag_add ..

theorem unscaleP_smul (c : ℝ) (p : Q) :
    Z.unscaleP X (c • p) = c • Z.unscaleP X p :=
  diag_smul ..

theorem unscaleP_next (p : Q) :
    Z.unscaleP X.next p = X.shrinkP (Z.unscaleP X p) := by
  rw [← Z.unscale_scale X.next (X.shrinkP _), Z.scaleP_shrink, scale_unscale]

theorem incoming_eq (x y : Q) :
    Z.incoming X x y = (1 / 2 : ℝ) • grad Z.A X.κ x +
      ((1 / 2 : ℝ) • Z.F X x + Z.J X (X.shrink x) y) := by
  rw [incoming, Z.L_eq, unscaleP_add, unscaleP_smul, J, Z.position_shrink]
  rfl

theorem outgoing_eq (x y : Q) :
    Z.outgoing X x y = (1 / 2 : ℝ) • grad Z.A X.next.κ y -
      ((1 / 2 : ℝ) • Z.F X.next y + X.shrinkP (Z.J X y (X.shrink x))) := by
  rw [outgoing, Z.L_eq, unscaleP_add, unscaleP_smul,
    J, Z.position_shrink, ← unscaleP_next]
  rfl

end Zoom

/-! ## Growth rectangles -/

/-- From centered position coordinates to relative positions. -/
def center (x : Q) := pair (x 0 - 1) (√2 * x 1 - 1)

theorem cd_center {k : ℕ∞ω} : ContDiff ℝ k center :=
  cd_pair ((cd_proj contDiff_id 0).sub contDiff_const)
    ((contDiff_const.mul (cd_proj contDiff_id 1)).sub contDiff_const)

namespace Scale
variable (X : Scale)

def unrect (z : P4) : P4 := X.put (center z.1) z.2

private theorem root_ne : √2 ≠ 0 := by positivity

theorem unrect_rect (z : P4) :
    X.unrect (rect X.W X.V z) = z := by
  simp only [unrect, put, center, rect, diag, pair₀, pair₁, mul_div_cancel₀ _ root_ne,
    add_sub_cancel_right, mul_div_cancel₀ _ X.W_pos.ne', mul_div_cancel₀ _ X.V_pos.ne',
    mul_div_cancel₀ _ (pow_ne_zero _ X.W_pos.ne'), pair_eta]

theorem rect_unrect (z : P4) :
    rect X.W X.V (X.unrect z) = z := by
  simp only [unrect, put, center, rect, diag, pair₀, pair₁,
    mul_div_cancel_left₀ _ X.W_pos.ne', mul_div_cancel_left₀ _ X.V_pos.ne',
    mul_div_cancel_left₀ _ (pow_ne_zero _ X.W_pos.ne'), sub_add_cancel,
    mul_div_cancel_left₀ _ root_ne, pair_eta]

end Scale

namespace Zoom
variable (Z : Zoom) (X : Scale)

def pa (z : P4) := Z.incoming X (center z.1) (center z.2)
def pb (z : P4) := Z.outgoing X (center z.1) (center z.2)

def rectStep := rect X.next.W X.next.V ∘ Z.M ∘ X.unrect

structure StrongStep : Prop where
  spans : ∀ᶠ z in 𝓝ˢ window, Z.Spans X (center z.1) (center z.2)
  incoming : Incoming (Z.pa X)
  outgoing : Small 1 window (hitTol / 2) (Z.pb X)

variable {Z X}

theorem StrongStep.step (h : Z.StrongStep X) : Step hitTol (Z.rectStep X) := by
  refine ⟨_, _, h.incoming, h.outgoing, h.spans.mono fun z hz => ?_⟩
  simp only [rectStep, Scale.unrect, pa, Function.comp_apply, hz.rule]
  exact X.next.rect_unrect (z.2, Z.pb X z)

variable {gate : GateTest 2} {ε : ℝ} {C : PC 2 ≃ P4}

theorem StrongStep.access (h : Z.StrongStep X)
    (ha : Access gate ε Z.A C Z.M X.W X.V) :
    Access gate ε Z.A C Z.M X.next.W X.next.V := by
  intro b
  obtain ⟨n, hn⟩ := ha b
  refine ⟨n + 1, ?_⟩
  have h' := hn.step h.step
  simpa only [Function.iterate_succ', rectStep, Function.comp_def, X.unrect_rect] using h'

variable (Z X)

/-- Physical target in the final (`X.next`) rectangle, still raw coordinates. -/
def targetQ (z : Q) := Z.position X.next (center z)

/-- Terminal raw momentum with sign reversed. Arguments are positions in
the last two rectangles (centered coordinates). -/
def targetP (y z : Q) := Z.L (Z.targetQ X z, Z.position X (center y))

/-- Access ending precisely with specified position and momentum from the
final link. The penultimate position can depend on the entrance position `d`
as well, but with controlled derivative. -/
def Launch (gate : GateTest 2) (ε : ℝ) (C : PC 2 ≃ P4) : Prop :=
  ∀ b : Bool, ∃ (n : ℕ) (a : Rn 2 × Q → Rn 2) (x : Rn 2 × Q → Q),
    Small 1 (gate.D ×ˢ target) ε a ∧
    ∀ y ∈ gate.D ×ˢ target, (x y, y.2) ∈ window ∧ DOne x y 1 ∧
      ∀ᶠ z in 𝓝 y,
        Z.K (Z.M^[n] (prepare Z.A b (C (gate.box b (z.1, a z))))) =
        (Z.targetQ X z.2, -Z.targetP X (x z) z.2)

variable {Z X}

theorem StrongStep.launch (h : Z.StrongStep X)
    (ha : Access gate ε Z.A C Z.M X.W X.V) :
    Z.Launch X gate ε C := by
  intro b
  obtain ⟨n, hn⟩ := ha b
  obtain ⟨a, x, hm, hx⟩ := hn.solve h.incoming
  refine ⟨n + 1, a, x, hm, fun y hy => ?_⟩
  obtain ⟨hxw, hd, he⟩ := hx y hy
  refine ⟨hxw, hd, ?_⟩
  filter_upwards [he, (hd.cd.continuousAt.prodMk continuousAt_snd).eventually
    (h.spans.filter_mono (nhds_le_nhdsSet hxw))] with z hz hs
  have hh := congrArg X.unrect hz
  simp only [Function.comp_apply, X.unrect_rect] at hh
  rw [Function.iterate_succ_apply', hh]
  exact hs.raw

/-- Propagate through a whole chain. -/
theorem launch_chain {Y : ℕ → Scale} {N : ℕ} (hN : 1 ≤ N)
    (hy : ∀ j, (Y (j + 1)).next = Y j)
    (ha : Access gate ε Z.A C Z.M (Y N).W (Y N).V)
    (hs : ∀ j < N, Z.StrongStep (Y (j + 1))) :
    Z.Launch (Y 1) gate ε C := by
  have h (j) (hj : j ≤ N) : Access gate ε Z.A C Z.M (Y j).W (Y j).V := by
    induction hj using Nat.decreasingInduction with
    | self => exact ha
    | of_succ j hj ih => rw [← hy]; exact (hs j hj).access ih
  exact (hs 0 hN).launch (h 1 hN)

end Zoom

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
