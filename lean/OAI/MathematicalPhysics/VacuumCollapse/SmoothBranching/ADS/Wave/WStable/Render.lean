module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Roll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI

/-!
# Rendering a secular stability certificate

Pass from the oscillator energy inequalities at zoom (Score) to
the real Hamiltonian splice for medium frequencies (Spool). This
is where we arrange for the exact statements (e.g. frequency support,
right inverse, positivity) to coexist with error tolerances for the
growth inequalities and with the ultra coordinates needed later in
the optical readout. The interface works with a given rendered
Hamiltonian, which will also be used in constructing Jacobi fields.

Compare ADS, conclusion, use of the moving coordinates. Endpoint: `Score.render`
and `Score.Rendered.fits`. We only need a certain set of consequences
of the spectral analysis (not the full statement about coordinate
changes). We transfer just the energy and the expanding coordinates.

Steps:

* Real amplitude algebra. Reduction of the inequalities to real
  inputs (though in the secular equation we allow complexification).
* Rendering lemmas. Regularize the time-dependent objects using
  `ZoomCalc` filtering, so pairings which symbolically are analytic
  survive and have reliable derivatives (`Stroke`).
* Energy (`Cushion`): smooth the rough metric correction constructed
  in `Roll`, preserving its readings and tilting back toward the identity
  if needed for positivity.
* Hamiltonian (`Turbine`): assume given a weak representative with
  symmetries (`Rotor`); we can regularize it with flat error in norm.
  We use only weak readings in proving the energy inequalities: since
  we test against the *strongly* represented metric or ultra output,
  there is no leakage term, even at the cutoff edge.
* Expanding coordinates (`Voice`) and their matrix (`Pinion`);
  an exact seed.
* Finally, transferring inequalities against arbitrary varying inputs,
  giving uniform estimates (`Rendered`).

All before passage along the diagonal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

/-!
## Spool algebra

For rendering the low splice. Reduction to real inputs for estimates. Also
some operations on the amplitude space, including the reading of rows.
-/

section

open Ultra ZoomCalc Pack Tune Years

variable [Request] [Design]

namespace Tune

variable [Moment]

variable {x y : Tune} {A : Op}

theorem half_add (x y z : Tune) : half x (y + z) = half x y + half x z := by
  unfold half
  rw [inner_add_right, Complex.add_re, mul_add]

theorem half_mul (x y : Tune) (r : ℝ) : half x (r • y) = r * half x y := by
  unfold half
  rw [inn_mul_right, Complex.smul_re, smul_eq_mul, mul_left_comm]

def beltPair (x : Tune) : Tune →ₗ[ℝ] ℝ where
  toFun := half x
  map_add' := half_add x
  map_smul' _ _ := half_mul ..

theorem half_re (hx : real x) (y : Tune) : half x (re y) = half x y := by
  have h : half x (rev y) = half y x := by
    have e := inner_rev_rev x y
    rw [hx] at e
    unfold half
    rw [e]
  rw [re_eq, half_mul, half_add, h, half_comm y, ← two_mul,
    inv_mul_cancel_left₀ two_ne_zero]

theorem raw_half (x y : Tune) : (⟪x, y⟫_ℂ).re = 2 * half x y :=
  (mul_inv_cancel_left₀ two_ne_zero _).symm

theorem Reality.re (h : Reality A) (x : Tune) : A (re x) = re (A x) := by
  rw [re_eq, A.map_smul_of_tower, map_add, re_eq, h]

def im (x : Tune) : Tune := re (-Complex.I • x)

theorem norm_im_le (x : Tune) : ‖im x‖ ≤ ‖x‖ :=
  (norm_re_le _).trans (by rw [norm_smul, norm_neg, Complex.norm_I, one_mul])

theorem Reality.im (h : Reality A) (x : Tune) : A (im x) = im (A x) := by
  rw [Tune.im, h.re, map_smul]; rfl

theorem re_im (x : Tune) : re x + Complex.I • im x = x := by
  rw [re_eq, im, re_eq, smul_comm Complex.I, smul_add Complex.I, rev_smul,
    smul_smul, smul_smul, mul_neg, map_neg, Complex.conj_I, neg_neg,
    Complex.I_mul_I, neg_neg, neg_one_smul, one_smul,
    ← smul_add, add_comm x (-_), ← add_assoc, add_neg_cancel_right,
    ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

theorem inner_re_im (x y : Tune) :
    (⟪re x, re y⟫_ℂ).re + (⟪im x, im y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  have r := half_re (real_re x) y
  have s := half_re (x := im x) (real_re _) (-Complex.I • y)
  change half (im x) (im y) = _ at s
  rw [raw_half, raw_half (im x), r, s, ← raw_half, ← raw_half,
    inner_smul_right, ← Complex.conj_I, ← inner_smul_left, ← Complex.add_re,
    ← inner_add_left, re_im]

theorem inn_sq (x : Tune) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem norm_re_im (x : Tune) : ‖re x‖ ^ 2 + ‖im x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [inn_sq] using inner_re_im x x

theorem Proper.reality (h : Proper A) : Reality A := h.rev

theorem proper_id : Proper (ContinuousLinearMap.id ℂ Tune) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

def properSub : Submodule ℝ Op where
  carrier := {A | Proper A}
  zero_mem' := ⟨fun _ _ => by simp, fun _ => map_zero rev, fun _ => map_zero inv⟩
  add_mem' {A B} (ha : Proper A) (hb : Proper B) := {
    symm x y := by
      rw [add_apply, add_apply, inner_add_left,
        inner_add_right, ha.symm, hb.symm]
    rev x := by rw [add_apply, map_add, ha.rev, hb.rev]; rfl
    inv x := by rw [add_apply, map_add, ha.inv, hb.inv]; rfl }
  smul_mem' r A (ha : Proper A) := {
    symm x y := by
      rw [smul_apply, smul_apply,
        inn_mul_left, inn_mul_right, ha.symm]
    rev x := by rw [smul_apply, map_smul, ha.rev]; rfl
    inv x := by rw [smul_apply, inv.map_smul_of_tower, ha.inv]; rfl }

def localSub : Submodule ℝ Op where
  carrier := {A | Local A}
  zero_mem' := fun _ => map_zero _
  add_mem' h k := fun x => by rw [add_apply, map_add, h x, k x]
  smul_mem' _ _ h := fun x => by
    rw [smul_apply, (cut low).map_smul_of_tower, h x]

def Narrow (A : Op) : Prop :=
  ∀ i j : Cal, low < |(i.freq : ℝ) - j.freq| → A (one j) i = 0

def narrowSub : Submodule ℝ Op where
  carrier := {A | Narrow A}
  zero_mem' := fun _ _ _ => rfl
  add_mem' h k := fun i j hx => (congrArg₂ (·+·) (h i j hx) (k i j hx)).trans (add_zero _)
  smul_mem' r _ h := fun i j hx => (congrArg (r • ·) (h i j hx)).trans (smul_zero _)

structure Pure (x : Tune) : Prop where
  real : Tune.real x
  odd : inv x = -x
  low : cut low x = x

def pureSub : Submodule ℝ Tune where
  carrier := {x | Pure x}
  zero_mem' := ⟨map_zero _, by rw [map_zero, neg_zero], map_zero _⟩
  add_mem' {x y} (h : Pure x) (k : Pure y) := {
    real := by rw [real, map_add, h.real, k.real]
    odd := by rw [map_add, h.odd, k.odd, neg_add]
    low := by rw [map_add, h.low, k.low] }
  smul_mem' _ x (h : Pure x) := {
    real := by rw [real, map_smul, h.real]
    odd := by rw [inv.map_smul_of_tower, h.odd, smul_neg]
    low := by rw [(cut low).map_smul_of_tower, h.low] }

theorem Pure.half_inv (h : Pure x) (y : Tune) : half x (inv y) = - half x y := by
  rw [half, ← inv_inner, h.odd, inner_neg_left, Complex.neg_re, mul_neg]; rfl

theorem Pure.half_cut (h : Pure x) (y : Tune) : half x (cut WStable.low y) = half x y := by
  rw [half, ← cut_inner, h.low]; rfl

def rid (x : Tune) := (2 : ℝ)⁻¹ • cut low (x - inv x)

theorem pure_rid (hx : real x) : Pure (rid x) where
  real := by rw [real, rid, map_smul, rev_cut, map_sub, rev_inv, hx]
  odd := by
    rw [rid, inv.map_smul_of_tower, inv_cut, map_sub, inv_inv, ← smul_neg, ← map_neg, neg_sub]
  low := by rw [rid, (cut low).map_smul_of_tower, cut_cut, min_self]

/-- Real duality test. -/
theorem real.probe (hx : real x) :
    ∃ y : Tune, real y ∧ ‖y‖ ≤ 1 ∧ 2 * half y x = ‖x‖ := by
  by_cases h : x = 0
  · subst x
    exact ⟨0,hx,by simp,by rw [← raw_half, inner_zero_left, Complex.zero_re, norm_zero]⟩
  have h := norm_pos_iff.mpr h
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [real, map_smul, hx]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  · rw [← raw_half, inn_mul_left, Complex.smul_re, smul_eq_mul, inn_sq, sq, inv_mul_cancel_left₀ h.ne']

end Tune

section Prices

variable [Block] {p : ℝ}

/-- An arbitrary family of real amplitudes at price zero. -/
structure Test (x : BTune) : Prop where
  real : Ev (Tune.real x)
  zero : RPrice 0 x

variable {x : BTune}

theorem Test.of_unit (hr : Ev (Tune.real x)) (hx : Ev (‖x‖ = 1)) : Test x :=
  ⟨hr, (RPrice.const (1 : ℝ)).of_le_real (hx.mono le_of_eq)⟩

theorem Test.re (hx : RPrice 0 x) : Test (re x) :=
  ⟨.of_forall (real_re _), hx.of_norm_le (.of_forall (norm_re_le _))⟩

theorem Test.J (hx : Test x) : Test (J x) :=
  ⟨hx.real.mono Tune.real.J, hx.zero.of_norm_le (.of_forall (norm_J _).le)⟩

theorem Test.sings [SchAPI] [OscAPI] [BridgeTheory]
    (hx : Test x) : ∃ y, Sings y x :=
  ⟨_, Sings.shadow hx.real hx.zero.moderate⟩

namespace RPrice

theorem via_test (hr : Ev (Tune.real x)) (h : ∀ y : BTune, Test y → RPrice p (half y x)) :
    RPrice p x := by
  obtain ⟨y,hy⟩ := ev_exists'.mp (hr.mono Tune.real.probe)
  have hz := (const (2 : ℝ)).mul (h y ⟨hy.mono (·.1),
    (const (1 : ℝ)).of_le_real (hy.mono (·.2.1))⟩)
  rw [zero_add] at hz
  exact hz.of_le_real (hy.mono (·.2.2.ge))

theorem via_image {A : Family Op}
    (h : ∀ x : BTune, Test x → RPrice p (A x)) : RPrice p A := by
  refine via_unit fun x hx => ?_
  have hx := (const (1 : ℝ)).of_le_real (hx.mono le_of_eq)
  have hy : Test (im x) := ⟨.of_forall (real_re _), hx.of_norm_le (.of_forall (norm_im_le _))⟩
  have hi := (const Complex.I).smul (h _ hy)
  rw [zero_add] at hi
  simpa only [← map_smul, ← map_add, re_im] using (h _ (.re hx)).add hi

theorem via_half {A : Family Op} (hr : Ev (Reality A))
    (h : ∀ x y : BTune, Test x → Test y → RPrice p (half x (A y))) : RPrice p A :=
  via_image fun _ hy => via_test ((hr.and hy.real).mono fun z => z.1.real z.2)
    (fun _ hx => h _ _ hx hy)

end RPrice
end Prices

/-! ### Reduction to real unit amplitudes -/

namespace Spool

variable [Moment] [Dial] (s : Spool) (t : ℝ)

def drift (x : Tune) :=
  (⟪x, (deriv s.G t) x⟫_ℂ).re + 2 * (⟪s.G t x, s.rhs t x⟫_ℂ).re

theorem rhs_mul (r : ℝ) (x : Tune) : s.rhs t (r • x) = r • s.rhs t x := by
  rw [rhs, (s.B t).map_smul_of_tower, J.map_smul_of_tower]; rfl

theorem energy_mul (r : ℝ) (x : Tune) : s.energy t (r • x) = r^2 * s.energy t x := by
  rw [energy, (s.G t).map_smul_of_tower, inn_mul_left, inn_mul_right, smul_smul, ← sq,
    Complex.smul_re]
  rfl

theorem energy_both (hg : Reality (s.G t)) (x : Tune) :
    s.energy t (re x) + s.energy t (im x) = s.energy t x := by
  rw [energy, energy, hg.re, hg.im, inner_re_im]
  rfl

theorem drift_mul (r : ℝ) (x : Tune) : s.drift t (r • x) = r^2 * s.drift t x := by
  rw [drift, drift, mul_add, (s.G t).map_smul_of_tower, (deriv s.G t).map_smul_of_tower, rhs_mul]
  simp only [inn_mul_left, inn_mul_right, smul_smul, ← sq, Complex.smul_re, smul_eq_mul]
  rw [mul_left_comm 2]

omit [Dial] in
theorem reality_J : Reality J := rev_J

theorem drift_both (hg : Reality (s.G t)) (hb : Reality (s.B t))
    (hd : Reality (deriv s.G t)) (x : Tune) :
    s.drift t (re x) + s.drift t (im x) = s.drift t x := by
  unfold drift rhs
  rw [hg.re, hg.im, hd.re, hd.im, hb.re, hb.im, reality_J.re, reality_J.im,
    add_add_add_comm, ← mul_add, inner_re_im, inner_re_im]

variable [Tempo]

def flaw (x : Tune) :=
  (deriv s.L t) x + s.L t (s.rhs t x) - sigma • s.A (s.L t x)

theorem flaw_mul (r : ℝ) (x : Tune) : s.flaw t (r • x) = r • s.flaw t x := by
  rw [flaw, rhs_mul, map_smul, map_smul, map_smul, map_smul, smul_comm sigma,
    ← smul_add, ← smul_sub]
  rfl

structure Bounds (s : Spool) (t : ℝ) (x : Tune) : Prop where
  psd : 0 ≤ s.energy t x
  lower : cost⁻¹ * ‖x‖ ^ 2 ≤ s.energy t x + ‖s.L t x‖ ^ 2
  growth_L : ‖s.flaw t x‖ ≤ sigma * leak * ‖x‖
  growth_G : s.drift t x ≤ 2 * g * sigma * s.energy t x + sigma * leak * ‖x‖ ^ 2

theorem bounds_zero : s.Bounds t 0 := by
  constructor <;> simp [energy, drift, flaw, rhs]

variable {s t}

theorem Bounds.smul {x : Tune} (h : s.Bounds t x) (r : ℝ) : s.Bounds t (r • x) where
  psd := by rw [energy_mul]; exact mul_nonneg (sq_nonneg _) h.psd
  lower := by
    rw [energy_mul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.lower (sq_nonneg _)
  growth_L := by
    rw [flaw_mul, norm_smul, norm_smul, mul_left_comm (sigma * leak)]
    exact mul_le_mul_of_nonneg_left h.growth_L (norm_nonneg _)
  growth_G := by
    rw [energy_mul, drift_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      mul_left_comm (2*g*sigma), mul_left_comm (sigma * leak), ← mul_add]
    exact mul_le_mul_of_nonneg_left h.growth_G (sq_nonneg _)

theorem via_unit (h : ∀ x, Tune.real x → ‖x‖ = 1 → s.Bounds t x)
    {x : Tune} (hx : Tune.real x) : s.Bounds t x := by
  by_cases e : x = 0
  · rw [e]; exact bounds_zero ..
  rw [← smul_inv_smul₀ (norm_ne_zero_iff.mpr e) x]
  exact (h _ (by rw [Tune.real, map_smul, hx]) (norm_smul_inv_norm e)).smul _

theorem both (h : ∀ x, Tune.real x → s.Bounds t x) (hσ : 0 ≤ sigma)
    (hg : Reality (s.G t)) (hb : Reality (s.B t)) (hd : Reality (deriv s.G t))
    (hl : ∀ x, s.L t (re x) = s.L t x)
    (hl' : ∀ x, (deriv s.L t) (re x) = (deriv s.L t) x)
    (x : Tune) :
    0 ≤ s.energy t x ∧
    ‖s.flaw t x‖ ≤ sigma * leak * ‖x‖ ∧
    s.drift t x ≤ 2 * g * sigma * s.energy t x + sigma * leak * ‖x‖ ^ 2 := by
  have a := h _ (real_re x)
  have b := h (im x) (real_re _)
  rw [← s.energy_both _ hg, ← s.drift_both _ hg hb hd, ← norm_re_im]
  refine ⟨add_nonneg a.psd b.psd, ?_, ?_⟩
  · have e : s.flaw t (re x) = s.flaw t x := by
      rw [flaw, rhs, hl, hl', hb.re, reality_J.re, hl]
      rfl
    have hn : 0 ≤ leak := inv_nonneg.mpr (pow_nonneg cost_pos.le _)
    rw [← e]
    exact a.growth_L.trans (mul_le_mul_of_nonneg_left (norm_re_le _) (mul_nonneg hσ hn))
  · rw [mul_add, mul_add, add_add_add_comm]
    exact add_le_add a.growth_G b.growth_G

end Spool
end

/-!
## Smooth rendering of coefficients

Filtered realization in varying spaces. We need exact linear constraints
preserved, and faithful value and derivative readings against arbitrary
tests. Together these guarantee we can use the energy growth inequalities
in the time-smooth real splice.
-/

section

open Ultra ZoomCalc Pack Tune Years

variable [Request] [Design]

omit [Request] [Design] in
theorem deriv_lm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (fun t => L (f t)) r = L (deriv f r) :=
  (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
    (hf.differentiable (by simp) r).hasDerivAt).deriv

variable [Block]

section

variable [UIdx]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def glaze (f : ℝ → E) := realizeRaw (stepR 1) f

variable [FiniteDimensional ℝ E] [FilterTheory]

theorem smooth_glaze (f : ℝ → E) : ContDiff ℝ ∞ (glaze f) :=
  (realizeRaw_spec _ _).1

theorem glaze_sub (S : Submodule ℝ E) {f : ℝ → E} (h : ∀ x, f x ∈ S) (r : ℝ) :
    glaze f r ∈ S ∧ deriv (glaze f) r ∈ S := by
  let g := fun x => (⟨f x,h x⟩ : S)
  have e : glaze f = fun x => S.subtype (glaze g x) :=
    realizeRaw_map _ g S.subtype
  rw [e, deriv_lm _ (smooth_glaze g)]
  exact ⟨(glaze g _).property,(deriv (glaze g) _).property⟩

end

/-- Faithful rendering at a point, tested against one scalar
observable. -/
structure Stroke (f : K → K) (t : K) (v d : Hy ℝ) : Prop where
  hol : Hol f (disc Score.discFee t)
  value : Reads (f t) v
  slope : Reads (difZ f t 1) d

variable {f : K → K} {t : K} {r v d : Hy ℝ}

theorem reads_price {a : K} (h : Reads a v) {p : ℝ} :
    Price p a ↔ RPrice p v :=
  h.price_iff.trans ⟨fun g => g.abs, RPrice.real⟩

theorem Stroke.value_price (h : Stroke f t v d) {p : ℝ} (g : Price p (f t)) :
    RPrice p v :=
  (reads_price h.value).mp g

theorem Stroke.slope_price [ArcTheory] (h : Stroke f t v d) {p : ℝ}
    (g : ∀ x, Price p (f x)) : RPrice (p - Score.discFee) d := by
  have z := h.hol.price_difZ_disc (fun x _ => g x) mem_disc_self (v:= (1 : K)) Price.one
  rw [add_zero] at z
  exact (reads_price h.slope).mp z

theorem Stroke.tilt [ArcTheory] {c : K} (h : Stroke (fun y => f y - c) t v d)
    (hf : Hol f (disc Score.discFee t)) {C k : Hy ℝ} (hc : Reads c C) (hk : Reads (1:K) k) :
    Stroke f t (C + k*v) (k*d) := by
  refine ⟨hf, ?_, ?_⟩
  · have z := hc.add (hk.mul h.value)
    rwa [one_mul, add_sub_cancel] at z
  · have z := hk.mul h.slope
    rwa [HolAt.difZ_sub (⟨_,hf⟩ : HolAt f t) (.const _), difZ_const, sub_zero, one_mul] at z

section
variable [FilterTheory] [TransferTheory]

theorem stroke_real {G : Hy (ℝ → ℝ)} (ht : Reads t r)
    (hf : Hol f (disc Score.discFee t))
    (h : ∀ ⦃x : K⦄ ⦃y : Hy ℝ⦄, Reads x y → Reads (f x) (G y)) :
    Stroke f t (glaze G r) (deriv (glaze G) r) := by
  have hp : max Score.discFee 0 < 1 :=
    max_lt (by unfold Score.discFee; price []) zero_lt_one
  obtain ⟨hm,hg⟩ := ModelsOn.realized (g:=G) (fun _ _ _ e => h e) hf hp
    (.of_forall (stepR_pos 1)) ⟨.rfl,.rfl⟩
  exact ⟨hf, hm mem_disc_self ht, hm.reads_difZ hg (.disc ..) ht .one⟩

/-- Smoothing, even in varying spaces, preserves analytic readings
against arbitrary linear tests. -/
theorem stroke_glaze {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], FiniteDimensional ℝ E]
    {G : Family (ℝ → E)} (L : Family (E →ₗ[ℝ] ℝ)) (ht : Reads t r)
    (hf : Hol f (disc Score.discFee t))
    (h : ∀ ⦃x : K⦄ ⦃y : Hy ℝ⦄, Reads x y → Reads (f x) (L (G y))) :
    Stroke f t (L (glaze G r)) (L (deriv (glaze G) r)) := by
  have z := stroke_real (G:=fun y => L (G y)) ht hf h
  have e [UIdx] := deriv_lm L (realizeRaw_spec (stepR 1) G).1 r
  simpa only [glaze, realizeRaw_map, e] using z

end

variable {x y : WallOsc} {v : BTune} {p q : ℝ}

theorem price_ipR [IntegrationTheory] [KIPTheory]
    (hx : Pos x) (hy : Pos y)
    (hp : Price p (knorm2 x)) (hq : Price q (knorm2 y)) :
    Price (p+q) (ipR x y) :=
  (hx.1.integrableZ.price_kip2 hy.1.integrableZ hp hq).re

variable [SchAPI] [OscAPI] [BridgeTheory]

theorem Sings.norm_price (h : Sings x v) :
    Price p (knorm2 x) ↔ RPrice p v := by
  have z := h.norm.price_iff (p := p)
  change _ ↔ RPrice p v at z
  rw [← z]
  constructor
  · intro g
    simpa only [zero_div, zero_add] using (Price.ofNat 2).sqrt.mul g
  · intro g
    have e : (1:K) ≤ K.sqrt 2 := by
      nlinarith only [K.sq_sqrt (a:=(2:K)) (by norm_num),
        ((K.sqrt_pos (a:=2)).mpr zero_lt_two)]
    exact g.of_le (knorm2_nonneg _) (le_mul_of_one_le_left (knorm2_nonneg _) e)

theorem Test.price (hv : Test v) (hx : Sings x v) : Price 0 (knorm2 x) :=
  hx.norm_price.mpr hv.zero

variable [FockTheory] [ModeTheory]

/-- An equivalent criterion for singing, testing against a previously
rendered vector. -/
theorem Sings.replace {v' : BTune} (hx : Sings x v) (hr : Ev (Tune.real v'))
    (h : ∀ ⦃y : WallOsc⦄ ⦃u : BTune⦄, Sings y u → Reads (ipR y x) (Tune.half u v')) :
    Sings x v' :=
  .of_pair hx.pos hx.keeps_mid hr (fun _ _ hj e =>
    ⟨h (sings_drum .one hj e), h (sings_drum .I hj e)⟩)

end

/-!
## Rendering the energy

We need a positive energy in the medium-frequency reversal.
Positivity of a quadratic form only after passage
to the oscillator limit will suffice; we can tilt the smoothed raw
energy ever so slightly, without changing any of its slope readings.
As the energy has been made low at both ends, this can all be done
with the identity left in place at higher frequencies.
-/

section

open Ultra ZoomCalc Pack Tune Years

variable [Request] [Design]

variable [Block]

namespace Score

variable {n : ℕ}

abbrev Wind := Family (ℝ → Op)

def rent : ℝ := -(c 60 : ℝ)

/-- Rendered energy. -/
structure Cushion (s : Score n) (G : Wind) : Prop where
  smooth [UIdx] : ContDiff ℝ ∞ G
  proper [UIdx] (t) : Proper (G t)
  proper' [UIdx] (t) : Proper (deriv G t)
  low [UIdx] (t x) : cut low (G t x - x) = G t x - x
  sings {t} {r : Hy ℝ} {x} {v : BTune} :
    Reads t r → Sings x v → Sings (s.G t x) (G r v)
  stroke {t} {r : Hy ℝ} {x} {v : BTune} {y} {w : BTune} :
    Reads t r → Sings x v → Sings y w →
    Stroke (fun τ => ipR x (s.G τ y)) t (half v (G r w)) (half v (deriv G r w))
  psd : Ev (∀ r, |r| ≤ m⁻¹ → ∀ x : Tune, Tune.real x → ‖x‖ = 1 → 0 ≤ half x (G r x))

theorem value_time {r : Hy ℝ} (hr : Ev (|r| ≤ m⁻¹)) : ∃ t : K, Reads t r :=
  Moderate.exists_value (moderate_iff.mpr
    ⟨-(s 800 : ℝ), by simp only [stepR_neg]; simp only [stepR_eq]; exact hr⟩)

private theorem sat_tilt (P : Hy (ℝ → Prop))
    (h : ∀ p : ℝ, 0 < p → Ev (P (1 - stepR p))) :
    ∃ k : Hy ℝ, Reads (1 : K) k ∧ Ev (P k) := by
  have hn (n : ℕ) : Ev (∃ k, ∀ m : ℕ, m ≤ n → P k ∧ |k-1| < stepR m) := by
    let p : ℝ := n+1
    filter_upwards [h p (by unfold p; positivity)] with _ hp
    refine ⟨_, fun m hm => ⟨hp, ?_⟩⟩
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (stepR_pos _),
      stepR_eq, stepR_eq]
    exact Real.rpow_lt_rpow_of_exponent_gt d_pos d_lt_one
      (lt_of_le_of_lt (Nat.cast_le.mpr hm) (lt_add_one _))
  obtain ⟨k,hk⟩ := sat (fun m k => P k ∧ |k-1| < stepR m) hn
  refine ⟨k, Reads.one.of_flat (flat_iff.mpr fun p => ?_), (hk 0).mono (·.1)⟩
  obtain ⟨m,hm⟩ := exists_nat_gt p
  filter_upwards [hk m, stepR_lt hm] with _ e z
  exact e.2.trans z

local instance finite_tune_op [UIdx] : FiniteDimensional ℝ Op := Module.Finite.trans ℂ _

section
variable [UIdx]

def pad (A : Op) (k : ℝ) : Op := ContinuousLinearMap.id ℂ Tune + k • A

theorem pad_apply (A : Op) (k : ℝ) (x : Tune) : pad A k x = x + k • A x := rfl

private theorem pad_pos (A : Op) {e : ℝ} (he : e < 1)
    {x : Tune} (hx : ‖x‖ = 1) (h : -e * 2⁻¹ ≤ half x (pad A 1 x)) :
    0 ≤ half x (pad A (1-e) x) := by
  have i : half x x = 2⁻¹ := by rw [half, inn_sq, hx, one_pow, mul_one]
  rw [pad_apply, one_smul, half_add, i] at h
  have z := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he.le)
  rw [pad_apply, half_add, half_mul, i]
  linarith only [z, sq_nonneg e]

def testOp (x y : Tune) : Op →ₗ[ℝ] ℝ where
  toFun A := half x (A y)
  map_add' _ _ := half_add ..
  map_smul' _ _ := half_mul ..

variable [FilterTheory]

theorem deriv_pad (A : ℝ → Op) (k r : ℝ) :
    deriv (fun t => pad (glaze A t) k) r = k • deriv (glaze A) r := by
  unfold pad
  rw [deriv_const_add]
  exact deriv_const_smul k ((smooth_glaze A).differentiable (by simp) _)

end

def Blank (s : Score n) (A : Wind) : Prop :=
  ∀ ⦃t⦄ ⦃r : Hy ℝ⦄, Reads t r →
    ∀ ⦃x⦄ ⦃v : BTune⦄, Sings x v → Sings (s.G t x - x) (A r v)

variable [SchAPI] [OscAPI] [BridgeTheory] [FockTheory]
variable [ArcTheory] [FilterTheory] [TransferTheory]
variable {s : Score n} {A : Wind}

private theorem pad_read (h : Backbone s) (ha : Blank s A)
    {k : Hy ℝ} (hk : Reads (1 : K) k)
    {t} {r : Hy ℝ} {x y} {v w : BTune} (ht : Reads t r) (hx : Sings x v) (hy : Sings y w) :
    Stroke (fun τ => ipR x (s.G τ y)) t
      (half v (pad (glaze A r) k w))
      (half v (deriv (fun t => pad (glaze A t) k) r w)) := by
  simp only [deriv_pad, pad_apply, half_add, half_mul, smul_apply]
  have gh := h.hol_G t hx.pos hy.pos
  refine Stroke.tilt ?_ gh (hx.half hy) hk
  refine stroke_glaze (G:=A) (testOp v w) ht (gh.sub (.const _)) ?_
  intro _ _ hu
  have z := hx.half (ha hu hy)
  rw [kip2_sub_right, KC.sub_re] at z
  exact z

private theorem tilt_exists (h : Backbone s) (ha : Blank s A) :
    ∃ k : Hy ℝ, Reads (1 : K) k ∧
      Ev (∀ r, |r| ≤ m⁻¹ → ∀ x : Tune, Tune.real x → ‖x‖ = 1 →
        0 ≤ half x (pad (glaze A r) k x)) := by
  refine sat_tilt (fun k => ∀ r, |r| ≤ m⁻¹ → ∀ x : Tune, Tune.real x → ‖x‖ = 1 →
    0 ≤ half x (pad (glaze A r) k x)) fun p hp => ?_
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr =>
    ev_forall'.mpr fun v => ev_imp.mpr fun hv => ev_imp.mpr fun hn => ?_
  obtain ⟨t,ht⟩ := value_time hr
  obtain ⟨x,hx⟩ := (Test.of_unit hv hn).sings
  have z := (pad_read h ha Reads.one ht hx hx).value
  have lt : -mon p * 2⁻¹ < s.energy t x :=
    lt_of_lt_of_le (mul_neg_of_neg_of_pos (neg_neg_of_pos (mon_pos _)) (inv_pos.mpr zero_lt_two))
      (h.psd t hx.pos)
  have g := ((Reads.mon p).neg.mul ((Reads.ofNat 2).inv two_ne_zero)).ev_lt z lt
  filter_upwards [g, hn, stepR_lt hp] with _ e n p
  rw [stepR_zero] at p
  exact pad_pos _ p n e.le

theorem Backbone.cushion [ModeTheory] [RotateTheory] [InstallTheory]
    (h : Backbone s) : ∃ G : Wind, s.Cushion G := by
  obtain ⟨A,ha,ha'⟩ := h.play
  obtain ⟨k,hk,hp⟩ := tilt_exists h ha'
  have hg [UIdx] := glaze_sub properSub (f:=A) (fun t => (ha t).1)
  have pr [UIdx] (t) : Proper (pad (glaze A t) k) :=
    properSub.add_mem proper_id (properSub.smul_mem k (hg t).1)
  refine ⟨fun t => pad (glaze A t) k, {
    smooth := contDiff_const.add ((contDiff_const (c:=k)).smul (smooth_glaze A))
    proper := pr
    proper' := fun t => by
      rw [deriv_pad]
      exact properSub.smul_mem k (hg t).2
    low := fun t x => by
      have l := glaze_sub localSub (f:=A) (fun t => (ha t).2) t
      rw [pad_apply, add_sub_cancel_left]
      exact localSub.smul_mem k l.1 x
    sings := ?_
    stroke := fun ht hx hy => pad_read h ha' hk ht hx hy
    psd := hp }⟩
  intro t r x v ht hx
  have z := (ha' ht hx).add hx
  rw [sub_add_cancel] at z
  exact z.replace (hx.real.mono (pr _).reality.real)
    (fun _ _ hy => (pad_read h ha' hk ht hy hx).value)

namespace Cushion
omit [FilterTheory] [TransferTheory]

variable {G : Wind} {t : K} {r : Hy ℝ} {w : BTune} {y : WallOsc}

omit [ArcTheory] in
private theorem price_image (h : Backbone s) (t) (hw : Test w) (hy : Sings y w) :
    Price rent (knorm2 (s.G t y)) :=
  have z : Price rent (mon rent * knorm2 y) := by
    simpa only [add_zero] using (Price.mon rent).mul (hw.price hy)
  z.of_le (knorm2_nonneg _) (h.norm_G t hy.pos)

omit [ArcTheory] in
theorem price (hg : s.Cushion G) (h : Backbone s) (ht : Reads t r) : RPrice rent (G r) := by
  refine .via_image fun w hw => ?_
  obtain ⟨_,hy⟩ := hw.sings
  exact (hg.sings ht hy).norm_price.mp (price_image h t hw hy)

theorem price_deriv [IntegrationTheory] [KIPTheory]
    (hg : s.Cushion G) (h : Backbone s) (ht : Reads t r) :
    RPrice (rent - discFee) (deriv G r) := by
  refine .via_half (.of_forall (hg.proper' _).reality) (fun v w hv hw => ?_)
  obtain ⟨_,hx⟩ := hv.sings
  obtain ⟨_,hy⟩ := hw.sings
  apply (hg.stroke ht hx hy).slope_price
  intro t
  simpa only [zero_add] using price_ipR hx.pos (h.pos_G t hy.pos)
    (hv.price hx) (price_image h t hw hy)

end Score.Cushion
end

/-!
## Hamiltonian and its rendering

We render the Hamiltonian of the low splice starting from a rough
finite-cutoff operator reading the secular Jacobi equation weakly.
The smoothed operator agrees to flat errors, so we can use it also
in forming reference Jacobi fields.

No need for a strong action reading (which one wouldn't expect
because of frequency leakage).
-/

section

open Ultra ZoomCalc Pack Tune Years

variable [Request] [Design]

variable [Block] [OptNorm] [SecNorm]

namespace Score

def liftFee : ℝ := 0.995 * s 600

/-- Weak form of the Jacobi equation. -/
structure Rotor (f : Staff) (A : Wind) : Prop where
  proper [UIdx] (t) : Proper (A t)
  band [UIdx] (t) : Narrow (A t)
  weak {t} {r : Hy ℝ} {x} {v : BTune} {y} {w : BTune} :
    Reads t r → Sings x v → Sings y w →
    Reads (ipR x (f.rhs t y)) (half v (J (A r w)))

/-- Bounds on the secular equation in the cutoff. -/
structure Swift (f : Staff) : Prop where
  hol (t) {x} {v : BTune} {y} {w : BTune} :
    Sings x v → Sings y w →
    Hol (fun τ => ipR x (f.rhs τ y)) (disc discFee t)
  price (t) {x} {v : BTune} {y} {w : BTune} :
    Sings x v → Sings y w → RPrice 0 v → RPrice 0 w →
    Price liftFee (ipR x (f.rhs t y))

/-- Rendered Hamiltonian. -/
structure Turbine (f : Staff) (B : Wind) : Prop extends Rotor f B where
  smooth [UIdx] : ContDiff ℝ ∞ B
  price {t : K} {r : Hy ℝ} : Reads t r → RPrice liftFee (B r)
  slope {t : K} {r : Hy ℝ} : Reads t r → RPrice (liftFee - discFee) (deriv B r)

section
variable [UIdx]

private def test (v w : Tune) : Op →ₗ[ℝ] ℝ where
  toFun A := half v (J (A w))
  map_add' _ _ := by rw [add_apply, map_add, half_add]
  map_smul' _ _ := by rw [smul_apply, J.map_smul_of_tower, half_mul]; rfl

omit [OptNorm] [SecNorm] in
theorem half_J (x y : Tune) : half (J x) (J y) = half x y := by
  rw [half, J_inner, J_J, inner_neg_right, neg_neg]; rfl

end

attribute [local instance] finite_tune_op

variable {f : Staff} {A B : Wind}
variable [SchAPI] [OscAPI] [BridgeTheory]

theorem Rotor.close (ha : Rotor f A) (hb : Rotor f B) (p : ℝ)
    {t : K} {r : Hy ℝ} (ht : Reads t r) :
    RPrice p (A r - B r) := by
  have h [UIdx] : Proper (A r - B r) :=
    properSub.sub_mem (ha.proper _) (hb.proper _)
  refine .via_half (.of_forall h.reality) (fun v w hv hw => ?_)
  obtain ⟨_,hx⟩ := hv.J.sings
  obtain ⟨_,hy⟩ := hw.sings
  have z := (ha.weak ht hx hy).sub (hb.weak ht hx hy)
  simp only [half_J, sub_self] at z
  exact ((reads_price z).mp Price.zero).congr (.of_forall (map_sub (beltPair v) _ _).symm)

theorem Rotor.price (ha : Rotor f A) (hf : Swift f)
    {t : K} {r : Hy ℝ} (ht : Reads t r) :
    RPrice liftFee (A r) := by
  refine .via_half (.of_forall (ha.proper _).reality) (fun v w hv hw => ?_)
  obtain ⟨_,hx⟩ := hv.J.sings
  obtain ⟨_,hy⟩ := hw.sings
  have z := ha.weak ht hx hy
  simp only [half_J] at z
  exact (reads_price z).mp (hf.price t hx hy hv.J.zero hw.zero)

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Rotor.turbine (ha : Rotor f A) (hf : Swift f) :
    Turbine f (glaze A) := by
  have hp [UIdx] := glaze_sub properSub (f:=A) ha.proper
  have hs {t} {r : Hy ℝ} {x} {v : BTune} {y} {w : BTune}
      (ht : Reads t r) (hx : Sings x v) (hy : Sings y w) :
      Stroke (fun τ => ipR x (f.rhs τ y)) t
        (half v (J (glaze A r w))) (half v (J (deriv (glaze A) r w))) :=
    stroke_glaze (G:=A) (test v w) ht (hf.hol t hx hy)
      (fun _ _ e => ha.weak e hx hy)
  have hb : Rotor f (glaze A) := {
    proper := fun t => (hp t).1
    band := fun t => (glaze_sub narrowSub (f:=A) ha.band t).1
    weak := fun ht hx hy => (hs ht hx hy).value }
  refine ⟨hb, smooth_glaze A, hb.price hf, ?_⟩
  intro t r ht
  refine .via_half (.of_forall (Proper.reality (hp _).2)) (fun v w hv hw => ?_)
  obtain ⟨_,hx⟩ := hv.J.sings
  obtain ⟨_,hy⟩ := hw.sings
  simpa only [half_J] using (hs ht hx hy).slope_price
    (fun t => hf.price t hx hy hv.J.zero hw.zero)

end Score
end

/-!
## Ultra coordinates

Rendering the low test states used to evaluate the instability,
and forming the ultra output of the medium splice from these rows.
-/

section

open Ultra ZoomCalc Pack Tune Years

variable [Request] [Design]

variable [Block]

namespace Score

variable [SchAPI] [OscAPI] [BridgeTheory] [FockTheory] [ModeTheory] [RotateTheory]

private theorem sings_rid {x} {v : BTune} (hx : Sings x v) (hn : Note x) :
    Sings x (rid v) := by
  have z := (hx.sub hx.invert).smul ((Reads.ofNat 2).inv two_ne_zero)
  rw [hn.inv, sub_neg_eq_add, ← two_smul K, inv_smul_smul₀ two_ne_zero] at z
  simpa only [rid, ContinuousLinearMap.map_smul_of_tower] using z.cut (keep_low hn.band)

/-- Play a family of low states. -/
theorem Note.concert {x : K → WallOsc} (hx : ∀ t, Note (x t))
    (hl : Lifts (Function.uncurry x)) :
    ∃ v : Family (ℝ → Tune), (∀ [UIdx] r, Pure (v r)) ∧
      ∀ ⦃t⦄ ⦃r : Hy ℝ⦄, Reads t r → Sings (x t) (v r) := by
  obtain ⟨w,hw,h⟩ := play_lift (U:=Set.univ) (hl.mono (Set.subset_univ _))
    (fun t _ => (hx t).pos) (fun t _ => (hx t).band) (fun t _ => keep_mid (hx t).band)
  exact ⟨fun r => rid (w r), fun r => pure_rid (hw r),
    fun t _ ht => sings_rid (h (Set.mem_univ _) ht) (hx t)⟩

theorem Note.play {x} (h : Note x) :
    ∃ v : BTune, (∀ [UIdx], Pure v) ∧ Sings x v := by
  obtain ⟨v,hv,z⟩ := Note.concert (fun _ => h)
    (h.pos.1.lifts.comp (.snd .id) (fun _ _ => Set.mem_univ _))
  exact ⟨v 0, hv _, z Reads.zero⟩

variable {n : ℕ}

/-- Rendered row. -/
structure Trill (s : Score n) (i : Fin n) (w : Family (ℝ → Tune)) : Prop where
  smooth [UIdx] : ContDiff ℝ ∞ w
  pure [UIdx] (r) : Pure (w r)
  pure' [UIdx] (r) : Pure (deriv w r)
  sings {t} {r : Hy ℝ} : Reads t r → Sings (s.row t i) (w r)
  stroke {t} {r : Hy ℝ} {x} {v : BTune} :
    Reads t r → Sings x v →
    Stroke (fun τ => s.l τ x i) t (half (w r) v) (half (deriv w r) v)

variable {s : Score n}

omit [ModeTheory] [RotateTheory] in
private theorem trill_stroke [FilterTheory] [TransferTheory] {i} {w : Family (ℝ → Tune)}
    (h : Register s)
    (g : ∀ ⦃t⦄ ⦃r : Hy ℝ⦄, Reads t r → Sings (s.row t i) (w r))
    {t} {r : Hy ℝ} {x} {v : BTune} (ht : Reads t r) (hx : Sings x v) :
    Stroke (fun τ => s.l τ x i) t (half (glaze w r) v) (half (deriv (glaze w) r) v) := by
  let L [UIdx] : Tune →ₗ[ℝ] ℝ := {
    toFun := fun z => half z v
    map_add' _ _ := by rw [half_comm, half_add, half_comm v, half_comm v]
    map_smul' _ _ := by rw [half_comm, half_mul, half_comm v]; rfl }
  refine stroke_glaze (G:=w) L ht (h.hol_l t i hx.pos) ?_
  exact fun _ _ e => (g e).half hx

theorem Register.trill [FilterTheory] [TransferTheory] (h : Register s) (i : Fin n) :
    ∃ w : Family (ℝ → Tune), s.Trill i w := by
  obtain ⟨v,hv,g⟩ := Note.concert (fun t => h.row_note t i) (h.lifts_row i)
  have hp [UIdx] := glaze_sub pureSub (f:=v) hv
  refine ⟨glaze v, smooth_glaze _, fun r => (hp r).1, fun r => (hp r).2, ?_,
    fun ht hx => trill_stroke h g ht hx⟩
  intro t r ht
  refine (g ht).replace (.of_forall (Pure.real (hp _).1)) ?_
  intro x u hx
  have z := hx.half (g ht)
  have b := ((g ht).half hx).eq z (.of_forall (half_comm ..))
  rw [ipR, ← b]
  exact (trill_stroke h g ht hx).value.congr (.of_forall (half_comm ..))

omit [ModeTheory] [RotateTheory]

variable [IntegrationTheory] [KIPTheory]

theorem Register.price_l (h : Register s) (i : Fin n)
    {v : BTune} {x} (hv : Test v) (hx : Sings x v) (t) :
    Price rent (s.l t x i) := by
  have z := h.row_note t i
  have hz := (Price.mon rent).of_le (knorm2_nonneg _) z.norm
  have hp := price_ipR z.pos hx.pos hz (hv.price hx)
  rwa [add_zero] at hp

end Score

variable [Dial]

namespace Knob

omit [Request] [Design] [Block]

abbrev Ix := Fin Dial.size

def pin (i : Ix) : Dial.V := EuclideanSpace.single i 1

theorem pin_apply (i j : Ix) : pin i j = if j = i then 1 else 0 := by
  simp [pin, EuclideanSpace.single, PiLp.single_apply]

theorem sum_pin (x : Dial.V) : ∑ i, x i • pin i = x := by
  ext j
  simp [pin_apply]

end Knob

open Knob

namespace RPrice

variable {p : ℝ}

omit [Dial] in
theorem sum {E : Hy Type} [∀ [UIdx], SeminormedAddCommGroup E] {ι : Type}
    {f : Family (ι → E)} {s : Finset ι} (h : ∀ i ∈ s, RPrice p (f i)) :
    RPrice p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using RPrice.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j e => h j (Finset.mem_insert_of_mem e)))

theorem vec {x : Hy Dial.V} (h : ∀ i : Ix, RPrice p (x i)) : RPrice p x := by
  refine (sum (s:=Finset.univ) (f:=fun i => x i • pin i) (fun i _ => ?_)).congr
    (.of_forall (sum_pin _))
  simpa only [add_zero] using (h i).smul (const (pin i))

theorem coord {x : Hy Dial.V} (h : RPrice p x) (i : Ix) : RPrice p (x i) :=
  h.of_norm_le (.of_forall (PiLp.norm_apply_le x i))

end RPrice

namespace Score

section
variable [UIdx]

def stack (w : Ix → Tune) : Tune →L[ℝ] Dial.V :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 (fun i => half (w i) x)
    map_add' _ _ := by ext i; exact half_add ..
    map_smul' _ _ := by ext i; exact half_mul .. }

theorem stack_apply (w : Ix → Tune) (x : Tune) (i) : stack w x i = half (w i) x := rfl

def stackMap : (Ix → Tune) →ₗ[ℝ] Tune →L[ℝ] Dial.V where
  toFun := stack
  map_add' f g := ContinuousLinearMap.ext fun x => by
    ext i
    change half (f i + g i) x = half (f i) x + half (g i) x
    rw [half_comm, half_add, half_comm x, half_comm x]
  map_smul' c f := ContinuousLinearMap.ext fun x => by
    ext i
    change half (c • f i) x = c * half (f i) x
    rw [half_comm, half_mul, half_comm x]

end

abbrev LOut := Family (ℝ → Tune →L[ℝ] Dial.V)

structure Voice (s : Score Dial.size) (L : LOut) : Prop where
  smooth [UIdx] : ContDiff ℝ ∞ L
  re [UIdx] (t x) : L t (Tune.re x) = L t x
  re' [UIdx] (t x) : deriv L t (Tune.re x) = deriv L t x
  odd [UIdx] (t x) : L t (inv x) = -L t x
  low [UIdx] (t x) : L t (cut low x) = L t x
  row {t} {r : Hy ℝ} (i) : Reads t r →
    ∃ v : BTune, Sings (s.row t i) v ∧ ∀ [UIdx] x, L r x i = half v x
  stroke {t} {r : Hy ℝ} {x} {v : BTune} (i) :
    Reads t r → Sings x v →
    Stroke (fun τ => s.l τ x i) t (L r v i) (deriv L r v i)

variable [SchAPI] [OscAPI] [BridgeTheory] [FockTheory] {s : Score Dial.size} {L : LOut}

theorem Register.voice [ModeTheory] [RotateTheory] [FilterTheory] [TransferTheory]
    (h : Register s) : ∃ L : LOut, s.Voice L := by
  choose w hw using h.trill
  have hs [UIdx] : ContDiff ℝ ∞ (fun t i => w i t) := contDiff_pi.mpr fun i => (hw i).smooth
  let W [UIdx] (t) := stack (fun i => w i t)
  have d [UIdx] (t) : deriv W t = stack (fun i => deriv (w i) t) := by
    change deriv (fun r => stackMap (fun i => w i r)) _ = _
    rw [deriv_lm _ hs, deriv_pi]
    · rfl
    · exact fun i => (hw i).smooth.differentiable (by simp) _
  exact ⟨W, {
    smooth := stackMap.toContinuousLinearMap.contDiff.comp hs
    re := fun t x => by ext i; exact half_re ((hw i).pure t).real _
    re' := fun t x => by rw [d]; ext i; exact half_re ((hw i).pure' t).real _
    odd := fun t x => by ext i; exact ((hw i).pure t).half_inv _
    low := fun t x => by ext i; exact ((hw i).pure t).half_cut _
    row := fun i ht => ⟨_, (hw i).sings ht, fun _ => rfl⟩
    stroke := fun i ht hx => by simp only [d]; exact (hw i).stroke ht hx }⟩

variable [IntegrationTheory] [KIPTheory] {t : K} {r : Hy ℝ}

theorem Voice.price (hw : s.Voice L) (h : Register s) (ht : Reads t r) :
    RPrice rent (L r) := by
  refine .via_unit fun v hv => .vec fun i => ?_
  have ht' := Test.re ((RPrice.const (1:ℝ)).of_le_real (hv.mono le_of_eq))
  obtain ⟨x,hx⟩ := ht'.sings
  have e [UIdx] := hw.re r v
  simpa only [e] using
    (hw.stroke i ht hx).value_price (h.price_l i ht' hx t)

theorem Voice.price_deriv [ArcTheory] (hw : s.Voice L) (h : Register s) (ht : Reads t r) :
    RPrice (rent - discFee) (deriv L r) := by
  refine .via_unit fun v hv => .vec fun i => ?_
  have ht' := Test.re ((RPrice.const (1:ℝ)).of_le_real (hv.mono le_of_eq))
  obtain ⟨x,hx⟩ := ht'.sings
  have e [UIdx] := hw.re' r v
  simpa only [e] using
    (hw.stroke i ht hx).slope_price (h.price_l i ht' hx)

end Score
end

/-!
## Ultra matrix and right inverse

Rendering of the finite-dimensional expanding sector; positive
expansion with a strict gap at the zoom scale transfers to real
Euclidean expansion in the reversal. Also, low seed amplitudes
reading prescribed expanding coordinates can be corrected to solve
the right inverse problem exactly.
-/

section

open Ultra ZoomCalc Pack Tune Years

open scoped Matrix

variable [Dial]

namespace Knob

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def columns (f : Ix → E) : Dial.V →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun x := ∑ i, x i • f i
    map_add' x y := by
      change ∑ i, (x i + y i) • f i = _
      simp only [add_smul, Finset.sum_add_distrib]
    map_smul' c x := by
      change ∑ i, (c * x i) • f i = c • _
      simp only [mul_smul, Finset.smul_sum] }

theorem columns_apply (f : Ix → E) (x) : columns f x = ∑ i, x i • f i := rfl

theorem columns_pin (f : Ix → E) (j) : columns f (pin j) = f j := by
  simp [columns_apply, pin_apply]

theorem action (A : Dial.V →L[ℝ] E) (x : Dial.V) :
    A x = ∑ i, x i • A (pin i) :=
  calc
    _ = A (∑ i, x i • pin i) := by rw [sum_pin]
    _ = _ := by simp only [map_sum, map_smul]

end

abbrev KnobMap := Dial.V →L[ℝ] Dial.V

theorem action_apply (A : KnobMap) (x : Dial.V) (i) :
    A x i = ∑ j, A (pin j) i * x j := by
  rw [action]
  simp [mul_comm]

theorem dot (x y : Dial.V) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

variable [Zoom]

/-- Coordinate reading, using the sup-product at zoom. -/
def Tags (x : Ix → K) (u : Hy Dial.V) : Prop := ∀ i, Reads (x i) (u i)

variable {x y : Ix → K} {u v : Hy Dial.V}

theorem Tags.ip (h : Tags x u) (g : Tags y v) : Reads (x ⬝ᵥ y) ⟪u, v⟫_ℝ := by
  simp only [dot]
  exact Reads.sum (fun i _ => (h i).mul (g i))

theorem Tags.sq (h : Tags x u) : Reads (x ⬝ᵥ x) (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using h.ip h

theorem tags_unit (h : Ev (‖u‖ = 1)) : ∃ x, Tags x u ∧ x ⬝ᵥ x = 1 := by
  have hp (i : Ix) : Moderate (u i) := by
    refine moderate_iff.mpr ⟨0, ?_⟩
    filter_upwards [h] with _ e
    rw [stepR_zero, ← e]; exact PiLp.norm_apply_le u i
  choose x hx using fun i => (hp i).exists_value
  exact ⟨x,hx,(Tags.sq hx).eq Reads.one (h.mono fun e => by rw [e, one_pow])⟩

end Knob

variable [Request] [Design] [Block]
open Knob

namespace RPrice

theorem via_pin {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    {A : Family (Dial.V →L[ℝ] E)} {p : ℝ} (h : ∀ i, RPrice p (A (pin i))) : RPrice p A := by
  refine via_unit (fun u hu => ?_)
  have e [UIdx] := action A u
  simp only [e]
  refine sum fun i _ => ?_
  have z := (const (1:ℝ)).of_le_real (hu.mono le_of_eq)
  simpa only [zero_add] using (z.coord i).smul (h i)

end RPrice

namespace Score

/-- Reads every entry; with TuneRead we also use the same fact as
matrix reading. -/
def Pinion (s : Score Dial.size) (A : Hy KnobMap) : Prop :=
  ∀ i j, Reads (s.A i j) (A (pin j) i)

theorem pinion (s : Score Dial.size) : ∃ A, s.Pinion A := by
  refine ⟨columns (fun j => WithLp.toLp 2 (fun i => rep (s.A i j))), fun i j => ?_⟩
  simp only [columns_pin]
  exact Reads.rep _

variable {s : Score Dial.size} {A : Hy KnobMap}

theorem Pinion.tags (ha : s.Pinion A) {x} {u : Hy Dial.V} (hu : Tags x u) :
    Tags (s.A *ᵥ x) (A u) := by
  intro i
  have e [UIdx] := action_apply A u i
  simp only [e]
  exact Reads.sum (s:=Finset.univ) (fun j _ => (ha i j).mul (hu j))

theorem Pinion.price (ha : s.Pinion A) (h : Register s) :
    RPrice rent A :=
  .via_pin fun j => .vec fun i => (reads_price (ha i j)).mp
    ((Price.mon rent).of_abs_le ((h.norm_A i j).trans (le_abs_self _)))

omit [Request] [Design] [Block] in
private theorem expand_all {a : ℝ} {B : KnobMap}
    (h : ∀ x, ‖x‖ = 1 → a * ‖x‖^2 ≤ ⟪x, B x⟫_ℝ) (x) :
    a * ‖x‖^2 ≤ ⟪x, B x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  let y := ‖x‖⁻¹ • x
  have hy := h y (norm_smul_inv_norm hx)
  have e : ‖x‖ • y = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  rw [← e, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, norm_smul, mul_pow, norm_norm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)

theorem Pinion.expands [Pace] (ha : s.Pinion A) (h : Register s) (hg : Reads s.gamma g) :
    Ev (∀ u, g * ‖u‖^2 ≤ ⟪u, A u⟫_ℝ) := by
  suffices Ev (∀ u, ‖u‖ = 1 → g * ‖u‖^2 ≤ ⟪u, A u⟫_ℝ) from this.mono expand_all
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  obtain ⟨x,hx,e⟩ := tags_unit hu
  have nx : x ≠ 0 := by rintro rfl; simp at e
  exact ((hg.mul hx.sq).ev_lt (hx.ip (ha.tags hx)) (h.expansion nx)).mono le_of_lt

/-! ### Exact seed -/

omit [Request] [Design] [Block] in
private theorem repair {B : KnobMap}
    (h : ‖B - ContinuousLinearMap.id ℝ Dial.V‖ ≤ 1/2) :
    ∃ U : KnobMap, ‖U‖ ≤ 2 ∧ ∀ x, B (U x) = x := by
  have z (x : Dial.V) : ‖x‖ ≤ 2 * ‖B x‖ := by
    have g : ‖B x - x‖ ≤ 1/2 * ‖x‖ :=
      ((B - ContinuousLinearMap.id ℝ Dial.V).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have f := norm_sub_le (B x) (B x - x)
    rw [sub_sub_cancel] at f
    linarith only [g,f]
  have i : Function.Injective B.toLinearMap := by
    intro x y e
    change B x = B y at e
    have d := z (x - y)
    rw [map_sub, e, sub_self, norm_zero, mul_zero] at d
    exact sub_eq_zero.mp (norm_le_zero_iff.mp d)
  let L := LinearEquiv.ofBijective _ ⟨i, LinearMap.surjective_of_injective i⟩
  let U : KnobMap := LinearMap.toContinuousLinearMap L.symm.toLinearMap
  have e (x) : B (U x) = x := L.apply_symm_apply _
  refine ⟨U, U.opNorm_le_bound zero_lt_two.le (fun x => ?_), e⟩
  have b := z (U x)
  rwa [e] at b

abbrev Kernel := Family (Dial.V →L[ℝ] Tune)

structure Root (L : LOut) (K : Kernel) : Prop where
  pure [UIdx] (u) : Pure (K u)
  price : RPrice rent K
  right : Ev (∀ u, L 0 (K u) = u)

variable {L : LOut}

private theorem repaired {B : Kernel}
    (hp : RPrice rent B) (hg : ∀ [UIdx] u, Pure (B u))
    (hr : RPrice 1 ((L 0).comp B - ContinuousLinearMap.id ℝ Dial.V)) :
    ∃ K, Root L K := by
  have hn := (hr.near_zero zero_lt_one).norm
  rw [norm_zero] at hn
  have hb : Ev (‖(L 0).comp B - ContinuousLinearMap.id ℝ Dial.V‖ ≤ 1/2) :=
    hn (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨U,hU⟩ := ev_exists.mp (hb.mono repair)
  refine ⟨B.comp U, fun _ => hg _, ?_, hU.mono (·.2)⟩
  have hu := (RPrice.const (2:ℝ)).of_le_real (hU.mono (·.1))
  have hz := hp.norm.mul hu.norm
  rw [add_zero] at hz
  exact hz.of_le_real (.of_forall (ContinuousLinearMap.opNorm_comp_le ..))

variable [SchAPI] [OscAPI] [BridgeTheory] [FockTheory] [ModeTheory] [RotateTheory]

theorem Voice.root (hw : s.Voice L) (h : Register s) :
    ∃ K, Root L K := by
  choose v hv hx using fun i => (h.seed_note i).play
  let B [UIdx] := columns (fun i => v i)
  have e [UIdx] (j) : B (pin j) = v j := columns_pin ..
  refine repaired (B:=B) (.via_pin fun j => ?_) (fun u => ?_) (.via_pin fun j => .vec fun i => ?_)
  · simp only [e]
    exact (hx j).norm_price.mp ((Price.mon rent).of_le (knorm2_nonneg _) (h.seed_note j).norm)
  · rw [action]
    exact pureSub.sum_mem (fun i _ => pureSub.smul_mem _ (by rw [e]; exact hv i))
  · change RPrice 1 (L 0 (B (pin j)) i - pin j i)
    simp only [e, pin_apply]
    have z := (hw.stroke i Reads.zero (hx j)).value
    simp only [h.right_inv, eq_comm (a:=j)] at z
    by_cases g : i = j
    · simp only [ite_eq_left g] at z ⊢
      exact (reads_price (z.sub Reads.one)).mp (by rw [sub_self]; exact Price.zero)
    · simp only [ite_eq_right g] at z ⊢
      exact (reads_price (z.sub Reads.zero)).mp (by rw [sub_self]; exact Price.zero)

end Score
end

/-!
## Rendering: transfer inequalities
-/

open Ultra ZoomCalc Pack Tune Years

variable [Request] [Design]

open Knob
open scoped Matrix

variable [Block]

theorem M_step [UIdx] (p : ℝ) : M ^ p = stepR (p * s 600) := by
  rw [M, ← Real.rpow_mul d_pos.le, stepR_eq, mul_comm]; rfl

theorem cost_step [UIdx] : cost = stepR (-(c 70 : ℝ)) := by rw [stepR_eq]; rfl

namespace RPrice

variable {E : Hy Type} [∀ [UIdx], SeminormedAddCommGroup E] {x : Family E} {p q : ℝ}

theorem le_M (hx : RPrice p x) (h : q * s 600 < p) : Ev (‖x‖ ≤ M ^ q) := by
  simp only [M_step]
  exact hx.le h

theorem rent (hx : RPrice Score.rent x) : Ev (‖x‖ ≤ cost) := by
  simp only [cost_step]
  exact hx.le (by unfold Score.rent; price [])

theorem slope (hx : RPrice (Score.rent - Score.discFee) x) : Ev (‖x‖ ≤ M ^ (0.99:ℝ)) :=
  hx.le_M (by unfold Score.rent Score.discFee; price [])

end RPrice

namespace Score

private def toler : ℝ := (c 70 : ℝ) * 100000

omit [Block] in
private theorem toler_lt : toler < (c 72 : ℝ) := by unfold toler; price []

private theorem leak_step [UIdx] : Spool.leak = stepR toler := by
  rw [toler, Spool.leak, cost_step, stepR_neg, inv_pow, _root_.inv_inv,
    stepR_eq, stepR_eq, ← Real.rpow_mul_natCast (show 0 ≤ Zoom.eps from d_pos.le)]
  rw [Nat.cast_ofNat]

private theorem leak_reads : Reads (mon toler) Spool.leak := by
  simp only [leak_step]; exact Reads.mon _

private theorem cost_reads : Reads (mon (c 70)) cost⁻¹ := by
  simp only [cost_step, stepR_neg, _root_.inv_inv]
  exact Reads.mon _

private theorem leak_slack : mon (c 72) < mon toler :=
  lt_of_not_ge fun e => toler_lt.not_ge
    (price_mon_iff.mp ((Price.mon _).of_le (mon_pos _).le e))

private theorem cost_slack : 2 * mon (c 70) < mon (c 60) := by
  have h : Price (c 70) ((2:K) * mon (c 70)) := by
    simpa only [zero_add] using (Price.ofNat 2).mul (Price.mon (c 70))
  exact lt_of_not_ge fun e => (by price [] : (c 60 : ℝ) < c 70).not_ge
    (price_mon_iff.mp (h.of_le (mon_pos _).le e))

variable [OptNorm] [SecNorm] [Dial] [Pace]

/-- A splice fully rendered (including the ability to test optical
readings via its rows). -/
structure Rendered (s : Score Dial.size) (f : Staff) (z : Family Spool) : Prop where
  good : s.Good f
  sigma_pos : 0 < f.σ
  speed : Reads f.σ sigma
  growth : Reads s.gamma g
  turbine : Turbine f z.B
  cushion : Cushion s z.G
  voice : Voice s z.L
  pinion : Pinion s z.A
  root : Root z.L z.seed

variable {s : Score Dial.size} {f : Staff}

theorem render [SchAPI] [OscAPI] [BridgeTheory] [FockTheory] [ModeTheory]
    [RotateTheory] [InstallTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    (h : s.Good f) (hp : 0 < f.σ) (hs : Reads f.σ sigma) (hg : Reads s.gamma g)
    {B : Wind} (hb : Turbine f B) :
    ∃ z : Family Spool, (∀ [UIdx], z.B = B) ∧ s.Rendered f z := by
  obtain ⟨G,hG⟩ := h.toBackbone.cushion
  obtain ⟨L,hL⟩ := h.toRegister.voice
  obtain ⟨A,hA⟩ := s.pinion
  obtain ⟨V,hV⟩ := hL.root h.toRegister
  exact ⟨⟨B, G, L, A, V⟩, fun [_] => rfl, h, hp, hs, hg, hb, hG, hL, hA, hV⟩

namespace Rendered
variable {z : Family Spool} (h : s.Rendered f z)
variable {t : K} {r : Hy ℝ} {x : WallOsc} {v : BTune}
include h

theorem positive : Ev (0 < sigma) := Reads.zero.ev_lt h.speed h.sigma_pos

theorem energy (ht : Reads t r) (hx : Sings x v) :
    Reads (2 * s.energy t x) (z.energy r v) := by
  simp only [Spool.energy, raw_half]
  exact (Reads.ofNat 2).mul (h.cushion.stroke ht hx hx).value

theorem l (ht : Reads t r) (hx : Sings x v) : Tags (s.l t x) (z.L r v) :=
  fun i => (h.voice.stroke i ht hx).value

theorem drift (ht : Reads t r) (hx : Sings x v) :
    Reads (2 * (difZ (fun τ => s.energy τ x) t 1 + 2 * ipR (s.G t x) (f.rhs t x)))
      (z.drift r v) := by
  have b := h.turbine.weak ht (h.cushion.sings ht hx) hx
  rw [mul_add]
  simp only [Spool.drift, raw_half]
  exact ((Reads.ofNat 2).mul (h.cushion.stroke ht hx hx).slope).add
    ((Reads.ofNat 2).mul ((Reads.ofNat 2).mul b))

theorem flaw (ht : Reads t r) (hx : Sings x v) (i) :
    Reads (difZ (fun τ => s.l τ x i) t 1 + s.l t (f.rhs t x) i -
        f.σ * (s.A *ᵥ s.l t x) i) (z.flaw r v i) := by
  obtain ⟨w,hw,e⟩ := h.voice.row i ht
  have b : Reads (s.l t (f.rhs t x) i) (z.L r (z.rhs r v) i) := by
    simp only [e]
    exact h.turbine.weak ht hw hx
  exact ((h.voice.stroke i ht hx).slope.add b).sub
    (h.speed.mul (h.pinion.tags (h.l ht hx) i))

variable [SchAPI] [OscAPI] [BridgeTheory] [FockTheory]

omit h [OptNorm] [SecNorm] [Dial] [Pace] [FockTheory] in
private theorem unit_sq (hx : Sings x v) (hn : Ev (‖v‖ = 1)) : 2 * knorm2 x ^ 2 = 1 := by
  have u : K.sqrt 2 * knorm2 x = 1 := hx.norm.eq Reads.one hn
  have z := congrArg (·^2) u
  rwa [mul_pow, K.sq_sqrt (by norm_num : (0:K) ≤ 2), one_pow] at z

private theorem lower (ht : Reads t r) (hx : Sings x v) (hn : Ev (‖v‖ = 1)) :
    Ev (cost⁻¹ * ‖v‖^2 ≤ z.energy r v + ‖z.L r v‖ ^ 2) := by
  have e := unit_sq hx hn
  have lt : mon (c 70) < 2 * s.energy t x + s.l t x ⬝ᵥ s.l t x := by
    have i := h.good.lower t hx.pos
    have b : mon (c 60) * knorm2 x ^ 2 = mon (c 60) * 2⁻¹ := by
      rw [← (eq_inv_of_mul_eq_one_right e)]
    rw [b] at i
    linarith only [cost_slack, i, h.good.psd t hx.pos]
  have z' := cost_reads.ev_lt ((h.energy ht hx).add (h.l ht hx).sq) lt
  filter_upwards [hn, z'] with _ e' l
  rw [e', one_pow, mul_one]
  exact l.le

private theorem growthG (ht : Reads t r) (hx : Sings x v) (hn : Ev (‖v‖ = 1)) :
    Ev (z.drift r v ≤ 2 * g * sigma * z.energy r v + sigma * Spool.leak * ‖v‖^2) := by
  have lt : 2 * (difZ (fun τ => s.energy τ x) t 1 + 2 * ipR (s.G t x) (f.rhs t x)) <
      2 * s.gamma * f.σ * (2 * s.energy t x) + f.σ * mon toler := by
    have i := mul_le_mul_of_nonneg_left (h.good.growth_G t hx.pos) (a:=2) zero_lt_two.le
    refine lt_of_le_of_lt i ?_
    rw [mul_add, mul_left_comm (2:K) (2 * s.gamma * f.σ),
      mul_left_comm (2:K) (f.σ * mon _), unit_sq hx hn, mul_one]
    exact add_lt_add_right (mul_lt_mul_of_pos_left leak_slack h.sigma_pos) _
  have z' := (h.drift ht hx).ev_lt
    (((((Reads.ofNat 2).mul h.growth).mul h.speed).mul (h.energy ht hx)).add
      (h.speed.mul leak_reads)) lt
  filter_upwards [hn, z'] with _ e l
  rw [e, one_pow, mul_one]
  exact l.le

private theorem growthL (ht : Reads t r) (hx : Sings x v) (hn : Ev (‖v‖ = 1)) :
    Ev (‖z.flaw r v‖ ≤ sigma * Spool.leak * ‖v‖) := by
  have p : Price 0 (knorm2 x) := (Test.of_unit hx.real hn).price hx
  have q : Price (c 72) (mon (c 72) * knorm2 x) := by
    simpa only [add_zero] using (Price.mon (c 72)).mul p
  have b : RPrice (c 72) (sigma⁻¹ • z.flaw r v) := by
    refine .vec fun i =>
      (reads_price ((h.speed.inv h.sigma_pos.ne').mul (h.flaw ht hx i))).mp ?_
    apply q.of_abs_le
    refine le_trans ?_ (le_abs_self _)
    rw [abs_mul, abs_inv, abs_of_pos h.sigma_pos, inv_mul_le_iff₀ h.sigma_pos, ← mul_assoc]
    exact h.good.growth_l t i hx.pos
  filter_upwards [hn, h.positive, b.le toler_lt] with _ e s0 y
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos s0, inv_mul_le_iff₀ s0] at y
  rwa [e, mul_one, leak_step]

private theorem bounds (hr : Ev (|r| ≤ m⁻¹)) :
    Ev (∀ x, Tune.real x → z.Bounds r x) := by
  obtain ⟨t,ht⟩ := value_time hr
  suffices Ev (∀ x, Tune.real x → ‖x‖ = 1 → z.Bounds r x) from
    this.mono (fun u _ => Spool.via_unit u)
  refine ev_forall'.mpr fun v => ev_imp.mpr fun hv => ev_imp.mpr fun hn => ?_
  obtain ⟨_,hx⟩ := (Test.of_unit hv hn).sings
  filter_upwards [h.cushion.psd, hr, hv, hn, h.lower ht hx hn,
      h.growthL ht hx hn, h.growthG ht hx hn] with _ psd hr hv hn lo l g
  refine ⟨?_, lo, l, g⟩
  rw [Spool.energy, raw_half]
  exact mul_nonneg zero_lt_two.le (psd _ hr _ hv hn)

variable [IntegrationTheory] [KIPTheory] [ArcTheory]

private theorem fitsAt (hr : Ev (|r| ≤ m⁻¹)) : Ev (z.FitsAt r) := by
  obtain ⟨t,ht⟩ := value_time hr
  have qb : 0.99 * Block.s 600 < liftFee := by unfold liftFee; price []
  have qd : 1.8 * Block.s 600 < liftFee - discFee := by unfold liftFee discFee; price []
  filter_upwards [h.bounds hr, h.positive, (h.turbine.price ht).le_M qb,
      (h.turbine.slope ht).le_M qd, (h.cushion.price h.good.toBackbone ht).rent,
      (h.cushion.price_deriv h.good.toBackbone ht).slope,
      (h.voice.price h.good.toRegister ht).rent, (h.voice.price_deriv h.good.toRegister ht).slope]
    with _ u pos b bd g gd l ld
  have pg := h.cushion.proper r
  have pb := h.turbine.proper r
  have v := Spool.both u pos.le pg.reality pb.reality (h.cushion.proper' r).reality
    (h.voice.re r) (h.voice.re' r)
  exact ⟨b, g, l, bd, gd, ld, pb, pg, h.voice.re r, h.voice.odd r, h.voice.low r,
    h.cushion.low r, h.turbine.band r, fun x => (v x).1, fun _ e => (u _ e).lower,
    fun x => (v x).2.1, fun x => (v x).2.2⟩

/-- Real secular splice certificate, on the designated long slab.
The entries of the spool are also ready for reading oscillator and
optical quantities. -/
theorem fits : Ev z.Fits := by
  have g : Ev (∀ r, |r| ≤ m⁻¹ → z.FitsAt r) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.fitsAt
  filter_upwards [g, (h.pinion.price h.good.toRegister).rent, h.root.price.rent,
      h.pinion.expands h.good.toRegister h.growth, h.root.right] with _ g a b e r
  exact ⟨h.turbine.smooth, h.cushion.smooth, h.voice.smooth, g _, a, e, b,
    fun u => (h.root.pure u).real, fun u => (h.root.pure u).odd, fun u => (h.root.pure u).low, r⟩

end Score.Rendered

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
