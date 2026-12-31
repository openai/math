module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyTelescope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A log-frequency weight

Given a starting frequency r and a sharply separated target p, we can
choose a window of log-width W around p. W tends to infinity but is
still small compared to both log N and the gap. The windows leave
sharp room for buffers: for instance the window and complement of the
doubled window are Apart.

We build an exponential test weight `tint` on this window. Our
propagation estimate will use a factorization `Tilt` for the
commutator of the generator with this test (left quantized).
We prove the key static estimate in `tilt_qt`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix FilterAll Ultra.Grow

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open scoped OpShortcut
open Rf

/-! ## Log-frequency windows -/

section

open Rf.Energy Freq Set Real

def offset (p W x : ℝ) : ℝ := (log x - log p) / W

variable {x y p r W : Hy ℝ} {b : Budget}

private theorem log_same (hx : Ev (0 < x)) (hy : Ev (0 < y)) (e : x ≐[b] y) :
    log x - log y ≲[b] 1 := by
  have u : Ev (log x - log y ≤ x/y) := filter_all _i => by
    rw [← log_div (¡hx).ne' (¡hy).ne']
    exact log_le_self (div_pos ¡hx ¡hy).le
  have v : Ev (log y - log x ≤ y/x) := filter_all _i => by
    rw [← log_div (¡hy).ne' (¡hx).ne']
    exact log_le_self (div_pos ¡hy ¡hx).le
  by_cases h : Ev (0 ≤ log x - log y)
  · ugrow [u, h, e, hy]
  · have k : Ev (0 ≤ log y - log x) :=
      (ev_not.mpr h).mono fun g => sub_nonneg.mpr (le_of_not_ge (mt sub_nonneg.mpr g))
    have t : log y - log x ≲[b] 1 := by ugrow [v, k, e, hx]
    simpa only [neg_sub] using t.neg

private theorem same_of_log (hx : Ev (0 < x)) (hy : Ev (0 < y))
    (e : Accepts b W) (d : log x - log y ≲[sharp] W) :
    x ≐[b] y := by
  have u : Ev (exp (log x - log y) = x/y) :=
    filter_all _i => by rw [exp_sub, exp_log ¡hx, exp_log ¡hy]
  have v : Ev (exp (-(log x - log y)) = y/x) :=
    filter_all _i => by rw [neg_sub, exp_sub, exp_log ¡hy, exp_log ¡hx]
  ugrow [u, v, e.growth d, e.growth d.neg, hx, hy]

/-- There's always room between separated nonzero scales. -/
theorem between (hx : Ev (x ≠ 0)) (s : x ≺[b] y) :
    ∃ z : Hy ℝ, Ev (0 < z) ∧ x ≺[b] z ∧ z ≺[b] y := by
  let z : Hy ℝ := √|x*y|
  have p : Ev (0 < z) := (hx.and s.nz).mono fun h =>
    sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero h.1 h.2))
  have e : Ev (z^2 = |x*y|) := .of_forall (sq_sqrt (abs_nonneg _))
  exact ⟨z, p, by ugrow [e, p, s, hx], by ugrow [e, p, s, hx]⟩

private theorem both (a : 1 ≺[b] x) (c : 1 ≺[b] y) :
    ∃ z : Hy ℝ, Ev (0 < z) ∧ 1 ≺[b] z ∧ z ≺[b] x ∧ z ≺[b] y := by
  by_cases h : x ≲[b] y
  · obtain ⟨z, p, i, g⟩ := between (.of_forall one_ne_zero) a
    exact ⟨z, p, i, g, g.trans_bound h⟩
  · obtain ⟨z, p, i, g⟩ := between (.of_forall one_ne_zero) c
    exact ⟨z, p, i, g.trans h, g⟩

variable [Freq]

/-- Width W is strictly between 1 and log N. -/
structure Wide (W : Hy ℝ) : Prop where
  pos : Ev (0 < W)
  broad : 1 ≺[sharp] W
  slow : W ≺[sharp] log N

/-- W is also small compared to the log gap in question. -/
def Gap (r p W : Hy ℝ) : Prop := W ≺[sharp] log r - log p

theorem find_window [Later] (hr : Ev (0 < r)) (hp : Ev (0 < p))
    (sep : ¬ r ≐[sharp] p) :
    ∃ W : Hy ℝ, Wide W ∧ Gap r p W := by
  have l : 1 ≺[sharp] log N := by
    intro b
    apply (Freq.huge.one_strict.antitone sharp_le)
    exact (same_of_log Freq.huge.pos (.of_forall zero_lt_one)
      accepts_one (by simpa only [log_one, sub_zero] using b)).1
  obtain ⟨W, pos, b, s, g⟩ := both l (fun e => sep (same_of_log hr hp accepts_one e))
  exact ⟨W, ⟨pos, b, s⟩, g⟩

theorem Wide.grow (w : Wide W) {c : ℝ} (hc : 0 < c) :
    Wide (c*W) where
  pos := w.pos.mono fun p => mul_pos hc p
  broad := by ugrow [w.broad, show Ev (0 < c) from .of_forall hc]
  slow := by ugrow [w.slow]

omit [Freq] in
theorem Gap.grow (h : Gap r p W) (c : ℝ) :
    Gap r p (c*W) := by
  unfold Gap at *
  ugrow [h]

namespace Wide

/-- Effective cost per differentiation of the exponential. -/
def slope (W : Hy ℝ) : Hy ℝ := log N / W

theorem slope_low (w : Wide W) : 1 ≲[sharp] slope W := by
  unfold slope
  ugrow [w.slow, w.pos]

theorem labor [Later] (w : Wide W) : Accepts subpow (slope W) := by
  apply accepts_sub
  unfold slope
  ugrow [w.broad, w.slow]

/-- Can always move to a slightly wider window when replacing an
argument by one of the same sharp order. -/
private theorem nest (w : Wide W) (hx : Ev (0 < x)) (hy : Ev (0 < y))
    (s : x ≐[sharp] y)
    {a c : ℝ} (h : a < c) (i : Ev (|offset p W x| ≤ a)) :
    Ev (|offset p W y| ≤ c) := by
  have t : (log y - log x)/W ≺[sharp] c - a :=
    by ugrow [log_same hy hx s.symm, w.broad, show Ev (0 < c - a) from .of_forall (sub_pos.mpr h)]
  exact filter_all _i => by
    have u := (¡(t.strict.lt)).le
    rw [abs_of_pos (sub_pos.mpr h)] at u
    have k := (abs_add_le _ _).trans (add_le_add u ¡i)
    rw [offset, ← add_div, sub_add_sub_cancel, sub_add_cancel] at k
    exact k

private theorem offset_log (w : Wide W) {a : ℝ}
    (i : Ev (|offset p W x| ≤ a)) :
    log x - log p ≲[sharp] W := by
  have j : (log x - log p)/W ≲[sharp] 1 :=
    .trans (.of_abs_le (i.mono fun q => q.trans (le_abs_self _))) (.const _)
  ugrow [j, w.pos]

end Wide

variable {I : Type}

/-- Window of lattice frequencies. Last argument measures width in
units of W. -/
def win (p W a : ℝ) : Set (Port I) := {i | |offset p W (mass i)| ≤ a}

omit [Freq] in section

theorem win_finite [Fintype I] (p W a : ℝ) (hw : 0 < W) :
    (win (I := I) p W a).Finite := by
  apply (finite_fball (exp (a*W + log p))).subset
  intro i hi
  change mass i ≤ _
  exact (log_le_iff_le_exp (mass_pos i)).mp
    (sub_le_iff_le_add.mp ((div_le_iff₀ hw).mp (le_of_abs_le hi)))

theorem win_grow (p W : ℝ) {c : ℝ} (hc : 0 < c) :
    win (I := I) p (c*W) 1 = win p W c := by
  ext i
  change |offset _ _ _| ≤ 1 ↔ _
  rw [offset, mul_comm, ← div_div, abs_div, abs_of_pos hc, div_le_one hc]
  rfl

theorem win_self (i : Port I) (W : ℝ) : i ∈ win (mass i) W 1 :=
  show |offset _ _ _| ≤ 1 by simp only [offset, sub_self, zero_div, abs_zero]; exact zero_le_one

end

namespace Wide

theorem apart (w : Wide W) (p : Hy ℝ) {a c : ℝ} (h : a < c) :
    Apart (win (I := I) p W a) (win (I := I) p W c)ᶜ :=
  fun _ _ hi hj s => ev_not.mp hj
    (w.nest (.of_forall (mass_pos _)) (.of_forall (mass_pos _)) s h hi)

theorem outside (w : Wide W) {i : Hy (Port I)} (h : Gap (mass i) p W) (a : ℝ) :
    Ev (i ∉ win p W a) :=
  ev_not.mpr (fun e => h (w.offset_log e))

end Wide

/-- Target at positive-power frequency. -/
structure High (p : Hy ℝ) : Prop where
  pos : Ev (0 < p)
  tall : 1 ≺ₛ p

theorem Wide.tall [Later] (w : Wide W) (e : High p) (a : ℝ) :
    Tall (win (I := I) p W a) p :=
  ⟨e.tall, fun _ i => (same_of_log (.of_forall (mass_pos _)) e.pos
    (accepts_sub w.slow) (w.offset_log i)).2⟩

end

/-!
## Exponential weight symbol

Using a reference length γ comparable to frequency, put
`a1 = exp(log(N) (bump((log γ - log p)/W) - 1))`.
First derivatives have a factor of a1 itself times log(N)/W times
a sharply bounded symbol. We test against the symbol a1 minus
its outside value (N⁻¹).
-/

section

open Freq Real Set
open scoped ContDiff Topology

/-- A bump with a plateau. -/
def shade (x : ℝ) := smoothTransition (10 - x^2)

private theorem shade_cd : ContDiff ℝ ∞ shade :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem shade_one {x : ℝ} (h : |x| ≤ 3) : shade x = 1 :=
  smoothTransition.one_of_one_le (le_sub_comm.mpr (by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)))

private theorem shade_zero {x : ℝ} (h : 4 ≤ |x|) : shade x = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr (by
    rw [← sq_abs]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 2)))

private theorem shade_cp : HasCompactSupport shade :=
  .of_support_subset_isCompact (isCompact_Icc (a := -4) (b := 4)) (fun _ h =>
    abs_le.mp (le_of_not_gt (fun e => h (shade_zero e.le))))

section Jet

variable {b : Budget}

private theorem jet_cp {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f) (cp : HasCompactSupport f)
    (x : Hy ℝ) :
    AllJetAt b 1 f x := by
  by_cases h : Ev (x ∈ tsupport f)
  · exact .of_compact cp (fun _ _ => s.contDiffAt) h
  exact AllJetAt.zero.congr ((ev_not.mpr h).mono fun n => notMem_tsupport_iff_eventuallyEq.mp n)

private theorem jet_exp {x : Hy ℝ} (h : Ev (x ≤ 0)) : AllJetAt b 1 exp x := by
  have low : exp x ≲[b] 1 := .of_le (.of_forall (exp_pos _).le)
    (h.mono fun e => exp_le_one_iff.mpr e)
  have j : AllJetAt b 1 exp (-x+x) := .of_compact isCompact_singleton
    (fun _ _ => contDiff_exp.contDiffAt) (.of_forall (neg_add_cancel _))
  simpa only [smul_eq_mul, one_mul, ← exp_add, add_neg_cancel_left] using
    (j.comp_add_left (-x)).const_smul low

private theorem centered {f : Hy (PS 3 → ℝ)} {W : Hy ℝ}
    (low : W⁻¹ ≲[b] 1) (hf : AllJetAt b (f 0) f 0) (pos : Ev (∀ z, 0 < f z)) (p : Hy ℝ) :
    AllJetAt b 1 (fun z => offset p W (f z) - offset p W (f 0)) 0 := by
  have ratio : AllJetAt b 1 (fun z => (f 0)⁻¹ • f z) 0 :=
    (hf.const_smul .rfl).mono (.of_ev_eq (pos.mono fun h => inv_mul_cancel₀ (h 0).ne'))
  have lg : AllJetAt b 1 log ((f 0)⁻¹ • f 0) :=
    .of_compact (isCompact_singleton (x := 1))
      (by rintro _ rfl; exact contDiffAt_id.log one_ne_zero)
      (pos.mono fun h => inv_mul_cancel₀ (h 0).ne')
  have j := (ratio.comp_left lg).const_smul low
  rw [one_mul] at j
  refine j.congr (pos.mono fun h => Filter.Eventually.of_forall fun z => ?_)
  simp only [offset]
  rw [← sub_div, sub_sub_sub_cancel_right, smul_eq_mul,
    smul_eq_mul, ← div_eq_inv_mul, ← div_eq_inv_mul, log_div (h z).ne' (h 0).ne']

end Jet

/-- Positive symbol of order one, comparable to frequency. -/
structure Length (γ : Hy (PS 3 → ℝ)) : Prop where
  pos : Ev (∀ z, 0 < γ z)
  same (z : Hy (PS 3)) : γ z ≐[sharp] brk z.2
  sym : Symb sharp 1 0 1 γ

variable {γ : Hy (PS 3 → ℝ)}

private theorem Length.inv (l : Length γ) :
    Symb sharp 1 0 (-1) (fun z => (γ z)⁻¹) := by
  simpa only [one_mul, Real.rpow_neg_one] using l.sym.rpow
    (fun z _ => l.pos.mono fun h => h z)
    (fun z _ => by simpa only [Real.rpow_one] using (l.same z).2) (-1)

variable [Freq] {W : Hy ℝ}

private theorem outer_sym (l : Length γ) (p : Hy ℝ) (w : Wide W) {f : ℝ → ℝ}
    (s : ContDiff ℝ ∞ f) (cp : HasCompactSupport f) :
    Symb sharp 1 0 0 (fun z => f (offset p W (γ z))) := by
  constructor
  · exact fun _ => l.sym.per.mono fun h ξ x k => congrArg (fun y => f (offset p W y)) (h ξ x k)
  · intro z _ k _
    simp only [Real.rpow_zero]
    refine AllJetAt.comp_centered (f := fun h => offset p W (γ (symZoom 1 0 z h)))
      (jet_cp s cp _) ?_ k
    apply centered (by ugrow [w.broad]) _ (l.pos.mono fun h _ => h _)
    exact (l.sym.allJet z).mono (by simpa only [Real.rpow_one, symZoom_zero] using (l.same z).2)

/-- Weight as a function of length (shifted to be zero outside the window). -/
def glint (n p W x : ℝ) : ℝ :=
  exp (log n * (shade (offset p W x) - 1)) - n⁻¹

private theorem glint_sym [Later] (l : Length γ) (p : Hy ℝ) (w : Wide W) :
    Symb subpow 1 0 0 (fun z => glint N p W (γ z)) := by
  have s : Symb subpow 1 0 0 (fun z => log N * (shade (offset p W (γ z)) - 1)) :=
    (((outer_sym l p w shade_cd shade_cp).mono_budget sharp_le).sub
      (.const 1)).const_smul_of_bound (r := log N) (.abs Freq.huge.log_subpow)
  refine (s.post (g := exp) ?_).sub (.const_bound (w := N⁻¹) (.abs ?_))
  · intro z _ j _
    simp only [Real.rpow_zero]
    exact jet_exp (Freq.huge.log.pos.mono fun h => mul_nonpos_of_nonneg_of_nonpos h.le
      (sub_nonpos.mpr (smoothTransition.le_one _))) j
  · ugrow [Freq.huge.one_strict]

/-- Window test symbol. -/
def tint (γ : Hy (PS 3 → ℝ)) (p W : Hy ℝ) : Hy (PS 3 → ℂ) :=
  fun z => glint N p W (γ z)

theorem tint_sym [Later] (l : Length γ) (p : Hy ℝ) (w : Wide W) :
    Symb subpow 1 0 0 (tint γ p W) :=
  (glint_sym l p w).map Complex.ofRealCLM

private def press (p W x : ℝ) : ℝ := deriv shade (offset p W x) * x⁻¹

omit [Freq] in
private theorem glint_d (n p W : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (glint n p W)
      ((log n / W) * (glint n p W x + n⁻¹) * press p W x) x := by
  have o : HasDerivAt (offset p W) (x⁻¹/W) x :=
    ((hasDerivAt_log hx.ne').sub_const (log p)).div_const W
  have s := (shade_cd.differentiable (by simp) _).hasDerivAt.comp x o
  have e := (((s.sub_const 1).const_mul (log n)).exp).sub_const n⁻¹
  rw [glint, sub_add_cancel, press, mul_comm (log n / W), mul_assoc, div_mul_eq_mul_div,
      mul_div_assoc, mul_div_assoc]
  exact e

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Freq] in
private theorem glint_grad (a : E) (n p W : ℝ)
    (g : PS 3 → ℝ) (z : PS 3) (pos : 0 < g z) (d : DifferentiableAt ℝ g z) (v : PS 3) :
    fderiv ℝ (fun y => glint n p W (g y) • a) z v =
      (log n/W * (glint n p W (g z) + n⁻¹) * press p W (g z)) •
      fderiv ℝ (fun y => g y • a) z v := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ a
  change fderiv ℝ (L ∘ (glint n p W ∘ g)) z v = _ • fderiv ℝ (L ∘ g) z v
  rw [(L.hasFDerivAt.comp z ((glint_d n p W pos).comp_hasFDerivAt z d.hasFDerivAt)).fderiv,
      (L.hasFDerivAt.comp z d.hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply, smul_apply, map_smul, ContinuousLinearMap.comp_apply]

end

private theorem press_sym (l : Length γ) (p : Hy ℝ) (w : Wide W) :
    Symb sharp 1 0 (-1) (fun z => press p W (γ z)) :=
  let s := outer_sym l p w (contDiff_infty_iff_deriv.mp shade_cd).2 shade_cp.deriv
  (s.mul l.inv).cong_order (zero_add _)

variable {I : Type}

theorem tint_core (l : Length γ) (p : Hy ℝ) (w : Wide W) :
    Ev (∀ i : Port I, i ∈ win p W 2 → ∀ x,
      tint γ p W (x, freq i.1) = ((1 - N⁻¹ : ℝ) : ℂ)) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun h => ev_forall.mpr fun x => ?_
  have g := w.nest (.of_forall (brk_pos _)) (l.pos.mono fun e => e _)
    (l.same (x, freq i.1)).symm (by norm_num : (2:ℝ) < 3) h
  exact g.mono fun e => by
    simp only [tint, glint, shade_one e, sub_self, mul_zero, exp_zero]

theorem tint_blank (l : Length γ) (p : Hy ℝ) (w : Wide W) :
    Ev (∀ i : Port I, i ∉ win p W 5 → ∀ x, tint γ p W (x, freq i.1) = 0) := by
  refine ev_forall.mpr fun i => ev_imp.mpr fun h => ev_forall.mpr fun x => ?_
  have g : Ev (¬ |offset p W (γ (x, freq i.1))| ≤ 4) := ev_not.mpr (fun e =>
    ev_not.mp h (w.nest (l.pos.mono fun j => j _) (.of_forall (brk_pos _))
      (l.same (x, freq i.1)) (by norm_num : (4:ℝ) < 5) e))
  exact filter_all _i => by
    simp only [tint, glint, shade_zero (le_of_not_ge ¡g), zero_sub, mul_neg_one,
      exp_neg, exp_log ¡Freq.huge.pos, sub_self, Complex.ofReal_zero]

end

/-!
## Factorization of the weight commutator

The leading term of the commutator with the exponential test factors
through the unshifted exponential. The other factor costs O(log(N)/W) on L².
We allow errors either of lower order or small as L² operators.
-/

section

open Freq Wide

variable {I : Type} [Fintype I]

/-- Commutator estimate needed to propagate log windows.

`Q` = quantized tint. For testing a generator `U`,
`[Q, U] = B • (Q + 1/N) + E + F`, where B costs O(slope)
on L², E costs essentially `f` on L², F is of order -1.
(The • in this display denotes operator composition.) -/
def Tilt [Freq] (γ : Hy (PS 3 → ℝ)) (f : Hy ℝ) (U : Hy (FOp 3 I I)) : Prop :=
  ∀ (p W : Hy ℝ), Wide W →
    let q : Hy (PS 3 → ℂ) := tint γ p W
    ∃ B E : Hy (FOp 3 I I),
      OBd sharp 1 1 B (slope W) ∧
      OBd subpow 1 1 E f ∧
      OrdOp subpow (-1) (kick q U - (B ∘ₗ (test I q + N⁻¹ • LinearMap.id)) - E)

section
variable [Freq]
variable {γ : Hy (PS 3 → ℝ)} {f : Hy ℝ} {U V : Hy (FOp 3 I I)}

theorem Tilt.add (a : Tilt γ f U) (b : Tilt γ f V) : Tilt γ f (U+V) := by
  intro p W h
  obtain ⟨_, _, c, d, x⟩ := a p W h
  obtain ⟨_, _, e, g, y⟩ := b p W h
  refine ⟨_, _, c.add e, d.add g, (x.add y).congr (.of_forall ?_)⟩
  intro
  rw [map_add, LinearMap.add_comp, add_sub_add_comm, add_sub_add_comm]

theorem Tilt.lower (h : ∀ p W : Hy ℝ, Wide W → OrdOp subpow (-1) (kick (tint γ p W) U)) :
    Tilt γ f U :=
  fun p W w => ⟨0, 0, .zero, .zero,
    (h p W w).congr (.of_forall (by intro; rw [LinearMap.zero_comp, sub_zero, sub_zero]))⟩

theorem Tilt.small (h : ∀ p W : Hy ℝ, Wide W →
    OBd subpow 1 1 (kick (tint γ p W) U) f) : Tilt γ f U :=
  fun p W w => ⟨0, _, .zero, h p W w,
    OrdOp.zero.congr (.of_forall (by intro; rw [LinearMap.zero_comp, sub_zero, sub_self]))⟩

end

section

/-- Antisymmetrized first product term (left quantization). -/
private def first (a c : MSym 3 I I) : MSym 3 I I :=
  mixTerm (.comp 0 0 0) 1 a c - mixTerm (.comp 0 0 0) 1 c a

private theorem first_matches {a b : MSym 3 I I} {z : PS 3} {r : ℝ}
    (h : ∀ v, fderiv ℝ a z v = r • fderiv ℝ b z v)
    (c : MSym 3 I I) :
    first a c z = r • first b c z := by
  simp only [first, Pi.sub_apply, mixTerm_one, mixD, Mix.comp, sub_zero, neg_zero,
    Complex.ofReal_zero, zero_div, zero_smul, zero_add, add_zero, smul_sub, Finset.smul_sum]
  simp only [pξ, px, h, smul_mul_assoc, mul_smul_comm, smul_comm _ r]

private theorem first_sym {a c : Hy (MSym 3 I I)} (h : Symb sharp 1 0 1 a)
    (g : Symb sharp 1 0 1 c) : Symb sharp 1 0 1 (first a c) :=
  ((h.mixTerm g _ 1).sub (g.mixTerm h _ 1)).cong_order (by norm_num)

variable [QTAPI]

private theorem first_quant {b : Budget} {a c : Hy (MSym 3 I I)}
    (ha : Symb b 1 0 0 a) (hc : Symb b 1 0 1 c) (comm : Ev (∀ z, a z * c z = c z * a z)) :
    OrdOp b (-1) ((qt 0 a ∘ₗ qt 0 c) - (qt 0 c ∘ₗ qt 0 a) - qt 0 (first a c)) := by
  have x := (QTAPI.qt_comp ha hc .standard 0 0 0 2).cong_order (l := -1) (by norm_num)
  have y := (QTAPI.qt_comp hc ha .standard 0 0 0 2).cong_order (l := -1) (by norm_num)
  refine (x.sub y).congr (comm.mono fun e => ?_)
  rw [sub_sub_sub_comm, ← map_sub, Finset.sum_range_succ _ 1, Finset.sum_range_one,
    Finset.sum_range_succ _ 1, Finset.sum_range_one,
    mixTerm_zero, mixTerm_zero, funext e, add_sub_add_left_eq_sub, first]

end

variable [Freq] {γ : Hy (PS 3 → ℝ)} {a : Hy (MSym 3 I I)}

/-- Symbolic factorization, using proportionality of the weight gradient
to the length gradient. The proportionality factor carries the weight
itself, before the constant shift (`glint_grad`). -/
private theorem factor [DecidableEq I] (l : Length γ) (p W : Hy ℝ) (w : Wide W)
    (h : Symb sharp 1 0 1 a) :
    ∃ b : Hy (MSym 3 I I), Symb sharp 1 0 0 b ∧
      Ev (∀ z, first (fun y => tint γ p W y • 1) a z =
        (slope W • b z) * (tint γ p W z • 1 + N⁻¹ • (1 : Matrix I I ℂ))) := by
  have c : Symb sharp 1 0 1 (fun z => γ z • (1 : Matrix I I ℂ)) :=
    ((l.sym.smul .matrix_one).cong_order (add_zero _))
  refine ⟨_, ((press_sym l p w).smul (first_sym c h)).cong_order (neg_add_cancel 1), ?_⟩
  have cd : Ev (Differentiable ℝ γ) :=
    (l.sym.cd (le_top (a := 1))).mono fun h => h.differentiable (by simp)
  exact filter_all _i => fun z => by
    simp only [tint, Complex.coe_smul, Wide.slope]
    rw [first_matches (glint_grad _ _ _ _ _ _ ((¡l.pos) z) ((¡cd) z)), ← add_smul,
      Matrix.smul_mul, Matrix.mul_smul, mul_one, mul_smul, mul_smul]

variable [Later] [QTAPI]

omit [Freq] [Later] in
private theorem cost {b : Hy (MSym 3 I I)} (h : Symb sharp 1 0 0 b) (r : Hy ℝ) :
    OBd sharp 1 1 (qt 0 (r • b)) r := by
  simpa only [zero_add, vsob_zero, mul_one, LinearMap.map_smul_of_tower] using
    ((h.qt_order .standard 0).bd 0).rsmul (.refl r)

/-- Factorization of the principal commutator. -/
theorem tilt_qt (l : Length γ) (h : Symb sharp 1 0 1 a) (f : Hy ℝ) :
    Tilt γ f (qt 0 a) := by
  classical
  intro p W w
  obtain ⟨b, s, e⟩ := factor l p W w h
  refine ⟨_, 0, cost s _, .zero, ?_⟩
  simp only [kick_eq, test, shell_eq, sub_zero]
  have q : Symb subpow 1 0 0 (fun z => tint γ p W z • (1 : Matrix I I ℂ)) :=
    ((tint_sym l p w).smul .matrix_one).cong_order (zero_add _)
  have d := first_quant q (h.mono_budget sharp_le)
    (.of_forall (by intro _ _; rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]))
  have b₀ := (s.mono_budget sharp_le).const_smul_of_bound (r := slope W) (.abs w.labor.bound)
  have inv : Symb subpow 1 0 0 (N⁻¹ • (1 : MSym 3 I I)) :=
    .const_smul_of_bound .matrix_one (.abs (by ugrow [Freq.huge.one_strict]))
  have g := (b₀.qt_comp1 (q.add inv) .standard 0 0 0).cong_order (l := -1) (by norm_num)
  refine (d.sub g).congr (e.mono fun z => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply]
  rw [funext z, sub_sub_sub_cancel_right, map_add, LinearMap.map_smul_of_tower _ N⁻¹, qt_one]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power
