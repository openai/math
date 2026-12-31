module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootProofFormPow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Plateau quadratic work

This file establishes the bilinear work estimates used above the seam.
The bilinear form here is the one in pair variables obtained by
pulling the effective local coefficient back.

* On the `red` region (above bootstrap but can be below the seam),
  we can balance the Hessian at low cost on the frames, by using
  the gain of a derivative on connection rows.
* On weak data, the balanced frame thus costs little in temporal
  `H^(-1/2)`; its clock commutators cost little even in `H^(1/2)`.
  The weak norm charges the wave part for a half derivative more,
  and the wave column of injection indeed costs that half.
* The local coefficient preserves high pitch; therefore on the
  `red` region it retains its sharp small price on `H^(-1/2)`.

This lets us test on elliptic data, and also control quadratic
work on data paired with a variation of themselves: chirped
and multiplied by a clock. This latter estimate is the skew-defect
estimate and is bilinear in the *weak* cost (we cannot afford
to lose even fractional derivatives from the weak costs here).

## Effective coefficient for the plateau comparison

In comparing actual work with work on slices, we'll have to treat
a physical-space Hessian at a proxy background. It's essential
to recover *sharp* estimates even though frequencies can be high.

Here we establish the required properties of this effective
coefficient by physical-space bounds and temporal striping.
Lowpass the actual background in time; the resulting coefficient,
balanced on connection slots on the target pane and localized with
an extra shutter, acts with small `L²` cost. All the multipliers
we're interested in have narrow temporal stripe, modulo negligible
operator errors. We keep track of that slot by slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Auction

section
open scoped Extensions.Matrix
open Ultra Micro RM Years Action
open MeasureTheory
open scoped Matrix.Norms.Elementwise Years.TimePrice
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

/-! ## Thresholds above bootstrap and below the seam -/

section
variable [Request] [Design] [Moment]

def dew : ℝ := N ^ (-0.9 * kap)
def tollage : ℝ := N ^ b

variable [Tempo] [Horizon]

def gray (i : Pane) : ℝ := P (mark i) * N ^ (-0.1 * b)
def red (i : Pane) : ℝ := P (mark i) * N ^ (-0.08 * b)

theorem gray_pos (i : Pane) : 0 < gray i :=
  mul_pos (P_pos _) (Real.rpow_pos_of_pos N_pos _)

theorem red_pos (i : Pane) : 0 < red i :=
  mul_pos (P_pos _) (Real.rpow_pos_of_pos N_pos _)

end

section
variable [Request] [Design] [Scene]

theorem dew_poly : dew ≐[coarse] 1 := by unfold dew N; price [coarse_m]
theorem tollage_poly : tollage ≐[coarse] 1 := by unfold tollage N; price [coarse_m]
theorem dew_small : dew ≲[faint] 1 := by unfold dew; price []
theorem tollage_large : 1 ≲[faint] tollage := by unfold tollage; price []

variable [Pace] [Span] (i : HPane)

theorem boot_gray : bootP (mark i) ≺[faint] gray i := by
  unfold bootP gray
  price [faint_m]

theorem gray_red : gray i ≺[faint] red i := by
  unfold gray red
  price [faint_m]

theorem red_seam (u : Slide) : red i ≺[faint] seam u (mark i) := by
  unfold red seam
  price [u.property.1, faint_m]

theorem grayP : P (mark i) / gray i ≲[faint] tollage := by
  unfold gray tollage
  price []

variable [Timing] [GoodSpan]

theorem gray_large : 1 ≺[faint] gray i := by
  unfold gray
  price [faint_m, Timing.P_lower (mark i)]

theorem red_large : 1 ≺[faint] red i := by aprice [gray_large i, gray_red i]

theorem gray_poly : gray i ≐[coarse] 1 := by
  unfold gray
  price [coarse_m, Timing.P_lower (mark i), Timing.P_upper (mark i)]

theorem red_poly : red i ≐[coarse] 1 := by
  unfold red
  price [coarse_m, Timing.P_lower (mark i), Timing.P_upper (mark i)]

theorem P_large (t : Hy ℝ) : 1 ≲[faint] P t := by price [Timing.P_lower t]

end

/-! ## Pixels -/

section
variable [HPeriod] [BaseAPI] {I : Type} [Fintype I] {b : Budget} {A : Hy ℝ}

private theorem scalar_bound {f : Hy (ESU → ℂ)}
    (h : Ev (MemLp f ⊤ cylVol)) (hb : ∀ p : Hy ESU, ‖f p‖ ≲[b] A) :
    OMB b 1 1 (scalarOp (I := I) f) A := by
  obtain ⟨C, hc, -, he⟩ := b.uniform (fun _ => True)
    (fun p => ‖f p‖) (fun _ => A) (fun p _ => hb p)
  refine ⟨C * |A|, ?_, by aprice [hc]⟩
  filter_upwards [h, he] with _ hm he
  exact mbd_scalarOp hm.aestronglyMeasurable (.of_forall fun p => le_trans (le_abs_self _) (he p trivial))

end

section
variable [Request] [Design] [Scene] {I J : Type} [Fintype I] [Fintype J] [RoughAPI]

theorem Flank.of_zero {p A : Hy ℝ} {m : ℝ} {j k : Lane} {T : Hy (COp I J)}
    (hp : 1 ≺[faint] p) (hA : A ≲[coarse] 1) (h : Rough faint A m j k T) (hm : m ≤ 0) :
    Flank p 1 1 T := by
  simpa only [Lane.wt_zero] using
    Flank.of_rough hp hA h (show 0 + m ≤ 0 by rwa [zero_add])

end

local notation "Ph" => Ix.Phase
local notation "PhMat" => Matrix Ix.Phase Ix.Phase ℂ

section
variable [Request] [Design] [Scene] [Pace] [Span]

/-- `f` is priced near the mark. Everywhere else it's bounded by a polynomial.
In addition it respects temporal stripes modulo negligible error. -/
structure Pixel (i : HPane) (A : Hy ℝ) (f : Hy (ESU → ℂ)) : Prop where
  per : Ev (Per f)
  mem : Ev (MemLp f ⊤ cylVol)
  flank : Flank (gray i) 1 1 (scalarOp (I := Ph) f)
  crude (p : Hy ESU) : ‖f p‖ ≲[coarse] 1
  bill (p : Hy ESU) (hp : Ev (arc p.1 (mark i) ≤ 2 * d⁻¹)) : ‖f p‖ ≲[faint] A

namespace Pixel

variable {i : HPane} {A B : Hy ℝ} {f g : Hy (ESU → ℂ)}

theorem mono (h : Pixel i A f) (hA : A ≲[faint] B) : Pixel i B f :=
  { h with bill p hp := (h.bill p hp).trans hA }

theorem add (hf : Pixel i A f) (hg : Pixel i A g) : Pixel i A (fun p => f p + g p) where
  per := filter_all _ => Per.add ¡hf.per ¡hg.per
  mem := filter_all _ => MemLp.add ¡hf.mem ¡hg.mem
  flank := (hf.flank.add hg.flank).congr (.of_forall (map_add (scalarOp (I := Ph)) f g).symm)
  crude p := (hf.crude p).norm_add (hg.crude p)
  bill p hp := (hf.bill p hp).norm_add (hg.bill p hp)

section
variable [BaseAPI]

theorem mul (hf : Pixel i A f) (hg : Pixel i B g) :
    Pixel i (A * B) (fun p => f p * g p) where
  per := filter_all _ => fun p => congrArg₂ _ ((¡hf.per) p) ((¡hg.per) p)
  mem := filter_all _ => (¡hf.mem).fun_mul ¡hg.mem
  flank := (hf.flank.mul hg.flank).congr <|
    filter_all _ => scalarOp_mul_scalarOp
      ((¡hf.mem).mono_exponent le_top) ((¡hg.mem).mono_exponent le_top)
  crude p := by simp only [norm_mul]; aprice [hf.crude p, hg.crude p]
  bill p hp := by simp only [norm_mul]; exact (hf.bill p hp).mul (hg.bill p hp)

theorem const {c : Hy ℂ} (h : ‖c‖ ≲[faint] A) (hb : ‖c‖ ≲[coarse] 1) :
    Pixel i A (fun _ => c) := by
  have hm : Ev (MemLp (fun _ => c) ⊤ cylVol) := .of_forall (memLp_const _)
  refine ⟨.of_forall (fun _ => rfl), hm,
    Stripe.flank ?_ (scalar_bound hm (fun _ => hb)), fun _ => hb, fun _ _ => h⟩
  refine ⟨0, by aprice [], .of_forall fun q r hqr => ?_⟩
  have : q = r := by
    by_contra ne
    apply hqr
    dsimp only
    rw [scalarOp_const, MatOp.smul_get, MatOp.one_get, unit_apply, ite_eq_right ne, smul_zero]
  simp only [this, sub_self, abs_zero, le_refl]

theorem small (c : ℂ) : Pixel i 1 (fun _ => c) :=
  const (by aprice []) (by aprice [])

theorem sum {ι : Type} {s : Finset ι} {f : Hy (ι → ESU → ℂ)}
    (h : ∀ j, Pixel i A (f j)) : Pixel i A (fun p => ∑ j ∈ s, f j p) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact const (by simp only [norm_zero]; aprice []) (by aprice [])
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end

variable [Timing] [GoodSpan] [RoughAPI]

theorem twoSided (h : TwoSided 1 f) : Pixel i 1 f where
  per := h.per
  mem := h.memLp
  flank := Flank.of_zero (gray_large i) (by aprice [])
    (h.rough.mono_budget (Budget.base_le _)) le_rfl
  crude p := by aprice [h.bound p]
  bill p _ := by aprice [h.bound p]

variable [GalaxyAPI]

theorem wide : Pixel i 1 (fun p => WideFn i p.1) where
  per := (coeff_WideFn faint i).per
  mem := (coeff_WideFn faint i).memLp
  flank := Flank.of_zero (gray_large i) (by aprice []) ((smooth_Wide faint i).tt le_rfl) le_rfl
  crude p := (coeff_WideFn coarse i).val p
  bill p _ := (coeff_WideFn faint i).val p

theorem shutter [BrightSky] (h : Pixel i A f) (hA : 1 ≲[coarse] A) (p : Hy ESU) :
    ‖(WideFn i p.1 : ℂ) * f p‖ ≲[faint] A := by
  simp only [norm_mul]
  by_cases hp : Ev (arc p.1 (mark i) ≤ 2 * d⁻¹)
  · aprice [h.bill p hp, wide.bill p hp]
  have hp' : Ev (2 * d⁻¹ ≤ arc p.1 (mark i)) := by aprice [hp]
  have tail : WideFn i p.1 ≺[coarse] 1 := by
    simpa only [iteratedDeriv_zero] using WideFn_tail 0 hp'
  simp only [Complex.norm_real]
  aprice [tail, h.crude p, hA, faint_le]

end Pixel

/-! ## Lifting pixels to matrices -/

/-- Matrix-valued multiplier. -/
structure Film (b : Budget) (i : HPane) (A : Hy ℝ) (C : Hy (ESU → PhMat)) : Prop where
  per : Ev (Per C)
  mem : Ev (MemLp C ⊤ cylVol)
  flank : Flank (gray i) 1 1 (matrixOp C)
  bill : OMB b 1 1 (matrixOp C) A

namespace Film
variable {b : Budget} {i : HPane} {A B : Hy ℝ} {C D : Hy (ESU → PhMat)}

theorem zero : Film b i A (fun _ => 0) := by
  have hf : Stripe (I := Ph) (J := Ph) (gray i) 0 :=
    ⟨0, by aprice [], .of_forall fun _ _ h => (h rfl).elim⟩
  have e : Ev (0 = matrixOp (0 : ESU → PhMat)) := .of_forall (map_zero _).symm
  exact ⟨.of_forall (fun _ => rfl), .of_forall (memLp_const _),
    (hf.flank RMB.zero).congr e, RMB.zero.congr e⟩

theorem add (h : Film b i A C) (g : Film b i A D) :
    Film b i A (fun p => C p + D p) := by
  have e : Ev (matrixOp C + matrixOp D = matrixOp (C + D)) :=
    .of_forall (map_add ..).symm
  exact ⟨filter_all _ => Per.add ¡h.per ¡g.per, filter_all _ => MemLp.add ¡h.mem ¡g.mem,
    (h.flank.add g.flank).congr e, (h.bill.add g.bill).congr e⟩

theorem sum {ι : Type} {s : Finset ι} {f : Hy (ι → ESU → PhMat)}
    (h : ∀ j, Film b i A (f j)) : Film b i A (fun p => ∑ j ∈ s, f j p) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

variable [BaseAPI]

theorem lift (M : PhMat) {f : Hy (ESU → ℂ)} (hf : Pixel i A f)
    (hb : ∀ p : Hy ESU, ‖f p‖ ≲[b] B) : Film b i B (fun p => f p • M) := by
  have mem : Ev (MemLp (fun _ => M) ⊤ cylVol) := .of_forall (memLp_const _)
  have stripe : Stripe (gray i) (matrixOp (fun _ => M)) := by
    refine ⟨0, by aprice [], .of_forall ?_⟩
    rintro _ ⟨q, k⟩ ⟨r, l⟩ h
    dsimp only at h ⊢
    by_cases e : q = r
    · simp [e]
    rw [matrixOp_const, MatOp.mmul_get, unit_apply, ite_eq_right e, mul_zero] at h
    exact False.elim (h rfl)
  have cost (b : Budget) : OMB b 1 1 (matrixOp (fun _ => M)) 1 :=
    ⟨_, filter_all _ => mbd_matrixOp (¡mem).aestronglyMeasurable (.of_forall fun _ => le_rfl), by aprice []⟩
  have e : Ev (scalarOp f ⊚ matrixOp (fun _ => M) = matrixOp (fun p => f p • M)) :=
    filter_all _ => scalarOp_mul_matrixOp
      ((¡hf.mem).mono_exponent le_top) ((¡mem).mono_exponent le_top)
  exact {
    per := filter_all _ => fun p => congrArg (· • M) ((¡hf.per) p)
    mem := filter_all _ => (¡hf.mem).smul ¡mem
    flank := (hf.flank.mul (stripe.flank (cost _))).congr e
    bill := (((scalar_bound hf.mem hb).mul (cost b)).congr e).trans (by aprice [])
  }

theorem of_pixel
    (h : ∀ k l, ∃ A, Pixel i A (fun p => C p k l))
    (hb : ∀ k l (p : Hy ESU), ‖C p k l‖ ≲[b] B) :
    Film b i B C := by
  classical
  have e : @C = fun [UIdx] p => ∑ k, ∑ l, C p k l • Matrix.single k l (1 : ℂ) := by
    funext _ p
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (C p)
  rw [e]
  refine sum fun k => sum fun l => ?_
  obtain ⟨A, hf⟩ := h k l
  exact lift _ hf (hb k l)

end Film

/-! ## Paying for the connection rows -/

/-- Per-row boost on the pane. -/
def boost [UIdx] (i : Pane) : Ph → ℝ
  | .inl _ => P (mark i)
  | .inr _ => 1

theorem boost_pos [UIdx] (i : Pane) (k : Ph) : 0 < boost i k := by
  cases k
  · exact P_pos _
  · exact one_pos

def balance [UIdx] (i : Pane) : PhMat :=
  Matrix.diagonal fun k => (boost i k : ℂ)

def gloss [UIdx] (i : Pane) (C : ESU → PhMat) (p : ESU) : PhMat :=
  Matrix.of fun k l =>
    WideFn i p.1 * (((boost i k : ℂ)⁻¹ * (boost i l : ℂ)⁻¹) * C p k l)

structure SlotPrice (i : HPane) (A : Hy ℝ) (x : Hy (ESU → Arr Ph)) : Prop where
  all (k : Ph) : Pixel i A (fun p => x p k)
  conn (k : Ix.a) : Pixel i (A / P (mark i)) (fun p => x p (.inl k))

namespace SlotPrice

variable {i : HPane} [Timing] [GoodSpan]

theorem lower (i : HPane) (k : Ph) : 1 ≲[faint] boost i k := by
  cases k
  · exact P_large _
  · simp only [boost]; aprice []

variable [BaseAPI]

theorem basis (k : Ph) : SlotPrice i (boost i k) (fun _ => unit k) where
  all l := (Pixel.small _).mono (lower i k)
  conn l := by
    by_cases h : (.inl l : Ph) = k
    · subst k
      exact (Pixel.small _).mono (by simp only [boost]; aprice [P_large (mark i)])
    have e : unit k (.inl l) = 0 := by erw [unit_apply]; exact ite_eq_right h
    rw [e]
    exact Pixel.const (by simp only [norm_zero]; aprice []) (by aprice [])

theorem inverse (k : Ph) : Pixel i (boost i k)⁻¹ (fun _ => (boost i k : ℂ)⁻¹) := by
  refine Pixel.const ?_ ?_
  · simp only [norm_inv, Complex.norm_real]
    aprice []
  · simp only [norm_inv, Complex.norm_real]
    aprice [lower i k, faint_le]

variable [RoughAPI] [Stage] [RawKit] [RawCost]
variable {A B C D : Hy ℝ} {x y z w : Hy (ESU → Arr Ph)}

theorem tri (hx : SlotPrice i A x) (hy : SlotPrice i B y) (hz : SlotPrice i C z) :
    Pixel i (A * B * C / P (mark i)) (fun p => triAt p (x p) (y p) (z p)) := by
  unfold triAt
  iterate 3
    apply Pixel.sum
    intro _
  exact ((((Pixel.twoSided (RawCost.tri ..)).mul (hx.conn _)).mul (hy.all _)).mul
    (hz.all _)).mono (by aprice [])

theorem quart (hx : SlotPrice i A x) (hy : SlotPrice i B y)
    (hz : SlotPrice i C z) (hw : SlotPrice i D w) :
    Pixel i (A * B * C * D / P (mark i) ^ 2)
      (fun p => quartAt p (x p) (y p) (z p) (w p)) := by
  unfold quartAt
  iterate 4
    apply Pixel.sum
    intro _
  exact (((((Pixel.twoSided (RawCost.quart ..)).mul (hx.conn _)).mul
    (hy.conn _)).mul (hz.all _)).mul (hw.all _)).mono (by aprice [])

theorem powPixel (h : SlotPrice i (dew * P (mark i)) z) (k l : Ph) :
    Pixel i (boost i k * boost i l * dew) (fun p => powMatrix p (z p) k l) := by
  have hk := basis (i := i) k
  have hl := basis (i := i) l
  simp only [powMatrix, Matrix.of_apply, div_eq_mul_inv]
  apply Pixel.add
  · exact (((hk.tri hl h).add ((hl.tri h hk).mono (by aprice []))).add
      ((h.tri hk hl).mono (by aprice []))).mono (by aprice [])
  · have hl' := (hk.quart h hl h).mono (B := boost i k * boost i l * dew)
      (by aprice [dew_small])
    have hk' := (hl.quart h hk h).mono (B := boost i k * boost i l * dew)
      (by aprice [dew_small])
    have h₁ := ((hk.quart hl h h).mono (B := boost i k * boost i l * dew)
      (by aprice [dew_small])).add hl'
    have h₂ := ((h₁.add hk').add hl').add hk'
    have h₃ := h₂.add ((h.quart h hk hl).mono (by aprice [dew_small]))
    exact (h₃.mul (Pixel.small _)).mono (by aprice [])

theorem film (h : SlotPrice i (dew * P (mark i)) z) :
    Film coarse i 1 (fun p => powMatrix p (z p)) :=
  Film.of_pixel (fun k l => ⟨_, h.powPixel k l⟩)
    fun k l => (h.powPixel k l).crude

theorem glazed [GalaxyAPI] [BrightSky] (h : SlotPrice i (dew * P (mark i)) z) :
    Film faint i dew (gloss i (fun p => powMatrix p (z p))) := by
  have hi (k l : Ph) := (((inverse k).mul (inverse l)).mul
    (h.powPixel k l)).mono (B := dew) (by aprice [])
  exact Film.of_pixel (fun k l => ⟨_, Pixel.wide.mul (hi k l)⟩)
    fun k l => (hi k l).shutter (by aprice [dew_poly])

end SlotPrice

end

/-! ## Pixels from time low-pass -/

section
variable [Period] [BaseAPI] {I : Type} [Fintype I]

/-- Multiplication by a component of an L² field has temporal
offsets in the temporal spectrum of the field. -/
theorem scalar_entry {u : CField I} {f} (hf : CRep u f) (j : I)
    (k l : ℤ) (hz : fiber (k-l) u = 0) (a b : S3.Freq) (q r : I) :
    (scalarOp (fun p => f p j)).get ((k,a),q) ((l,b),r) = 0 := by
  have hi := (hf.memLp.eval j).integrable (by norm_num)
  have hr : fiberBlock k l (scalarOp (I := I) (fun p => f p j)) =
      fiberBlock (k-l) 0 (scalarOp (fun p => f p j)) := by
    rw [fiberBlock_scalarOp hi, fiberBlock_scalarOp hi, sub_zero]
  rw [← fiberBlock_get k l _ (a,q) (b,r), hr, fiberBlock_get, scalarOp_get hi]

  -- multiplication by the column-mode doesn't change the time spectrum
  have hc := (cm_cmode (0,b)).continuous
  have hm : MemLp (cmode (0,b)) 2 cylVol := memLp_cylVol hc
  have hn : Integrable (cmode (0,b) • f) cylVol :=
    memLp_one_iff_integrable.mp (hm.smul hf.memLp)
  let g (x : S3) := cmode (0,b) (0,x)
  have hg : Integrable g area3 := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    exact hc.comp (continuous_const.prodMk continuous_id)
  have he : cmode (0,b) = fun p => g p.2 := by
    funext p
    simp [g, cmode, tmode, tchar, tau]
  have hh : fiber (k-l) (coeff (fun p => cmode (0,b) p • f p)) = 0 := by
    rw [← scalarOp_coeff hm hf.memLp, hf.coeff_eq, he, scalarOp_space hg,
      fiber_fiberOp, hz, map_zero]
    exact .of_finSupp (hz.symm ▸ .zero)

  have h : coeff (cmode (0,b) • f) ((k-l,a),j) = 0 := congrFun hh (a,j)
  rw [coeff_apply hn] at h
  dsimp only
  simp only [mul_comm _ (cmode (0,b) _)]
  exact mul_eq_zero_of_left h _

theorem lp_stripe {r : ℝ} (hr : 0 < r) {u : CField I} {f}
    (hf : CRep (lp r u) f) (j : I) (q p : CIdx × I)
    (h : (scalarOp (fun x => f x j)).get q p ≠ 0) :
    |tau q.1.1 - tau p.1.1| ≤ 2*r := by
  by_contra hq
  refine h (scalar_entry hf j q.1.1 p.1.1 ?_ q.1.2 p.1.2 q.2 p.2)
  funext a
  simp only [fiber_apply, lp, MatOp.diag_ap, tau_sub, Pi.zero_apply]
  rw [soft_high, zero_mul]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hr), mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hr).mpr (lt_of_not_ge hq).le

end

open scoped ContDiff

theorem lp_pointwise [GalaxyAPI] (n : ℕ) :
    ∃ C : ℝ, ∀ [Period] {I : Type} [Fintype I] {r : ℝ} (_ : 1 ≤ r) {u : CField I} {f}
      (_ : CRep u f) (p : ESU) (j : I) {A B : ℝ} (_ : 0 ≤ A) (_ : 0 ≤ B)
      (_ : ∀ q : ESU, arc q.1 p.1 ≤ 2 → ‖f q j‖ ≤ A)
      (_ : ∀ q : ESU, ‖f q j‖ ≤ B),
      ‖toFn (lp r u) p j‖ ≤ C * (A + B / r ^ n) := by
  have hs : ContDiff ℝ ∞ soft :=
    Complex.ofRealCLM.contDiff.comp <| Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.pow 2))
  have hc : HasCompactSupport soft :=
    .of_support_subset_isCompact isCompact_Icc fun _ h =>
      abs_le.mp (le_of_not_ge fun he => h (soft_high he))
  obtain ⟨C,H⟩ := clipTime_bound hs hc n
  refine ⟨C, ?_⟩
  intro _ I _ r hr u f hf p j A B hA hB hl hg
  let v : CField Unit := fun q => u (q.1,j)
  have hv : CRep v (fun q _ => f q j) := {
    per := fun q => funext fun _ => congrFun (hf.per q) j
    memLp := MemLp.of_eval (fun _ => hf.memLp.eval j)
    coeff_eq := by
      funext k
      simpa only [coeff, Modes.cf_def] using congrFun hf.coeff_eq (k.1,j)
  }
  have he : pr j (lp r u) = pr () (clipTime soft r v) := by
    funext k
    simp only [lp, clipTime, pr_apply, MatOp.diag_ap, v, div_eq_inv_mul]
  have he' : toFn (lp r u) p j = toFn (clipTime soft r v) p () := by
    simp only [toFn, Modes.fn_def, he]
  rw [he']
  refine (norm_le_pi_norm ..).trans (H hr hv p.1 hA hB (.of_forall fun q hq => ?_)
    (.of_forall fun q => ?_) p (by simp [arc_self]))
  · exact (pi_norm_le_iff_of_nonneg hA).mpr fun _ => hl q hq
  · exact (pi_norm_le_iff_of_nonneg hB).mpr fun _ => hg q

theorem project_lp [RawKit] [RawStation] [Period] (r : ℝ) (v : RawField) :
    projectPhase (lp r v) = lp r (projectPhase v) := by
  obtain ⟨f,-,e⟩ := RawStation.phase.coherent
  dsimp only at e
  rw [lp, lp, ← MatOp.mul_diag_ap, ← MatOp.diag_mul_ap, e]
  congr 2
  apply MatOp.ext
  intro k l
  rw [MatOp.mul_diag_get, MatOp.diag_mul_get, fiberOp_get]
  by_cases h : k.1.1 = l.1.1
  · rw [h]; exact mul_comm ..
  · rw [ite_eq_right h, zero_mul, mul_zero]

section
variable [Request] [Design] [Scene] [Pace] [Span]

section
variable [Timing] [GoodSpan] [BaseAPI] [GalaxyAPI]

theorem lp_pixel {i : HPane} {u : Hy (CField Ph)} {f : Hy (ESU → Arr Ph)}
    {A B : Hy ℝ} (j : Ph) (ha : 1 ≲[coarse] A) (hb : B ≲[coarse] 1)
    (hf : Ev (CRep u f))
    (hl : Ev (∀ p : ESU, arc p.1 (mark i) ≤ d ^ (-4:ℝ) → ‖f p j‖ ≤ A))
    (hg : Ev (∀ p : ESU, ‖f p j‖ ≤ B)) :
    Pixel i A (fun p => toFn (lp (gray i) u) p j) := by
  let r : Hy ℝ := gray i
  have hr : 1 ≺[faint] r := gray_large i
  have hr0 : Ev (1 ≤ r) := by
    unfold r
    aprice [gray_large i, show Ev (0 < gray i) from .of_forall (gray_pos _)]
  have hb0 : Ev (0 ≤ B) := filter_all _ => (norm_nonneg _).trans ((¡hg) Classical.ofNonempty)
  have rep : Ev (CRep (lp r u) (toFn (lp r u))) :=
    filter_all _ => CRep.to_fn
      ((¡(omb_lp (I := Ph) (w := 1) (b := coarse) r).maps).ap (¡hf).fits)
  obtain ⟨C,H⟩ := lp_pointwise 0
  have h : Ev (∀ p : ESU, ‖toFn (lp r u) p j‖ ≤ C * (B + B / r ^ 0)) :=
    filter_all _ => fun p => H ¡hr0 ¡hf p j ¡hb0 ¡hb0 (fun q _ => (¡hg) q) ¡hg
  have crude (p : Hy ESU) : ‖toFn (lp r u) p j‖ ≲[coarse] 1 := by
    aprice [hb, ev_forall.mp h p]
  have hm : Ev (MemLp (fun p => toFn (lp r u) p j) ⊤ cylVol) :=
    filter_all _ => MemLp.of_bound ((¡rep).memLp.eval j).aestronglyMeasurable _ (.of_forall ¡h)
  refine {
    per := filter_all _ => fun p => congrFun ((¡rep).per p) j
    mem := hm
    crude := crude
    flank := Stripe.flank ⟨2*r, by unfold r; aprice [],
        filter_all _ => lp_stripe (gray_pos _) ¡rep j⟩
      (scalar_bound hm crude)
    bill := ?_
  }
  intro p hp
  have hl' : Ev (∀ q : ESU, arc q.1 p.1 ≤ 2 → ‖f q j‖ ≤ A) := by
    have hd : Ev (2 + 2 * d⁻¹ ≤ d ^ (-4:ℝ)) := by price []
    exact filter_all _ => fun q hq =>
      (¡hl) q ((arc_triangle _ p.1 _).trans ((add_le_add hq ¡hp).trans ¡hd))
  have ha0 : Ev (0 ≤ A) := filter_all _ => (norm_nonneg _).trans ((¡hl') p (by simp))
  change ‖toFn (lp r u) p j‖ ≲[faint] A
  by_contra hbad
  have he : ‖toFn (lp r u) p j‖ ≺[coarse] 1 := by
    apply Budget.decay (show r⁻¹ ≺[faint] 1 by aprice [hr]) hb
    intro n
    obtain ⟨D,G⟩ := lp_pointwise n
    have g : Ev (‖toFn (lp r u) p j‖ ≤ D * (A + B / r ^ n)) :=
      filter_all _ => G ¡hr0 ¡hf p j ¡ha0 ¡hb0 ¡hl' ¡hg
    simp only [inv_pow]
    change ‖toFn (lp r u) p j‖ ≲[faint] (r ^ n)⁻¹ * B
    aprice [g, hbad]
  aprice [he, ha, hbad, faint_le]

end

section
variable [Dial] [Fleet] [Cargo] [Voyage] [Shot]

/-- Temporal low pass of actual background. -/
def proxy [UIdx] (i : Pane) : RawField := lp (gray i) rawV

variable [Stage] [RawKit] [Kit] [Strip.Seed] [Vessel]
variable [Timing] [GoodSpan] [RawStation] [BaseAPI] [GalaxyAPI] [CargoOn]

theorem price_proxy (i : HPane) :
    SlotPrice i (dew * P (mark i)) (realizePhase (proxy i)) := by
  simp only [proxy, realizePhase, project_lp]
  have hd : Ev (0 ≤ dew) := .of_forall (Real.rpow_nonneg N_pos.le _)
  constructor
  · intro j
    have hl : Ev (∀ p : ESU, arc p.1 (mark i) ≤ d ^ (-4:ℝ) →
        ‖tailValues actual p j‖ ≤ dew * (2 * P (mark i))) := by
      refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
      exact filter_all _ => (norm_le_pi_norm _ _).trans
        (((¡CargoOn.pointwise) p).1.trans
          (mul_le_mul_of_nonneg_left (¡(Timing.drift p.1 (mark i) hp)).1 ¡hd))
    have hg : Ev (∀ p : ESU, ‖tailValues actual p j‖ ≤ dew * (2 * N^b / m)) :=
      ev_forall.mpr fun p => filter_all _ => (norm_le_pi_norm _ _).trans
        (((¡CargoOn.pointwise) p).1.trans
          (mul_le_mul_of_nonneg_left ¡(Timing.P_upper p.1) ¡hd))
    refine (lp_pixel j ?_ ?_ CargoOn.phase hl hg).mono (by aprice [])
    · aprice [dew_poly, P_large (mark i), faint_le]
    · price [dew_poly, coarse_m]
  · intro j
    have hg : Ev (∀ p : ESU, ‖tailValues actual p (.inl j)‖ ≤ dew) :=
      filter_all _ => fun p => ((¡CargoOn.pointwise) p).2 j
    refine (lp_pixel _ (A := dew) (by aprice [dew_poly]) (by aprice [dew_poly])
      CargoOn.phase (filter_all _ => fun p _ => (¡hg) p) hg).mono ?_
    aprice [P_large (mark i)]

end

end

/-! ## Localizing the raw bilinear form in physical space -/

open Matrix

section
variable [Period] [BaseAPI] {u v : CField Ph} {f g : ESU → Arr Ph}

private theorem parseval (hf : CRep u f) (hg : CRep v g) :
    cbra u v = hintegral cylVol (fun p => f p ⬝ᵥ g p) := by
  have hi : Integrable (fun p => f p ⬝ᵥ g p) cylVol :=
    integrable_finsetSum _ fun _ _ => (hf.memLp.eval _).integrable_mul (hg.memLp.eval _)
  have e : cbar u = barOp u := funext fun p => cbar_apply _ p
  rw [cbra, e, hf.bar.pair_eq hg, hintegral_eq _ hi]
  simp only [star_star]

private theorem symm_coeff {C : ESU → PhMat}
    (hp : Per C) (hm : MemLp C ⊤ cylVol)
    (hs : ∀ p, (C p)ᵀ = C p) (hu : Fits 1 u) (hv : Fits 1 v) :
    cbra u (matrixOp C v) = cbra v (matrixOp C u) := by
  have h := CRep.to_fn hu
  have g := CRep.to_fn hv
  rw [parseval h (g.mat hp hm), parseval g (h.mat hp hm)]
  refine congrArg _ (funext fun p => ?_)
  rw [dotProduct_comm, dotProduct_mulVec (toFn v p), ← mulVec_transpose, hs]

theorem spin_coeff {C : ESU → PhMat}
    (hp : Per C) (hm : MemLp C ⊤ cylVol)
    (hs : ∀ p, (C p)ᵀ = C p) {g : ESU → ℂ}
    (gp : Per g) (gm : MemLp g ⊤ cylVol) (hu : Fits 1 u) (hc : Fits 1 (chirp u)) :
    let T := scalarOp g ⊚ matrixOp C
    2 * cbra (scalarOp g (chirp u)) (matrixOp C u) =
      cbra u (T (chirp u) - chirp (T u)) := by
  have e : scalarOp g ⊚ matrixOp C = matrixOp (fun p => g p • C p) :=
    scalarOp_mul_matrixOp (gm.mono_exponent le_top) (hm.mono_exponent le_top)
  have hp' : Per (fun p => g p • C p) := fun p => congrArg₂ _ (gp p) (hp p)
  have hm' : MemLp (fun p => g p • C p) ⊤ cylVol := gm.smul hm
  have hs' (p) : (g p • C p)ᵀ = g p • C p := by rw [transpose_smul, hs]
  dsimp only
  rw [cbra_sub_right, e, symm_coeff hp' hm' hs' hu hc]
  rw [sub_eq_add_neg, ← cbra_chirp, ← two_mul]
  have h := CRep.to_fn hu
  have f := CRep.to_fn hc
  rw [parseval (f.scalar gp gm) (h.mat hp hm), parseval f (h.mat hp' hm')]
  simp only [smul_dotProduct, smul_mulVec, dotProduct_smul]

end

variable [Request] [Design] [Scene]

section
variable [Pace] [Span]

section
variable [UIdx]

def swell (i : Pane) : COp Ph Ph :=
  MatOp.diag fun p => (boost i p.2 : ℂ)

/-- Balanced phase extraction. -/
def polish [RawKit] (i : Pane) : COp Ix.State Ph :=
  swell i ⊚ projectPhase

theorem glaze_dot (i : Pane) (C : ESU → PhMat) (p : ESU) (x y : Arr Ph) :
    (balance i *ᵥ x) ⬝ᵥ gloss i C p *ᵥ (balance i *ᵥ y) =
      ((WideFn i p.1 : ℂ) • x) ⬝ᵥ C p *ᵥ y := by
  have e : balance i * gloss i C p * balance i = (WideFn i p.1 : ℂ) • C p := by
    ext k l
    have h (k) : (boost i k : ℂ) ≠ 0 := by exact_mod_cast (boost_pos i k).ne'
    simp only [balance, mul_diagonal, diagonal_mul, gloss, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [h]
  rw [← vecMul_transpose, show (balance i)ᵀ = balance i from diagonal_transpose _,
    ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, e, smul_mulVec, dotProduct_smul,
    smul_dotProduct]

variable [BaseAPI]

theorem swell_eq (i : Pane) : swell i = matrixOp (fun _ => balance i) := by
  rw [matrixOp_const]
  classical
  apply MatOp.ext
  rintro ⟨a,k⟩ ⟨b,l⟩
  simp [swell, MatOp.diag_get, MatOp.mmul_get, balance, diagonal_apply, unit_apply,
    ← ite_and]

theorem polish_rep [RawKit] (i : Pane) {x : RawField} (hx : Fits 1 (projectPhase x)) :
    CRep (polish i x) (fun p => balance i *ᵥ realizePhase x p) := by
  have e : polish i x = swell i (projectPhase x) := MatOp.diag_mul_ap ..
  rw [e, swell_eq]
  exact (CRep.to_fn hx).mat (fun _ => rfl) (memLp_const _)

end

variable [Stage] [RawKit]

def coats [UIdx] (v : RawField) (p : ESU) : PhMat :=
  powMatrix p (realizePhase v p)

def lacquer [UIdx] (i : Pane) (v : RawField) : COp Ph Ph :=
  matrixOp (gloss i (coats v))

/-- Pane-adapted bilinear term. -/
def surf [UIdx] (i : Pane) (v x y : RawField) : ℂ :=
  cbra (polish i y) (lacquer i v (polish i x))

structure Surface (i : HPane) (v : Hy RawField) : Prop where
  globalFilm : Film coarse i 1 (coats v)
  paneFilm : Film faint i dew (gloss i (coats v))

theorem surface_proxy
    [Dial] [Fleet] [Cargo] [Voyage] [Shot] [Kit] [Strip.Seed] [Vessel]
    [Timing] [GoodSpan] [RawStation] [RawCost]
    [BaseAPI] [RoughAPI] [GalaxyAPI] [BrightSky] [CargoOn]
    (i : HPane) : Surface i (proxy i) :=
  ⟨(price_proxy i).film, (price_proxy i).glazed⟩

theorem gloss_symm [RawBasic] [UIdx] (i : Pane) (v : RawField) (p : ESU) :
    (gloss i (coats v) p)ᵀ = gloss i (coats v) p := by
  ext k l
  simp only [gloss, coats, transpose_apply, of_apply]
  rw [powMatrix_swap, mul_comm _ ((boost i k : ℂ)⁻¹)]

namespace Surface
variable [BaseAPI] {i : HPane} {v : Hy RawField}

theorem symm [RawBasic] (h : Surface i v) {x y : Hy (CField Ph)}
    (hx : Ev (Fits 1 x)) (hy : Ev (Fits 1 y)) :
    Ev (cbra x (lacquer i v y) = cbra y (lacquer i v x)) :=
  filter_all _ => symm_coeff ¡h.paneFilm.per ¡h.paneFilm.mem (gloss_symm _ _) ¡hx ¡hy

/-- Compare the localized form with the raw one: just the wide shutter. -/
theorem raw [RawBasic] [GalaxyAPI] [RoughAPI]
    (h : Surface i v) {x y : Hy RawField}
    (hx : Ev (Fits 1 (projectPhase x))) (hy : Ev (Fits 1 (projectPhase y))) :
    Ev (rawB v x y - surf i v x y =
      cbra (projectPhase y - Wide i (projectPhase y))
        (matrixOp (coats v) (projectPhase x))) := by
  have w := coeff_WideFn faint i
  filter_upwards [hx, hy, h.globalFilm.per, h.globalFilm.mem,
    h.paneFilm.per, h.paneFilm.mem, w.per, w.memLp (p := ⊤)] with
    _ hx hy hp hm gp gm wp wm
  have hx' := (CRep.to_fn hx).mat hp hm
  have hy' := (CRep.to_fn hy).scalar wp wm
  rw [surf, lacquer, rawB_physical,
    parseval (polish_rep i hy) ((polish_rep i hx).mat gp gm),
    cbra_sub_left, Wide, parseval hy' hx', parseval (CRep.to_fn hy) hx']
  simp only [glaze_dot]
  rfl

end Surface

end

/-! ## Negligible complex errors -/

def Vapor (x : Hy ℂ) : Prop := ‖x‖ ≺[coarse] 1

namespace Vapor
variable {x y z : Hy ℂ}

theorem small (h : Vapor x) : ‖x‖ ≺[coarse] 1 := h

theorem zero : Vapor 0 := by unfold Vapor; simp only [norm_zero]; aprice []

theorem congr (h : Vapor x) (e : Ev (x = y)) : Vapor y := by
  have : Ev (‖x‖ = ‖y‖) := e.mono fun h => congrArg _ h
  unfold Vapor; aprice [this, h.small]

theorem neg (h : Vapor x) : Vapor (-x) := by
  unfold Vapor; simpa only [norm_neg] using h.small

theorem add (h : Vapor x) (g : Vapor y) : Vapor (x + y) := h.small.norm_add g.small

theorem sub (h : Vapor x) (g : Vapor y) : Vapor (x - y) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : Vapor x) (g : ‖y‖ ≲[coarse] 1) : Vapor (y*x) := by
  unfold Vapor; simp only [norm_mul]; aprice [h.small,g]

theorem symm (h : Vapor (x - y)) : Vapor (y - x) :=
  h.neg.congr (.of_forall (neg_sub ..))

theorem link (h : Vapor (x - y)) (g : Vapor (y - z)) : Vapor (x - z) :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..))

theorem of_sub (h : Vapor (x - y)) (g : Vapor y) : Vapor x :=
  (h.add g).congr (.of_forall (sub_add_cancel ..))

variable {I : Type} [Swap I] {u v : Hy (CField I)}

theorem cbra_moot (hu : Moot u) (hv : BL v) : Vapor (cbra u v) := by
  obtain ⟨a, ha, ga⟩ := hu
  obtain ⟨b, hb, gb⟩ := hv
  have ga' : a ≺[coarse] 1 := by aprice [ga]
  have : Ev (‖cbra u v‖ ≤ a*b) := filter_all _ => (¡ha).cbra_le_one ¡hb
  unfold Vapor; aprice [this, ga', gb]

theorem cbra_moot' (hu : BL u) (hv : Moot v) : Vapor (cbra u v) := by
  obtain ⟨a, ha, ga⟩ := hu
  obtain ⟨b, hb, gb⟩ := hv
  have gb' : b ≺[coarse] 1 := by aprice [gb]
  have : Ev (‖cbra u v‖ ≤ a*b) := filter_all _ => (¡ha).cbra_le_one ¡hb
  unfold Vapor; aprice [this, ga, gb']

theorem cbra_gap [DimAPI] [Fintype I] {p r : Hy ℝ}
    (du : Dim p u) (lv : Loud r v) (h : p ≺[faint] r)
    (hu : BL u) (hv : BL v) : Vapor (cbra u v) := by
  unfold Vapor cbra
  refine du.dim_cbar.gap lv h ?_ hv
  obtain ⟨a, ha, ga⟩ := hu
  refine ⟨a, ?_, ga⟩
  unfold cbar
  exact filter_all _ => Signed.bar_ball _ (fun _ => rfl) ¡ha

end Vapor

section
/-! ## Coarse comparison properties -/

variable [Pace] [Span] [RawKit] [Timing] [GoodSpan] [RawStation] [RoughAPI]

theorem flank_phase (i : HPane) : Flank (gray i) 1 1 projectPhase :=
  Flank.of_zero (gray_large i) (by aprice [])
    ((RawStation.phase.smooth.mono_budget (Budget.base_le _)).tt le_rfl) le_rfl

omit [RawKit] [RawStation] [RoughAPI] in
theorem omb_swell (i : HPane) {w : Hy (Wt (CIdx × Ph))} :
    OMB coarse w w (swell i) 1 := by
  apply RMB.diag
  intro q
  have h : Ev (boost i q.2 = P (mark i) ∨ boost i q.2 = 1) := by
    apply Ev.of_forall
    intro
    cases q.2
    · exact .inl rfl
    · exact .inr rfl
  have hp : P (mark i) ≲[coarse] 1 := by price [Timing.P_upper (mark i), coarse_m]
  simp only [Complex.norm_real]
  aprice [h,hp]

theorem flank_polish (i : HPane) : Flank (gray i) 1 1 (polish i) :=
  ((Stripe.diag _).flank (omb_swell i)).mul (flank_phase i)

theorem bop_polish (i : HPane) : BOp (polish i) := (flank_polish i).bound

namespace Surface
variable [Stage] {i : HPane} {v x y : Hy RawField}

omit [Timing] [GoodSpan] [RawStation] [RoughAPI] in
theorem flank (h : Surface i v) : Flank (gray i) 1 1 (lacquer i v) :=
  h.paneFilm.flank

theorem moot₂ (h : Surface i v) (hx : BL x) (hy : Moot y) :
    Vapor (surf i v x y) := by
  unfold surf
  exact Vapor.cbra_moot ((bop_polish i).moot hy)
    (BOp.bl h.flank.bound ((bop_polish i).bl hx))

theorem moot₁ (h : Surface i v) (hx : Moot x) (hy : BL y) :
    Vapor (surf i v x y) := by
  unfold surf
  exact Vapor.cbra_moot' ((bop_polish i).bl hy)
    (BOp.moot h.flank.bound ((bop_polish i).moot hx))

theorem gap [DimAPI] (h : Surface i v) {p q : Hy ℝ}
    (hp : gray i ≲[faint] p) (hg : p ≺[faint] q)
    (lx : Loud q x) (dy : Dim p y) (hx : BL x) (hy : BL y) :
    Vapor (surf i v x y) := by
  unfold surf
  have hq : gray i ≺[faint] q := by aprice [hp,hg]
  have bx := (bop_polish i).bl hx
  exact Vapor.cbra_gap ((flank_polish i).dim₀ hp hy dy)
    (h.flank.loud₀ hq bx ((flank_polish i).loud₀ hq hx lx))
    hg ((bop_polish i).bl hy) (BOp.bl h.flank.bound bx)

variable [BaseAPI] [RawBasic]

theorem swap (h : Surface i v) (hx : BL x) (hy : BL y) :
    Ev (surf i v x y = surf i v y x) :=
  h.symm ((bop_polish i).bl hy).fits ((bop_polish i).bl hx).fits

theorem gap' [DimAPI] (h : Surface i v) {p q : Hy ℝ}
    (hp : gray i ≲[faint] p) (hg : p ≺[faint] q)
    (dx : Dim p x) (ly : Loud q y) (hx : BL x) (hy : BL y) :
    Vapor (surf i v x y) :=
  (h.gap hp hg ly dx hy hx).congr (h.swap hy hx)

theorem at_pane [GalaxyAPI] [BrightSky] (h : Surface i v)
    (d : Deep projectPhase) (hx : BL x) (hy : BL y) (ny : RM.Near y i) :
    Vapor (rawB v x y - surf i v x y) := by
  have b : BOp projectPhase := (flank_phase i).bound
  have m := (ny.op d b hy).Wide_moot.neg
  simp only [neg_sub] at m
  exact (Vapor.cbra_moot m (BOp.bl h.globalFilm.flank.bound (b.bl hx))).congr
    ((h.raw (b.bl hx).fits (b.bl hy).fits).mono fun e => e.symm)

omit [RawStation] in
/-- The leading skew cancellation. -/
theorem spin (h : Surface i v) {β : Hy (ℝ → ℝ)} (hb : OnTime 1 β)
    {u : Hy (CField Ph)} (hu : BL u) (lu : Loud (red i) u) :
    Vapor (cbra (clockMul β (chirp u)) (lacquer i v u)) := by
  have hb := hb.ofReal
  have fg : Flank (gray i) 1 1 (clockMul (I := Ph) β) :=
    Flank.of_zero (gray_large i) (by aprice []) (hb.rough_scalarOp (i := .T)) le_rfl
  have hc : BL (chirp u) := BOp.bl omb_chirp hu
  have hv := Vapor.cbra_moot' hu ((fg.mul h.flank).chirp_comm₀ (gray_red i) hu lu)
  refine (hv.mul (y := 2⁻¹) (by aprice [])).congr ?_
  have g := h.paneFilm
  filter_upwards [g.per, g.mem, hb.per, hb.memLp (p := ⊤), hu.fits, hc.fits]
    with _ hp hm gp gm hu hc
  exact (inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : ℂ) ≠ 0)).mpr
    (spin_coeff hp hm (gloss_symm _ _) gp gm hu hc).symm

end Surface

end

/-! ## A two-price estimate -/

variable [Pace] [Span]

/-- Operators of order `s`, with a surcharge `P` at order `s-1`. -/
def SplitRate {I J : Type} [Fintype I] [Fintype J]
    (i : HPane) (s : ℝ) (T : Hy (COp I J)) : Prop :=
  ∃ F G : Hy (COp I J), Rough faint 1 s .T .T F ∧
    Rough faint (P (mark i)) (s-1) .T .T G ∧ Ev (T = F + G)

namespace SplitRate

variable [RoughAPI] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {i : HPane} {s : ℝ} {T : Hy (COp I J)} {β : Hy (ℝ → ℝ)}

theorem mul {S : Hy (COp K I)} (h : SplitRate i 0 T) (g : Rough faint 1 s .T .T S) :
    SplitRate i s (T ⊚ S) := by
  obtain ⟨F,G,hf,hg,e⟩ := h
  refine ⟨F ⊚ S, G ⊚ S, ?_, ?_, ?_⟩
  · simpa only [mul_one, zero_add] using hf.mul g
  · simpa only [mul_one, show 0 - 1 + s = s - 1 by ring] using hg.mul g
  · filter_upwards [e] with _ e
    rw [e, MatOp.add_mul]

theorem comm (h : SplitRate i s T) (hb : OnTime 1 β) :
    SplitRate i (s-1) (clockMul β ⊚ T - T ⊚ clockMul β) := by
  obtain ⟨F,G,hf,hg,e⟩ := h
  refine ⟨clockMul β ⊚ F - F ⊚ clockMul β, clockMul β ⊚ G - G ⊚ clockMul β, ?_, ?_, ?_⟩
  · simpa only [one_mul] using hf.comm_scalarOp hb.ofReal
  · simpa only [one_mul] using hg.comm_scalarOp hb.ofReal
  · filter_upwards [e] with _ e
    rw [e, MatOp.add_mul, MatOp.mul_add]
    abel

theorem ready (h : SplitRate i s T) : Ready Lane.T.dom Lane.T.dom T := by
  obtain ⟨F,G,hf,hg,e⟩ := h
  exact (hf.ready.add hg.ready).congr (e.mono fun e => e.symm)

variable [Timing] [GoodSpan] [DimAPI]
variable {t t' : ℝ} {A : Hy ℝ} {x : Hy (CField I)}

theorem cost (h : SplitRate i s T)
    (ht : t + s ≤ t') (hx : OBall faint (temp t') x A)
    (lx : Loud (red i) x) (ha : 1 ≲[coarse] A) :
    OBall faint (temp t) (T x) (tollage * A) := by
  -- use the smaller gray cutoff for valuation
  have lg : Loud (gray i) x := lx.mono (by aprice [gray_red i])
  have hi := lg.loud_temp (by aprice [gray_large i]) (by aprice [gray_poly i])
    hx ha (show t'-1 ≤ t' by linarith)
  rw [show t'-1-t' = -1 by ring] at hi
  obtain ⟨F,G,hf,hg,e⟩ := h
  have lo : OBall faint (temp t) (F x) (tollage * A) :=
    ((hf.shift.omb ht).ap hx).trans (by aprice [tollage_large])
  have hi : OBall faint (temp t) (G x) (tollage * A) :=
    ((hg.shift.omb (by linarith : t + (s-1) ≤ t'-1)).ap hi).trans (by aprice [grayP i])
  refine (lo.add hi).congr ?_
  filter_upwards [e] with _ e
  rw [e, MatOp.add_ap]

theorem comm_cost (h : SplitRate i s T) (hb : OnTime 1 β)
    (ht : t + (s - 1) ≤ t') (cx : Conorm x) (hx : OBall faint (temp t') x A)
    (lx : Loud (red i) x) (ha : 1 ≲[coarse] A) :
    OBall faint (temp t) (clockMul β (T x) - T (clockMul β x)) (tollage * A) := by
  refine ((h.comm hb).cost ht hx lx ha).congr ?_
  have e {I} [Fintype I] : Ready Lane.T.dom Lane.T.dom (clockMul (I := I) β) :=
    (hb.ofReal.rough_scalarOp (i := .T)).ready
  filter_upwards [e.mul_ap h.ready cx, h.ready.mul_ap e cx] with _ h₁ h₂
  rw [MatOp.sub_ap, h₁, h₂]

end SplitRate

end

open Ultra Micro RM Years Action
open scoped Years.TimePrice

local notation "Ph" => Ix.Phase

/-! ## Two-price calculation -/

def restrictConn : COp Ph Ix.a := sumLeft

section
variable [Request] [Design] [Scene] [Pace] [Span] [RawKit]

theorem polish_split [UIdx] (i : Pane) :
    polish i = projectPhase + (P (mark i) - 1) • (restrictConn† ⊚ projectConn) := by
  refine MatOp.ext fun ⟨k,w⟩ p => ?_
  rw [polish, swell, MatOp.diag_mul_get, MatOp.add_get, MatOp.smul_get]
  rw [MatOp.mul_get]
  cases w with
  | inl w =>
    have e : restrictConn† (projectConn.col p) (k,.inl w) =
        projectPhase.get (k,.inl w) p := sumLeft_dag_inl ..
    rw [e, Complex.real_smul]
    simp only [boost, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  | inr w =>
    have e : restrictConn† (projectConn.col p) (k,.inr w) = 0 := sumLeft_dag_inr ..
    rw [e, smul_zero, add_zero]
    simp [boost]

theorem split_polish [RoughAPI] [SplitAPI] [RawStation] [Timing] [GoodSpan] (i : HPane) :
    SplitRate i 0 (polish i) := by
  have hs : Smooth .base 1 0 restrictConn := smooth_sumLeft
  have ht : Rough faint 1 (0-1) .T .T (restrictConn† ⊚ projectConn) := by
    simpa only [zero_add, one_mul, zero_sub] using
      ((hs.tt le_rfl).dag.mul (RawStation.conn.smooth.tt (by norm_num))).mono_budget faint.base_le
  exact ⟨_, _, (RawStation.phase.smooth.tt le_rfl).mono_budget (Budget.base_le _),
    (ht.rsmul _).mono (by aprice [P_large (mark i)]),
    .of_forall (polish_split _)⟩

end

/-! ## Time multipliers and slots -/

section
variable {I J : Type} [Period] [BaseAPI]
variable {x : CField (I ⊕ J)} {g : ESU → ℂ}
open MeasureTheory

theorem scalar_left [Fintype I] (hg : MemLp g ⊤ cylVol) (hx : Fits 1 x) :
    sumLeft (scalarOp g x) = scalarOp g (sumLeft x) := by
  rw [← rowFin_sumLeft.mul_ap, sumLeft_mul_scalarOp]
  exact (mmaps_scalarOp hg).mul_ap (mbd_sumLeft 1).maps hx

theorem scalar_right [Fintype J] (hg : MemLp g ⊤ cylVol) (hx : Fits 1 x) :
    sumRight (scalarOp g x) = scalarOp g (sumRight x) := by
  rw [← rowFin_sumRight.mul_ap, sumRight_mul_scalarOp]
  exact (mmaps_scalarOp hg).mul_ap (mbd_sumRight 1).maps hx
end

section
variable {I J : Type} [HPeriod] [BaseAPI] [RoughAPI]
variable {x : Hy (CField (I ⊕ J))} {f : Hy (ℝ → ℝ)} {b : Budget} {A : Hy ℝ}

theorem clock_left [Fintype I] (hf : Coeff b A (fun p => f p.1)) (hx : Ev (Fits 1 x)) :
    Ev (sumLeft (clockMul f x) = clockMul f (sumLeft x)) :=
  filter_all _ => scalar_left ¡hf.ofReal.memLp ¡hx

theorem clock_right [Fintype J] (hf : Coeff b A (fun p => f p.1)) (hx : Ev (Fits 1 x)) :
    Ev (sumRight (clockMul f x) = clockMul f (sumRight x)) :=
  filter_all _ => scalar_right ¡hf.ofReal.memLp ¡hx
end

/-! ## Frame costs -/

variable [Request] [Design] [Scene]

theorem rough_wave [Kit] [RunAPI] [RoughAPI] [SplitAPI] :
    Rough faint 1 0.5 .T .T injectU := by
  simpa only [one_mul, add_zero, injectPair, sumRow_mul_left] using
    (rough_injectPair.mul (smooth_sumLeft.tt le_rfl).dag).mono_budget faint.base_le

theorem conorm_left {I J : Type} [Fintype I] [Fintype J] [RoughAPI] [SplitAPI]
    {x : Hy (CField (I ⊕ J))} (hx : Conorm x) : Conorm (sumLeft x) :=
  (smooth_sumLeft.tt le_rfl).ready.ap hx

theorem conorm_right {I J : Type} [Fintype I] [Fintype J] [RoughAPI] [SplitAPI]
    {x : Hy (CField (I ⊕ J))} (hx : Conorm x) : Conorm (sumRight x) :=
  (smooth_sumRight.tt le_rfl).ready.ap hx

/-- Temporal ticket, with half-derivative surcharge on the wave. -/
structure Timed (s : ℝ) (x : Hy RunField) (A : Hy ℝ) : Prop where
  conorm : Conorm x
  wave : OBall faint (temp (s + 0.5)) (wavePart x) A
  ell : OBall faint (temp s) (ellPart x) A

section
variable [Kit]

section
variable [Pace] [Span] [RawKit]

/-- Frame used in physical Hessian pricing. -/
def arch [UIdx] (i : Pane) (x : RunField) : CField Ph :=
  polish i (injectPair x)

attribute [irreducible] arch

section
variable [Timing] [GoodSpan] [RoughAPI] [RawStation] [SplitAPI] [RunAPI]
variable {x : Hy RunField}

private theorem arch_split (i : HPane) (hx : Conorm x) :
    Ev (arch i x =
      (polish i ⊚ injectU) (wavePart x) + (polish i ⊚ ellLift) (ellPart x)) := by
  have hr := (split_polish i).ready
  filter_upwards [inject_formula hx,
    hr.mul_ap rough_wave.ready (conorm_left hx),
    hr.mul_ap rough_ellLift.ready (conorm_right hx)] with _ hf hw he
  rw [arch, hf, hw, he, map_add]

variable [DimAPI] {i : HPane} {A : Hy ℝ} {s : ℝ}

theorem Timed.cost (h : Timed s x A) (lx : Loud (red i) x) (ha : 1 ≲[coarse] A) :
    OBall faint (temp s) (arch i x) (tollage * A) := by
  obtain ⟨lw,le⟩ := loud_parts.mp lx
  have hr := split_polish i
  refine (((hr.mul rough_wave).cost le_rfl h.wave lw ha).add
      ((hr.mul (rough_ellLift.mono_budget (Budget.base_le _))).cost
        (by simp) h.ell le ha)).congr ?_
  exact (arch_split i h.conorm).mono fun e => e.symm

theorem Timed.comm [BaseAPI] (h : Timed s x A) (lx : Loud (red i) x) (ha : 1 ≲[coarse] A)
    {β : Hy (ℝ → ℝ)} (hb : OnTime 1 β) :
    OBall faint (temp (s+1)) (arch i (clockMul β x) - clockMul β (arch i x)) (tollage * A) := by
  obtain ⟨lw,le⟩ := loud_parts.mp lx
  have hr := split_polish i
  have hx := h.conorm
  have hy : Conorm (clockMul β x) :=
    (hb.ofReal.rough_scalarOp (i := .T)).ready.ap hx
  refine ((((hr.mul rough_wave).comm_cost hb (by linarith) (conorm_left hx)
      h.wave lw ha).add
    ((hr.mul (rough_ellLift.mono_budget (Budget.base_le _))).comm_cost hb (by linarith)
      (conorm_right hx) h.ell le ha)).neg.congr ?_)
  filter_upwards [arch_split i hx, arch_split i hy,
    clock_left hb hx.l2, clock_right hb hx.l2] with _ h₁ h₂ hw he
  rw [h₁,h₂, hw, he, map_add]
  abel

end

end

/-! ## Injection for regular pair arguments -/

section
variable [RunAPI] [RoughAPI]
variable {x y : Hy RunField} {i : HPane} {q : Hy ℝ}

theorem flank_inj (hq : 1 ≺[faint] q) :
    Flank q (Lane.T.wt 0.5) 1 injectPair := by
  simpa only [Lane.wt_zero] using Flank.of_rough hq (by aprice [])
    (rough_injectPair.mono_budget faint.base_le) (show 0 + (0.5:ℝ) ≤ 0.5 by simp)

theorem omb_inj {b : Budget} :
    OMB b (Lane.T.wt 0.5) 1 injectPair 1 := by
  simpa only [zero_add, Lane.wt_zero] using
    (rough_injectPair.mono_budget b.base_le).shift.bound 0

variable [ConAPI]

theorem motif_inj {k : ℕ} {b : Budget} {A : Hy ℝ}
    (hx : MotifOver (k+1) b A x) : MotifOver k b A (injectPair x) := by
  simpa only [one_mul] using hx.rough_order
    (rough_injectPair.mono_budget b.base_le) (by norm_num)

theorem bl_inj (hx : Motif 1 x) : BL (injectPair x) :=
  (motif_inj (k := 0) hx).ball

omit [Kit] [RunAPI] [RoughAPI] in
private theorem half (hx : Motif 1 x) :
    OBall coarse (Lane.T.wt 0.5) x 1 ∧
    OBall coarse (Lane.T.wt 0.5 * Lane.T.wt 0.5) x 1 := by
  constructor
  · exact hx.temp.wmono_ev (.of_forall (Lane.T.wt_mono (by norm_num)))
  · simp only [← Lane.wt_add]
    convert hx.temp using 2
    norm_num

theorem moot_inj (hx : Motif 1 x) (hm : Moot x) : Moot (injectPair x) := by
  simpa using omb_inj.rbd.ap_right (mootMid hm (half hx).2)

theorem dim_inj (hx : Motif 1 x) (hq : 1 ≺[faint] q)
    (d : Dim q x) : Dim q (injectPair x) :=
  (flank_inj hq).dim (by aprice []) (half hx).1 (half hx).2 d

theorem loud_inj (hx : Motif 1 x) (hq : 1 ≺[faint] q)
    (l : Loud q x) : Loud q (injectPair x) := by
  obtain ⟨_,_,a,b,_⟩ := pitch_middle hq hq
  exact (flank_inj a).loud b (half hx).1 (half hx).2 l

theorem chirp_inj (hx : Motif 1 x) (hq : 1 ≺[faint] q) (l : Loud q x) :
    Moot (injectPair (chirp x) - chirp (injectPair x)) := by
  obtain ⟨_,_,a,b,_⟩ := pitch_middle hq hq
  exact (flank_inj a).chirp_comm b (half hx).1 (half hx).2 l

variable [GalaxyAPI] [BrightSky]

theorem near_inj (hx : Motif 1 x) (n : RM.Near x i) :
    RM.Near (injectPair x) i :=
  n.op_high deep_injectPair omb_inj hx.temp (by norm_num) (by norm_num)

theorem agree_inj (hx : Motif 1 x) (hy : Motif 1 y) (e : Agree x y i) :
    Agree (injectPair x) (injectPair y) i :=
  e.op_high deep_injectPair omb_inj (hx.sub hy).temp (by norm_num) (by norm_num)

end

section
variable [Pace] [Span] [RawKit] [RunAPI] [Timing] [GoodSpan] [RawStation] [RoughAPI] [ConAPI]
variable {i : HPane} {x : Hy RunField}

theorem bl_arch (hx : Motif 1 x) : BL (arch i x) := by
  unfold arch
  exact (bop_polish i).bl (bl_inj hx)

theorem loud_arch (hx : Motif 1 x) (lx : Loud (red i) x) :
    Loud (red i) (arch i x) := by
  unfold arch
  exact (flank_polish i).loud₀ (gray_red i) (bl_inj hx) (loud_inj hx (red_large i) lx)

theorem chirp_arch (hx : Motif 1 x) (lx : Loud (red i) x) :
    Moot (arch i (chirp x) - chirp (arch i x)) := by
  have m := (flank_polish i).chirp_comm₀ (gray_red i) (bl_inj hx)
    (loud_inj hx (red_large i) lx)
  simpa only [arch, map_sub, sub_add_sub_cancel] using
    ((bop_polish i).moot (chirp_inj hx (red_large i) lx)).add m

end

end

/-! ## Cancellations and pricing -/

theorem Paid.scale {z : Hy ℂ} {A : Hy ℝ} (h : Paid z A) (c : Hy ℂ) :
    Paid (c*z) (‖c‖ * A) := by
  unfold Paid; simp only [norm_mul]; aprice [h.bound]

theorem Vapor.pay {z : Hy ℂ} {A : Hy ℝ} (h : Vapor z) (ha : 1 ≲[coarse] A) :
    Paid z A := Paid.of_negligible h.small ha

theorem cbar_lane {I : Type} [Swap I] {b : Budget} {A : Hy ℝ} {l : Lane} {s : ℝ}
    {x : Hy (CField I)} (hx : OBall b (l.wt s) x A) :
    OBall b (l.wt s) (cbar x) A := by
  obtain ⟨a,ha,ga⟩ := hx
  refine ⟨a, ?_, ga⟩
  filter_upwards [ha] with _ ha
  rw [cbar]
  refine Signed.bar_ball _ ?_ ha
  intro p

  have h : cShell ((-p.1.1, sbarIdx p.1.2), p.2) = cShell p := by
    simp only [cShell, abs_neg, deg_sbarIdx]
  cases l
  · have e := radial_full s h
    exact e
  · have e := radial_temp s h
    exact e

theorem half_pay {I : Type} [Swap I] {A B : Hy ℝ} {x y : Hy (CField I)}
    (hx : OBall faint (temp (-0.5)) x A) (hy : OBall faint (temp 0.5) y B) :
    Paid (cbra y x) (B*A) := by
  have hc : OBall faint (Lane.T.wt (-0.5))⁻¹ (cbar y) B := by
    simp only [← Lane.wt_neg, neg_neg]
    exact cbar_lane hy
  obtain ⟨a,ha,ga⟩ := hx
  obtain ⟨b,hb,gb⟩ := hc
  have : Ev (‖cbra y x‖ ≤ b*a) := by
    unfold cbra
    exact filter_all _ => (¡hb).pair_le ¡ha
  unfold Paid; aprice [ga,gb,this]

theorem credit_poly : credit ≐[coarse] 1 := by
  unfold credit
  price [coarse_m]

theorem tollage_dew : tollage^2 * dew ≲[faint] credit := by
  unfold tollage dew credit
  price []

theorem Ticket.timed [Kit] {A : Hy ℝ} {x : Hy RunField}
    (h : Ticket .weak faint x A) (hc : Conorm x) :
    Timed (-0.5) x A := by
  refine ⟨hc, ?_, h.ell⟩
  change OBall faint (Lane.T.wt _) (wavePart x) A
  simp only [neg_add_cancel, Lane.wt_zero]
  exact h.wave

theorem Timed.chirp_map [RoughAPI] {A : Hy ℝ} {x : Hy RunField} {s : ℝ}
    (h : Timed s x A) : Timed s (chirp x) A := by
  refine ⟨?_, ?_, ?_⟩
  · exact conorm_diag (fun k => (Real.sign (tau k) : ℂ)) (omb_chirp (b := faint)) h.conorm
  · simp only [chirp_wave]; exact pay_ap omb_chirp h.wave
  · simp only [chirp_ell]; exact pay_ap omb_chirp h.ell

variable [Kit] [Pace] [Span] [RawKit] [Stage]

/-- Local effective Hessian term on pairs. -/
def board [UIdx] (i : Pane) (v : RawField) (x y : RunField) : ℂ :=
  surf i v (injectPair x) (injectPair y)

attribute [irreducible] board

namespace Surface
variable [RoughAPI] [ConAPI] [SplitAPI] [RunAPI]
variable [Timing] [GoodSpan] [RawStation] [DimAPI]
variable {i : HPane} {v : Hy RawField} {x y : Hy RunField} {A B : Hy ℝ}

theorem paired (h : Surface i v) (hx : Motif 1 x)
    (lx : Loud (red i) x) (tx : Timed (-0.5) x A) (ha : 1 ≲[coarse] A)
    {z : Hy (CField Ph)} (hz : OBall faint (temp 0.5) z (tollage * B)) :
    Paid (cbra z (lacquer i v (arch i x))) (credit * A * B) := by
  have hc := h.flank.loud_cost (by norm_num) (gray_red i) (bl_arch hx) (loud_arch hx lx)
    h.paneFilm.bill (tx.cost lx ha)
    (by aprice [dew_poly]) (by aprice [dew_poly,tollage_poly,ha])
  exact (half_pay hc hz).weaken (by aprice [tollage_dew])

theorem estimate (h : Surface i v)
    (hx : Motif 1 x) (lx : Loud (red i) x) (ly : Loud (red i) y)
    (wx : Ticket .weak faint x A) (ty : Timed 0.5 y B)
    (ha : 1 ≲[coarse] A) (hb : 1 ≲[coarse] B) :
    Paid (board i v x y) (credit * A * B) := by
  have s := h.paired hx lx (wx.timed hx.conorm) ha (ty.cost ly hb)
  simpa only [board, surf, arch] using s

/-- Perturbative skew defect in the weak norm. -/
theorem skew [BaseAPI] [RawBasic]
    (h : Surface i v) (hx : Motif 1 x) (lx : Loud (red i) x)
    (wx : Ticket .weak faint x A) (ha : 1 ≲[coarse] A)
    {β : Hy (ℝ → ℝ)} (hb : OnTime 1 β) :
    Paid (board i v x (clockMul β (chirp x))) (credit * A^2) := by
  let y : Hy (CField Ph) := lacquer i v (arch i x)
  have by' : BL y := BOp.bl h.flank.bound (bl_arch hx)
  have b : BOp (clockMul (I := Ph) β) :=
    (Flank.of_zero (gray_large i) (by aprice []) (hb.ofReal.rough_scalarOp (i := .T)) le_rfl).bound
  have lin : Vapor (cbra (clockMul β (arch i (chirp x))) y) := by
    apply Vapor.of_sub _ (h.spin hb (bl_arch hx) (loud_arch hx lx))
    simpa only [map_sub, cbra_sub_left] using Vapor.cbra_moot (b.moot (chirp_arch hx lx)) by'
  have lc := (flank_chirp (gray i)).loud₀ (gray_red i) hx.ball lx
  have tx := wx.timed hx.conorm
  have comm := tx.chirp_map.comm lc ha hb
  rw [show (-0.5:ℝ)+1 = 0.5 by norm_num] at comm
  have rem := h.paired hx lx tx ha comm
  simp only [cbra_sub_left] at rem
  have total := rem.of_sub (lin.pay (by aprice [credit_poly, ha]))
  simpa only [board, surf, arch, pow_two, mul_assoc] using total

end Surface

/-! ## Through and above the seam -/

omit [Kit] in
theorem linear_surf [UIdx] (i : Pane) (v : RawField) : Laws₂ (surf i v) := by
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · intros; simp only [surf, map_add, cbra_add_right]
  · intros; simp only [surf, map_smul, cbra_smul_right, smul_eq_mul]
  · intros; simp only [surf, map_add, cbra_add_left]
  · intros; simp only [surf, map_smul, cbra_smul_left, smul_eq_mul]

theorem linear_board [UIdx] (i : Pane) (v : RawField) : Laws₂ (board i v) := by
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · intros; simp only [board, map_add, (linear_surf i v).one.map_add]
  · intros; simp only [board, map_smul, (linear_surf i v).one.map_smul]
  · intros; simp only [board, map_add, (linear_surf i v).two.map_add]
  · intros; simp only [board, map_smul, (linear_surf i v).two.map_smul]

namespace Surface
variable [RoughAPI] [ConAPI] [RunAPI] [Timing] [GoodSpan] [RawStation]
variable {i : HPane} {v : Hy RawField} {p q : Hy ℝ} {x y : Hy RunField}

theorem erase (h : Surface i v) (hx : Motif 1 x) (hy : Motif 1 y)
    (my : Moot y) : Vapor (board i v x y) := by
  unfold board
  exact h.moot₂ (bl_inj hx) (moot_inj hy my)

variable [DimAPI]

theorem flank_left (h : Surface i v) (hx : Motif 1 x) (hy : Motif 1 y)
    (lx : Loud q x) (dy : Dim p y) (hp : gray i ≲[faint] p) (hq : p ≺[faint] q) :
    Vapor (board i v x y) := by
  unfold board
  exact h.gap hp hq (loud_inj hx (by aprice [gray_large i,hp,hq]) lx)
    (dim_inj hy (by aprice [gray_large i,hp]) dy) (bl_inj hx) (bl_inj hy)

variable [BaseAPI] [RawBasic]

theorem flank_right (h : Surface i v) (hx : Motif 1 x) (hy : Motif 1 y)
    (dx : Dim p x) (ly : Loud q y) (hp : gray i ≲[faint] p) (hq : p ≺[faint] q) :
    Vapor (board i v x y) := by
  unfold board
  exact h.gap' hp hq (dim_inj hx (by aprice [gray_large i,hp]) dx)
    (loud_inj hy (by aprice [gray_large i,hp,hq]) ly) (bl_inj hx) (bl_inj hy)

variable [SplitAPI] {A : Hy ℝ}

theorem above (h : Surface i v) (hx : Motif 1 x) (hy : Motif 1 y)
    (wx : Ticket .weak faint x A) (ha : 1 ≲[coarse] A)
    (ly : Loud q y) (ty : Timed 0.5 y 1) (hq : red i ≺[faint] q) :
    Paid (board i v x y) (credit * A) := by
  let r : Hy ℝ := red i
  have hl := motif_lp r hx
  have dm : Dim (red i) (lp r x) := dim_lp (.of_forall (red_pos _))
  have lo := h.flank_right hl hy dm ly (by aprice [gray_red i]) hq
  have hi := h.estimate (hx.sub hl) (loud_lp r)
    (ly.mono (by aprice [hq])) (wx.sub (wx.low_weak r)) ty ha (by aprice [])
  simp only [mul_one] at hi
  have total := hi.add (lo.pay (by aprice [credit_poly,ha]))
  refine total.congr (.of_forall ?_)
  intro
  rw [(linear_board ..).one.map_sub, sub_add_cancel]

/-- Final cancellation lemma for the nonlinear comparison.
`d` is the (wide-localized) high part; `x` the same plus
a sliced residual after removing a boot representative.
`e` is the red piece of that residual.
`t` tests the work with a high variation; `s` tests with a sliced variation.
We need three facts on these tests:

* the high test is indeed high
* up to negligible error it's a clock times chirp on `d`
* modulo the lower frequencies, the same is true for
  the sliced test on `e`.

Thus we pay here with **quadratic** accuracy in the weak bill.
-/
theorem work (h : Surface i v) (hq : red i ≺[faint] q)
    {d e t s : Hy RunField} {c : Hy ℂ} {β : Hy (ℝ → ℝ)}
    (ha : 1 ≲[coarse] A) (hc : ‖c‖ ≐[coarse] 1) (hb : OnTime 1 β)
    (hx : Motif 1 x) (hd : Motif 1 d) (he : Motif 1 e)
    (wd : Ticket .weak faint d A) (we : Ticket .weak faint e A)
    (ld : Loud q d) (le : Loud (red i) e)
    (dx : Dim (red i) (x - (d+e)))
    (ht : Motif 1 t) (hs : Motif 1 s)
    (lt : Loud q t)
    (mt : Moot (t - c • clockMul β (chirp d)))
    (ds : Dim (red i) (s - c • clockMul β (chirp e))) :
    Paid (board i v x t + board i v d s) (‖c‖ * (credit * A ^ 2)) := by
  have sep : gray i ≲[faint] red i := by aprice [gray_red i]
  have br := (hb.ofReal.rough_scalarOp (I := RunIx) (i := .T)).mono_budget faint_le
  have m {u : Hy RunField} (hu : Motif 1 u) : Motif 1 (c • clockMul β (chirp u)) := by
    simpa only [one_mul] using
      ((motif_chirp hu).rough₁ br).smul (show ‖c‖ ≲[coarse] 1 by aprice [hc])
  have both := hd.add he
  -- Replace to arrange a difference of skew works
  have errX := h.flank_right (hx.sub both) ht dx lt sep hq
  have errT := h.erase both (ht.sub (m hd)) mt
  have errS := h.flank_left hd (hs.sub (m he)) ld ds sep hq
  have square₁ := h.skew both ((ld.mono (by aprice [hq])).add le) (wd.add we) ha hb
  have square₂ := h.skew he le we ha hb

  refine (((square₁.sub square₂).scale c).add
    (((errX.add errT).add errS).pay (by aprice [ha,hc,credit_poly]))).congr (.of_forall ?_)
  intro
  have lin := linear_board i v
  simp only [map_add, lin.one.map_sub, lin.two.map_sub, lin.two.map_smul, lin.one.map_add,
    lin.two.map_add, smul_eq_mul]
  ring

end Surface

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau
