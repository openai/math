module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APITail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# Localization on the cylinder in the escape argument

More on temporal estimates; locality of derivatives and off-diagonal
gains for the operators involved in the equation.

* `Mask`: smooth scalar multipliers costed to all fixed orders.
* `Hover`: enrich `Flight` to also track commuting up to twice with
  any mask.
* `faceJet`: time derivatives when there are smooth extensions
  from each side of the wall.
* Bounds on the operators in the equation (see `Nib.OK`),
  even with two commutators.
* Time gates versus masks. In particular one can exploit control
  which only holds in a certain time range.
* `Residual.localize`: The vector in the tail argument can be cut off
  and it still solves the equations (with further localization in
  the conclusion). In particular, taking a (smooth) cutoff supported
  inside a chart, we have a good input for the transfer from the cylinder
  to a torus.
* `timeOp`: iterated time derivative. Locality lemma `timeOp_local`:
  if smooth scalar multipliers agree around points where a cutoff is nonzero,
  then they have the same effect when followed by any number of time
  derivatives and finally multiplication by that cutoff.
  We check the agreement using individual columns of composite operators.
  In particular, multiplying by something identically zero or one near
  the region under consideration causes no difficulty.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RM.Charge RM.Matcalc FilterAll
open RM Ultra Micro Years MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J K : Type}

/-! ## Getting started with temporal operators -/

theorem mbd_frame0 [Period] (s : ℝ) :
    MBd (temp (s+1)) (temp s) (frameOp (I := I) 0) 1 := by
  rw [frameOp_zero]
  refine .diag zero_le_one fun p => ?_
  simp only [temp_apply, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Real.rpow_add (tlam_pos _), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (abs_tau_le _) (Real.rpow_pos_of_pos (tlam_pos _) _).le

section
variable [Request] [Design] [Scene]

@[charge_rule] theorem Cost.frame0 (s : ℝ) : Cost (s+1) s (frameOp (I := I) 0) :=
  RBd.of_ball (.of_forall (mbd_frame0 s))

@[charge_rule] theorem Flight.frame0 : Flight 1 1 (frameOp (I := I) 0) :=
  .of_all zero_le_one le_rfl Cost.frame0

variable {f g : Hy (ESU → ℂ)} {A B : Hy (COp I J)} {C : Hy (COp J K)} {m n w v : ℝ}

abbrev Mask (f : Hy (ESU → ℂ)) : Prop := Coeff coarse 1 f

section
variable [Fintype I] [Fintype J] [RoughAPI]

theorem Cost.smooth (ha : Smooth coarse 1 m A) (hm : m ≤ 0) (s : ℝ) : Cost (s+m) s A :=
  (ha.tt hm).shift.bound s

theorem Flight.smooth (ha : Smooth coarse 1 m A) (hm : m ≤ 0) : Flight m 0 A :=
  .of_all le_rfl hm (Cost.smooth ha hm)

theorem Mask.cost (hf : Mask f) (s : ℝ) : Cost s s (scalarOp (I := I) f) :=
  (Cost.smooth hf.smooth_scalarOp le_rfl s).raise (add_zero _).le

theorem Mask.flight (hf : Mask f) : Flight 0 0 (scalarOp (I := I) f) :=
  Flight.smooth hf.smooth_scalarOp le_rfl

theorem Mask.swift (hf : Mask f) : Swift (scalarOp (I := I) f) := hf.flight.swift

theorem Mask.absorb [BaseAPI] (hf : Mask f) (hg : Mask g) (h : Ev (∀ y, f y * g y = f y)) :
    Ev (scalarOp (I := I) f ⊚ scalarOp g = scalarOp f) := by
  filter_upwards [hf.memLp (p := 2), hg.memLp (p := 2), h] with i hf hg he
  exact (scalarOp_mul_scalarOp hf hg).trans (congrArg scalarOp (funext he))

end

/-! ## Second commutator algebra -/

def peel [Period] (f : ESU → ℂ) (A : COp I J) : COp I J :=
  scalarOp f ⊚ A - A ⊚ scalarOp f

/-- Temporal order as in `Flight`, but also gaining a derivative
each time we commute with a scalar cutoff (up to twice). We use the same
cutoff twice; see `distant` below. -/
structure Hover (m w : ℝ) (A : Hy (COp I J)) : Prop where
  flight : Flight m w A
  peel1 {f : Hy (ESU → ℂ)} : Mask f → Flight (m-1) w (peel f A)
  peel2 {f : Hy (ESU → ℂ)} : Mask f → Flight (m-2) w (peel f (peel f A))

namespace Hover

theorem congr (ha : Hover m w A) (h : Ev (A = B)) : Hover m w B where
  flight := ha.flight.congr h
  peel1 hf := (ha.peel1 hf).congr (filter_all _ => congrArg _ ¡h)
  peel2 hf := (ha.peel2 hf).congr (filter_all _ => congrArg _ (congrArg _ ¡h))

@[charge_adjust] theorem adjust (ha : Hover m w A) (hm : m ≤ n) (hw : w ≤ v) :
    Hover n v A where
  flight := ha.flight.adjust hm hw
  peel1 hf := (ha.peel1 hf).adjust (sub_le_sub hm le_rfl) hw
  peel2 hf := (ha.peel2 hf).adjust (sub_le_sub hm le_rfl) hw

theorem add (ha : Hover m w A) (hb : Hover m w B) : Hover m w (A+B) where
  flight := ha.flight.add hb.flight
  peel1 hf := ((ha.peel1 hf).add (hb.peel1 hf)).congr (by unfold peel; matcalc)
  peel2 hf := ((ha.peel2 hf).add (hb.peel2 hf)).congr (by unfold peel; matcalc)

theorem smul (ha : Hover m w A) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Hover m w (c • A) where
  flight := ha.flight.smul hc
  peel1 hf := ((ha.peel1 hf).smul hc).congr (by unfold peel; matcalc)
  peel2 hf := ((ha.peel2 hf).smul hc).congr (by unfold peel; matcalc)

theorem neg (ha : Hover m w A) : Hover m w (-A) :=
  (ha.smul (c := -1) (by price [])).congr (by matcalc)

theorem sub (ha : Hover m w A) (hb : Hover m w B) : Hover m w (A-B) :=
  (ha.add hb.neg).congr (by matcalc)

theorem mul [Fintype I] [Fintype J] [Fintype K] [RoughAPI]
    (hc : Hover m w C) (ha : Hover n v A) : Hover (m+n) (w+v) (C ⊚ A) where
  flight := hc.flight.mul ha.flight
  peel1 {f} hf := by
    have h : Flight (m+n-1) (w+v) (peel f C ⊚ A + C ⊚ peel f A) := by
      charge [hc.flight, ha.flight, hc.peel1 hf, ha.peel1 hf] <;> linarith
    refine h.congr ?_
    unfold peel
    matcalc using [hc.flight.swift, ha.flight.swift, hf.swift (I := I),
      hf.swift (I := J), hf.swift (I := K)]
  peel2 {f} hf := by
    have h : Flight (m+n-2) (w+v) (peel f (peel f C) ⊚ A + C ⊚ peel f (peel f A) +
        (peel f C ⊚ peel f A + peel f C ⊚ peel f A)) := by
      charge [hc.flight, ha.flight, hc.peel1 hf, ha.peel1 hf, hc.peel2 hf, ha.peel2 hf]
        <;> linarith
    refine h.congr ?_
    unfold peel
    matcalc using [hc.flight.swift, ha.flight.swift, hf.swift (I := I),
      hf.swift (I := J), hf.swift (I := K)]

open scoped ComplexConjugate in
theorem dag [RoughAPI] (ha : Hover m w A) : Hover m w A† := by
  have d (L : Type) (f : Hy (ESU → ℂ)) :
      Ev ((scalarOp (I := L) fun y => conj (f y))† = scalarOp f) :=
    .of_forall (((congrArg MatOp.dag (dag_scalarOp f)).symm.trans (MatOp.dag_dag _)))
  refine ⟨ha.flight.dag, fun {f} hf => (ha.peel1 hf.conj).dag.neg.congr ?_,
    fun {f} hf => (ha.peel2 hf.conj).dag.congr ?_⟩
  all_goals unfold peel; matcalc [d I f, d J f]

attribute [charge_rule] add smul neg sub mul dag

/-! ### Getting off-diagonal estimates

If the outer cutoff is supported where an intermediate cutoff is one,
and we are interested in applying to inputs away from that cutoff,
we can benefit fully from second commutator gains.
-/

section
variable [Fintype I] [Fintype J] [RoughAPI]

theorem distant [BaseAPI] (ha : Hover m w A) (hf : Mask f) (hg : Mask g)
    (h : Ev (∀ y, f y * g y = f y)) {x : Hy (CField I)}
    (hx : Nimble x) (h0 : Ev (scalarOp g x = 0)) :
    ∃ U : Hy (COp I J), Flight (m-2) w U ∧ Ev (U x = scalarOp f (A x)) := by
  refine ⟨scalarOp f ⊚ peel g (peel g A), ?_, ?_⟩
  · charge [hf.flight (I := J), ha.peel2 hg] <;> simp
  unfold peel
  matcalc [hf.absorb (I := J) hg h, h0] using [hf.swift (I := J),
    hg.swift (I := I), hg.swift (I := J), ha.flight.swift, hx]

/-! ### Examples -/

private theorem peel_smooth (ha : Smooth coarse 1 m A) (hf : Mask f) :
    Smooth coarse 1 (m-1) (peel f A) := by
  simpa only [one_mul, peel] using ha.comm_scalarOp hf

private theorem mk_smooth (ha : Smooth coarse 1 m A) (hm : m ≤ 1)
    (h : Flight m w A) : Hover m w A where
  flight := h
  peel1 hf :=
    (Flight.smooth (peel_smooth ha hf) (sub_nonpos.mpr hm)).adjust le_rfl h.nonneg
  peel2 hf :=
    (Flight.smooth (peel_smooth (peel_smooth ha hf) hf) (by linarith)).adjust
      (by linarith) h.nonneg

theorem smooth (ha : Smooth coarse 1 m A) (hm : m ≤ 0) : Hover m 0 A :=
  mk_smooth ha (hm.trans zero_le_one) (.smooth ha hm)

@[charge_rule] theorem frame0 : Hover 1 1 (frameOp (I := I) 0) :=
  mk_smooth (Smooth.frameOp _) le_rfl .frame0

theorem matrix [BaseAPI] {M : Hy (ESU → Matrix J I ℂ)}
    (hm : Ev (MemLp M 2 cylVol)) (ha : Flight 0 0 (matrixOp M)) :
    Hover 0 0 (matrixOp M) := by
  have hp {f : Hy (ESU → ℂ)} (hf : Mask f) : Ev (peel f (matrixOp M) = 0) := by
    filter_upwards [hm, hf.memLp (p := 2)] with i hm h
    exact sub_eq_zero.mpr
      ((scalarOp_mul_matrixOp h hm).trans (matrixOp_mul_scalarOp hm h).symm)
  refine ⟨ha, fun hf => Flight.zero.congr (MC.rev (hp hf)), fun {f} hf => Flight.zero.congr ?_⟩
  filter_upwards [hp hf] with i he
  rw [he]
  unfold peel
  matcalc

end

end Hover

end

/-! ## Two-sided smooth coefficients

Differentiation along the cylinder does not see the interface.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def faceJet (F : Bool → ESU → E) (j : ℕ) (p : ESU) : E :=
  Ederivs (List.replicate j 0) (F (face p)) p

section
variable [Period]

structure Halves (F : Bool → ESU → E) : Prop where
  per (b : Bool) : Per (F b)
  smooth (b : Bool) : Cm ESU ∞ (F b)

namespace Halves

variable {F : Bool → ESU → E}

theorem deriv (h : Halves F) (j : ℕ) (t : ℝ) (x : S3) :
    HasDerivAt (fun u => faceJet F j (u,x)) (faceJet F (j+1) (t,x)) t :=
  hasDerivAt_Ederiv (((h.smooth (face (t,x))).Ederivs _).of_le (by simp)).cmAt

variable [BaseAPI]

theorem jetPer (h : Halves F) (j : ℕ) : Per (faceJet F j) :=
  fun p => (h.per (face p)).ederivs _ ((h.smooth _).of_le (WithTop.coe_le_coe.mpr le_top)) p

theorem memLp (h : Halves F) (j : ℕ) {p : ENNReal} : MemLp (faceJet F j) p cylVol := by
  classical
  let s : Set ESU := {x | 0 ≤ ESU.z x}
  let g b := Ederivs (List.replicate j 0) (F b)
  have k (b) : MemLp (g b) p cylVol :=
    memLp_cylVol ((h.smooth _).Ederivs _).continuous
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (ESU.cm_z (k := 1)).continuous.measurable
  have he : faceJet F j = s.piecewise (g true) (g false) := by
    funext x
    change g (decide (0 ≤ ESU.z x)) x = _
    by_cases b : 0 ≤ ESU.z x
    · rw [decide_eq_true b, Set.piecewise_eq_of_mem s _ _ (show x ∈ s from b)]
    · rw [decide_eq_false b, Set.piecewise_eq_of_notMem s _ _ (show x ∉ s from b)]
  rw [he]
  exact .piecewise hs ((k _).restrict _) ((k _).restrict _)

theorem integrable (h : Halves F) (j : ℕ) : Integrable (faceJet F j) cylVol :=
  (h.memLp j).integrable le_top

theorem bounded (h : Halves F) (j : ℕ) : ∃ C : ℝ, ∀ p, ‖faceJet F j p‖ ≤ C := by
  choose C hC using fun b =>
    ((h.per b).ederivs (List.replicate j 0)
      ((h.smooth b).of_le (WithTop.coe_le_coe.mpr le_top))).exists_bound
        ((h.smooth b).Ederivs _).continuous
  obtain ⟨c,hc⟩ := Set.finite_range C |>.bddAbove
  exact ⟨c, fun p => (hC _ p).trans (hc ⟨_,rfl⟩)⟩

theorem tempJet (h : Halves F) (j n : ℕ) {C : ℝ}
    (hb : ∀ i ≤ n, ∀ p, ‖faceJet F (j+i) p‖ ≤ C) :
    TempJet n (fun i => faceJet F (j+i)) C where
  per i _ := h.jetPer (j+i)
  meas _ _ := (h.integrable _).aestronglyMeasurable
  bound i hi := Filter.Eventually.of_forall (hb i hi)
  deriv i _ := Filter.Eventually.of_forall fun x t => h.deriv (j+i) t x

theorem exists_tempJet (h : Halves F) (j n : ℕ) :
    ∃ C : ℝ, TempJet n (fun i => faceJet F (j+i)) C := by
  choose C hC using fun i => h.bounded (j+i)
  obtain ⟨c,hc⟩ := ((Set.finite_Iic n).image C).bddAbove
  exact ⟨c, h.tempJet j n fun i hi p => (hC i p).trans (hc ⟨_, hi, rfl⟩)⟩

variable [Fintype I] [Fintype J]

theorem coeff_frame {F : Bool → ESU → Arr I} (h : Halves F) (j : ℕ) :
    frameOp 0 (coeff (faceJet F j)) = coeff (faceJet F (j+1)) :=
  frameOp_zero_coeff (h.jetPer _) (h.integrable _) (h.integrable _)
    (Filter.Eventually.of_forall fun x t => h.deriv j t x)

variable {M : Bool → ESU → Matrix J I ℂ}

theorem comm (h : Halves M) (j : ℕ) :
    frameOp 0 ⊚ matrixOp (faceJet M j) - matrixOp (faceJet M j) ⊚ frameOp 0 =
      matrixOp (faceJet M (j+1)) :=
  comm_frameOp_zero_matrixOp (h.jetPer _) (h.integrable _) (h.integrable _)
    (Filter.Eventually.of_forall fun x t => h.deriv j t x)

theorem maps (h : Halves M) (j : ℕ) (s : ℝ) :
    MMaps (temp s) (temp s) (matrixOp (faceJet M j)) :=
  let ⟨n, hn⟩ := exists_nat_gt |s|
  let ⟨_, he⟩ := h.exists_tempJet j n
  (he.mbd_matrix hn.le).maps

end Halves

end

section
variable [Request] [Design] [Scene]

namespace LowCoeff

variable {F : Hy (Bool → ESU → E)}

theorem halves (h : ∀ b, LowCoeff (F b)) : Ev (Halves F) := by
  filter_upwards [(h true).per, (h false).per, (h true).smooth, (h false).smooth]
    with i t f t' f'
  exact ⟨fun | true => t | false => f, fun | true => t' | false => f'⟩

end LowCoeff

omit [Request] [Design] [Scene] in
theorem one_value {α : Type*} [Finite α] (x : Hy α) : ∃ a : α, Ev (x = a) := by
  by_contra h
  have hb : Ev (∀ a : α, x ≠ a) := Filter.eventually_all.mpr fun a =>
    ev_not.mpr (fun ha => h ⟨a,ha⟩)
  obtain ⟨i, hi⟩ := hb.exists
  exact hi _ rfl

namespace LowCoeff

variable {F : Hy (Bool → ESU → E)}

theorem uniformFace (h : ∀ b, LowCoeff (F b)) :
    ∃ C : Hy ℝ, C ≲[coarse] 1 ∧ Ev (∀ j ≤ 100, ∀ p, ‖faceJet F j p‖ ≤ C) := by
  have hu (y : Hy (Fin 101 × ESU)) (_ : Ev True) :
      ‖faceJet F y.1 y.2‖ ≲[coarse] 1 := by
    obtain ⟨j,hj⟩ := one_value y.1
    obtain ⟨b,hb⟩ := one_value (face y.2)
    have he : Ev (‖faceJet F y.1 y.2‖ ≤ ‖Ederivs (List.replicate j.val 0) (F b) y.2‖) := by
      filter_upwards [hj,hb] with i hi hi'
      rw [faceJet, hi, hi']
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) he).trans
      ((h b).bound _ (by rw [List.length_replicate]; omega) _)
  obtain ⟨C,hC,_,he⟩ := coarse.uniform
    (fun _ : Fin 101 × ESU => True) (fun y => ‖faceJet F y.1 y.2‖) (fun _ => 1) hu
  refine ⟨C, coarse.bound_one.mpr hC, ?_⟩
  filter_upwards [he] with i hi j hj p
  simpa using hi (⟨j, by omega⟩,p) trivial

variable [Fintype I] [Fintype J] [BaseAPI] {M : Hy (Bool → ESU → Matrix J I ℂ)}

theorem flight (h : ∀ b, LowCoeff (M b)) (j : ℕ) (hj : j ≤ 94) :
    Flight 0 0 (matrixOp (faceJet M j)) := by
  refine .level (.of_maps 0 fun s => ?_) fun s hs => ?_
  · rw [add_zero]
    exact (halves h).mono fun hh => hh.maps j s
  · obtain ⟨C,hC,hb⟩ := uniformFace h
    have he : Ev (MBd (temp s) (temp s) (matrixOp (faceJet M j))
        (3 ^ 6 * (dimCost I J * C))) := by
      filter_upwards [halves h,hb] with i hh hb
      exact (hh.tempJet j 6 (fun k hk => hb (j+k) (by omega))).mbd_matrix (by simpa using hs)
    exact ⟨_,he,by price [hC]⟩

variable [RoughAPI]

theorem hover (h : ∀ b, LowCoeff (M b)) (j : ℕ) (hj : j ≤ 94) :
    Hover 0 0 (matrixOp (faceJet M j)) :=
  .matrix ((halves h).mono fun hh => hh.memLp _) (flight h j hj)

theorem hover_face (h : ∀ b, LowCoeff (M b)) :
    Hover 0 0 (matrixOp fun y => M (face y) y) :=
  hover h 0 (by decide)

end LowCoeff

/-! ## The operators in the equation -/

namespace Nib
omit [Scene]
variable [Period] [Fintype I] (B : Nib I J)

def rightOp : COp I I :=
  B.A ⊚ frameOp 0 + B.skew + ((D : ℂ) + 1) • B.Mt

def leftOp : COp I I :=
  frameOp 0 ⊚ B.A + B.skew + (D : ℂ) • B.Mt

theorem right_eq (x : CField I) : B.right x = B.rightOp x := by
  simp only [rightOp, right, MatOp.add_ap, MatOp.smul_ap, frameOp_zero, MatOp.mul_diag_ap]

theorem left_eq (x : CField I) : B.left x = B.leftOp x := by
  simp only [leftOp, left, MatOp.add_ap, MatOp.smul_ap, frameOp_zero, MatOp.diag_mul_ap]

end Nib

variable [Fintype I]

namespace Nib.OK
variable [Fintype J] [RoughAPI] {B : Hy (Nib I J)}

theorem vac_hover (h : OK B) : Hover 0 0 B.vac :=
  .smooth (h.vac.smooth.mono_budget (Budget.subpow_le_poly ..)) le_rfl

theorem c_hover (h : OK B) : Hover 0 0 B.c :=
  .smooth h.c le_rfl

variable [BaseAPI]

theorem M_hover (h : OK B) :
    Hover 0 0 (matrixOp fun y => B.M (face y) y) :=
  LowCoeff.hover_face h.M

theorem e_hover (h : OK B) :
    Hover 0 0 (matrixOp fun y => B.e (face y) y) :=
  LowCoeff.hover_face h.e

theorem A_hover (h : OK B) : Hover 0 0 B.A :=
  h.vac_hover.add h.M_hover

theorem Mt_hover (h : OK B) : Hover 0 0 B.Mt :=
  LowCoeff.hover h.M 1 (by decide)

theorem skew_hover (h : OK B) : Hover 0 0 B.skew := by
  unfold skew; dsimp only
  charge [h.e_hover, h.c_hover]
  all_goals simp

theorem right_hover (h : OK B) : Hover 1 1 B.rightOp := by
  unfold rightOp
  charge [h.A_hover, h.skew_hover, h.Mt_hover] <;> price []

theorem left_hover (h : OK B) : Hover 1 1 B.leftOp := by
  unfold leftOp
  charge [h.A_hover, h.skew_hover, h.Mt_hover] <;> price []

end Nib.OK

/-! ## Time gates -/

section
omit [Scene]
variable [Moment]

theorem measurable_foldTime : Measurable foldTime := by
  have h : Measurable (fun t => toIcoDiv Yperiod_pos (-(Yperiod / 2)) t) := by
    simp only [toIcoDiv_eq_floor]
    exact Int.floor_mono.measurable.comp ((measurable_id.sub_const _).div_const _)
  have k : Measurable (fun n : ℤ => n • Yperiod) := measurable_of_countable _
  exact measurable_id.sub (k.comp h)

open Classical in
def switch (S : Set ℝ) (y : ESU) : ℂ := if foldTime y.1 ∈ S then 1 else 0

variable {S : Set ℝ}

theorem measurable_switch (h : MeasurableSet S) : Measurable (switch S) :=
  .ite ((measurable_foldTime.comp measurable_fst) h) measurable_const measurable_const

theorem norm_switch_le (S : Set ℝ) (y : ESU) : ‖switch S y‖ ≤ 1 := by
  unfold switch; split <;> simp

theorem memLp_switch (h : MeasurableSet S) {p : ENNReal} : MemLp (switch S) p cylVol :=
  .of_bound (measurable_switch h).aestronglyMeasurable 1 (.of_forall (norm_switch_le S))

variable [BaseAPI]

theorem mbd_gate (h : MeasurableSet S) : MBd 1 1 (gate (I := I) S) 1 :=
  mbd_scalarOp (measurable_switch h).aestronglyMeasurable (.of_forall (norm_switch_le S))

theorem absorb_scalar {f g : ESU → ℂ} (hf : MemLp f ⊤ cylVol) (hg : MemLp g ⊤ cylVol)
    (h : ∀ y, f y * g y = f y) {x : CField I} (hx : Fits 1 x) :
    scalarOp f (scalarOp g x) = scalarOp f x := by
  rw [← (mmaps_scalarOp hf).mul_ap (mmaps_scalarOp hg) hx,
      scalarOp_mul_scalarOp (hf.mono_exponent le_top) (hg.mono_exponent le_top)]
  rw [show (fun y => f y * g y) = f from funext h]

theorem absorb_gate {f : ESU → ℂ} (hf : MemLp f ⊤ cylVol) (hs : MeasurableSet S)
    (h : ∀ y, f y ≠ 0 → foldTime y.1 ∈ S) {x : CField I} (hx : Fits 1 x) :
    scalarOp f (gate S x) = scalarOp f x := by
  refine absorb_scalar hf (memLp_switch hs) (fun y => ?_) hx
  by_cases e : f y = 0
  · rw [e, zero_mul]
  · rw [switch, ite_eq_left (h y e), mul_one]

theorem gate_absorb (hs : MeasurableSet S) {f : ESU → ℂ} (hf : MemLp f ⊤ cylVol)
    (h : ∀ y : ESU, foldTime y.1 ∈ S → f y = 1) {x : CField I} (hx : Fits 1 x) :
    gate S (scalarOp f x) = gate S x := by
  refine absorb_scalar (memLp_switch hs) hf (fun y => ?_) hx
  unfold switch
  split
  next he => rw [h y he, mul_one]
  next => rw [zero_mul]

end

variable [BaseAPI]

theorem Cost.gate {S : Hy (Set ℝ)} (h : Ev (MeasurableSet S)) :
    Cost 0 0 (gate (I := I) S) :=
  cost0.mpr (RBd.of_ball (h.mono mbd_gate))

def ActiveIn [Moment] (f : ESU → ℂ) (S : Set ℝ) : Prop :=
  ∀ y, f y ≠ 0 → foldTime y.1 ∈ S

variable [RoughAPI]

namespace Mask
variable {f : Hy (ESU → ℂ)} {S : Hy (Set ℝ)} {x : Hy (CField I)}

theorem absorb_gate (hf : Mask f) (hs : Ev (MeasurableSet S))
    (h : Ev (ActiveIn f S)) (hx : Ev (Fits 1 x)) :
    Ev (scalarOp f (gate S x) = scalarOp f x) :=
  filter_all _ => Escape.absorb_gate ¡(hf.memLp (p := ⊤)) ¡hs ¡h ¡hx

theorem gate_absorb (hf : Mask f) (hs : Ev (MeasurableSet S))
    (h : Ev (∀ y : ESU, foldTime y.1 ∈ S → f y = 1)) (hx : Ev (Fits 1 x)) :
    Ev (gate S (scalarOp f x) = gate S x) :=
  filter_all _ => Escape.gate_absorb ¡hs ¡(hf.memLp (p := ⊤)) ¡h ¡hx

theorem crop (hf : Mask f) (hs : Ev (MeasurableSet S)) (h : Ev (ActiveIn f S))
    (hx : Ev (Fits 1 x)) (hd : Moot (gate S x)) :
    Dust 0 (scalarOp f x) :=
  (Dust.ap (hf.cost 0) (dust0.mpr hd)).congr (hf.absorb_gate hs h hx)

end Mask

/-! ## Localization of the tail equations -/

namespace Hover

variable {A : Hy (COp I I)} {f a g : Hy (ESU → ℂ)}
variable {x : Hy (CField I)} {S : Hy (Set ℝ)}

/-- For the order-zero equation, the localized field satisfies the
equation even globally (assuming the cutoff is supported in good times). -/
theorem cut0 (ha : Hover 0 0 A) (hf : Mask f) (hs : Ev (MeasurableSet S))
    (h : Ev (ActiveIn f S)) (hx : Nimble x) (hd : Dust (-1) x) (hm : Moot (gate S (A x))) :
    Dust 0 (A (scalarOp f x)) := by
  have h₁ := hf.crop hs h (ha.flight.swift.ap hx).fits hm
  have h₂ : Dust 0 (peel f A x) := by charge [ha.peel1 hf, hd] <;> norm_num
  refine (h₁.sub h₂).congr ?_
  unfold peel
  matcalc using [ha.flight.swift, hf.swift (I := I), hx]

/-- For the first-order equation, we ask again that the localized field
satisfy the equation, but only where the cutoff is one (and in good times).
We use an intermediate cutoff. -/
theorem cut1 (ha : Hover 1 1 A) (hf : Mask f) (ha' : Mask a) (hg : Mask g)
    (hs : Ev (MeasurableSet S)) (h : Ev (ActiveIn g S))
    (hga : Ev (∀ y, g y * a y = g y)) (haf : Ev (∀ y, a y * f y = a y))
    (hx : Nimble x) (hd : Dust (-1) x) (hm : Moot (gate S (A x))) :
    Dust 0 (scalarOp g (A (scalarOp f x))) := by
  have h₁ := hg.crop hs h (ha.flight.swift.ap hx).fits hm
  have h0 : Ev (scalarOp a (x - scalarOp f x) = 0) := by
    matcalc [ha'.absorb (I := I) hf haf] using [hx, ha'.swift (I := I), hf.swift (I := I)]
  have hn := hx.sub (hf.swift.ap hx)
  obtain ⟨U,hU,e⟩ := ha.distant hg ha' hga hn h0
  have h₂ : Dust 0 (U (x - scalarOp f x)) := by
    charge [hU, hd, hf.flight (I := I)] <;> norm_num
  exact (h₁.sub (h₂.congr e)).congr (by matcalc)

end Hover

namespace Residual

variable [Span]
variable {B : Hy (Nib I J)} {z : Hy (CField I)}

omit [BaseAPI] [RoughAPI] in
theorem nimble (hz : Residual B z) : Nimble z := hz.swift

omit [BaseAPI] [RoughAPI] in
theorem dust (hz : Residual B z) : Dust (-1) z := hz.high

omit [BaseAPI] [RoughAPI] in
theorem tier (hz : Residual B z) : Tier 0 z := tier0.mpr hz.bound

theorem localize [Fintype J] (hz : Residual B z) (hb : Nib.OK B) {f a g : Hy (ESU → ℂ)}
    (hf : Mask f) (ha : Mask a) (hg : Mask g)
    (h : Ev (ActiveIn f stage))
    (hga : Ev (∀ y, g y * a y = g y)) (haf : Ev (∀ y, a y * f y = a y)) :
    Dust 0 (B.A (scalarOp f z)) ∧
    Dust 0 (scalarOp g (B.right (scalarOp f z))) ∧
    Dust 0 (scalarOp g (B.left (scalarOp f z))) := by
  have hs : Ev (MeasurableSet stage) := .of_forall measurableSet_Icc
  have h' : Ev (ActiveIn g stage) := by
    filter_upwards [h,hga,haf] with i h₀ e e' y hy
    exact h₀ _ (right_ne_zero_of_mul ((e' y).symm ▸ right_ne_zero_of_mul ((e y).symm ▸ hy)))
  simp only [Nib.right_eq, Nib.left_eq]
  have hr := hz.right
  have hl := hz.left
  simp only [Nib.right_eq, Nib.left_eq] at hr hl
  exact ⟨hb.A_hover.cut0 hf hs h hz.nimble hz.dust hz.base,
    hb.right_hover.cut1 hf ha hg hs h' hga haf hz.nimble hz.dust hr,
    hb.left_hover.cut1 hf ha hg hs h' hga haf hz.nimble hz.dust hl⟩

end Residual

end

/-! ## Iterated temporal derivatives and support -/

section
variable [Period]

/-- Iterated time derivative. -/
abbrev timeOp (j : ℕ) : COp I I := framesOp (List.replicate j 0)

theorem timeOp_zero : timeOp (I := I) 0 = 1 := framesOp_nil

theorem timeOp_succ (j : ℕ) : timeOp (I := I) (j+1) = frameOp 0 ⊚ timeOp j :=
  framesOp_cons ..

theorem timeOp_one : timeOp (I := I) 1 = frameOp 0 := by
  rw [timeOp_succ, timeOp_zero, MatOp.mul_one]

theorem timeOp_zero_ap (x : CField I) : timeOp 0 x = x := by
  rw [timeOp_zero, MatOp.one_ap]

theorem timeOp_succ_ap (j : ℕ) (x : CField I) : timeOp (j+1) x = frameOp 0 (timeOp j x) := by
  rw [timeOp_succ, frameOp_zero, MatOp.diag_mul_ap]

theorem mbd_timeOp (j : ℕ) (s : ℝ) :
    MBd (temp (s+j)) (temp s) (timeOp (I := I) j) 1 := by
  induction j generalizing s with
  | zero =>
    rw [timeOp_zero, Nat.cast_zero, add_zero]
    exact .one
  | succ j ih =>
    rw [timeOp_succ, Nat.cast_succ, add_comm _ 1, ← add_assoc]
    simpa only [mul_one] using (mbd_frame0 s).mul (ih (s+1))

theorem mbd_timeOp0 (j : ℕ) :
    MBd (temp j) 1 (timeOp (I := I) j) 1 := by
  simpa only [SobWt.zero, zero_add] using mbd_timeOp j 0

variable [Fintype I] [BaseAPI]
variable {f f' g : ESU → ℂ}

theorem maps_scalar (hp : Per f) (hf : Cm ESU ∞ f) (s : ℝ) :
    MMaps (temp s) (temp s) (scalarOp (I := I) f) :=
  let ⟨n, hn⟩ := exists_nat_gt |s|
  have h : Halves (fun _ => f) := ⟨fun _ => hp, fun _ => hf⟩
  let ⟨_, he⟩ := h.exists_tempJet 0 n
  (he.mbd_scalar hn.le).maps

private theorem local_col (hp : Per f) (hf : Cm ESU ∞ f)
    (hg : MemLp g 2 cylVol) (j : ℕ) (p : CIdx × I) :
    (scalarOp g ⊚ timeOp j ⊚ scalarOp f).col p =
      coeff (fun y => g y • Ederivs (List.replicate j 0) (fun z => f z • cWave p z) y) := by
  let q y := f y • cWave p y
  have hpq : Per q := hp.map₂ (CRep.wave p).per (· • ·)
  have hcq : Cm ESU ∞ q := hf.smul (cm_cWave p)
  rw [MatOp.mul_col, MatOp.mul_col, scalarOp_col, timeOp,
      ← coeff_Ederivs hpq _ (hcq.of_le (WithTop.coe_le_coe.mpr le_top))]
  exact scalarOp_coeff hg (memLp_cylVol (hcq.Ederivs _).continuous)

open Filter
open scoped Topology

theorem timeOp_local (hp : Per f) (hf : Cm ESU ∞ f) (hp' : Per f') (hf' : Cm ESU ∞ f')
    (hg : MemLp g ⊤ cylVol) (h : ∀ y, g y ≠ 0 → f =ᶠ[𝓝 y] f')
    (j : ℕ) {x : CField I} (hx : Fits (temp j) x) :
    scalarOp g (timeOp j (scalarOp f x)) = scalarOp g (timeOp j (scalarOp f' x)) := by
  have he : scalarOp (I := I) g ⊚ timeOp j ⊚ scalarOp f =
      scalarOp g ⊚ timeOp j ⊚ scalarOp f' := by
    refine MatOp.ext_col fun p => ?_
    have hg₂ : MemLp g 2 cylVol := hg.mono_exponent le_top
    rw [local_col hp hf hg₂, local_col hp' hf' hg₂]
    refine congrArg coeff (funext fun y => ?_)
    by_cases hy : g y = 0
    · rw [hy, zero_smul, zero_smul]
    exact congrArg _ (frDs_congr _ _ ((h y hy).mono fun _ hy' => congrArg (· • _) hy'))
  have mt := (mbd_timeOp0 (I := I) j).maps
  have mf := maps_scalar (I := I) hp hf j
  have mf' := maps_scalar (I := I) hp' hf' j
  have mg := mmaps_scalarOp (I := I) hg
  rw [← mt.mul_ap mf hx, ← mt.mul_ap mf' hx,
      ← mg.mul_ap (mt.mul mf) hx, ← mg.mul_ap (mt.mul mf') hx, he]

theorem timeOp_keep (hp : Per f) (hf : Cm ESU ∞ f) (hg : MemLp g ⊤ cylVol)
    (h : ∀ y, g y ≠ 0 → ∀ᶠ z in 𝓝 y, f z = 1) (j : ℕ) {x : CField I} (hx : Fits (temp j) x) :
    scalarOp g (timeOp j (scalarOp f x)) = scalarOp g (timeOp j x) := by
  rw [timeOp_local hp hf (.const (1 : ℂ)) cm_const hg h j hx, scalarOp_const,
      one_smul, MatOp.one_ap]

theorem timeOp_vanish (hp : Per f) (hf : Cm ESU ∞ f) (hg : MemLp g ⊤ cylVol)
    (h : ∀ y, g y ≠ 0 → ∀ᶠ z in 𝓝 y, f z = 0) (j : ℕ) {x : CField I} (hx : Fits (temp j) x) :
    scalarOp g (timeOp j (scalarOp f x)) = 0 := by
  rw [timeOp_local hp hf (.const (0 : ℂ)) cm_const hg h j hx, scalarOp_const,
      zero_smul, MatOp.zero_ap, map_zero, map_zero]

omit [BaseAPI] [Fintype I] in
theorem timeOp_succ_right (j : ℕ) (x : CField I) :
    timeOp (j+1) x = timeOp j (frameOp 0 x) := by
  induction j with
  | zero => rw [timeOp_succ_ap, timeOp_zero_ap, timeOp_zero_ap]
  | succ j ih => rw [timeOp_succ_ap, ih, timeOp_succ_ap]

end

variable [Request] [Design] [Scene]

@[charge_rule]
theorem Cost.time (j : ℕ) (s : ℝ) : Cost (s+j) s (timeOp (I := I) j) :=
  RBd.of_ball (.of_forall (mbd_timeOp j s))

@[charge_rule]
theorem Swift.time (j : ℕ) : Swift (timeOp (I := I) j) :=
  .of_maps j (fun s => (Cost.time j s).omb.maps)

variable [BaseAPI]

/-- Raising temporal regularity. -/
theorem oball_temp_step {b : Budget} {r : Hy ℝ} {s : ℝ} {x : Hy (CField I)}
    (hx : OBall b (temp s) x r) (hd : OBall b (temp s) (frameOp 0 x) r) :
    OBall b (temp (s+1)) x r := by
  obtain ⟨a,ha,ca⟩ := hx
  obtain ⟨v,hv,cv⟩ := hd
  refine ⟨Real.sqrt (a^2 + v^2), ?_, by price [ca, cv]⟩
  filter_upwards [ha, hv] with i hi hi'
  change Ball _ _ _
  simpa using (energy_temp s).ball hi (fun _ => hi')

theorem Tier.step {s : ℝ} {x : Hy (CField I)} (hx : Tier s x)
    (hd : Tier s (frameOp 0 x)) : Tier (s+1) x :=
  oball_temp_step hx hd

theorem oball_temp_nat {b : Budget} {r : Hy ℝ} {j : ℕ} {x : Hy (CField I)}
    (h : ∀ k ≤ j, OBall b 1 (timeOp k x) r) : OBall b (temp j) x r := by
  induction j generalizing x with
  | zero =>
    simpa only [Nat.cast_zero, SobWt.zero, timeOp_zero_ap] using h 0 le_rfl
  | succ j ih =>
    rw [Nat.cast_succ]
    refine oball_temp_step (ih fun k hk => h k (Nat.le_succ_of_le hk)) (ih fun k hk => ?_)
    simpa only [timeOp_succ_right] using h (k+1) (Nat.succ_le_succ hk)

theorem nimble_time {x : Hy (CField I)} (h : ∀ j : ℕ, Ev (Fits 1 (timeOp j x))) : Nimble x := by
  have hn (j : ℕ) : Ev (Fits (temp j) x) := by
    induction j generalizing x with
    | zero => simpa only [Nat.cast_zero, SobWt.zero, timeOp_zero_ap] using h 0
    | succ j ih =>
      rw [Nat.cast_succ]
      have hd : Ev (Fits (temp j) (frameOp 0 x)) :=
        ih (fun k => by simpa only [timeOp_succ_right] using h (k+1))
      filter_upwards [ih h,hd] with i hi hi'
      exact ((energy_temp j).fits _).mpr ⟨hi, fun _ => hi'⟩
  intro s
  obtain ⟨n,hn'⟩ := exists_nat_gt s
  filter_upwards [hn n] with i hi
  exact hi.wmono (temp.mono hn'.le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
