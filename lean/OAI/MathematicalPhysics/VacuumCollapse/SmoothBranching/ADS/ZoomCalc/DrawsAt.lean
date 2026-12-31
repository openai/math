module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Drawing the same expression in the Price symbol and real model

Closure calculus for `DrawsAt`. In particular by transfer a directional
derivative may be drawn using an ordinary real derivative.

All the statements are pointwise: hypotheses at any chosen basepoint imply
the result there. For instance inversion requires only that the symbol be
nonzero at that point; the proof uses that the symbol is already continuous
for the valuation just by liftability (`LiftsOn.tendsto`). Matrix results use
`Matrix.Norms.Elementwise`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt

set_option autoImplicit false

public section
noncomputable section

open Ultra Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

variable [Zoom] {A B C R S T : Type} {a : A}
  [Prices A] [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]

section Basic
variable [Sub A]

section
variable [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
  {f f' : A → B} {g g' : Hy (R → S)}

theorem const [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]
    {b : B} {y : Hy S} (hb : Reads b y) :
    DrawsAt (fun _ => b) (fun _ => y) a :=
  drawsAt_iff.mpr <| .of_forall fun _ _ _ => ⟨hb, .const hb.moderate_norm⟩

theorem one [One B] [One S] [RepsOne B S] :
    DrawsAt (fun _ => (1 : B)) (fun _ => 1) a :=
  drawsAt_iff.mpr <| .of_forall fun _ _ _ => ⟨.one, .const (.const _)⟩

section Pair

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]
  {d : A → C} {e : Hy (R → T)}

theorem map (L : B → C) (M : S →L[ℝ] T)
    (hm : ∀ ⦃b⦄ ⦃y : Hy S⦄, Reads b y → Reads (L b) (M y)) (h : DrawsAt f g a) :
    DrawsAt (fun x => L (f x)) (fun x => M (g x)) a :=
  drawsAt_iff.mpr <| (drawsAt_iff.mp h).mono fun _ h _ hx =>
    ⟨hm (h hx).1, (h hx).2.map M⟩

theorem pair (h : DrawsAt f g a) (h' : DrawsAt d e a) :
    DrawsAt (fun x => (f x, d x)) (fun x => (g x, e x)) a := by
  apply drawsAt_iff.mpr
  filter_upwards [drawsAt_iff.mp h, drawsAt_iff.mp h'] with _ h h' _ hx
  exact ⟨(h hx).1.pair (h' hx).1, (h hx).2.prodMk (h' hx).2⟩

variable {p : A → B × C} {q : Hy (R → S × T)}

theorem fst (h : DrawsAt p q a) :
    DrawsAt (fun x => (p x).1) (fun x => (q x).1) a :=
  h.map Prod.fst (.fst ..) fun _ _ h => h.fst

theorem snd (h : DrawsAt p q a) :
    DrawsAt (fun x => (p x).2) (fun x => (q x).2) a :=
  h.map Prod.snd (.snd ..) fun _ _ h => h.snd

end Pair

variable [AddCommGroup B] [RepsGroup B S]

theorem zero : DrawsAt (fun _ => (0 : B)) (fun _ => 0) a :=
  drawsAt_iff.mpr <| .of_forall fun _ _ _ => ⟨.zero, .zero⟩

theorem add (h : DrawsAt f g a) (h' : DrawsAt f' g' a) :
    DrawsAt (fun x => f x + f' x) (fun x => g x + g' x) a := by
  apply drawsAt_iff.mpr
  filter_upwards [drawsAt_iff.mp h, drawsAt_iff.mp h'] with _ h h' _ hx
  exact ⟨(h hx).1.add (h' hx).1, (h hx).2.add (h' hx).2⟩

theorem neg (h : DrawsAt f g a) :
    DrawsAt (fun x => -f x) (fun x => -g x) a :=
  drawsAt_iff.mpr <| (drawsAt_iff.mp h).mono fun _ h _ hx =>
    ⟨(h hx).1.neg, (h hx).2.neg⟩

theorem sub (h : DrawsAt f g a) (h' : DrawsAt f' g' a) :
    DrawsAt (fun x => f x - f' x) (fun x => g x - g' x) a := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} {s : Finset ι} {f : A → ι → B} {g : Hy (R → ι → S)}
    (h : ∀ i ∈ s, DrawsAt (fun x => f x i) (fun x => g x i) a) :
    DrawsAt (fun x => ∑ i ∈ s, f x i) (fun x => ∑ i ∈ s, g x i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert _ _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section Pi
variable {ι : Type} [Fintype ι] {X Y : ι → Type}
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, Reps (X i) (Y i)]
  {f : A → ∀ i, X i} {g : Hy (R → ∀ i, Y i)}

theorem pi (h : ∀ i, DrawsAt (fun x => f x i) (fun x => g x i) a) : DrawsAt f g a :=
  drawsAt_iff.mpr <| (eventually_all.mpr fun i => drawsAt_iff.mp (h i)).mono fun _ h _ hx =>
    ⟨fun i => (h i hx).1, .pi fun i => (h i hx).2⟩

theorem apply (h : DrawsAt f g a) (i : ι) :
    DrawsAt (fun x => f x i) (fun x => g x i) a :=
  h.map (· i) (.proj i) fun _ _ h => h.apply i

end Pi

section Scalar
variable [NormedRing S] [NormedAlgebra ℝ S] [Reps B S] {f f' : A → B} {g g' : Hy (R → S)}

theorem intCast [Ring B] [RepsGroup B S] [RepsOne B S] (z : ℤ) :
    DrawsAt (fun _ => (z : B)) (fun _ => (z : S)) a :=
  drawsAt_iff.mpr <| .of_forall fun _ _ _ => ⟨.intCast _, .const (.const _)⟩

theorem smul [NormedAddCommGroup T] [NormedSpace ℝ T] [Reps C T]
    [Module S T] [IsScalarTower ℝ S T] [IsBoundedSMul S T] [SMul B C] [RepsSMul B S C T]
    {d : A → C} {e : Hy (R → T)} (h : DrawsAt f g a) (h' : DrawsAt d e a) :
    DrawsAt (fun x => f x • d x) (fun x => g x • e x) a := by
  apply drawsAt_iff.mpr
  filter_upwards [drawsAt_iff.mp h, drawsAt_iff.mp h'] with _ h h' _ hx
  refine ⟨(h hx).1.smul (h' hx).1, ?_⟩
  simpa only [mul_one] using! (h hx).2.bilinear (.lsmul ℝ S) (h' hx).2

theorem mul [Mul B] [RepsMul B S] (h : DrawsAt f g a) (h' : DrawsAt f' g' a) :
    DrawsAt (fun x => f x * f' x) (fun x => g x * g' x) a :=
  h.smul h'

theorem pow [Monoid B] [RepsOne B S] [RepsMul B S] (h : DrawsAt f g a) (n : ℕ) :
    DrawsAt (fun x => f x ^ n) (fun x => g x ^ n) a := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

end Scalar

theorem prod [NormedCommRing S] [NormedAlgebra ℝ S] [Reps B S] [CommMonoid B]
    [RepsOne B S] [RepsMul B S] {ι : Type*} {s : Finset ι} {f : A → ι → B} {g : Hy (R → ι → S)}
    (h : ∀ i ∈ s, DrawsAt (fun x => f x i) (fun x => g x i) a) :
    DrawsAt (fun x => ∏ i ∈ s, f x i) (fun x => ∏ i ∈ s, g x i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert _ _ hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Basic

section Calculus

variable [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [RepsCart B S]

section
variable [AddCommGroup A] [Module K A] [Arcs A] [Cart A] [RepsCart A R]

protected theorem id : DrawsAt (fun x => x) (fun x => x) a :=
  drawsAt_iff.mpr <| .of_forall fun _ _ hx => ⟨hx, .id hx.moderate_norm⟩

variable [TransferTheory] {f : A → B} {g : Hy (R → S)}

theorem reads_difZ {x : Hy R} {v : A} {w : Hy R} (h : DrawsAt f g a) (hx : Reads a x)
    (hv : Reads v w) : Reads (difZ f a v) (fderiv ℝ g x w) :=
  let ⟨_, ha, m, t⟩ := h
  m.reads_difZ t ha hx hv

theorem difZ_apply {v : A → A} {w : Hy (R → R)}
    (h : DrawsAt f g a) (hv : DrawsAt v w a) :
    DrawsAt (fun x => difZ f x (v x)) (fun x => fderiv ℝ g x (w x)) a := by
  apply drawsAt_iff.mpr
  filter_upwards [h.eventually, hv.eventually] with _ h hv _ hx
  refine ⟨h.reads_difZ hx (hv.reads hx), ?_⟩
  simpa only [mul_one] using (h.jet hx).fderiv.clm_apply (hv.jet hx)

protected theorem difZ {v : A} {w : Hy R} (h : DrawsAt f g a) (hv : Reads v w) :
    DrawsAt (fun x => difZ f x v) (fun x => fderiv ℝ g x w) a :=
  h.difZ_apply (.const hv)

end

/-- The single-coordinate instance. -/
protected theorem pd [TransferTheory] {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)} {a : ι → K}
    (h : DrawsAt f g a) (i : ι) :
    DrawsAt (fun x => difZ f x (Pi.single i 1)) (pd i g) a := by
  exact h.difZ (w := Pi.single i 1) fun j => by
    by_cases h : j = i
    · simp only [Pi.single_apply, ite_eq_left h]; exact .one
    · simp only [Pi.single_apply, ite_eq_right h]; exact .zero

end Calculus

/-! ## Inverses and roots

For the real jet bounds on inverses and square roots we rescale
to a smooth function at 1. -/

section Inverse

private theorem scale [NormedField S] [NormedAlgebra ℝ S] (F : S → S)
    (hf : ContDiffAt ℝ ∞ F 1) {y : Hy S} (hne : Ev (y ≠ 0))
    (hy : Moderate ‖y‖) (hi : Moderate ‖y⁻¹‖) (hv : Moderate ‖F y‖)
    (he : Ev (∀ z, F z = F y * F (y⁻¹ * z))) : AllJetAt wide 1 F y := by
  have hg : AllJetAt wide 1 (fun z => y⁻¹ * z) y := by
    simpa only [mul_one] using (AllJetAt.const hi).mul (.id hy)
  have hj : AllJetAt wide 1 F (y⁻¹ * y) :=
    (AllJetAt.of_near hf tendsto_const_nhds).congr_point
      (hne.mono fun h => (inv_mul_cancel₀ h).symm)
  have h : AllJetAt wide 1 (fun z => F y * F (y⁻¹ * z)) y := by
    simpa only [mul_one] using (AllJetAt.const hv).mul (hg.comp_left hj)
  exact h.congr (he.mono fun h => Eventually.of_forall h)

omit [Zoom] in
private theorem nonzero [Prices B] [AddCommGroup B] [PriceGroup B] {b : B}
    (hn : b ≠ 0) : ∀ᶠ z in nhdsZ b, z ≠ 0 := by
  obtain ⟨p, hp⟩ := not_forall.mp (mt PriceGroup.sep hn)
  filter_upwards [mem_nhdsZ.mpr (.disc p b)] with _ hz he
  apply hp
  rw [he] at hz
  simpa only [zero_sub, neg_neg] using (show High p (0 - b) from hz).price.neg

variable [AddCommGroup A] [Module K A] [Arcs A] [Cart A] [RepsCart A R]

section
variable [Field B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedField S] [NormedAlgebra ℝ S] [Reps B S] [RepsCart B S] [RepsInv B S]
  {f f' : A → B} {g g' : Hy (R → S)}

theorem inv (h : DrawsAt f g a) (hn : f a ≠ 0) :
    DrawsAt (fun x => (f x)⁻¹) (fun x => (g x)⁻¹) a := by
  suffices DrawsAt Inv.inv Inv.inv (f a) from this.comp h
  apply drawsAt_iff.mpr
  filter_upwards [nonzero hn] with _ hz y hy
  have hi := hy.inv hz
  have he : Ev (y ≠ 0) := ev_not.mpr fun h => hz (hy.eq .zero h)
  refine ⟨hi, scale _ (contDiffAt_inv ℝ one_ne_zero) he hy.moderate_norm
    hi.moderate_norm hi.moderate_norm ?_⟩
  filter_upwards [he] with _ he z
  rw [mul_inv, inv_inv, inv_mul_cancel_left₀ he]

theorem div [RepsMul B S] (h : DrawsAt f g a) (h' : DrawsAt f' g' a) (hn : f' a ≠ 0) :
    DrawsAt (fun x => f x / f' x) (fun x => g x / g' x) a := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv hn)

end

theorem sqrt {f : A → K} {g : Hy (R → ℝ)} (h : DrawsAt f g a) (hp : 0 < f a) :
    DrawsAt (fun x => (f x).sqrt) (fun x => √(g x)) a := by
  suffices DrawsAt K.sqrt Real.sqrt (f a) from this.comp h
  apply drawsAt_iff.mpr
  filter_upwards [nonzero hp.ne', eventually_nearZ_of_reads (0 < ·) (fun _ hy => hy.ev_pos hp)]
    with _ hz he y hy
  have hy' : Ev (0 < y) := (he hy).mono fun h => h.self_of_nhds
  refine ⟨hy.sqrt, scale _ (Real.contDiffAt_sqrt one_ne_zero) (hy'.mono fun h => h.ne')
    hy.moderate_norm (hy.inv hz).moderate_norm hy.sqrt.moderate_norm ?_⟩
  filter_upwards [hy'] with _ hp z
  rw [← Real.sqrt_mul hp.le, mul_inv_cancel_left₀ hp.ne']

end Inverse

section Complex
open scoped ComplexConjugate

variable [Sub A] {f : A → K} {g : Hy (R → ℝ)} {d : A → KC} {e : Hy (R → ℂ)}

theorem sin (h : DrawsAt f g a) :
    DrawsAt (fun x => (f x).sin) (fun x => Real.sin (g x)) a := by
  apply drawsAt_iff.mpr
  filter_upwards [drawsAt_iff.mp h] with _ h _ hx
  refine ⟨(h hx).1.sin, (h hx).2.comp_left (allJetAt_iff.mpr fun n =>
    ⟨.of_forall Real.contDiff_sin.contDiffAt, .of_abs_le (.of_forall ?_)⟩)⟩
  intro
  rw [abs_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, abs_one]
  exact Real.abs_iteratedDeriv_sin_le_one ..

theorem cos (h : DrawsAt f g a) :
    DrawsAt (fun x => (f x).cos) (fun x => Real.cos (g x)) a := by
  apply drawsAt_iff.mpr
  filter_upwards [drawsAt_iff.mp h] with _ h _ hx
  refine ⟨(h hx).1.cos, (h hx).2.comp_left (allJetAt_iff.mpr fun n =>
    ⟨.of_forall Real.contDiff_cos.contDiffAt, .of_abs_le (.of_forall ?_)⟩)⟩
  intro
  rw [abs_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, abs_one]
  exact Real.abs_iteratedDeriv_cos_le_one ..

theorem ofK (h : DrawsAt f g a) :
    DrawsAt (fun x => KC.ofK (f x)) (fun x => (g x : ℂ)) a :=
  h.map KC.ofK Complex.ofRealCLM fun _ _ h => h.ofK

theorem re (h : DrawsAt d e a) :
    DrawsAt (fun x => (d x).re) (fun x => (e x).re) a :=
  h.map KC.re Complex.reCLM fun _ _ h => h.1

theorem im (h : DrawsAt d e a) :
    DrawsAt (fun x => (d x).im) (fun x => (e x).im) a :=
  h.map KC.im Complex.imCLM fun _ _ h => h.2

theorem «conj» (h : DrawsAt d e a) :
    DrawsAt (fun x => conj (d x)) (fun x => conj (e x)) a :=
  h.map _ Complex.conjCLE.toContinuousLinearMap fun _ _ h => h.conj

theorem of_re_im (hr : DrawsAt (fun x => (d x).re) (fun x => (e x).re) a)
    (hi : DrawsAt (fun x => (d x).im) (fun x => (e x).im) a) :
    DrawsAt d e a := by
  simpa only [KC.re_add_im, Complex.re_add_im] using hr.ofK.add (hi.ofK.mul (.const .I))

theorem phase (h : DrawsAt f g a) :
    DrawsAt (fun x => KC.phase (f x)) (fun x => Complex.exp (g x * Complex.I)) a := by
  apply of_re_im
  · simp only [KC.phase_re, Complex.exp_ofReal_mul_I_re]; exact h.cos
  · simp only [KC.phase_im, Complex.exp_ofReal_mul_I_im]; exact h.sin

theorem wave (h : DrawsAt f g a) :
    DrawsAt (fun x => KC.wave (f x))
      (fun x => Complex.exp (↑(2 * Real.pi * g x : ℝ) * Complex.I)) a :=
  ((const ((Reads.ofNat (A := K) 2).mul .pi_const)).mul h).phase

end Complex

section Matrix
variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
  {f : A → Matrix m n B} {g : Hy (R → Matrix m n S)}

section
variable [Sub A]

section
variable [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S]

theorem matrix (h : ∀ i j, DrawsAt (fun x => f x i j) (fun x => g x i j) a) :
    DrawsAt f g a :=
  pi fun i => pi (h i)

theorem entry (h : DrawsAt f g a) (i : m) (j : n) :
    DrawsAt (fun x => f x i j) (fun x => g x i j) a :=
  (apply h i).apply j

theorem transpose (h : DrawsAt f g a) :
    DrawsAt (fun x => (f x).transpose) (fun x => (g x).transpose) a :=
  matrix fun i j => h.entry j i

end

section
variable [NormedRing S] [NormedAlgebra ℝ S] [Reps B S] [Ring B] [RepsGroup B S] [RepsMul B S]

theorem matrix_mul {d : A → Matrix n k B} {e : Hy (R → Matrix n k S)}
    (h : DrawsAt f g a) (h' : DrawsAt d e a) :
    DrawsAt (fun x => f x * d x) (fun x => g x * e x) a := by
  refine matrix fun i j => ?_
  simp only [Matrix.mul_apply]
  exact sum fun l _ => (h.entry i l).mul (h'.entry l j)

theorem mulVec {d : A → n → B} {e : Hy (R → n → S)}
    (h : DrawsAt f g a) (h' : DrawsAt d e a) :
    DrawsAt (fun x => (f x).mulVec (d x)) (fun x => (g x).mulVec (e x)) a := by
  refine pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact sum fun j _ => (h.entry i j).mul (h'.apply j)

end
end

variable [DecidableEq n] {d : A → Matrix n n B} {e : Hy (R → Matrix n n S)}

section
variable [Sub A] [NormedCommRing S] [NormedAlgebra ℝ S] [Reps B S] [CommRing B]
  [RepsGroup B S] [RepsMul B S] [RepsOne B S]

theorem det (h : DrawsAt d e a) :
    DrawsAt (fun x => (d x).det) (fun x => (e x).det) a := by
  simp only [Matrix.det_apply']
  refine sum fun σ _ => mul (intCast _) ?_
  exact prod fun i _ => h.entry (σ i) i

theorem adjugate (h : DrawsAt d e a) :
    DrawsAt (fun x => (d x).adjugate) (fun x => (e x).adjugate) a := by
  refine matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (matrix fun k l => ?_)
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split
  · split
    · exact one
    · exact zero
  exact h.entry k l

end

variable [AddCommGroup A] [Module K A] [Arcs A] [Cart A] [RepsCart A R]
  [Field B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedField S] [NormedAlgebra ℝ S] [Reps B S] [RepsCart B S]
  [RepsMul B S] [RepsOne B S] [RepsInv B S]

theorem matrix_inv (h : DrawsAt d e a) (hn : (d a).det ≠ 0) :
    DrawsAt (fun x => (d x)⁻¹) (fun x => (e x)⁻¹) a := by
  refine matrix fun i j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply]
  exact (h.det.inv hn).mul (h.adjugate.entry i j)

end Matrix

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
