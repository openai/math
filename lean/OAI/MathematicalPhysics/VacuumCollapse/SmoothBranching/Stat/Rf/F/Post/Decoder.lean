module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Post.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Image
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI

/-!
# Estimates and decoding

## Constraint additions; exterior and Maxwell estimates

On one torus slab. We now assume that in a scene the evolution is as predicted by
`ReadsAs`: the Fourier transform of the temporal increments is prescribed on each
slice.

* Thus the auxiliary equations hold.
* The charges of the full residue are closed by nonlocal fluxes: for E, F, G
  the specified Riesz transforms of charge; for H a specified addition.
* Exterior estimates: treat Riesz blocks abstractly. If charge is z, flux f, and
  spatial principal term in the charge evolution ∑ Aᵢ ∂ᵢ f, the addition gives
  f = c ∑ ρᵢ Bᵢ z where Bᵢ is adjoint to Aᵢ. Thus testing principal against charge
  gives a nonpositive Fourier form. This yields all required estimates for E, F, G.

Thus it remains only to estimate H (Maxwell). We give first the classical portion:
express its flux as a static op on its charge using variable multiplications and
the specified addition, then reduce its payment to L² estimates and a Gårding estimate.

Finally we work with frequency-scale fields: assume an actual coframe close to an
effective one in value, with polynomial bounds on jets (SlowFrame). The addition
is a good operator whose symbol is set for damping at the effective coframe.
The op recovering the flux is then order zero, and the principal subsidiary op on
charge is order one, with dissipative symbol at high frequencies (by stability from
the effective one). Use Gårding with polynomial budget. The estimates at hyper
slices uniformize, giving the last payment. `Scene.charges` completes the hypotheses
of the classical restoration argument.

## Decoding and recovery

The geometric readout of an Rf system (`Image`) gives a law on arbitrary inputs,
in terms of the slots, their spatial derivatives, and the evolution RHS, using array
operations. Here apply it to a solution:

* Decode to a scene (`render`), whose spatially evolved increments have Fourier
  transforms exactly the unweighted states.
* Differentiate this identity in time on each Fourier coefficient; no operator
  derivatives are needed. Identify the spatial derivatives the usual way.
  Thus we obtain the evolution of a scene in the sense of `Scene.Evolved`.
* Apply this with a frequency-scale solution and a macroscopic canvas. Use the
  bounds to verify smallness, regularity, and SlowFrame, recovering actual fields,
  equations and estimates on the guard.

This does not yet transfer the moment tests to the geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Post

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix PolyFamily

section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD
open Filter

open MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {ι : Type} [Fintype ι]
variable {k l : ℕ∞ω}

/-! ## Field and Fourier API -/

namespace Field

variable {f g : V 3 → X}

lemma sum {h : ι → V 3 → X} (hc : ∀ i, Field k (h i)) :
    Field k (fun x => ∑ i, h i x) where
  cd := ContDiff.sum (fun i _ => (hc i).cd)
  per x n := Finset.sum_congr rfl fun i _ => (hc i).per x n

lemma d0 (h : Field 1 f) (i) : Field 0 (SmoothBranching.pd i f) := h.pd i (by simp)

lemma comp_pd (h : Field 1 f) (L : X →L[ℝ] Y) (i) :
    (fun x => L (SmoothBranching.pd i f x)) = SmoothBranching.pd i (fun x => L (f x)) :=
  funext fun x => (pd_clm_comp L (h.diff one_ne_zero x)).symm

variable [FiniteDimensional ℝ X]

lemma rhs (hf : Field k f) {A : Fin 3 → X → Y} (h : ∀ i, Lin (A i))
    (hl : l + 1 ≤ k) : Field l (rhs A f) :=
  Field.sum fun i => (hf.pd i hl).lin (h i)

lemma encode (hf : Field k f) : Field k (fun x => enc (f x)) := hf.cl encL

lemma lp (hf : Field k f) : MemLp (fun x => enc (f x)) 2 tvol := memLp_tvol hf.encode.cont _

lemma fit (hf : Field k f) : Fits 1 (vhat f) := by
  rw [vhat_eq]; exact fits_vanalyze hf.lp

lemma fit_sob {n : ℕ} (hf : Field n f) {s : ℝ} (hs : s ≤ n) : Fits (vsob s) (vhat f) := by
  rw [vhat_eq]; exact fits_vanalyze_sob hf.encode.per hf.encode.cd hs

lemma eq_of_vhat (hf : Field k f) (hg : Field l g) (h : vhat f = vhat g) : f = g := by
  rw [vhat_eq, vhat_eq] at h
  have e := eq_of_vanalyze hf.encode.per hf.encode.cont hg.encode.per hg.encode.cont h
  exact funext fun x => enc_injective (congrFun e x)

lemma vhat_pd (hf : Field 1 f) (i) : vhat (SmoothBranching.pd i f) = vdiffOp i (vhat f) := by
  rw [vhat_eq, vhat_eq]
  exact (congrArg vanalyze (hf.comp_pd encL i)).trans (vanalyze_pd hf.encode.per hf.encode.cd i)

lemma vhat_mul [FiniteDimensional ℝ Y] (hf : Field k f)
    {A : V 3 → X → Y} (h : ∀ x, Lin (A x)) (hc : Continuous (fun x => mtx (A x))) :
    vhat (fun x => A x (f x)) = vmulOp (fun x => mtx (A x)) (vhat f) := by
  have hp : MatLp (fun x => mtx (A x)) 2 := fun i j => memLp_tvol (hc.matrix_elem i j) _
  rw [vhat_eq, vhat_eq, vmulOp_vanalyze hp hf.lp]
  exact congrArg vanalyze (funext fun x => (mtx_enc (h x) _).symm)

end Field

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

def standard (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    Form X :=
  Form.real.pi.pull coords.toContinuousLinearMap coords.injective

lemma enc_dot (x y : X) :
    star (enc x) ⬝ᵥ enc y = ↑((standard X).op x y) := by
  change _ = Complex.ofReal (Form.real.pi.op (coords x) (coords y))
  rw [Form.pi_app, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply, enc_apply, enc_apply, ← starRingEnd_apply, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  rfl

lemma parseval {f g : V 3 → X} (hf : Field k f) (hg : Field l g) :
    (standard X).test f g = (pair (vhat f) (vhat g)).re := by
  rw [vhat_eq, vhat_eq, pair_vanalyze hf.lp hg.lp]
  simp only [enc_dot, integral_complex_ofReal, Complex.ofReal_re, Form.test]

lemma parseval_energy {f : V 3 → X} (hf : Field k f) :
    (standard X).energy f = wnorm 1 (vhat f) ^ 2 := by
  rw [Form.energy, parseval hf hf, hf.fit.pair_self, Complex.ofReal_re]

lemma vhat_sum (f : ι → V 3 → X) :
    vhat (fun x => ∑ i, f i x) = ∑ i, vhat (f i) := by
  rw [← map_sum]
  exact congrArg vhat (funext fun x => (Finset.sum_apply x _ _).symm)

lemma vhat_neg (f : V 3 → X) : vhat (fun x => -f x) = -vhat f := map_neg vhat f

/-! ## Riesz payments -/

/-- Flux formula, given three inputs. -/
def Riesz (c : ℝ) (g : Fin 3 → V 3 → Y) (f : V 3 → Y) : Prop :=
  vhat f = c • ∑ i, rhoOp i (vhat (g i))

lemma Riesz.lin {c : ℝ} {g : Fin 3 → V 3 → Y} {f : V 3 → Y} (h : Riesz c g f)
    {L : Y → X} (l : Lin L) :
    Riesz c (fun i x => L (g i x)) (fun x => L (f x)) := by
  rw [Riesz, ← ap_vhat l]
  rw [h, LinearMap.map_smul_of_tower, map_sum]
  simp only [ap_rhoOp, ap_vhat l]

/-- Parseval consequences of the flux formula; used with various direct sum forms. -/
def RieszGood (q : Form Y) : Prop :=
  ∀ ⦃c : ℝ⦄ ⦃g : Fin 3 → V 3 → Y⦄ ⦃f : V 3 → Y⦄,
    0 ≤ c → (∀ i, Field 1 (g i)) → Field 1 f → Riesz c g f →
    q.energy f ≤ c^2 * ∑ i, q.energy (g i) ∧
    ∑ i, q.test (g i) (pd i f) ≤ 0

private lemma rho_bound (ξ : V 3) (c : ℝ) (g : Fin 3 → ℂ) :
    ‖c • ∑ i, rhoSym i ξ * g i‖ ^ 2 ≤ c^2 * ∑ i, ‖g i‖ ^ 2 := by
  have h : ∑ i, ‖rhoSym i ξ‖ ^ 2 ≤ 1 := by
    simp only [rhoSym, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div, ← eucl_sq]
    exact (div_le_one (pow_pos (ell_pos ξ) _)).mpr <|
      pow_le_pow_left₀ (eucl_nonneg ξ) (eucl_le_ell ξ) _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simp only [norm_mul]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_of_le_one_left (by positivity) h)

private lemma rho_sign (ξ : V 3) {c : ℝ} (hc : 0 ≤ c) (g : Fin 3 → ℂ)
    {f : ℂ} (hf : f = c • ∑ i, rhoSym i ξ * g i) :
    ∑ i, (conj (g i) * (Complex.I * ↑(ξ i) * f)).re ≤ 0 := by
  have h i : Complex.I * ↑(ξ i) = -↑(ell ξ) * conj (rhoSym i ξ) := by
    have : (ell ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ell_pos ξ).ne'
    rw [rhoSym, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_div]
    field_simp
  have e i : conj (g i) * (Complex.I * ↑(ξ i) * f) =
      (-↑(ell ξ) * ↑c) * (conj (rhoSym i ξ * g i) * ∑ j, rhoSym j ξ * g j) := by
    rw [hf, h, map_mul, Complex.real_smul]
    ring
  simp only [e, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ell_pos ξ).le) hc) (sq_nonneg _)

lemma parseval_test {f g : V 3 → X} (hf : Field k f) (hg : Field l g) :
    HasSum (fun p => (conj (vhat f p) * vhat g p).re) ((standard X).test f g) := by
  rw [parseval hf hg]
  exact Complex.hasSum_re (hf.fit.hasSum_pair_one hg.fit)

lemma parseval_sq {f : V 3 → X} (hf : Field k f) :
    HasSum (fun p => ‖vhat f p‖ ^ 2) ((standard X).energy f) := by
  simpa only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using parseval_test hf hf

theorem standard_good : RieszGood (standard X) := by
  intro c g f hc hg hf h
  have e p : vhat f p = c • ∑ i, rhoSym i (freq p.1) * vhat (g i) p := by
    rw [h, Pi.smul_apply, Finset.sum_apply]
    simp only [rhoOp_apply]
  constructor
  · refine hasSum_le ?_ (parseval_sq hf) ((hasSum_sum fun i _ => parseval_sq (hg i)).mul_left _)
    intro p; rw [e]; exact rho_bound _ _ _
  · refine (hasSum_sum fun i _ => parseval_test (hg i) (hf.d0 i)).nonpos ?_
    intro p
    simp only [hf.vhat_pd, vdiffOp_apply]
    exact rho_sign _ hc _ (e p)

theorem RieszGood.pi {q : Form Y} (hq : RieszGood q) : RieszGood (q.pi (ι := ι)) := by
  intro c g f hc hg hf h
  have hh j := hq hc (fun i => (hg i).lin (lin_eval j)) (hf.lin (lin_eval j)) (h.lin (lin_eval j))
  constructor
  · simp only [Form.energy, q.pi_test hf.cont hf.cont,
      show ∀ i, _ from fun i => q.pi_test (hg i).cont (hg i).cont]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hh j).1
  · have e i j : (fun x => pd i f x j) = pd i (fun x => f x j) := hf.comp_pd (.proj j) i
    simp only [show ∀ i, _ from fun i => q.pi_test (hg i).cont (hf.d0 i).cont, e]
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos fun j _ => (hh j).2

omit [FiniteDimensional ℝ Y] in
/-- Uniform price for applying a fixed linear map. -/
lemma energy_map (p : Form X) (q : Form Y) (L : X →L[ℝ] Y) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : V 3 → X, Continuous f →
      q.energy (fun x => L (f x)) ≤ D * p.energy f := by
  obtain ⟨D, h0, h⟩ := compact_lower (K := {(0 : ℝ)}) isCompact_singleton p
    (g := fun _ x => q.op (L x) (L x))
    (by unfold Function.uncurry; fun_prop)
    (by intros; rw [map_smul, map_smul, map_smul, smul_apply,
      smul_eq_mul, smul_eq_mul]; ring)
  refine ⟨D, h0, fun f hf => ?_⟩
  unfold Form.energy Form.test
  rw [← integral_const_mul]
  have hc := L.continuous.comp hf
  exact integral_mono (q.integral hc hc) ((p.integral hf hf).const_mul _) fun x =>
    h 0 (Set.mem_singleton _) (f x)

/-- Uniform payment for a Riesz block. -/
theorem RieszGood.payment {p : Form X} {q : Form Y} (hq : RieszGood q)
    {c : ℝ} (hc : 0 ≤ c)
    {A : Fin 3 → Y → X} {B : Fin 3 → X → Y}
    (la : ∀ i, Lin (A i)) (lb : ∀ i, Lin (B i))
    (adj : ∀ i x y, p.op x (A i y) = q.op (B i x) y) :
    ∃ C, ∀ {z f}, Field 1 z → Field 1 f → Riesz c (fun i x => B i (z x)) f →
      Paid p q C z f (rhs A f) := by
  choose D nn cost using fun i => energy_map p q (lb i).cl
  refine ⟨c^2 * ∑ i, D i, fun {z f} hz hf h => ?_⟩
  have hb i := hz.lin (lb i)
  obtain ⟨fl, top⟩ := hq hc hb hf h
  refine ⟨hz.cont, hf.cont, (hf.rhs la (l := 0) (by simp)).cont, ?_, ?_⟩
  · refine fl.trans ?_
    rw [mul_assoc, Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => cost i z hz.cont) (sq_nonneg _)
  · refine le_trans ?_ (mul_nonneg
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => nn i)) (p.energy_nn z))
    simp only [Form.test, rhs, map_sum, adj]
    rw [integral_finsetSum _ fun i _ => q.integral (hb i).cont (hf.d0 i).cont]
    exact top

section
omit [FiniteDimensional ℝ X]
variable (p : Form X)

lemma adj_long (i : Fin 3) (x : Sp3 X) (y : X) :
    p.pi.op x (long3 (Pi.single i 1) y) = p.op (x i) y := by
  rw [p.pi_app, Finset.sum_eq_single i]
  · rw [long3, Pi.single_eq_same, one_smul]
  · intro j _ h
    rw [long3, Pi.single_eq_of_ne h, zero_smul, map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma adj_div (i : Fin 3) (x : X) (y : Sp3 X) :
    p.op x (alongD i y) = p.pi.op (-long3 (Pi.single i 1) x) y := by
  rw [alongD, map_neg, p.symm, p.pi.symm, map_neg, adj_long]

lemma adj_cross (n : V 3) (x y : Sp3 X) :
    p.pi.op x (cross3 n y) = p.pi.op (-cross3 n x) y := by
  have e0 (a b c : X) : row3 a b c 0 = a := rfl
  have e1 (a b c : X) : row3 a b c 1 = b := rfl
  have e2 (a b c : X) : row3 a b c 2 = c := rfl
  simp only [Form.pi_app, Fin.sum_univ_three, cross3, w11Sp,
    e0, e1, e2, map_neg, map_sub, map_smul, neg_apply, sub_apply, smul_apply]
  abel

lemma lin_alongD (i : Fin 3) : Lin (alongD (X := X) i) := (lin_eval i).neg

end

lemma lin_alongE (i) : Lin (alongE i) := plin% (alongE i)
lemma lin_alongF (i) : Lin (alongF i) := plin% (alongF i)

/-! ## Reading off fluxes -/

abbrev Addition := FOp 3 (Idx HP) (Idx MaxA)
abbrev Cof := Mat 4 4

/-- Consequences for the *full residue* on a slice. -/
structure Closed (A : Addition) (m : V 3 → Cof) (v : V 3 → Res) : Prop where
  e : Riesz 2 (fun i x => ze (v x) i) (fun x => fe (v x))
  f : Riesz 2 (fun i x => -alongF i (zf (v x))) (fun x => ff (v x))
  g : Riesz 1 (fun i x => -long3 (Pi.single i 1) (zg (v x))) (fun x => fg (v x))
  h : vhat (fun x => extract (m x) (v x).H) = A (vhat (fun x => zh (v x)))

private lemma flux_plus {v : V 3 → X} {w : V 3 → Y} {L : Y → X} (l : Lin L)
    {p : V 3 → X} (e : ∀ x, v x = L (w x) + p x) :
    vhat v = ap L (vhat w) + vhat p := by
  rw [ap_vhat l, ← map_add]
  exact congrArg vhat (funext e)

private lemma flux_minus {v : V 3 → X} {w : V 3 → Y} {L : Y → X} (l : Lin L)
    {p : V 3 → X} (e : ∀ x, v x = -L (w x) + p x) :
    vhat v = -(ap L (vhat w)) + vhat p := by
  rw [ap_vhat l, ← map_neg, ← map_add]
  exact congrArg vhat (funext e)

lemma closed {A : Addition} {m : V 3 → Cof} {v : V 3 → Res} {w : V 3 → State}
    {p : V 3 → Out₁} {q : V 3 → Out₀}
    (r : ReadsAs A (vhat w) p q)
    (fix : ∀ x, Scene.Fixes (m x) (v x) (w x) (p x) (q x)) :
    Closed A m v where
  e := by
    unfold fe
    rw [Riesz, flux_plus (plin% (fun s : State => s.1.I)) (fun x => (fix x).E0), r.tractor]
    have e x : ze (v x) = _ := (fix x).Es
    simp only [e]
    abel
  f := by
    unfold ff
    rw [Riesz, flux_plus (plin% (fun s : State => s.1.U)) (fun x => (fix x).Fm), r.conn]
    have e x : zf (v x) = _ := (fix x).Fs
    simp only [vhat_neg, map_neg, Finset.sum_neg_distrib, smul_neg, e, alongF]
    abel
  g := by
    unfold fg
    rw [Riesz, flux_minus (plin% (fun s : State => s.2.b)) (fun x => (fix x).Gt), r.b]
    have e x : zg (v x) = _ := (fix x).G0
    simp only [one_smul, vhat_neg, map_neg, Finset.sum_neg_distrib, e]
    abel
  h := by
    rw [flux_plus (plin% (fun s : State => s.2.a)) (fun x => (fix x).He), r.a]
    have e x : zh (v x) = _ := (fix x).H0
    simp only [e]
    abel

/-- The only payment not automatically covered. -/
def HPaid (C : ℝ) (v : V 3 → Res) :=
  Paid (standard HP) (standard HP).pi C
    (fun x => zh (v x)) (fun x => fh (v x)) (rhs alongD (fun x => fh (v x)))

theorem charge {v : V 4 → Res} (reg : Reg 1 v)
    {A : ℝ → Addition} {m : ℝ → V 3 → Cof}
    (close : ∀ t ∈ span, Closed (A t) (m t) (cut v t))
    {C} (pay : ∀ t ∈ span, HPaid C (cut v t)) :
    Charged v := by
  obtain ⟨ce, he⟩ := standard_good.payment (c := 2) (by norm_num) lin_alongE lin_eval
    (adj_long (standard Tcr))
  obtain ⟨cf, hf⟩ := standard_good.pi.payment (c := 2) (by norm_num) lin_alongF
    (fun i => (lin_alongF i).neg) (fun i => adj_cross (standard TAlg) (Pi.single i 1))
  obtain ⟨cg, hg⟩ := standard_good.pi.payment (c := 1) (by norm_num) lin_alongD
    (fun i => plin% (fun x : LorAlg => -long3 (Pi.single i 1) x)) (adj_div (standard LorAlg))
  refine ⟨(standard Tcr).pi.prod ((standard TAlg).pi.prod
    ((standard LorAlg).prod (standard HP))),
    (standard Tcr).prod ((standard TAlg).pi.prod
      ((standard LorAlg).pi.prod (standard HP).pi)),
    max (max ce cf) (max cg C), fun t ht => ?_⟩
  have r := reg.slice ht
  have h := close t ht
  exact Paid.prod
    ((he (r.lin lin_ze) (r.lin lin_fe) h.e).mono (le_max_of_le_left (le_max_left _ _)))
    (Paid.prod
      ((hf (r.lin lin_zf) (r.lin lin_ff) h.f).mono (le_max_of_le_left (le_max_right _ _)))
      (Paid.prod
        ((hg (r.lin lin_zg) (r.lin lin_fg) h.g).mono (le_max_of_le_right (le_max_left _ _)))
        (Paid.mono (pay t ht) (le_max_of_le_right (le_max_right _ _)))))

lemma sheet_ind {P : V 4 → Prop} (h : ∀ t ∈ span, ∀ x, P (tx t x)) :
    ∀ z ∈ sheet, P z := fun z hz => tx_sp z ▸ h (z 0) hz (sp z)

private lemma momentum_eq {w : V 3 → X} (hw : Field 1 w) {L : X → Y} (l : Lin L)
    {f : V 3 → Y} (hf : Field 1 f)
    {g : Fin 3 → V 3 → Y} (hg : ∀ i, Field 1 (g i))
    (e : ap L (vhat w) = -vhat f - ∑ i, vdiffOp i (vhat (g i))) :
    (fun x => L (w x)) = fun x => -f x - ∑ i, pd i (g i) x := by
  apply (hw.lin l).eq_of_vhat
    ((hf.neg.mono (by decide)).sub (Field.sum fun i => (hg i).d0 i))
  rw [← ap_vhat l, e]
  simp only [show ∀ i, _ from fun i => ((hg i).vhat_pd i).symm,
    ← vhat_sum, ← map_neg, ← map_sub]
  rfl

namespace Scene

/-- Analytic evolution read geometrically. -/
structure Evolved (s : Scene) (A : ℝ → Addition) : Prop where
  reads : ∀ t ∈ span, ReadsAs (A t) (vhat (cut s.temp t)) (cut s.P t) (cut s.Q t)

def coframe (s : Scene) (z : V 4) := (s.u z).cof

namespace Evolved
variable [MaxwellAPI] {s : Scene} {A : ℝ → Addition}
  (ev : s.Evolved A) (hs : s.Ready 1)
include ev hs

lemma close {t} (ht : t ∈ span) : Closed (A t) (cut s.coframe t) (cut s.residue t) :=
  closed (ev.reads t ht) fun _ => hs.fixes ht

lemma charged {C} (pay : ∀ t ∈ span, HPaid C (cut s.residue t)) : Charged s.residue :=
  charge hs.residue_reg (fun _ ht => ev.close hs ht) pay

lemma lives : s.Lives := by
  refine hs.lives (sheet_ind ?_) (sheet_ind ?_)
  · intro t ht
    have l := plin% (fun w : State => w.1.potential)
    refine congrFun (((hs.temp_reg.slice ht).lin l).eq_of_vhat
      ((hs.P_reg.slice ht).lin (plin% Out₁.potential)) ?_)
    rw [← ap_vhat l]
    exact (ev.reads t ht).potential
  · intro t ht x
    have h i : Reg 1 (fun z => tail (s.P z).flux i) :=
      hs.P_reg.lin (plin% (fun p : Out₁ => tail p.flux i))
    refine (congrFun (momentum_eq (hs.temp_reg.slice ht)
      (plin% (fun w : State => w.2.momentum))
      ((hs.Q_reg.slice ht).lin (plin% Out₀.force)) (fun i => (h i).slice ht)
      (ev.reads t ht).momentum) x).trans ?_
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
    exact pd_tx_right (((h i).cd ht).differentiableAt one_ne_zero) i

end Evolved

end Scene

/-! ## Maxwell payment, classical reduction -/

namespace Maxwell

abbrev OpHP := FOp 3 (Idx HP) (Idx HP)

def onCharge (m : Cof) (i : Fin 3) := mtx (restoreCharge m i)
def onAdd (m : Cof) (i : Fin 3) := mtx (restoreAdd m i)

/-- Op on the charge giving one flux component. -/
def op (A : Addition) (m : V 3 → Cof) (i : Fin 3) : OpHP :=
  vmulOp (fun x => onCharge (m x) i) + (vmulOp (fun x => onAdd (m x) i) ∘ₗ A)

/-- Op giving charge evolution principal term. -/
def principal (A : Addition) (m : V 3 → Cof) : OpHP :=
  -(∑ i, vdiffOp i ∘ₗ op A m i)

structure Ticket (K : ℝ) (A : Addition) (m : V 3 → Cof) : Prop where
  bd (i) : Bd 1 1 (op A m i) K
  upper : ∀ u, Fits (vsob (1/2)) u →
    ∀ R, Ball 1 u R → (pair u (principal A m u)).re ≤ K * R ^ 2

variable [Wave.FeedbackAPI]

lemma cd_onCharge {m} (h : TimeFrame m) (i) :
    ContDiffAt ℝ k (fun m => onCharge m i) m :=
  cd_mtx fun _ => cd_restoreCharge i contDiffAt_id h contDiffAt_const

lemma cd_onAdd {m} (h : TimeFrame m) (i) :
    ContDiffAt ℝ k (fun m => onAdd m i) m :=
  cd_mtx fun _ => cd_restoreAdd i contDiffAt_id h contDiffAt_const

variable [MaxwellAPI] {A : Addition} {v : V 3 → Res} {m : V 3 → Cof}

lemma exact_op (hv : Field 1 v) (hm : Field 1 m)
    (fr : ∀ x, TimeFrame (m x))
    (hl : ∀ x, lowSlot (colegs (m x)) (v x).H = 0) (cl : Closed A m v) (i) :
    vhat (fun x => fh (v x) i) = op A m i (vhat (fun x => zh (v x))) := by
  let z x := zh (v x)
  let a x := extract (m x) (v x).H
  have hz : Field 1 z := hv.lin lin_zh
  have ha : Field 1 a := (hm.prod (hv.lin (plin% Res.H))).mapAt
    (φ := fun p => extract p.1 p.2) fun x =>
      cd_extract contDiffAt_fst contDiffAt_snd (fr x)
  have e : (fun x => fh (v x) i) = (fun x => restoreCharge (m x) i (z x)) +
      (fun x => restoreAdd (m x) i (a x)) := by
    funext x
    rw [Pi.add_apply, restore_sum]
    exact congrArg (fun b => tail b i) (Wave.EA_left (fr x) (hl x)).symm
  rw [e, map_add,
    hz.vhat_mul (fun x => lin_restoreCharge (m x) i)
      (hm.mapAt (φ := fun m => onCharge m i) (fun x => cd_onCharge (fr x) i)).cont,
    ha.vhat_mul (fun x => lin_restoreAdd (m x) i)
      (hm.mapAt (φ := fun m => onAdd m i) (fun x => cd_onAdd (fr x) i)).cont,
    show vhat a = _ from cl.h]
  rfl

end Maxwell

lemma vhat_div {f : V 3 → Sp3 X} (h : Field 1 f) :
    vhat (rhs alongD f) = -(∑ i, vdiffOp i (vhat (fun x => f x i))) := by
  unfold rhs alongD
  rw [vhat_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : (fun x => pd i f x i) = _ := h.comp_pd (.proj i) i
  rw [vhat_neg, e]
  exact congrArg Neg.neg ((h.lin (lin_eval i)).vhat_pd i)

namespace Maxwell

variable {A : Addition} {v : V 3 → Res} {m : V 3 → Cof}

lemma exact_principal {f : V 3 → Sp3 HP} (hf : Field 1 f)
    {u} (h : ∀ i, vhat (fun x => f x i) = op A m i u) :
    vhat (rhs alongD f) = principal A m u := by
  rw [vhat_div hf, principal, LinearMap.neg_apply, LinearMap.sum_apply]
  simp only [h, LinearMap.comp_apply]

theorem paid (hv : Field 1 v) {K} (t : Ticket K A m)
    (h : ∀ i, vhat (fun x => fh (v x) i) = op A m i (vhat (fun x => zh (v x)))) :
    HPaid (max (3*K^2) K) v := by
  have hz := hv.lin lin_zh
  have hf := hv.lin lin_fh
  have hj := hf.rhs lin_alongD (l := 0) (by simp)
  refine ⟨hz.cont, hf.cont, hj.cont, ?_, ?_⟩
  · rw [parseval_energy hz, Form.energy, Form.pi_test _ hf.cont hf.cont]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    rw [mul_assoc, ← mul_pow]
    have e (r : ℝ) : 3 * r = ∑ _i : Fin 3, r := by simp
    rw [e]
    apply Finset.sum_le_sum
    intro i _
    change (standard HP).energy _ ≤ _
    rw [parseval_energy (hf.lin (lin_eval i)), h i]
    exact pow_le_pow_left₀ (wnorm_nonneg _ _) ((t.bd i).ap hz.fit.self).wnorm_le _
  · rw [parseval_energy hz, parseval hz hj, exact_principal hf h]
    exact (t.upper _ (hz.fit_sob (n := 1) (by norm_num)) _ hz.fit.self).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Maxwell

namespace Scene
variable {s : Scene}

lemma Ready.low_slot (hs : s.Ready 1) {z} (hz : z ∈ sheet) :
    lowSlot (colegs (s.coframe z)) (s.residue z).H = 0 := by
  change lowSlot (s.u z).e (resH _ _ _ _) = _
  have d : LorAlg.dual 0 = 0 := (Lin.zero (plin% LorAlg.dual))
  rw [lowSlot_resH, hs.symmetric hz, d, smul_zero]

theorem Evolved.charged_of_ticket [MaxwellAPI] [Wave.FeedbackAPI]
    {A : ℝ → Addition} (ev : s.Evolved A) (hs : s.Ready 1) {K}
    (ticket : ∀ t ∈ span, Maxwell.Ticket K (A t) (cut s.coframe t)) :
    Charged s.residue := by
  refine ev.charged hs (C := max (3*K^2) K) (fun t ht => ?_)
  have hv := hs.residue_reg.slice ht
  have hm : Reg 1 s.coframe := hs.cof_reg.mono (by decide)
  exact Maxwell.paid hv (ticket t ht) (Maxwell.exact_op hv (hm.slice ht)
    (fun _ => hs.frame ht) (fun _ => hs.low_slot ht) (ev.close hs ht))

end Scene

/-! ## Maxwell estimates

Now apply with frequency-scale fields. The actual coframe is close to an effective
one in value, with polynomial cost through all standard jet orders. The addition's
principal symbol is set for damping at the effective coframe. At the actual one the
principal symbol of the subsidiary system is still strictly dissipative at high
frequencies. Use Gårding with polynomial budget.
-/

open Ultra

namespace Maxwell

/-- A controlled coframe on a spatial slice, and an effective one. -/
structure SlowFrame [Freq] (m m₀ : Hy (V 3 → Cof)) : Prop where
  per : Ev (TPer m)
  jet (x : Hy (V 3)) : AllJetAt poly 1 m x
  around (x : Hy (V 3)) :
    ∃ e : Hy Cof, Ev (TimeFrame e) ∧ NearStd 2 e (m x) ∧ NearStd 2 e (m₀ x)

abbrev AddValue := MatC HP MaxA
abbrev EndHP := MatC HP HP

def amp (m : Cof) (a : AddValue) (i : Fin 3) :=
  onCharge m i + onAdd m i * a

def rate (m : Cof) (a : AddValue) (ξ : V 3) :=
  -(∑ i, (Complex.I * ↑(ξ i)) • amp m a i)

def Diss (M : Matrix ι ι ℂ) : Prop := ∀ v, (star v ⬝ᵥ (M *ᵥ v)).re ≤ 0

lemma diss_scale (M : Matrix ι ι ℂ) {r : ℝ} (hr : 0 < r) :
    Diss (r • M) ↔ Diss M := by
  simp only [Diss, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul,
    ← not_lt, mul_pos_iff_of_pos_left hr]

private lemma dot_pos {v : ι → ℂ} (h : v ≠ 0) : 0 < (star v ⬝ᵥ v).re := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  simp only [dotProduct, Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul',
    Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) _⟩

lemma diss_neg_one [DecidableEq ι] : ∀ᶠ M in 𝓝 (-1 : Matrix ι ι ℂ), Diss M := by
  have h : ∀ᶠ M in 𝓝 (-1 : Matrix ι ι ℂ), ∀ v ∈ Metric.sphere 0 1,
      (star v ⬝ᵥ (M *ᵥ v)).re < 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    refine (show ContinuousAt _ _ from ?_).eventually (gt_mem_nhds ?_)
    · fun_prop
    · simpa [Matrix.neg_mulVec] using dot_pos (v := v) (by rintro rfl; simp at hv)
  filter_upwards [h] with M h v
  by_cases hv : v = 0
  · simp [hv]
  have hr := norm_pos_iff.mpr hv
  have hh := h (‖v‖⁻¹ • v) (by simp [norm_smul, hr.ne'])
  rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, star_trivial, smul_dotProduct,
    smul_smul, Complex.real_smul, Complex.re_ofReal_mul] at hh
  exact le_of_not_gt fun hp => (mul_pos (by positivity) hp).not_ge hh.le

lemma rate_scale (m : Cof) (a : AddValue) (ξ : V 3) (s : ℝ) :
    rate m a (s • ξ) = s • rate m a ξ := by
  simp only [rate, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_neg, Finset.smul_sum]
  congr 1; apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, mul_smul, Complex.coe_smul]

lemma rate_damped {m : Cof} {a : AddValue} {ξ : V 3} (hd : Damps m ξ a) (hp : 0 < eucl ξ) :
    rate m a ((eucl ξ)⁻¹ • ξ) = -1 := by
  have h : rate m a ξ = -(eucl ξ • 1) := congrArg Neg.neg hd
  rw [rate_scale, h, smul_neg, inv_smul_smul₀ hp.ne']

private lemma mm_cont {J K : Type} {Z : Type} [TopologicalSpace Z] {p : Z}
    {R : Type} [NormedRing R] {f : Z → Matrix J ι R} {g : Z → Matrix ι K R}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) :
    ContinuousAt (fun x => f x * g x) p :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp₂ hf hg

variable [Wave.FeedbackAPI]

lemma rate_cont {p : Cof × AddValue × V 3} (h : TimeFrame p.1) :
    ContinuousAt (fun q : Cof × AddValue × V 3 => rate q.1 q.2.1 q.2.2) p := by
  have hc (i) : ContinuousAt (fun q : Cof × AddValue × V 3 => amp q.1 q.2.1 i) p :=
    ((cd_onCharge (k := 0) h i).continuousAt.comp continuousAt_fst).add
      (mm_cont ((cd_onAdd (k := 0) h i).continuousAt.comp continuousAt_fst)
        continuousAt_snd.fst)
  unfold rate
  fun_prop

-- Avoid costly reductions into sums.

attribute [local irreducible] rate

lemma dissipative {m m₀ e : Hy Cof} {ξ : Hy (V 3)} {a : Hy AddValue}
    (fr : Ev (TimeFrame e)) (hm : NearStd 2 e m) (hm₀ : NearStd 2 e m₀)
    (ha : ‖a‖ ≲[sharp] 1) (hp : Ev (0 < eucl ξ)) (hd : Ev (Damps m₀ ξ a)) :
    Ev (Diss (rate m a ξ)) := by
  let n : Hy (V 3) := (eucl ξ)⁻¹ • ξ
  have bn : ‖n‖ ≲[sharp] 1 := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hp] with _ h
    exact (norm_le_eucl _).trans (by
      rw [eucl_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'])
  obtain ⟨a', na⟩ := NearStd.of_bounded ha
  obtain ⟨n', nn⟩ := NearStd.of_bounded bn
  have step (v : Hy Cof) (nv : NearStd 2 e v) :
      NearStd 2 (rate e a' n') (rate v a n) :=
    (nv.prod (na.prod nn)).map (f := fun p => rate p.1 p.2.1 p.2.2) (.const _)
      (fr.mono fun h => rate_cont (p := (_, _, _)) h)
  have h := ((step m hm).prod (step m₀ hm₀)).map_const
    ((continuous_fst.sub continuous_snd).sub (continuous_const (y := 1)))
  simp only [Pi.sub_apply, sub_self, zero_sub] at h
  have dn := h.ev (.const Diss) (.of_forall diss_neg_one)
  filter_upwards [dn, hp, hd] with _ dn hp hd
  dsimp only [n] at dn
  rw [rate_damped hd hp, sub_neg_eq_add, add_sub_cancel_right,
    rate_scale, diss_scale _ (inv_pos.mpr hp)] at dn
  exact dn

end Maxwell

lemma sharp_poly [Freq] [Later] : sharp ≤ poly :=
  sharp_le.trans (Budget.subpow_le_poly _ _)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
lemma jet_std {j : ℕ} {x y : Hy X} (h : NearStd j x y) {g : X → Y}
    (hg : Ev (ContDiffAt ℝ ∞ g x)) : AllJetAt (Budget.level j) 1 g y := fun n =>
  (h.nearJet (.const n) (.const g) (hg.mono fun hh =>
    hh.of_le (WithTop.coe_le_coe.mpr le_top))).jet

namespace Maxwell
variable [Freq] [Later] {m m₀ : Hy (V 3 → Cof)}

lemma SlowFrame.leading (h : SlowFrame m m₀) {κ : Type} [Fintype κ]
    {g : Cof → Matrix ι κ ℂ} (hg : ∀ e, TimeFrame e → ContDiffAt ℝ ∞ g e) :
    Leading poly 0 (vmulOp (fun x => g (m x))) (fun z => g (m z.1)) := by
  refine Leading.position (h.per.mono fun p x l => congrArg g (p x l)) ?_
  intro x
  obtain ⟨e, fr, near, _⟩ := h.around x
  exact (h.jet x).comp_left ((jet_std near (fr.mono fun w => hg _ w)).mono_budget sharp_poly)

variable [Wave.FeedbackAPI] [QTAPI]
    {A : Hy Addition} {a : Hy (PS 3 → AddValue)}

lemma op_leading (hp : SlowFrame m m₀) (hl : Leading sharp 0 A a) (i : Fin 3) :
    Leading poly 0 (op A m i) (fun z => amp (m z.1) (a z) i) :=
  (hp.leading (fun _ h => cd_onCharge h i)).add
    (((hp.leading (fun _ h => cd_onAdd h i)).comp
      (hl.mono_budget sharp_poly)).cong_order (add_zero _))

lemma principal_leading (hp : SlowFrame m m₀) (hl : Leading sharp 0 A a) :
    Leading poly 1 (principal A m) (fun z => rate (m z.1) (a z) z.2) := by
  let f : Hy (Fin 3 → OpHP) := fun i => vdiffOp i ∘ₗ op A m i
  let b : Hy (Fin 3 → PS 3 → EndHP) :=
    fun i z => ((Complex.I * ↑(z.2 i)) • (1 : EndHP)) * amp (m z.1) (a z) i
  have h (i) : Leading poly 1 (f i) (b i) :=
    ((Leading.diff i).comp (op_leading hp hl i)).cong_order (add_zero _)
  refine ((Leading.sum (s := Finset.univ) (f := f) (a := b) fun i _ => h i).neg).congr_sym ?_
  refine .of_forall <| funext fun z => ?_
  simp only [rate, Pi.neg_apply, Finset.sum_apply, b, smul_mul_assoc, one_mul]

omit [Wave.FeedbackAPI] [QTAPI] [Freq] [Later] in
private lemma over {b : Budget} {C K : Hy ℝ}
    (h : C ≲[b] 1) (k : 1 ≺[b] K) : Ev (C ≤ |K|) := by
  have s : C ≺[b] K := fun g => k (g.trans h)
  exact s.strict.lt.mono fun hh => (le_abs_self _).trans hh.le

omit [Wave.FeedbackAPI] [QTAPI] [Freq] [Later] in
private lemma high {b : Budget} {ξ : Hy (V 3)} (h : 1 ≺[b] brk ξ) :
    Ev (2 ≤ eucl ξ) := by
  filter_upwards [over (.const 3) h] with _ h'
  rw [abs_of_pos (brk_pos _)] at h'
  linarith [brk_le_one_add_eucl ξ]

attribute [local irreducible] rate

private lemma upper (hp : SlowFrame m m₀) (hl : Leading sharp 0 A a)
    (hd : Ev (∀ z : PS 3, 2 ≤ eucl z.2 → Damps (m₀ z.1) z.2 (a z))) :
    FormUpper poly (vsob (1/2)) 1 (principal A m) := by
  rw [← vsob_zero, ← zero_div (2 : ℝ)]
  refine (principal_leading hp hl).garding (by norm_num) ?_
  intro z hz v
  obtain ⟨e, fr, h, h₀⟩ := hp.around z.1
  have ba : ‖a z‖ ≲[sharp] 1 := by simpa only [Real.rpow_zero] using hl.sym.val z
  have hz' := high hz
  have dn := dissipative fr h h₀ ba (hz'.mono fun u => lt_of_lt_of_le (by norm_num : (0:ℝ)<2) u)
    ((hd.and hz').mono fun h => h.1 _ h.2)
  refine .of_le (.of_forall (le_max_left _ _)) ?_
  filter_upwards [dn] with _ d
  rw [max_eq_left (d v), Real.rpow_zero, one_mul]
  exact sq_nonneg _

lemma ticket (hp : SlowFrame m m₀) (hl : Leading sharp 0 A a)
    (hd : Ev (∀ z : PS 3, 2 ≤ eucl z.2 → Damps (m₀ z.1) z.2 (a z)))
    {K : Hy ℝ} (hk : 1 ≺[poly] K) : Ev (Ticket |K| A m) := by
  have bd : Ev (∀ i, Bd 1 1 (op A m i) |K|) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨C, hb, hc⟩ := (op_leading hp hl i).ord 0
    simp only [add_zero, vsob_zero] at hc
    exact (hc.and (over hb hk)).mono fun h => h.1.mono h.2
  obtain ⟨C, hb, hc⟩ := upper hp hl hd
  filter_upwards [bd, hc, over hb hk] with _ b h k
  exact ⟨b, fun u hu R hr => (h u hu R hr).trans
    (mul_le_mul_of_nonneg_right k (sq_nonneg _))⟩

end Maxwell

namespace Scene

def effective_coframe (s : Scene) (z : V 4) := (s.c.base z).cof

def Damping (s : Scene) (A : AddSlot) : Prop :=
  ∀ t ∈ span, ∀ x ξ, ξ ≠ 0 →
    Damps (s.effective_coframe (tx t x)) ξ (A.top t (x, ξ))

lemma cut_damp {s : Scene} {A : AddSlot} (h : s.Damping A) {t} (ht : t ∈ span)
    (z : PS 3) (hz : 2 ≤ eucl z.2) :
    Damps (cut s.effective_coframe t z.1) z.2 (homCut (A.top t) z) := by
  rw [homCut, lpLowSym_one_large hz, sub_zero, one_smul]
  exact h t ht _ _ (by intro e; rw [e] at hz; norm_num [eucl] at hz)

variable [Freq] [Later] [MaxwellAPI] [Wave.FeedbackAPI] [QTAPI]
  {s : Hy Scene} {A : Hy AddSlot}

/-- The required subsidiary estimates. -/
theorem charges (hs : Ev (s.Ready 1)) (he : Ev (s.Evolved A.op)) (hd : Ev (s.Damping A))
    (ha : SlotGood 0 A)
    (slow : ∀ t : Hy ℝ, Ev (t ∈ span) →
      Maxwell.SlowFrame (cut s.coframe t) (cut s.effective_coframe t)) :
    Ev (Charged s.residue) := by
  obtain ⟨K, hk⟩ := poly.proper
  have huge : 1 ≺[poly] K := mt poly.bound_one.mp hk
  have tickets : Ev (∀ t ∈ span, Maxwell.Ticket |K| (A.op t) (cut s.coframe t)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      Maxwell.ticket (slow t ht) (ha.leading t)
        ((hd.and ht).mono fun h => cut_damp h.1 h.2) huge
  filter_upwards [he, hs, tickets] with _ e h t
  exact e.charged_of_ticket h t

end Scene
end

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD
open Filter

open DeckStat MeasureTheory

abbrev System := Sys I layout
abbrev Path := ℝ → FSeq 3 I

/-! ## Differentiating the Fourier transform -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma ap_ext {u v : FSeq 3 (Idx (X × Y))}
    (h₁ : ap Prod.fst u = ap Prod.fst v)
    (h₂ : ap Prod.snd u = ap Prod.snd v) :
    u = v := by
  refine vecAt_ext fun k => ?_
  have h := congrArg (vecAt k) h₁
  have g := congrArg (vecAt k) h₂
  rw [vecAt_ap, vecAt_ap] at h g
  exact duo_ext h g

lemma deriv_analyze {u : V 4 → ℂ} (hu : Reg 1 u) (k : Λ 3) {t} (ht : t ∈ span) :
    HasDerivWithinAt (fun s => analyze (cut u s) k)
      (analyze (cut (pd 0 u) t) k) span t := by
  let f (z : V 4) := osc (-k) (sp z) * u z
  have d x : ContDiffAt ℝ 1 f (tx t x) :=
    ((contDiff_osc _).comp contDiff_sp).contDiffAt.mul (hu.cd ht)
  have e x : pd 0 f (tx t x) = osc (-k) x * pd 0 u (tx t x) := by
    have h := hasDerivAt_tx_left ((d x).differentiableAt one_ne_zero)
    apply h.unique
    simp only [f, sp_tx]
    exact (hasDerivAt_tx_left ((hu.cd ht).differentiableAt one_ne_zero)).const_mul _
  rw [analyze_eq (integrable_tvol (((hu.pd 0 (l := 0) (by simp)).slice ht).cont))]
  have h := (under_integral d).2
  simp only [e] at h
  refine h.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) ht
  rw [analyze_eq (integrable_tvol (hu.slice hs).cont)]
  simp only [f, sp_tx]

lemma deriv_vhat {u w : V 4 → X} (hu : Reg 1 u) (h : ∀ z ∈ sheet, pd 0 u z = w z) :
    PathDerivOn span (fun t => vhat (cut u t)) (fun t => vhat (cut w t)) := by
  rintro ⟨k, i⟩ t ht
  simp only [vhat_eq, vanalyze_apply]
  let L : X →L[ℝ] ℂ := (.proj i : CV X →L[ℝ] ℂ).comp encL
  have e : cut (pd 0 (fun z => L (u z))) t = fun x => L (w (tx t x)) :=
    funext fun _ => (pd_clm_comp L ((hu.cd ht).differentiableAt one_ne_zero)).trans
      (congrArg L (h _ ht))
  have d := deriv_analyze (hu.cl L) k ht
  rw [e] at d; exact d

end

lemma deriv_same {u u' v v' : Path} (hu : PathDerivOn span u u')
    (hv : PathDerivOn span v v') (e : Set.EqOn u v span) : Set.EqOn u' v' span :=
  fun _ ht => funext fun i =>
    (uniqueDiffOn_Icc zero_lt_one _ ht).eq_deriv _ (hu.congr e (fun _ _ => rfl) i _ ht) (hv i _ ht)

lemma deriv_unweigh {u u' : Path} (hu : PathDerivOn span u u') :
    PathDerivOn span (fun t => unweigh (u t)) (fun t => unweigh (u' t)) := by
  rintro ⟨k,i⟩ t ht
  change HasDerivWithinAt (fun s => vecAt k (unweigh (u s)) i) (vecAt k (unweigh (u' t)) i) span t
  simp only [unweigh, vecAt_mmulOp, Matrix.mulVec, dotProduct]
  exact HasDerivWithinAt.fun_sum fun j _ => (hu (k,j) t ht).const_mul _

/-! ## Decoding -/

def render (r : Reply) (c : Canvas) (g : System) (v : Path) : Scene where
  r := r
  c := c
  l z := vreal (lo g (z 0) (v (z 0))) (sp z)
  h z := vreal (hi g (z 0) (v (z 0))) (sp z)

lemma cut_l (r c g v t) : cut (render r c g v).l t = vreal (lo g t (v t)) := by
  funext x; simp [render, cut]

lemma cut_h (r c g v t) : cut (render r c g v).h t = vreal (hi g t (v t)) := by
  funext x; simp [render, cut]

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma Field.vreal {f : V 3 → X} (h : Field 2 f) : vreal (vhat f) = f := by
  apply vreal_vhat
  rw [vhat_eq]
  exact vsynth_vanalyze h.encode.per h.encode.cont
    (summable_vanalyze (k := 2) h.encode.per h.encode.cd (by norm_num))

lemma decode_cut {u : V 4 → X} (hu : Reg 3 u) {t} (ht : t ∈ span)
    {a} (e : vhat (cut u t) = a) (x) :
    vreal a x = u (tx t x) ∧
    (fun i => vreal (vdiffOp i a) x) = tail (parts u (tx t x)) := by
  rw [← e]
  have h := hu.slice ht
  refine ⟨congrFun (h.mono (by decide)).vreal x, funext fun i => ?_⟩
  rw [← (h.mono (by decide)).vhat_pd, (h.pd i (by decide)).vreal]
  exact pd_tx_right ((hu.cd ht).differentiableAt (by decide)) i

end

namespace Scene

/-- The analytic and geometric evolutions paired. -/
structure Linked (s : Scene) (g : System) (v : Path) (A : AddSlot) (ρ : ℝ) : Prop where
  ready : s.Ready 2
  image {t} : t ∈ span → ImageAt s.r.resp s.c g A ρ t
  low {t} : t ∈ span → vhat (cut s.l t) = lo g t (v t)
  high {t} : t ∈ span → vhat (cut s.h t) = hi g t (v t)
  small {z} : z ∈ sheet → ‖s.l z‖ ≤ ρ
  real {t} : t ∈ span → vflipConj (v t) = v t
  deriv : PathDerivOn span v (fun t => g.F t (v t))

namespace Linked
variable {s : Scene} {g : System} {v : Path} {A : AddSlot} {ρ t : ℝ}
    (h : s.Linked g v A ρ)
include h

lemma spatial (ht : t ∈ span) : vhat (cut s.state t) = unweigh (v t) := by
  apply ap_ext
  · rw [ap_vhat lin_fst, ← (h.image ht).low, ← h.low ht, ap_vhat lin_lowSpatial]
    rfl
  · rw [ap_vhat lin_snd, ← (h.image ht).high, ← h.high ht, ap_vhat lin_highSpatial]
    rfl

lemma temporal (ht : t ∈ span) : vhat (cut s.temp t) = unweigh (g.F t (v t)) :=
  deriv_same (deriv_vhat (h.ready.state_reg.mono (by decide)) (fun _ => h.ready.pd_state))
    (deriv_unweigh h.deriv) (fun _ => h.spatial) ht

lemma fields (ht : t ∈ span) (x) : readFields g t (v t) x = cut s.input t x := by
  have l := decode_cut h.ready.low ht (h.low ht) x
  have u := decode_cut h.ready.high ht (h.high ht) x
  exact Prod.ext (Prod.ext l.1 (Prod.ext l.2 u.1)) u.2

lemma evolved : s.Evolved A.op where
  reads t ht := by
    have a := (h.image ht).evolution (v t) (h.real ht) fun x => by
      rw [(decode_cut h.ready.low ht (h.low ht) x).1]
      exact h.small ht
    simp only [h.fields ht] at a
    rw [h.temporal ht]
    exact a

lemma damping : s.Damping A := fun _ ht => (h.image ht).damps

private lemma start_from {b : Slab.Bottom}
    (e : ∀ x, s.state (tx 0 x) =
      gather (b.sp x - (s.c.bg (tx 0 x)).toSplit.spatial) 0
        (b.mom x - s.c.aux (tx 0 x) 0)) :
    s.Starts b where
  init x := by
    change (s.c.bg _).toSplit.spatial + splitSp (s.state _) = _
    rw [e, splitSp_gather, add_sub_cancel]
  pot x := congrArg (fun u => u.1.potential) (e x)
  mom x := by
    rw [h.ready.momentum (show tx 0 x ∈ sheet from ⟨le_rfl, zero_le_one⟩)]
    have d : (s.h (tx 0 x)).momentum = b.mom x - s.c.aux (tx 0 x) 0 :=
      congrArg (fun u => u.2.momentum) (e x)
    rw [d, add_sub_cancel]

lemma starts {f : Slab} {b : Slab.Bottom} {δ} {l} (fit : s.c.Fits f δ l)
    (hi : f.Initial b 1) (hv : v 0 = shot f b) :
    s.Starts b := by
  have h0 : (0:ℝ) ∈ span := ⟨le_rfl, zero_le_one⟩
  let a x := b.sp x - (s.c.bg (tx 0 x)).toSplit.spatial
  let m x := b.mom x - s.c.aux (tx 0 x) 0
  have ha : Field 1 a :=
    (show Field 1 b.sp from ⟨hi.per, hi.cd⟩).sub <|
      (((h.ready.bg_reg.slice h0).mono (by decide)).lin (plin% Split.spatial))
  have hm : Field 1 m :=
    (show Field 1 b.mom from ⟨hi.perMom, hi.cdMom⟩).sub <|
      (((h.ready.aux_reg.slice h0).mono (by decide)).lin (lin_eval 0))
  have hg : Field 1 (fun x => gather (a x) 0 (m x)) :=
    (ha.prod ((ha.cl (0 : SplitSp →L[ℝ] V 4)).prod hm)).cl gatherEquiv.toContinuousLinearMap
  refine h.start_from <| congrFun <| (h.ready.state_reg.slice h0).eq_of_vhat hg ?_
  rw [h.spatial h0, hv, shot, load, pack_eq, unweigh_weigh]
  refine congrArg vhat (funext fun x => ?_)
  have hx : tx 0 x ∈ sheet := h0
  rw [← (fit.bg hx).eq_of_nhds, ← (fit.aux hx).eq_of_nhds]

end Linked

end Scene

/-! ## Jets at the inverse-frequency scale -/

open Ultra
local notation "N" => Freq.N

lemma soft_poly [Freq] : subpow ≤ poly := Budget.subpow_le_poly _ _

lemma n_small [Freq] : N⁻¹ ≺ₛ 1 := by
  simpa only [Real.rpow_neg_one, Real.rpow_zero] using!
    (Freq.huge.rpow_lt_rpow (.const (-1)) (.const 0)).mpr (.of_forall neg_one_lt_zero)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {A B : Hy ℝ} {b : Budget}

lemma jet_scale {s : Hy ℝ} (hs : s ≲[b] 1) {f : Hy (X → Y)} (hf : AllJetAt b A f 0) :
    AllJetAt b A (fun x => f (s • x)) 0 := by
  have hid : AllJetAt b 1 (fun x : X => x) 0 :=
    AllJetAt.of_clm (L := .id _ X) (.const _) (.const _)
  have hi := hid.const_smul hs
  simp only [mul_one] at hi
  exact hi.comp_left (hf.congr_point (.of_forall (smul_zero _).symm))

lemma jet_center {f : Hy (X → Y)} {x : Hy X} (hf : AllJetAt b A f x) :
    AllJetAt b A (fun y => f (x+y)) 0 :=
  AllJetAt.comp_add_left _ (hf.congr_point (.of_forall (add_zero _).symm))

lemma jet_uncenter {f : Hy (X → Y)} {x : Hy X}
    (hf : AllJetAt b A (fun y => f (x+y)) 0) : AllJetAt b A f x := by
  have h := hf.congr_point (.of_forall (neg_add_cancel x).symm)
  simpa using AllJetAt.comp_add_left (-x) h

variable [Freq]

/-- Subpower cost on inverse-frequency jets. -/
structure Ripple (A : Hy ℝ) (f : Hy (X → Y)) : Prop where
  jet (x : Hy X) : AllJetAt subpow A (fun y => f (x + N⁻¹ • y)) 0

namespace Ripple

variable {f g : Hy (X → Y)}

lemma of_jet (h : ∀ x : Hy X, AllJetAt subpow A f x) : Ripple A f :=
  ⟨fun x => jet_scale n_small.bound (jet_center (h x))⟩

lemma unscaled (h : Ripple A f) (x : Hy X) : AllJetAt poly A f x := by
  have hN : N ≲[poly] 1 := Freq.huge.same_poly.1
  apply jet_uncenter
  refine (jet_scale hN ((h.jet x).mono_budget soft_poly)).congr ?_
  filter_upwards [Freq.huge.pos] with _ hn
  exact .of_forall fun y => congrArg f (congrArg (x + ·) (inv_smul_smul₀ hn.ne' y).symm)

lemma val (h : Ripple A f) (x : Hy X) : ‖f x‖ ≲ₛ A := by
  simpa only [smul_zero, add_zero] using (h.jet x).val

lemma mono (h : Ripple A f) (hb : A ≲ₛ B) : Ripple B f := ⟨fun x => (h.jet x).mono hb⟩

lemma cl (h : Ripple A f) (L : Y →L[ℝ] Z) : Ripple A (fun x => L (f x)) :=
  ⟨fun x => (h.jet x).map L⟩

lemma lin [FiniteDimensional ℝ Y] (h : Ripple A f) {L : Y → Z} (l : Lin L) :
    Ripple A (fun x => L (f x)) := h.cl l.cl

lemma const_smul (h : Ripple A f) {s : Hy ℝ} (hs : s ≲ₛ B) :
    Ripple (B*A) (fun x => s • f x) := ⟨fun x => (h.jet x).const_smul hs⟩

lemma add (hf : Ripple A f) (hg : Ripple A g) : Ripple A (fun x => f x + g x) :=
  ⟨fun x => (hf.jet x).add (hg.jet x)⟩

lemma prod (hf : Ripple A f) {u : Hy (X → Z)} (hu : Ripple A u) :
    Ripple A (fun x => (f x, u x)) := ⟨fun x => (hf.jet x).prodMk (hu.jet x)⟩

lemma map (hf : Ripple 1 f) {φ : Hy (Y → Z)}
    (hφ : ∀ x : Hy X, AllJetAt subpow A φ (f x)) :
    Ripple A (fun x => φ (f x)) :=
  ⟨fun x => (hf.jet x).comp_left ((hφ x).congr_point (.of_forall (by simp)))⟩

lemma cd (h : Ripple A f) (n : ℕ) : Ev (ContDiff ℝ n f) :=
  (ev_forall.mpr fun x => (h.unscaled x n).cd).mono fun hh => contDiff_iff_contDiffAt.mpr hh

lemma deriv (h : Ripple A f) : Ripple (N*A) (fderiv ℝ f) where
  jet x := by
    refine ((h.jet x).fderiv.const_smul (.refl N)).congr ?_
    filter_upwards [Freq.huge.pos] with _ hn
    apply Eventually.of_forall
    intro y
    dsimp only
    rw [fderiv_comp_smul (f := fun z => f (x+z)) (c := (N⁻¹ : ℝ)), fderiv_comp_add_left,
      smul_inv_smul₀ hn.ne']

lemma normalized (h : Ripple N⁻¹ f) : Ripple 1 (fun x => N • f x) :=
  (h.const_smul (.refl N)).mono (.of_ev_eq (Freq.huge.pos.mono fun hn => mul_inv_cancel₀ hn.ne'))

lemma deriv_normal (h : Ripple N⁻¹ f) : Ripple 1 (fderiv ℝ f) :=
  h.deriv.mono (.of_ev_eq (Freq.huge.pos.mono fun hn => mul_inv_cancel₀ hn.ne'))

end Ripple

end

/-! ## Macroscopic and rippling fields -/

namespace Scene

abbrev Plate := Backdrop × Low

def plate (s : Scene) (z : V 4) : Plate := (s.c.base z, s.l z)
def back (p : Plate) := p.1.cof
def front (p : Plate) := p.1.cof + p.2.cof

lemma back_lin : Lin back := plin% back
lemma front_lin : Lin front := plin% front
lemma back₀ (d : Backdrop) : back (d, 0) = d.cof := rfl
lemma front₀ (d : Backdrop) : front (d, 0) = d.cof :=
  (congrArg (d.cof + ·) (map_zero Low.cofL)).trans (add_zero _)

variable [Freq]

/-- All-scale pieces needed later, including for transfer of moment tests. -/
structure Controlled (s : Hy Scene) : Prop where
  base (z : Hy (V 4)) : AllJetAt sharp 1 s.c.base z
  macroBase (z : Hy (V 4)) : ∃ d : Hy Backdrop, Ev d.Regular ∧ NearStd 2 d (s.c.base z)
  low : Ripple N⁻¹ s.l
  high : Ripple 1 s.h

variable [Later] {s : Hy Scene}

namespace Controlled
open SmoothBranching.Extensions

variable (h : Controlled s)
include h

lemma back_ripple : Ripple 1 s.c.base := .of_jet fun z => (h.base z).mono_budget sharp_le

lemma plate_ripple : Ripple 1 s.plate :=
  h.back_ripple.prod (h.low.mono n_small.bound)

lemma low_tiny (z : Hy (V 4)) : ‖s.l z‖ ≺[sharp] 1 :=
  fun g => n_small ((g.mono sharp_le).trans (h.low.val z))

lemma around (z : Hy (V 4)) :
    ∃ d : Hy Backdrop, Ev d.Regular ∧ NearStd 2 (d, (0 : Low)) (s.plate z) := by
  obtain ⟨d, reg, near⟩ := h.macroBase z
  exact ⟨d, reg, near.prod ((NearStd.iff_dist (.const 0)).mpr
    (by simpa only [dist_zero_right] using h.low_tiny z))⟩

lemma frames_near (z : Hy (V 4)) :
    ∃ e : Hy Cof, Ev (TimeFrame e) ∧ NearStd 2 e (s.coframe z) ∧
      NearStd 2 e (s.effective_coframe z) := by
  obtain ⟨d, reg, near⟩ := h.around z
  have a := near.map_const front_lin.cl.continuous
  simp only [Lin.cl_apply, front₀] at a
  exact ⟨d.cof, reg.mono (·.frame), a, near.map_const back_lin.cl.continuous⟩

lemma frame [MaxwellAPI] : Ev (∀ z, TimeFrame (s.coframe z)) :=
  ev_forall.mpr fun z => by
    obtain ⟨e, fr, near, _⟩ := h.frames_near z
    exact near.ev (.const TimeFrame) (fr.mono fun r => MaxwellAPI.open_timeFrame.mem_nhds r)

lemma slow (hs : Ev (s.Ready 1)) (t : Hy ℝ) :
    Maxwell.SlowFrame (cut s.coframe t) (cut s.effective_coframe t) where
  per := hs.mono fun r => r.cof_reg.per _
  around _ := h.frames_near _
  jet x := by
    apply jet_uncenter
    have a : Ripple 1 s.coframe := h.plate_ripple.lin front_lin
    have lift : AllJetAt poly 1 (tx (n := 3) 0) 0 :=
      .of_near (contDiffAt_const.tx contDiffAt_id) tendsto_const_nhds
    refine (lift.comp_left ((jet_center (a.unscaled (tx t x))).congr_point
      (.of_forall tx_zero_zero.symm))).congr ?_
    exact .of_forall (by intro; simp only [← tx_add, add_zero]; exact .rfl)

lemma small {ρ : Hy ℝ} (pos : Ev (0 < ρ)) (hρ : 1 ≲[sharp] ρ) :
    Ev (∀ z, ‖s.l z‖ ≤ ρ) :=
  ev_forall.mpr fun z => by
    have b : ‖s.l z‖ ≺[sharp] ρ := fun g => h.low_tiny z (hρ.trans g)
    filter_upwards [b.strict.lt, pos] with _ b p
    simpa only [abs_of_pos p, abs_norm] using b.le

lemma vanish {φ : Plate → ℝ} (hc : Continuous φ) (zero : ∀ d, φ (d, 0) = 0)
    {ε : Hy ℝ} (he : Std 2 ε) (hp : Ev (0 < ε)) :
    Ev (∀ z, φ (s.plate z) < ε) :=
  ev_forall.mpr fun z => by
    obtain ⟨d, _, near⟩ := h.around z
    exact near.ev (he.map fun e p => φ p < e) <|
      hp.mono fun w => hc.continuousAt.eventually (gt_mem_nhds (by rwa [zero]))

lemma low_lin {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : Low → X} (l : Lin φ) {ε : Hy ℝ} (he : Std 2 ε) (hp : Ev (0 < ε)) :
    Ev (∀ z, ‖φ (s.l z)‖ < ε) :=
  h.vanish (l.cl.continuous.comp continuous_snd).norm
    (fun _ => by simp) he hp

end Controlled

structure CloseTo (s : Scene) (f : Slab) (ε : ℝ) : Prop where
  dist {z : V 4} : z ∈ sheet → dist (f.g z) (s.g z) < ε
  omega {z : V 4} : z ∈ sheet → |f.Ω z - (s.u z).I.Ω| ≤ ε / 2
  lowI {z : V 4} : z ∈ sheet → ‖(s.u z).I - (f.u z).I‖ ≤ ε
  lowU {z : V 4} : z ∈ sheet → ‖(s.u z).U - (f.u z).A‖ ≤ ε

lemma Controlled.close (h : Controlled s)
    {f : Hy Slab} {δ ε : Hy ℝ} {l : Hy Long} (fit : Ev (s.c.Fits f δ l))
    (he : Std 2 ε) (hp : Ev (0 < ε)) : Ev (s.CloseTo f ε) := by
  let gap p := dist (metric (back p)) (metric (front p))
  have hc : Continuous gap := Continuous.dist
    (by exact (show ContDiff ℝ 0 _ by poly_fam).continuous)
    (by exact (show ContDiff ℝ 0 _ by poly_fam).continuous)
  filter_upwards [fit, h.vanish hc (fun d => by simp [gap, back₀, front₀]) he hp,
    h.low_lin (plin% (fun p : Low => p.I.Ω)) (he.map (· / 2)) (hp.mono (half_pos ·)),
    h.low_lin (plin% Low.I) he hp, h.low_lin (plin% Low.U) he hp] with _ fit g o i u
  constructor
  · intro z hz
    change dist (f.u z).metric _ < _
    rw [← (fit.bg hz).eq_of_nhds]
    exact g z
  · intro z hz
    change |(f.u z).I.Ω - ((s.c.bg z).I.Ω + (s.l z).I.Ω)| ≤ _
    rw [← (fit.bg hz).eq_of_nhds, sub_add_cancel_left, abs_neg]
    exact (o z).le
  · intro z hz
    change ‖(s.c.bg z).I + (s.l z).I - (f.u z).I‖ ≤ _
    rw [← (fit.bg hz).eq_of_nhds, add_sub_cancel_left]
    exact (i z).le
  · intro z hz
    change ‖(s.c.bg z).A + (s.l z).U - (f.u z).A‖ ≤ _
    rw [← (fit.bg hz).eq_of_nhds, add_sub_cancel_left]
    exact (u z).le

end Scene

/-! ## Applying the decoder -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma true_synth {u : FSeq 3 (Idx X)} (hr : vflipConj u = u) (hs : Fits (vsob 2) u) :
    vhat (vreal u) = u := by
  simp only [vhat_eq, enc_vreal hr]
  exact vanalyze_vsynth' (hs.summable_vsob (by norm_num))

lemma true_ap {u : FSeq 3 (Idx X)} (h : vhat (vreal u) = u) {f : X → Y} (l : Lin f) :
    vhat (vreal (ap f u)) = ap f u := by
  rw [funext (vreal_ap l u), ← ap_vhat l, h]

lemma slot_value [Freq] [QTAPI] {g : Hy System} {v : Hy Path} (sol : Solution g v)
    {S : Hy (Slot I (Idx X))} {m : ℝ} (good : SlotGood m S) (hm : m ≤ 0) :
    Ev (∀ t ∈ span, vhat (vreal (S.op t (v t))) = S.op t (v t)) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have hv : Ev (Fits (vsob 2) (v t)) := by simpa using (sol.profile t ht).active 2 |>.fits
  obtain ⟨C, _, hC⟩ := ((good.leading t).ord.mono_order hm) 2
  simp only [add_zero] at hC
  filter_upwards [ht, hv, hC, sol.real, good.real] with _ ht hv hC rv rs
  exact true_synth (by rw [rs t, rv t ht]) (hC.ap hv.self).fits

end

variable [Freq] {r : Reply} {c : Hy Canvas} {g : Hy System} {v : Hy Path}

/-- Recovered from a render (guard solution; quantitative Kernel tests still to come). -/
structure Recovered (s : Hy Scene) (f : Hy Slab) (δ : Hy ℝ) (b : Hy Slab.Bottom) : Prop where
  controlled : Scene.Controlled s
  ready (n : ℕ) : Ev (s.Ready n)
  aligned : Ev (s.Aligned f δ b)
  eqn : Ev (∀ z ∈ f.guard, resAt s.u z 0 = 0)
  norm : Ev (∀ z ∈ f.guard, (s.u z).I.dot (s.u z).I = 0)

/-- Regularity estimates used for the decoder. -/
structure Resolution (s : Hy Scene) : Prop where
  low : Ripple N⁻¹ s.l
  high : Ripple 1 s.h

lemma render_controlled (cv : Canvas.Valid r.resp c) (res : Resolution (render r c g v)) :
    Scene.Controlled (render r c g v) where
  base := cv.jet
  low := res.low
  high := res.high
  macroBase z := by
    obtain ⟨K, std, hk⟩ := cv.regular
    obtain ⟨d, hd, near⟩ := NearStd.of_compact std (hk.mono (·.1)) (hk.mono (·.2.2 z))
    exact ⟨d, (hk.and hd).mono fun h => h.1.2.1 _ h.2, near⟩

variable [Later] [MaxwellAPI] [QTAPI]

omit [QTAPI] in
lemma render_ready (law : r.Law) (cv : Canvas.Valid r.resp c)
    (con : Scene.Controlled (render r c g v)) (n : ℕ) :
    Ev ((render r c g v).Ready n) := by
  obtain ⟨_, _, reg⟩ := cv.regular
  filter_upwards [con.back_ripple.cd (n+1), cv.per, reg, cv.effective, con.low.cd (n+1),
    con.high.cd (n+1), con.frame] with _ base per reg eff low high fr
  rw [Nat.cast_add, Nat.cast_one] at base low high
  exact {
    law := law
    base := ⟨per, fun _ => base.contDiffAt⟩
    regular := fun {z} _ => reg.2.1 _ (reg.2.2 z)
    effective := fun hz => eff _ hz
    low := ⟨fun t => by rw [cut_l]; exact tper_vreal _, fun _ => low.contDiffAt⟩
    high := ⟨fun t => by rw [cut_h]; exact tper_vreal _, fun _ => high.contDiffAt⟩
    frame := fun _ => fr _
  }

omit [MaxwellAPI] in
lemma render_linked (con : Scene.Controlled (render r c g v))
    (ready : Ev ((render r c g v).Ready 2))
    (good : Good g) (im : Image r.resp c g) (sol : Solution g v) :
    ∃ (A : Hy AddSlot) (ρ : Hy ℝ),
      SlotGood 0 A ∧ Ev ((render r c g v).Linked g v A ρ) := by
  obtain ⟨A, ρ, ha, pos, hρ, h⟩ := im
  refine ⟨A, ρ, ha, ?_⟩
  have l := slot_value (X := Low) sol good.L (by norm_num)
  have u := slot_value (X := In₀) sol good.U₀ le_rfl
  filter_upwards [ready, h, l, u, con.small pos hρ.2, sol.real, sol.deriv]
    with _ rd im l u sm real deriv
  refine ⟨rd, fun ht => im _ ht, fun ht => ?_, fun ht => ?_, fun _ => sm _,
    fun ht => real _ ht, deriv⟩
  · rw [cut_l]; exact l _ ht
  · rw [cut_h]
    exact true_ap (u _ ht) (plin% (fun p : In₀ => p.2.h))

variable [Wave.FeedbackAPI] [PDE.FinitePropagation] [DivAPI] [EvolutionAPI]

theorem recover (law : r.Law) (cv : Canvas.Valid r.resp c)
    {f : Hy Slab} {δ : Hy ℝ} (std : Std 2 δ) (hf : Ev (f.Good 1 δ))
    {l : Hy Long} (fit : Ev (c.Fits f δ l))
    (good : Good g) (im : Image r.resp c g) (sol : Solution g v)
    {b : Hy Slab.Bottom} (hi : Ev (f.Initial b 1)) (hv : Ev (v 0 = shot f b))
    (res : Resolution (render r c g v)) :
    Recovered (render r c g v) f δ b := by
  let s : Hy Scene := render r c g v
  have con := render_controlled cv res
  have rd := render_ready law cv con
  obtain ⟨A, ρ, ha, linked⟩ := render_linked con (rd 2) good im sol
  have al : Ev (s.Aligned f δ b) := by
    filter_upwards [hf, fit, hi, linked, hv, con.close fit std (hf.mono (·.pos))]
      with _ f₁ fit i k v close
    have fit' : s.c.Fits f δ s.c.long := by
      change c.Fits f δ c.long; rw [fit.long]; exact fit
    exact ⟨f₁, fit', i, k.starts fit i v, close.dist, close.omega⟩
  have ev := linked.mono (·.evolved)
  have charges := Scene.charges (rd 1) ev (linked.mono (·.damping)) ha
    (fun t _ => con.slow (rd 1) t)
  refine ⟨con, rd, al, ?_, ?_⟩
  · filter_upwards [al, rd 1, ev, charges] with _ h hs e est
    exact fun _ => h.exact_guard hs (e.lives hs) est
  · filter_upwards [al, rd 1, ev, charges] with _ h hs e est
    exact fun _ => h.norm_guard hs (e.lives hs) est

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Post
