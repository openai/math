module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Mellin
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# Epstein zeta on conjugation-invariant lattices

Continuation via `Mellin`. Its derivative `green` at zero has Wirtinger derivative
`force`. Laplace identity (`laplace`) at zero computes the antiholomorphic
derivative of `force`, constant π × density. Meanwhile `force` computes minus the
continuation of the spun Dirichlet series at 1.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Real Topology


variable [Weft]

def κ : ℂ := π * density

lemma κ_ne_zero : κ ≠ 0 := by
  simp [κ,density,Real.pi_ne_zero,Weft.up.ne']

/-- Epstein zeta. Value at `s=1` regularized by dropping the completed pole. -/
def ep (z s : ℂ) : ℂ :=
  ((π:ℂ)^s / Gamma s) * (regular (spoke s z) + density/(s-1))

/-- Its derivative at 0. -/
def green (z : ℂ) : ℂ := regular (spoke 0 z) - density

def force (z : ℂ) : ℂ := jet (spoke 0 z)

/-- Companion zeta with numerator `conj (z + pt l)`. Entire. -/
def spun (z s : ℂ) : ℂ :=
  - (((π:ℂ)^s / π) / Gamma s) * jet (spoke (s-1) z)

variable {z : ℂ}

omit [Weft] in
private lemma pn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'

omit [Weft] in
private lemma pg : Differentiable ℂ (fun s : ℂ => (π:ℂ)^s / Gamma s) :=
  (differentiable_id.const_cpow (.inl pn)).mul differentiable_one_div_Gamma

private lemma reg (h : allowed z) :
    Differentiable ℂ (fun s => regular (spoke s z)) :=
  fun s => (regular_analytic (p := spoke s z) (good_diag.mpr h)).differentiableAt.comp
    (f := fun s => spoke s z) s (by unfold spoke; fun_prop)

lemma ep_pole (h : allowed z) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 1 = κ ∧
      ∀ s ≠ 1, (s - 1) * ep z s = f s := by
  refine ⟨_, pg.mul (((differentiable_id.sub_const 1).mul (reg h)).add_const (density:ℂ)),
    by simp [κ], ?_⟩
  intro s hs
  simp only [Pi.mul_apply, id, ep]
  have := mul_inv_cancel₀ (sub_ne_zero.mpr hs)
  linear_combination ((π:ℂ)^s / Gamma s) * density * this

lemma ep_difference {w : ℂ} (h : allowed z) (k : allowed w) :
    Differentiable ℂ (fun s => ep z s - ep w s) := by
  unfold ep
  simp only [← mul_sub,add_sub_add_right_eq_sub]
  exact pg.mul ((reg h).sub (reg k))

lemma ep_zero : ep z 0 = 0 := by simp [ep,Gamma_zero]

lemma deriv_ep (h : allowed z) : HasDerivAt (ep z) (green z) 0 := by
  have a : HasDerivAt (fun s : ℂ => (Gamma s)⁻¹) 1 0 := by
    have eq : (fun s : ℂ => (Gamma s)⁻¹) = fun s => s * (Gamma (s+1))⁻¹ := by
      funext s
      rcases eq_or_ne s 0 with rfl|hs
      · simp [Gamma_zero]
      rw [Gamma_add_one _ hs,mul_inv, mul_inv_cancel_left₀ hs]
    rw [eq]
    have d : Differentiable ℂ (fun s : ℂ => (Gamma (s+1))⁻¹) :=
      differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)
    simpa using! (hasDerivAt_id' (0:ℂ)).mul (d 0).hasDerivAt
  have b := (differentiable_id.const_cpow (.inl pn) (0:ℂ)).hasDerivAt.mul a
  have k := (reg h 0).hasDerivAt.add
    ((hasDerivAt_const (0:ℂ) (density:ℂ)).div ((hasDerivAt_id' 0).sub_const 1) (by simp))
  unfold ep
  convert! b.mul k using 1
  simp [green,Gamma_zero,sub_eq_add_neg, div_neg]

lemma differentiable_spun (h : allowed z) : Differentiable ℂ (spun z) :=
  ((differentiable_id.const_cpow (.inl pn) |>.div_const _).mul
    differentiable_one_div_Gamma).neg.mul
    (fun s => (jet_analytic (p := spoke (s-1) z) (good_diag.mpr h)).differentiableAt.comp
      (f := fun s => spoke (s-1) z) s (by unfold spoke; fun_prop))

lemma spun_one (z : ℂ) : spun z 1 = -force z := by simp [spun,force]

lemma green_real (z : ℂ) : conj (green z) = green z := by simp [green,regular_real]

lemma green_jet (h : allowed z) : Jet green z (force z) (conj (force z)) := by
  have g := good_diag.mpr h
  have j := jet_spoke (regular_analytic (p := spoke 0 z) g)
  rw [(regular_dZ g).lineDeriv] at j
  have c := j.real (.of_forall regular_real)
  rw [c] at j
  obtain ⟨_,d,q⟩ := j
  exact ⟨_,d.sub_const _,q⟩

lemma force_jet (h : allowed z) : ∃ a, Jet force z a κ := by
  have g := good_diag.mpr h
  have j := jet_spoke (jet_analytic (p := spoke 0 z) g)
  have e := (laplace 0 _ g).lineDeriv
  change lineDeriv ℂ jet (spoke 0 z) vW = _ at e
  rw [e, zero_mul,add_zero] at j
  exact ⟨_,j⟩

private def latticeBasis : PeriodPair where
  ω₁ := 1
  ω₂ := Weft.period
  indep := LinearIndependent.pair_iff.mpr (by
    intro a b e
    simp [Complex.real_smul, Complex.ext_iff] at e
    simp [Weft.up.ne'] at e
    simpa [e.2] using e)

private lemma sum_base (z : ℂ) (r : ℝ) (h : r < -2) :
    Summable (fun l => ‖z + pt l‖ ^ r) := by
  let u (l : Index) : latticeBasis.lattice := ⟨pt l, PeriodPair.mem_lattice.mpr
    ⟨l.1,l.2, by simp [latticeBasis,pt]⟩⟩
  have hi : Function.Injective u := fun _ _ e => pt_injective (congrArg Subtype.val e)
  have s := ZLattice.summable_norm_sub_rpow latticeBasis.lattice r (by simpa using h) (-z)
  simpa [u,Function.comp_def,add_comm] using s.comp_injective hi

def size (z : ℂ) (l : Index) : ℝ := ‖z + pt l‖ ^ 2

lemma size_pos (h : allowed z) (l) : 0 < size z l := sq_pos_of_pos (norm_pos_iff.mpr (h l))

private lemma spark_real (z : ℂ) (t : ℝ) (l : Index) :
    (Real.exp (-π * size z l * t) : ℂ) = spark (spoke t z) l := by
  simp [size,spark,spoke,freq_diag]

lemma sum_ep (h : allowed z) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun l => 1 / (size z l : ℂ) ^ s) (ep z s) := by
  have sp : 0 < s.re := by linarith
  have summ : Summable (fun l => ‖(1:ℂ)‖ / size z l ^ s.re) := by
    refine (sum_base z (-((2:ℕ) * s.re)) (by push_cast; linarith)).congr fun l => ?_
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast_mul (norm_nonneg _)]
    simp [size]
  have k := hasSum_mellin_pi_mul (a := fun _ => 1) (fun l => Or.inr (size_pos h l)) sp
    (F := fun t => heat (spoke t z))
    (fun t ht => (heat_sum (p := spoke t z) (by simpa [spoke] using ht)).congr_fun fun l =>
      by rw [spark_real,one_mul]) summ
  unfold ep spoke
  rw [regular_mellin (good_diag.mpr h) hs]
  refine (k.mul_left _).congr_fun fun l => ?_
  have gn := Gamma_ne_zero_of_re_pos sp
  have ps : (π:ℂ)^s ≠ 0 := by simp
  rw [cpow_neg]
  field_simp

lemma sum_spun (h : allowed z) {s : ℂ} (hs : 3/2 < s.re) :
    HasSum (fun l => conj (z + pt l) / (size z l : ℂ) ^ s) (spun z s) := by
  have sp : 0 < s.re := by linarith
  let a l := -(π:ℂ) * conj (z + pt l)
  have summ : Summable (fun l => ‖a l‖ / size z l ^ s.re) := by
    refine ((sum_base z (1 - (2:ℕ) * s.re) (by push_cast; linarith)).mul_left
      ‖-(π:ℂ)‖).congr fun l => ?_
    rw [Real.rpow_sub (norm_pos_iff.mpr (h l)), Real.rpow_natCast_mul (norm_nonneg _)]
    simp [size,a,mul_div_assoc,-map_add]
  have G (t : ℝ) (ht : 0 < t) :
      HasSum (fun l => a l * (Real.exp (-π * size z l * t) : ℂ)) (heatZ (spoke t z) / t) := by
    refine ((heatZ_sum (p := spoke t z) (by simpa [spoke])).div_const _).congr_fun fun l => ?_
    rw [spark_real]
    simp only [a,spoke,sparkZ,map_add]
    have nt : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    field_simp
  have k := hasSum_mellin_pi_mul (fun l => Or.inr (size_pos h l)) sp G summ
  unfold spun spoke
  rw [jet_mellin, sub_add_cancel]
  refine (k.mul_left _).congr_fun fun l => ?_
  have gn := Gamma_ne_zero_of_re_pos sp
  have ps : (π:ℂ)^s ≠ 0 := by simp
  unfold a
  rw [cpow_neg]
  field_simp [pn]

private lemma transport (h : allowed z) (w c : ℂ) (hc : ‖c‖ = 1)
    (e : Index ≃ Index) (he : ∀ l, w + pt l = c * (z + pt (e l))) :
    allowed w ∧ ep w = ep z ∧ ∀ s, spun w s = conj c * spun z s := by
  have nc : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hw : allowed w := fun l => by rw [he]; exact mul_ne_zero nc (h _)
  have hz l : size w l = size z (e l) := by simp [size,he,hc]
  refine ⟨hw, ?_, ?_⟩
  · have D := (ep_difference hw h).differentiableOn.analyticOnNhd isOpen_univ
    have H := D.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      (fun _ _ => analyticAt_const) isPreconnected_univ (z₀ := 2) trivial (by
        filter_upwards [continuous_re.continuousAt.eventually
          (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with s hs
        exact sub_eq_zero.mpr ((sum_ep hw hs).unique
          ((e.hasSum_iff.mpr (sum_ep h hs)).congr_fun (fun l => by simp [hz]))))
    exact funext fun s => sub_eq_zero.mp (H (x := s) trivial)
  · have D := (differentiable_spun hw).differentiableOn.analyticOnNhd isOpen_univ
    exact fun s => D.eqOn_of_preconnected_of_eventuallyEq
      (((differentiable_spun h).const_mul (conj c)).differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (z₀ := 2) trivial (by
        filter_upwards [continuous_re.continuousAt.eventually
          (lt_mem_nhds (show 3/2 < (2:ℂ).re by norm_num))] with s hs
        refine (sum_spun hw hs).unique (((e.hasSum_iff.mpr (sum_spun h hs)).mul_left
          _).congr_fun fun l => ?_)
        simp [he,hz,mul_div_assoc]) (x := s) trivial

lemma period (h : allowed z) (l : Index) :
    allowed (z + pt l) ∧ ep (z + pt l) = ep z ∧ spun (z + pt l) = spun z := by
  obtain ⟨a,b,c⟩ := transport h (z+pt l) 1 (by simp) (Equiv.addLeft l) (by
    intro i; simp [pt]; ring)
  exact ⟨a,b,funext fun s => by simp [c]⟩

lemma parity (h : allowed z) :
    allowed (-z) ∧ ep (-z) = ep z ∧ ∀ s, spun (-z) s = -spun z s := by
  simpa using transport h (-z) (-1) (by simp) (Equiv.neg _) (by
    intro i; simp [pt]; ring)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
