module
import Mathlib.MeasureTheory.Function.Jacobian
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Adm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root.HalfRootDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Hard waves on the broken cone: geometry for D6

We need smooth estimates at the wavelength, although in the loop
integral the off-shell response can get large as any two waves
approach collinearity. There is only logarithmic loss after integration,
as long as we change angular variables first to track this singularity.
Here we supply:
* the linear change of variables,
* the log-loss majorant,
* the angular gap estimate,
* relative symbol estimates on output frequency and q (dispersion
  polynomial), even through cancellation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped Accelerate FastAdditive

namespace Coh.Freeze.Angle
open scoped Dominance StableAttractors.Price

open Stat
attribute [local instance] Run.curr

open Filter Topology MeasureTheory Set
open Torus (br)

/-! ## Polarized dilations, change of variables -/

section

@[expose] public def stretch (s : ℝ) (a b : X 3) : X 3 →L[ℝ] X 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => s • y + (a ⬝ᵥ y) • b
      map_add' := by intros; rw [smul_add, dotProduct_add, add_smul]; abel
      map_smul' := by intros; simp [dotProduct_smul, smul_add, mul_smul, smul_comm s] }

lemma stretch_apply (s : ℝ) (a b y : X 3) :
    stretch s a b y = s • y + (a ⬝ᵥ y) • b := rfl

lemma stretch_det (s : ℝ) (a b : X 3) :
    (stretch s a b).det = s^2 * (s + a ⬝ᵥ b) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  have e : a ⬝ᵥ b = a 0*b 0 + a 1*b 1 + a 2*b 2 := Fin.sum_univ_three _
  simp [LinearMap.toMatrix'_apply, stretch_apply, e]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma change_variable (f : X 3 →L[ℝ] X 3) (hf : 0 < f.det) (g : X 3 → E) :
    (∫ y, g y) = (∫ y, f.det • g (f y)) ∧
      (Integrable g → Integrable (fun y => f.det • g (f y))) := by
  have u : IsUnit f.toLinearMap :=
    f.toLinearMap.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hf.ne')
  have b : Function.Bijective f := (Module.End.isUnit_iff _).mp u
  have h : ∀ x ∈ univ, HasFDerivWithinAt f f univ x :=
    fun _ _ => f.hasFDerivAt.hasFDerivWithinAt
  constructor
  · simpa [b.2.range_eq, abs_of_pos hf] using!
      integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ h b.1.injOn g
  · have l := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume MeasurableSet.univ h b.1.injOn g
    simp only [image_univ, b.2.range_eq, integrableOn_univ, abs_of_pos hf] at l
    exact l.mp

lemma dot_ang {ξ : X 3} (hne : ξ ≠ 0) : ang ξ ⬝ᵥ ang ξ = 1 := by
  rw [← len_sq_dot, len_ang hne, one_pow]

@[expose] public def align (ξ ζ : X 3) : X 3 →L[ℝ] X 3 :=
  stretch 1 (ang ξ) ((len ξ)⁻¹ • (ζ - ξ))

public lemma align_self (ξ η : X 3) : align ξ ξ η = η := by simp [align, stretch_apply]

lemma align_ang {ξ : X 3} (hne : ξ ≠ 0) (ζ : X 3) :
    align ξ ζ (ang ξ) = (len ξ)⁻¹ • ζ := by
  rw [align, stretch_apply, dot_ang hne]
  simp [ang, smul_sub]

lemma align_map {ξ : X 3} (hne : ξ ≠ 0) (ζ : X 3) :
    align ξ ζ ξ = ζ := by
  calc
    _ = align ξ ζ (len ξ • ang ξ) := by rw [len_smul_ang]
    _ = _ := by
      rw [map_smul, align_ang hne, smul_smul, mul_inv_cancel₀ (len_ne_zero.mpr hne), one_smul]

@[expose] public def jac (ξ ζ : X 3) : ℝ := 1 + ang ξ ⬝ᵥ ((len ξ)⁻¹ • (ζ - ξ))

public lemma aligned (ξ : X 3) :
    ∀ᶠ ζ in 𝓝 ξ,
      (∀ g : X 3 → E, (∫ y, g y) = ∫ y, jac ξ ζ • g (align ξ ζ y)) ∧
      ∀ y, len y ≤ 2 * len (align ξ ζ y) := by
  have hs : Continuous (fun ζ => len (ang ξ) * len ((len ξ)⁻¹ • (ζ - ξ))) :=
    continuous_const.mul (continuous_len.comp (by fun_prop))
  filter_upwards [hs.continuousAt.eventually
    (gt_mem_nhds (show len (ang ξ) * len ((len ξ)⁻¹ • (ξ - ξ)) < 1/2 by simp))]
    with ζ h
  let v := (len ξ)⁻¹ • (ζ - ξ)
  change len (ang ξ) * len v < 1/2 at h
  constructor
  · have e : (align ξ ζ).det = jac ξ ζ := by simp [align, stretch_det, jac]
    have hp : 0 < (align ξ ζ).det := by
      rw [e]
      change 0 < 1 + ang ξ ⬝ᵥ v
      price [abs_dot_le (ang ξ) v]
    intro g
    rw [← e]
    exact (change_variable _ hp g).1
  · intro y
    rw [align, stretch_apply, one_smul]
    let r := (ang ξ ⬝ᵥ y) • v
    change _ ≤ 2 * len (y+r)
    have hh := len_sub_le (y+r) r
    rw [add_sub_cancel_right] at hh
    have hr : len r = |ang ξ ⬝ᵥ y| * len v := len_smul ..
    price [len_nonneg v, len_nonneg y, abs_dot_le (ang ξ) y]

end

/-! ## Logarithmic angular weight

A sum of L¹-preserving dilations in the two transverse dimensions.
Conveniently sum dyadic levels < per (still polylog; final scale
more than enough).
-/

section
open DSS (level index)

def tube (ξ : X 3) (s : ℝ) : X 3 →L[ℝ] X 3 :=
  stretch s (ang ξ) ((1-s) • ang ξ)

lemma tube_det {ξ : X 3} (hne : ξ ≠ 0) (s : ℝ) : (tube ξ s).det = s^2 := by
  rw [tube, stretch_det, dotProduct_smul, dot_ang hne]
  simp

lemma tube_ang {ξ : X 3} (hne : ξ ≠ 0) (s : ℝ) :
    tube ξ s (ang ξ) = ang ξ := by
  rw [tube, stretch_apply, dot_ang hne, one_smul, sub_smul]
  simp

def chunk (ξ : X 3) (s : ℝ) (η : X 3) :=
  s^2 * br (tube ξ s η) ^ (-4 : ℝ)

lemma chunk_nn (ξ : X 3) (s : ℝ) (η : X 3) : 0 ≤ chunk ξ s η :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Torus.br_pos _).le _)

public def weight [Trial] (ξ η : X 3) : ℝ :=
  ∑ j ∈ Finset.range per, chunk ξ (level j) η

lemma chunk_le [Trial] (ξ η : X 3) {j : ℕ} (hj : j < per) :
    chunk ξ (level j) η ≤ weight ξ η :=
  Finset.single_le_sum (fun i _ => chunk_nn ξ (level i) η) (Finset.mem_range.mpr hj)

def vol := ∫ y : X 3, br y ^ (-4 : ℝ)

lemma chunk_mass {ξ : X 3} (hne : ξ ≠ 0) {s : ℝ} (hs : 0 < s) :
    StableAttractors.Mass volume (chunk ξ s) vol := by
  obtain ⟨e, h⟩ := change_variable (tube ξ s)
    (by rw [tube_det hne]; positivity) (fun y => br y ^ (-4 : ℝ))
  rw [tube_det hne] at e h
  exact .of_nonneg (chunk_nn _ _) (h (Torus.integrable_br (by norm_num))) e.ge

variable [Run]

public lemma weight_mass {ξ : ℋ (X 3)} (hne : Ev (ξ ≠ 0)) :
    N.g.MassDom volume (weight ξ) 1 := by
  have h : Ev (StableAttractors.Mass volume (weight ξ) ((per : ℝ)*vol)) := by
    evt [hne] with hne
    unfold weight
    generalize per = n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
      exact ⟨integrable_zero _ _ _, by simp⟩
    | succ n ih =>
      simp only [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      exact ih.add (chunk_mass hne (lt_of_lt_of_le zero_lt_one (DSS.level_one _)))
  refine (Gauge.MassDom.of_mass h).trans ?_
  dominance only [N_per, N.const_bd vol]

@[expose] public def gap (ξ η : X 3) : ℝ := len (ang ξ - ang η)

public abbrev θ : ℝ := 1e-8

@[expose] public def tariff [Trial] (ξ η : X 3) : ℝ :=
  (gap ξ η + freq^(-θ/2))⁻¹ ^ 2

variable {ξ η : ℋ (X 3)}

lemma ang_mag (hne : Ev (ξ ≠ 0)) : N.Mag 0 (ang ξ) := by
  have e : Ev (len (ang ξ) = 1) := hne.mono len_ang
  dominance only [sizes (ang ξ), e]

public lemma gap_info (hx : Ev (ξ ≠ 0)) (hy : Ev (η ≠ 0)) :
    N.Bd 0 (gap ξ η) ∧ Ev (0 ≤ gap ξ η) :=
  ⟨by unfold gap; dominance [ang_mag hx, ang_mag hy, sizes (ang ξ-ang η)], Ev.all (len_nonneg _)⟩

lemma tube_soft (hx : Ev (ξ ≠ 0)) (hy : N.Mag 0 η) (s : ℋ ℝ)
    (h : N.Bd 0 (s*gap ξ η)) : N.Bd 0 (tube ξ s η) := by
  have ne : Ev (η ≠ 0) := by dominance
  let D : ℋ _ := ang ξ - ang η
  have hd : N.Bd 0 (tube ξ s D) := by
    simp only [tube, stretch_apply]
    change N.Bd 0 (s*len D) at h
    dominance! [ang_mag hx, ang_mag ne, sizes D, sizes (ang ξ),
      Ev.all (abs_dot_le (ang ξ) D), Ev.all (abs_nonneg (ang ξ ⬝ᵥ D))]
  have h' : N.Bd 0 (len η • (ang ξ - tube ξ s D)) := by
    dominance [ang_mag hx, sizes η]
  refine h'.congr ?_
  evt [hx] with hx
  rw [show D = ang ξ - ang η by rfl, map_sub, tube_ang hx, sub_sub_cancel,
    ← map_smul, len_smul_ang]

public lemma tariff_dom (hx : N.Mag 0 ξ) (hy : N.Mag 0 η) :
    N.g.Dom (tariff ξ η) (weight ξ η) := by
  have ne : Ev (ξ ≠ 0) := by dominance
  obtain ⟨gb, gp⟩ := gap_info ne (show Ev (η ≠ 0) by dominance)
  let L : ℋ ℝ := (gap ξ η + freq^(-θ/2))⁻¹
  let j : ℋ ℕ := index (max 1 L)
  let s : ℋ ℝ := level j
  have th : θ = 1e-8 := rfl
  obtain ⟨fm, fp, f1⟩ := power_info
  have su : Ev (s ≤ max 1 L) := Ev.all (DSS.index_le (le_max_left ..))
  have sl : Ev (L < s * 2) := Ev.all ((le_max_right _ _).trans_lt (DSS.index_large _))
  have spos : Ev (1 ≤ s) := Ev.all (DSS.level_one _)
  have le : Ev (j < per) := by
    have u : Ev (s < freq) := by dominance!
    evt [u, log_freq_big (fun _ => 1)] with u h
    apply DSS.level_mono.lt_iff_lt.mp
    refine u.trans_le ?_
    rw [DSS.level, ← exp_period, period_eq, ← Real.log_le_iff_le_exp freq_pos]
    exact le_self_pow₀ h (by decide)
  have hs : N.Bd 0 (s * gap ξ η) := by dominance!
  have lb : Ev (chunk ξ s η ≤ weight ξ η) := by evt [le] with h; exact chunk_le _ _ h
  unfold chunk at lb
  change N.g.Dom (L^2) _
  have lp : Ev (0 < L) := by dominance!
  have hb : N.Bd 0 (br (tube ξ s η)) := by
    dominance only [tube_soft ne hy s hs, Ev.all (Torus.br_le_norm (tube ξ s η)),
      Ev.all (Torus.br_pos (tube ξ s η))]
  dominance only [lb, sl, lp, hb, Ev.all (Torus.br_pos (tube ξ s η))]

end

/-! ## Ray geometry -/

@[expose] public def cone (g : Mat 4) (ξ : X 3) : X 4 := Ray.cov g 0 ξ

section
variable {g : Mat 4}

lemma cone_hom (g : Mat 4) {r : ℝ} (hr : 0 ≤ r) (ξ : X 3) :
    cone g (r • ξ) = r • cone g ξ := by simpa using! Ray.cov_dil g 0 hr ξ

public lemma null (hg : Temporal g) (ξ : X 3) : g.inv.bil (cone g ξ) (cone g ξ) = 0 := by
  simpa using! Ray.inv_bil_cov hg (Ray.radicand_nonneg hg le_rfl ξ)

public lemma vel_pos (hg : Temporal g) {η : X 3} (hne : η ≠ 0) :
    0 < Ray.vel g 0 η 0 := Ray.vel_pos hg ((Ray.radicand_zero_pos hg).mpr hne)

lemma q_mix (hg : Temporal g) (ξ η : X 3) (s t : ℝ) :
    Root.q g (s • cone g ξ + t • cone g η) =
      2*s*t*g.inv.bil (cone g ξ) (cone g η) := by
  rw [Root.q, Mat.bil_add_left, Mat.bil_add_right, Mat.bil_add_right]
  simp only [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, null hg]
  rw [hg.lorentz.symm.inv.bil (cone g η)]
  ring

lemma q_diff (hg : Temporal g) (ξ η : X 3) :
    Root.q g (cone g ξ - cone g η) = -2*g.inv.bil (cone g ξ) (cone g η) := by
  simpa [sub_eq_add_neg] using q_mix hg ξ η 1 (-1)

def sgn (a : Bool) : ℝ := sign a 1

lemma as_smul (a : Bool) (k : X 4) : sign a k = sgn a • k := by
  cases a <;> simp [sgn, sign]

@[expose] public def broken (g : Mat 4) (ξ η : X 3) (a b : Bool) : X 4 :=
  sign a (cone g η) + sign b (cone g ξ)

lemma q_broken (hg : Temporal g) (R : X 3 →L[ℝ] X 3) (ξ η : X 3) (a b : Bool) :
    Root.q g (broken g (R ξ) (R η) a b) =
      (-sgn a * sgn b * len ξ * len η) *
      Root.q g (cone g (R (ang ξ)) - cone g (R (ang η))) := by
  have e (ξ : X 3) : cone g (R ξ) = len ξ • cone g (R (ang ξ)) := by
    rw [← cone_hom g (len_nonneg ξ), ← map_smul, len_smul_ang]
  rw [broken, add_comm, as_smul, as_smul, e ξ, e η, smul_smul, smul_smul, q_mix hg, q_diff hg]
  ring

end

section
variable [Run] {ξ η : ℋ (X 3)} {g : ℋ (Mat 4)}

public lemma nz {d : ℕ} {ξ : ℋ (X d)} (hx : N.Mag 0 ξ) : Ev (ξ ≠ 0) := by dominance

public lemma q_lower (hg : N.g.Adm g) (hx : N.Mag 0 ξ) (hy : N.Mag 0 η)
    (a b : Bool) :
    N.g.Dom (gap ξ η ^ 2) (Root.q g (broken g ξ η a b)) := by
  let p : ℋ _ := ang ξ
  let r : ℋ _ := ang η
  have h1 : Ev (len p = 1 ∧ len r = 1) := by
    evt [nz hx, nz hy] with h k; exact ⟨len_ang h, len_ang k⟩
  have h2 : N.g.Dom (‖p-r‖^2) (g.inv.bil (cone g p) (cone g r)) := by
    simpa only [cone, dist_eq_norm] using hg.bil_gap h1
  have s (i : Bool) : N.Lo 0 (fun [Cur] => sgn i) := by
    cases i <;> simp only [sgn, sign, Bool.false_eq_true, ↓reduceIte] <;> dominance
  have e : Ev (Root.q g (broken g ξ η a b) =
      (-sgn a * sgn b * len ξ * len η) * (-2 * g.inv.bil (cone g p) (cone g r))) := by
    evt [hg.temporal] with h
    simpa only [ContinuousLinearMap.id_apply, q_diff h] using q_broken h (.id ℝ _) ξ η a b
  unfold gap
  dominance! only [h2, e, hx, hy, sizes (p-r), s a, s b, sizes ξ, sizes η]

lemma sum_lo (hg : N.g.Adm g) (hx : N.Mag 0 ξ) (hy : N.Mag 0 η) :
    N.Lo 0 (cone g η + cone g ξ) := by
  let k : ℋ _ := cone g η + cone g ξ
  have hi : N.Bd 0 g.inv := Scale.Bd.zero_iff.mpr hg.inv
  have h₁ : N.g.Dom (g.inv.mv k 0) ‖k‖ := by
    dominance [hi.dom_mv k, Ev.all (norm_le_pi_norm (g.inv.mv k) 0)]
  have h₂ : Ev (0 < Ray.vel g 0 ξ 0 ∧ Ray.vel g 0 ξ 0 ≤ g.inv.mv k 0) := by
    evt [hg.temporal, nz hx, nz hy] with h x y
    refine ⟨vel_pos h x, ?_⟩
    rw [show k = cone g η + cone g ξ by rfl, Mat.mv_add, Pi.add_apply]
    change _ ≤ Ray.vel g 0 η 0 + Ray.vel g 0 ξ 0
    price [vel_pos h y]
  change N.Lo 0 k
  rw [Ev.and_iff] at h₂
  dominance [hg.lo_vel ξ]

lemma diff_dom : N.g.Dom (η-ξ) ‖cone g η - cone g ξ‖ := by
  refine Gauge.Dom.of_le (Ev.all ?_)
  intro
  have h := X.norm_tail_le (cone g η - cone g ξ)
  simpa [cone, Ray.cov] using h

end

/-! ## Relative angular estimates -/

variable [Run]
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

/-- Abbreviation for symbol estimates at a point, along arbitrary
parameter families, at fixed derivative costs. -/
public abbrev S (z : ℋ E) (w : ℋ (ι → ℝ)) (s : ℋ ℝ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℋ (E → F)) :=
  N.g.Sym ⊤ f z w s

/-- Background field during a path estimate: banked center, controlled through all orders. -/
public structure Stage (z : ℋ E) (w : ℋ (ι → ℝ)) (g : ℋ (E → Mat 4)) : Prop where
  banked : InBank (g z)
  metric : S z w 1 g

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.InBank.adm {m : ℋ (Mat 4)} (h : InBank m) : N.g.Adm m :=
  ⟨h.temporal, h.cost⟩

variable {z : ℋ E} {w : ℋ (ι → ℝ)} {g : ℋ (E → Mat 4)}
  {ξ η : ℋ (X 3)} {ζ : ℋ (E → X 3)}

public lemma Stage.inv (h : Stage z w g) : S z w 1 (fun v => (g v).inv) :=
  h.metric.mat_inv (h.banked.temporal.mono fun t => t.lorentz.det) h.banked.adm.inv

public lemma S.dot {d : ℕ} {s t : ℋ ℝ} {k l : ℋ (E → X d)} (hk : S z w s k) (hl : S z w t l) :
    S z w (s*t) (fun v => k v ⬝ᵥ l v) :=
  Gauge.Sym.sum _ fun i _ => (hk.apply i).mul (hl.apply i)

public lemma S.sign {s : ℋ ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℋ (E → F)} (hk : S z w s k) (a : Bool) :
    S z w s (fun v => sign a (k v)) := by cases a; exact hk; exact hk.neg

public lemma S.q {s : ℋ ℝ} {k : ℋ (E → X 4)}
    (hk : S z w s k) (hg : Stage z w g) :
    S z w (s^2) (fun v => Root.q (g v) (k v)) :=
  (hg.inv.bil hk hk).mono (by dominance)

public lemma Stage.cone_sym {k : ℋ (E → X 3)} (hg : Stage z w g)
    (hk : S z w 1 k) (hl : N.Lo 0 (k z)) :
    S z w 1 (fun v => cone (g v) (k v)) :=
  (hg.metric.twin.cov hg.banked.adm hg.banked.adm hk.twin (by dominance) (by dominance)).left

namespace Align

variable (hx : N.Mag 0 ξ) (hz : S z w 1 ζ)
include hx hz

lemma vel : S z w 1 (fun v => (len ξ)⁻¹ • (ζ v - ξ)) := by
  have c : S z w 1 (fun _ => (len ξ)⁻¹) := Gauge.Sym.const (by dominance [sizes ξ])
  exact (c.smul (hz.sub (.const (by dominance)))).mono (by dominance)

public lemma jac_bounded : S z w 1 (fun v => jac ξ (ζ v)) := by
  have d : S z w 1 (fun _ => ang ξ) := Gauge.Sym.const (by dominance [ang_mag (nz hx)])
  exact (Gauge.Sym.const (by dominance)).add ((d.dot (vel hx hz)).mono (by dominance))

public lemma map_sym {s : ℋ ℝ} {h : ℋ (E → X 3)} (hh : S z w s h) :
    S z w s (fun v => align ξ (ζ v) (h v)) := by
  have d : S z w 1 (fun _ => ang ξ) := Gauge.Sym.const (by dominance [ang_mag (nz hx)])
  simp only [align, stretch_apply, one_smul]
  exact hh.add (((d.dot hh).smul (vel hx hz)).mono (by dominance))

variable (he : Ev (ζ z = ξ)) (hg : Stage z w g)
include he hg

lemma twin {l r : ℋ (X 3)} (hl : N.Mag 0 l) (hr : N.Mag 0 r) :
    N.g.Twin ⊤ (fun v => cone (g v) (align ξ (ζ v) l))
      (fun v => cone (g v) (align ξ (ζ v) r)) z w ‖l-r‖ := by
  have twinG : N.g.Twin ⊤ g g z w ‖l-r‖ :=
    ⟨hg.metric, hg.metric, by simp only [sub_self]; exact .zero⟩
  have go (p : ℋ (X 3)) (hp : N.Mag 0 p) :
      (S z w 1 (fun v => align ξ (ζ v) p)) ∧
      N.g.Dom (1 : ℋ ℝ) ‖align ξ (ζ z) p‖ := by
    have e : Ev (align ξ (ζ z) p = p) := by evt [he]; rw [he, align_self]
    exact ⟨map_sym hx hz (.const (by dominance)), by dominance⟩
  refine twinG.cov hg.banked.adm hg.banked.adm
    ⟨(go _ hl).1, (go _ hr).1, ?_⟩ (go _ hl).2 (go _ hr).2
  simp only [← map_sub]
  exact map_sym hx hz (.const (by dominance))

variable (hy : N.Mag 0 η)
include hy

public lemma broken_rel (a b : Bool) :
    S z w ‖broken (g z) ξ η a b‖
      (fun v => broken (g v) (ζ v) (align ξ (ζ v) η) a b) := by
  have h := twin hx hz he hg hy hx
  have sum := (h.left.add h.right).mono
    (show N.g.Dom (1 : ℋ ℝ) ‖cone (g z) η + cone (g z) ξ‖ from by
      dominance [sum_lo hg.banked.adm hx hy])
  have diff := h.sub_sym.mono (diff_dom (g := g z)).norm
  suffices S z w ‖broken (g z) ξ η a b‖
      (fun v => broken (g v) (align ξ (ζ v) ξ) (align ξ (ζ v) η) a b) by
    refine this.congr ?_
    evt [nz hx] with hn
    exact Eventually.of_forall fun v => by simp only [align_map hn]
  cases a <;> cases b
  · exact sum
  · exact diff
  · simp only [broken, sign, Bool.false_eq_true, ↓reduceIte,
      show ∀ u v : X 4, -u+v = -(u-v) by intros; abel, norm_neg]
    exact diff.neg
  · simp only [broken, sign, ↓reduceIte, ← neg_add, norm_neg]
    exact sum.neg

public lemma q_rel (near : Ev (∀ᶠ v in 𝓝 z, Temporal (g v))) (a b : Bool) :
    S z w (gap ξ η ^ 2)
      (fun v => Root.q (g v) (broken (g v) (ζ v) (align ξ (ζ v) η) a b)) := by
  have twin' := twin hx hz he hg (ang_mag (nz hx)) (ang_mag (nz hy))
  have d := S.q twin'.sub_sym hg
  have s : S z w 1 (fun _ => -sgn a * sgn b * len ξ * len η) :=
    Gauge.Sym.const (by dominance [sizes ξ, sizes η, N.const_bd (sgn a), N.const_bd (sgn b)])
  refine ((s.mul d).mono (by unfold gap; dominance [sizes (ang ξ-ang η)])).congr ?_
  evt [near, nz hx] with h hn
  filter_upwards [h] with v hv
  simpa only [align_map hn] using q_broken hv (align ξ (ζ v)) ξ η a b

end Align

end Coh.Freeze.Angle

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
