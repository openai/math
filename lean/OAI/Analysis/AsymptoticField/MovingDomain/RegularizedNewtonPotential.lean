module

public import OAI.Analysis.AsymptoticField.MovingDomain.KernelSeparationPaths
public import OAI.Analysis.AsymptoticField.CompactKernelFamilies
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.ElemBasic


open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol Matrix

variable [Scale]

@[expose] public section
namespace Plummer

def coeff : 𝓡 := (4 * cpi)⁻¹

/-- Smoothed Newton kernel `1 / (4π √(x ⋅ x + d²))`. -/
def fund (d : 𝓡) (x : AsymptoticVector3) : 𝓡 :=
  coeff * rad d x

/-- `i`-derivative of `fund`. -/
def first (i : Fin 3) (d : 𝓡) (x : AsymptoticVector3) : 𝓡 :=
  -coeff * x i * rad d x ^ 3

/-- `i, j`-derivative of `fund`. -/
def second (i j : Fin 3) (d : 𝓡) (x : AsymptoticVector3) : 𝓡 :=
  coeff * (3 * x i * x j * rad d x ^ 5 - (if i = j then 1 else 0) * rad d x ^ 3)

/-- Smoothed kernel times the local vector, for Newton-divergence. -/
def div (d : 𝓡) (x a : AsymptoticVector3) : 𝓡 :=
  ∑ i, first i d x * a i

/-- Gradient of `div`. -/
def gradDiv (d : 𝓡) (x a : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => ∑ j, second i j d x * a j

/-- Smoothed kernel times the local vector, for Biot–Savart. -/
def biotSavart (d : 𝓡) (x a : AsymptoticVector3) : AsymptoticVector3 :=
  (fun i => first i d x) ⨯₃ a

/-- `i`-derivative of `biotSavart`. -/
def dBs (i : Fin 3) (d : 𝓡) (x a : AsymptoticVector3) : AsymptoticVector3 :=
  (fun j => second i j d x) ⨯₃ a

/-- Smoothed Leray kernel times the local vector.
To catch the identity term, subtract the trace. -/
def leray (d : 𝓡) (x a : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => gradDiv d x a i - ∑ j, second j j d x * a i

theorem norm_coeff : ‖(coeff : 𝓡)‖ = 1 := by
  rw [coeff, cpi, norm_inv, norm_mul, norm_fixed Real.pi_pos.ne']
  simp

variable {d : 𝓡} {x : AsymptoticVector3}

theorem cdAt_rad (h : x ≠ 0 ∨ d ≠ 0) (v) :
    HasRegularDerivAlongAt x v (rad d) (-(x ⬝ᵥ v) * rad d x ^ 3) := by
  have n := (csqrt_pos.mpr (quad_pos h)).ne'
  refine ((((HasRegularDerivAlongAt.id.dot .id).add (.const (d ^ 2))).csqrt
    (quad_pos h)).inv n).of_eq ?_
  rw [dotProduct_comm v x, rad]
  ring

theorem dirDerivWithin_fund (h : x ≠ 0 ∨ d ≠ 0) (i) :
    dirDerivWithin univ (asymptoticUnitVec i) (fund d) x = first i d x := by
  refine ((cdAt_rad h (asymptoticUnitVec i)).const_mul coeff).eqn.trans ?_
  simp [asymptoticUnitVec, first]
  ring

theorem dirDerivWithin_first (h : x ≠ 0 ∨ d ≠ 0) (i j) :
    dirDerivWithin univ (asymptoticUnitVec i) (first j d) x = second i j d x := by
  refine (((HasRegularDerivAlongAt.id.apply j).const_mul (-coeff)).mul
    ((cdAt_rad h (asymptoticUnitVec i)).pow 3)).eqn.trans ?_
  unfold second
  rw [show asymptoticUnitVec i j = (if i = j then (1 : 𝓡) else 0) by
        simp [asymptoticUnitVec, Pi.single_apply, eq_comm (a := j)],
    show x ⬝ᵥ asymptoticUnitVec i = x i by simp [asymptoticUnitVec]]
  ring

theorem regular_fund (hd : 0 < d) : Regular (fund d) :=
  RegularOn.mul (.const _) (regular_rad hd)

theorem regular_first (hd : 0 < d) (i) : Regular (first i d) :=
  ((regular_fund hd).cd uniqueDiffOn_univ _).congr fun
    _ _ => (dirDerivWithin_fund (Or.inr hd.ne') i).symm

theorem regular_second (hd : 0 < d) (i j) : Regular (second i j d) :=
  ((regular_first hd j).cd uniqueDiffOn_univ _).congr fun
    _ _ => (dirDerivWithin_first (Or.inr hd.ne') i j).symm

lemma cKernel_value [NearlyInternal.ColKernelTheory] {x : AsymptoticVector3} (hx : x ≠ 0) :
    NearlyInternal.cKernel (newtonKernel 0) x = coeff * (clen x)⁻¹ := by
  obtain ⟨g, hg⟩ := VRep.exists_rep x
  refine (NearlyInternal.newtonianPotential_isCKernel.rep hx (g := g) hg).eq ?_
  have h : Represents (fun _ => (4 * Real.pi)⁻¹) coeff := by
    simpa only [coeff, cpi, fixed_inv, fixed_mul, fixed_ofNat] using represents_fixed (4 * Real.pi)⁻¹
  simp only [newtonKernel, lt_self_iff_false, ↓reduceIte, mul_one, mul_inv (4 * Real.pi)]
  exact h.mul (hg.clen.inv (clen_pos.mpr hx).ne')

end Plummer
end

open DoorProof Plummer

/-! ## Newton kernel error -/

section
variable {d : 𝓡} {x : AsymptoticVector3}

lemma discrepancy [NearlyInternal.ColKernelTheory] (d : 𝓡) (x : AsymptoticVector3) :
    ‖x‖ ^ 3 * ‖fund d x - NearlyInternal.cKernel (newtonKernel 0) x‖ ≤ ‖d‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [cKernel_value hx, fund, rad, ← mul_sub, norm_mul, norm_coeff, one_mul]
  let a := clen x
  let b := csqrt (x ⬝ᵥ x + d ^ 2)
  have ha : 0 < a := clen_pos.mpr hx
  have h := quad_pos (Or.inl hx) (d := d)
  have hb : 0 < b := csqrt_pos.mpr h
  have na : ‖a‖ = ‖x‖ := norm_clen x
  have nb : ‖x‖ ≤ ‖b‖ := by
    rw [norm_csqrt h.le, quad_norm, Real.sqrt_sq (by positivity)]
    exact le_max_left ..
  have g : ‖x‖ ^ 3 ≤ ‖(a + b) * (b * a)‖ := by
    rw [pow_succ', sq, norm_mul, norm_mul, norm_add_of_nonneg ha.le hb.le, na]
    gcongr
    exact le_max_left ..
  refine (mul_le_mul_of_nonneg_right g (norm_nonneg (b⁻¹ - a⁻¹))).trans ?_
  rw [inv_sub_inv hb.ne' ha.ne', ← norm_mul, mul_assoc,
    mul_div_cancel₀ _ (mul_ne_zero hb.ne' ha.ne'), ← sq_sub_sq]
  have e : a ^ 2 - b ^ 2 = -(d ^ 2) := by rw [sq_clen, sq_csqrt h.le]; ring
  rw [e, norm_neg, norm_pow]

open Metric

variable {f : AsymptoticVector3 → 𝓡} {A : ℝ}

noncomputable abbrev convolve (g f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) :=
  spaceIntegral fun y => g (x - y) * f y

lemma spaceable {g : AsymptoticVector3 → 𝓡} (hg : Regular g)
    (hr : Regular f) (hc : BoundedSupport f) (x : AsymptoticVector3) :
    Spaceable (fun y => g (x - y) * f y) :=
  Spaceable.smul_left ⟨hr.ni, hc⟩ (hg.ni.after ((NearlyInternalOn.const x).sub .id))

section
variable [NearlyInternal.ColKernelTheory]

-- If localized to a core-size ball, bound both terms.
lemma error_near (hd : 0 < d) (hr : Regular f) (hc : BoundedSupport f)
    (hb : ∀ y, ‖f y‖ ≤ A) (hs : Function.support f ⊆ closedBall x ‖d‖) :
    ‖convolve (fund d) f x - NearlyInternal.cNewton f x‖ ≤ ‖d‖ ^ 2 * A := by
  have hp := norm_pos_iff.mpr hd.ne'
  refine um_sub ?_ (by simpa using NearlyInternal.cNewton_op.norm hr hp hs hb x (Or.inr rfl))
  rw [show ‖d‖ ^ 2 * A = (‖d‖⁻¹ * A) * ‖d‖ ^ 3 by field_simp]
  apply norm_spaceIntegral_le_ball (spaceable (regular_fund hd) hr hc x).ni x hp.le
  · intro y hy
    rw [← dist_eq_norm]
    exact hs (right_ne_zero_of_mul hy)
  · intro y
    rw [norm_mul, fund, norm_mul, norm_coeff, one_mul, norm_rad]
    exact mul_le_mul (inv_anti₀ hp (le_max_right ..)) (hb y) (norm_nonneg _) (by positivity)

-- Off the support, the integrated discrepancy controls the error.
lemma error_far (hd : 0 < d) (hr : Regular f) (hc : BoundedSupport f)
    (hb : ∀ y, ‖f y‖ ≤ A) (hx : x ∉ tsupport f) :
    ‖convolve (fund d) f x - NearlyInternal.cNewton f x‖ ≤ ‖d‖ ^ 2 * A := by
  have hk : Spaceable (fun y => NearlyInternal.cKernel (newtonKernel 0) (x - y) * f y) :=
    ⟨(NearlyInternal.newtonianPotential_isCKernel.regular_tail hr hx).ni, hc.mul_left _⟩
  have g := spaceable (regular_fund hd) hr hc x
  rw [NearlyInternal.cNewton, NearlyInternal.newtonianPotential_isCKernel.conv_off
    (by norm_num) hr.ni hc hx, convolve]
  simp only [smul_eq_mul]
  rw [← spaceIntegral_sub g hk]
  refine norm_spaceIntegral_le_of_center (g.sub hk) x (fun y => ?_)
  rw [← sub_mul, norm_mul, ← mul_assoc, norm_sub_rev y]
  exact mul_le_mul (discrepancy d _) (hb y) (norm_nonneg _) (sq_nonneg _)

-- Split f into the piece g near x and the (subtracted) tail g − f.
lemma error_fund (hd : 0 < d) (hr : Regular f) (hc : BoundedSupport f)
    (hb : ∀ y, ‖f y‖ ≤ A) (x) :
    ‖convolve (fund d) f x - NearlyInternal.cNewton f x‖ ≤ ‖d‖ ^ 2 * A := by
  have hp := norm_pos_iff.mpr hd.ne'
  obtain ⟨χ, hχ, hjet, hs, he⟩ := exists_ballCut x hp
  let g := fun y => χ y * f y
  have rg : Regular g := hχ.mul hr
  have cg : BoundedSupport g := hc.mul_left χ
  have bg (y) : ‖g y‖ ≤ A := by
    rw [show g y = _ from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hjet y).norm).trans (hb y)
  have hg := error_near hd rg cg bg (x := x) (fun y hy => hs
    (fun e => hy (by simp [g, e])))
  have hw := error_far hd (f := g - f) (rg.sub hr) (cg.sub hc)
    (fun y => um_sub (bg y) (hb y)) (x := x) (by
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_
      filter_upwards [ball_mem_nhds x hp] with y hy
      simp [g, he y hy])
  have h := um_sub hg hw
  rw [NearlyInternal.cNewton_op.sub rg hr cg hc, Pi.sub_apply] at h
  simp only [convolve, Pi.sub_apply, mul_sub] at h
  rwa [spaceIntegral_sub (spaceable (regular_fund hd) rg cg _) (spaceable (regular_fund hd) hr hc _),
    sub_sub_sub_comm, sub_sub_cancel, sub_sub_cancel] at h

end

/-! ## Scalar Doors

Spatial errors transfer to differentiated kernels by commuting to the test
function. Prices are algebraic from the inverse radical; `scalar` handles the
conversion to `Door` format, so we can give them as actual inverse powers.
-/

lemma ibp (hr : Regular f) (hc : BoundedSupport f)
    {g k : AsymptoticVector3 → 𝓡} (hg : Regular g) {v}
      (he : ∀ z, dirDerivWithin univ v g z = k z) (x) :
    convolve k f x = convolve g (dirDerivWithin univ v f) x := by
  cases show dirDerivWithin univ v g = k from funext he
  have h := spaceIntegral_smul_dirDerivWithin
    (hg.after ((RegularOn.const x).sub .id)) hr (Or.inr hc) v
  have l (y) : dirDerivWithin univ v (fun y => g (x - y)) y = -dirDerivWithin univ v g (x - y) := by
    rw [(hg.regAt Filter.univ_mem).cdr.dirDerivWithin_comp
      ((RegularAt.const x).sub .id).cdr (fun _ _ => trivial)]
    rw [(RegularAt.const x).cdr.dirDerivWithin_sub RegularAt.id.cdr,
      dirDerivWithin_id_univ, dirDerivWithin_const, zero_sub, dirDerivWithin_neg_dir]
  simp only [l, smul_eq_mul, neg_mul] at h
  rw [spaceIntegral_neg (spaceable (hg.cd uniqueDiffOn_univ v) hr hc _), neg_neg] at h
  exact h.symm

lemma error_first [NearlyInternal.ColKernelTheory]
    (hd : 0 < d) (hr : Regular f) (hc : BoundedSupport f)
    (i) (hb : ∀ y, ‖dirDerivWithin univ (asymptoticUnitVec i) f y‖ ≤ A) (x) :
    ‖convolve (first i d) f x - NearlyInternal.cPDNewton i f x‖ ≤ ‖d‖ ^ 2 * A := by
  rw [ibp hr hc (regular_fund hd) (fun _ => dirDerivWithin_fund (Or.inr hd.ne') i),
    ← NearlyInternal.dirDerivWithin_cNewton hr hc, NearlyInternal.cNewton_op.cd hr hc]
  exact error_fund hd (hr.cd uniqueDiffOn_univ _) (hc.cd _) hb x

lemma fare_coeff : Fare (fun _ => coeff) 1 :=
  (LineExtensionBound.const solo coeff).mono norm_coeff.le

lemma scalar {m : ℕ} (hm : m ≤ 3) {T} {k : 𝓡 → AsymptoticVector3 → 𝓡}
    (hop : NearlyInternal.COp m T)
    (hr : ∀ {d}, 0 < d → Regular (k d))
    (hk : ∀ {d r}, Keel r → ∀ D, D = max ‖r 0‖ ‖d‖ → 0 < D →
      Fare (fun t => k d (r t)) (D⁻¹ ^ (3 - m)))
    (he : ∀ {d}, 0 < d → ∀ {f}, Regular f → BoundedSupport f → ∀ {A}, ThroughTwo f A →
      ∀ x, ‖convolve (k d) f x - T f x‖ ≤ ‖d‖ ^ 2 * A) :
    Door m T (fun d x a => k d x * a) where
  op := hop
  reg hd := ((hr hd).after (by fun_prop)).mul (by fun_prop)
  linear _ _ := ⟨fun _ _ => mul_add .., fun _ _ => mul_left_comm ..⟩
  fare _ _ g _ _ h _ hp hl := by
    refine ((hk g _ rfl (hp.trans_le hl)).mul h).mono ?_
    rw [mul_div_assoc, mul_comm _ (_ / _)]
    apply mul_le_mul_of_nonneg_right _ h.nonneg
    refine (pow_le_pow_left₀ (by positivity) (inv_anti₀ hp hl) _).trans ?_
    rw [inv_pow, pow_sub₀ _ hp.ne' hm, ← div_eq_mul_inv, inv_div]
  error hd _ hf hc _ ha := he hd hf hc ha

variable [NearlyInternal.ColKernelTheory]

public theorem door_cNewton : Door 2 NearlyInternal.cNewton (fun d x a => fund d x * a) := by
  refine scalar (by decide) ?_ regular_fund ?_ ?_
  · norm_num; exact NearlyInternal.cNewton_op
  · rintro d r hr _ rfl _
    exact (fare_coeff.mul (hr.rad d)).mono (by simp)
  · exact fun hd _ hf hc _ hb => error_fund hd hf hc (hb [] (by decide))

public theorem door_cPDNewton (i) : Door 1 (NearlyInternal.cPDNewton i)
    (fun d x a => first i d x * a) := by
  refine scalar (by decide) ?_ (fun h => regular_first h i) ?_ ?_
  · norm_num; exact NearlyInternal.cPDNewton_op i
  · intro d r hr D h hp
    have f := hr.fare.mono (show ‖r 0‖ ≤ D by rw [h]; exact le_max_left ..)
    refine ((fare_coeff.neg.mul (f.apply i)).mul ((hr.rad d).pow 3)).mono ?_
    simp only [← h, one_mul, Nat.reduceSub]
    field_simp; exact le_rfl
  · exact fun hd _ hf hc _ hb => error_first hd hf hc i (hb [i] (by simp))

public theorem door_dirDerivWithin_cPDNewton (i j) :
    Door 0 (fun f => dirDerivWithin univ (asymptoticUnitVec i) (NearlyInternal.cPDNewton j f))
      (fun d x a => second i j d x * a) := by
  refine scalar (by decide) ?_ (fun h => regular_second h i j) ?_ ?_
  · norm_num; exact NearlyInternal.dirDerivWithin_cPDNewton_op i j
  · intro d r hr D h hp
    have f := hr.fare.mono (show ‖r 0‖ ≤ D by rw [h]; exact le_max_left ..)
    have t := (LineExtensionBound.const solo (3 : 𝓡)).mono (norm_ofNat_col 3).le
    have b := (LineExtensionBound.const solo (if i = j then (1 : 𝓡) else 0)).mono
      (B := 1) (by split <;> simp)
    have g := ((t.mul (f.apply i)).mul (f.apply j)).mul ((hr.rad d).pow 5)
    refine (fare_coeff.mul (g.sub (b.mul ((hr.rad d).pow 3)))).mono ?_
    simp only [← h, one_mul, Nat.reduceSub]
    refine max_le ?_ le_rfl
    field_simp; exact le_rfl
  · intro d hd f hf hc A hb x
    rw [ibp hf hc (regular_first hd j) (fun _ => dirDerivWithin_first (Or.inr hd.ne') i j),
      (NearlyInternal.cPDNewton_op j).cd hf hc]
    exact error_first hd (hf.cd uniqueDiffOn_univ _) (hc.cd _) j (hb [j, i] (by simp)) x

end

/-! ## Vector algebra

Work with `Draft`s for intermediate combinations (avoid reproving
`COp`s). In particular the Hessian draft, expressed with one derivative
on the input function, is the common ingredient of all differentiated
operators. For Leray's identity term use `clap_cNewton` to get the
right combination with the trace.
-/

namespace DoorProof.Draft
variable {m : ℕ} {T S : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → 𝓡}
  {K L : 𝓡 → AsymptoticVector3 → AsymptoticVector3 → 𝓡}

lemma space {f} (h : Draft m T K) {d} (hd : 0 < d)
    (hr : Regular f) (hc : BoundedSupport f) (x : AsymptoticVector3) :
    Spaceable (fun y => K d (x - y) (f y)) :=
  ⟨((h.reg hd).after (((RegularOn.const x).sub .id).prod hr)).ni,
    hc.of_support (fun y he => by rw [he]; exact (h.linear hd _).map_zero)⟩

lemma project {T : (AsymptoticVector3 → 𝓡) → AsymptoticVector3 → 𝓡} {K}
    (h : Door m T K) (i : Fin 3) :
    Draft m (fun f : AsymptoticVector3 → AsymptoticVector3 => T (fun y => f y i))
      (fun d x a => K d x (a i)) where
  reg hd := (h.reg hd).after (RegularOn.id.fst.prod (RegularOn.id.snd.apply i))
  linear hd x := ⟨fun _ _ => (h.linear hd x).map_add .., fun _ _ => (h.linear hd x).map_smul ..⟩
  fare hd _ r _ _ a := h.fare hd r (a.apply i)
  error hd _ hr hc _ hb := h.error hd (hr.apply i) (hc.apply i) (by
    intro is hi y
    rw [(hr.regAt Filter.univ_mem).cdr.cds_apply]
    exact (norm_le_pi_norm _ _).trans (hb is hi y))

lemma sub (h : Draft m T K) (g : Draft m S L) :
    Draft m (fun f x => T f x - S f x) (fun d x a => K d x a - L d x a) where
  reg hd := (h.reg hd).sub (g.reg hd)
  linear hd x := by
    constructor
    · intro a b; rw [(h.linear hd x).map_add, (g.linear hd x).map_add, add_sub_add_comm]
    · intro a b; rw [(h.linear hd x).map_smul, (g.linear hd x).map_smul, smul_sub]
  fare hd _ r _ _ a _ p q := (h.fare hd r a p q).sub_same (g.fare hd r a p q)
  error hd _ hr hc _ hb x := by
    rw [rawOp, spaceIntegral_sub (h.space hd hr hc x) (g.space hd hr hc x), sub_sub_sub_comm]
    exact um_sub (h.error hd hr hc hb x) (g.error hd hr hc hb x)

lemma add (h : Draft m T K) (g : Draft m S L) :
    Draft m (fun f x => T f x + S f x) (fun d x a => K d x a + L d x a) := by
  simpa only [sub_self, zero_sub, sub_neg_eq_add] using h.sub ((h.sub h).sub g)

lemma sum {T : Fin 3 → (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → 𝓡}
    {K : Fin 3 → 𝓡 → AsymptoticVector3 → AsymptoticVector3 → 𝓡}
    (h : ∀ i, Draft m (T i) (K i)) :
    Draft m (fun f x => ∑ i, T i f x) (fun d x a => ∑ i, K i d x a) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

lemma pi {T : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3}
    {K : 𝓡 → AsymptoticVector3 → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ i, Draft m (fun f x => T f x i) (fun d x a => K d x a i)) :
    Draft m T K where
  reg hd := RegularOn.pi (fun i => (h i).reg hd)
  linear hd x :=
    ⟨fun a b => funext fun i => ((h i).linear hd x).map_add a b,
    fun a b => funext fun i => ((h i).linear hd x).map_smul a b⟩
  fare hd _ r _ _ a _ p q := LineExtensionBound.pi ((h 0).fare hd r a p q).nonneg
    (fun i => (h i).fare hd r a p q)
  error {d} hd f hr hc _ hb x := by
    have g := fun i => (h i).error hd hr hc hb x
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (g 0))).mpr (fun i => ?_)
    have s := fun j => (h j).space hd hr hc x
    have t : Spaceable (fun y => K d (x - y) (f y)) :=
      ⟨.pi (fun j => (s j).ni), .pi (fun j => (s j).supp)⟩
    have e : (spaceIntegral fun y => K d (x - y) (f y) i) = rawOp K d f x i :=
      spaceIntegral_clm t (ContinuousLinearMap.proj i)
    rw [Pi.sub_apply, ← e]
    exact g i

lemma congr (h : Draft m T K)
    (g : ∀ {f}, Regular f → BoundedSupport f → ∀ x, S f x = T f x) :
    Draft m S K :=
  ⟨h.reg, h.linear, h.fare, fun hd _ hr hc _ hb x => by rw [g hr hc]; exact h.error hd hr hc hb x⟩

lemma door {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {T : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → F} {K}
    (h : Draft m T K) (g : NearlyInternal.COp m T) :
    Door m T K :=
  ⟨h, g⟩

lemma cross {take : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → AsymptoticVector3}
    {k : Fin 3 → 𝓡 → AsymptoticVector3 → 𝓡}
    (h : ∀ j l, Draft m (fun f => NearlyInternal.cPDNewton j (fun y => take f y l))
      (fun d x a => k j d x * a l))
    (i) :
    Draft m (fun f x => NearlyInternal.cBs (take f) x i)
      (fun d x a => ((fun j => k j d x) ⨯₃ a) i) := by
  simp only [NearlyInternal.cBs_apply, CrossMatrix.cross_product_apply]
  exact (h _ _).sub (h _ _)

end DoorProof.Draft

variable [NearlyInternal.ColKernelTheory]

lemma hess (i j l) :
    Draft 0 (fun f : AsymptoticVector3 → AsymptoticVector3 => NearlyInternal.cPDNewton j
      (fun y => dirDerivWithin univ (asymptoticUnitVec i) f y l))
      (fun d x a => second i j d x * a l) := by
  refine (Draft.project (door_dirDerivWithin_cPDNewton i j) l).congr (fun {f} hr hc x => ?_)
  have e : dirDerivWithin univ (asymptoticUnitVec i)
    (fun y => f y l) = (fun y => dirDerivWithin univ (asymptoticUnitVec i) f y l) :=
    funext fun _ => (hr.regAt Filter.univ_mem).cdr.dirDerivWithin_apply l _
  rw [(NearlyInternal.cPDNewton_op j).cd (hr.apply l) (hc.apply l), e]

lemma grad (i) :
    Draft 0 (fun f => dirDerivWithin univ (asymptoticUnitVec i) (NearlyInternal.cNewtonDiv f))
      (fun d x a => gradDiv d x a i) :=
  (Draft.sum (fun j => hess i j j)).congr
    (fun hr hc x => congrFun (NearlyInternal.cNewtonDiv_op.cd hr hc (asymptoticUnitVec i)) x)

public theorem door_cNewtonDiv : Door 1 NearlyInternal.cNewtonDiv Plummer.div :=
  (Draft.sum (fun i => Draft.project (door_cPDNewton i) i)).door (by
    norm_num; exact NearlyInternal.cNewtonDiv_op)

public theorem door_grad_cNewtonDiv :
    Door 0 (fun f => cgrad univ (NearlyInternal.cNewtonDiv f)) gradDiv :=
  (Draft.pi grad).door (by norm_num; exact NearlyInternal.cgrad_cNewtonDiv_op)

public theorem door_cLeray : Door 0 NearlyInternal.cLeray Plummer.leray := by
  refine Draft.door ?_ (by norm_num; exact NearlyInternal.cLeray_op)
  refine Draft.pi (fun i =>
    ((grad i).sub (Draft.sum fun j => Draft.project (door_dirDerivWithin_cPDNewton j j) i)).congr ?_)
  intro f hr hc x
  have h := congrFun (NearlyInternal.clap_cNewton (hr.apply i) (hc.apply i)) x
  unfold clap at h
  simp only [NearlyInternal.dirDerivWithin_cNewton (hr.apply i) (hc.apply i), Pi.neg_apply] at h
  rw [NearlyInternal.cLeray, h, sub_neg_eq_add, add_comm]

public theorem door_cBs : Door 1 NearlyInternal.cBs Plummer.biotSavart := by
  refine Draft.door ?_ (by norm_num; exact NearlyInternal.cBs_op)
  exact Draft.pi (Draft.cross (take := id) (fun j => Draft.project (door_cPDNewton j)))

public theorem door_dirDerivWithin_cBs (i) :
    Door 0 (fun f => dirDerivWithin univ (asymptoticUnitVec i) (NearlyInternal.cBs f)) (dBs i) := by
  refine Draft.door ?_ (by norm_num; exact NearlyInternal.dirDerivWithin_cBs_op i)
  exact Draft.pi (fun j => (Draft.cross (hess i) j).congr
    (fun hr hc x => congrFun (congrFun (NearlyInternal.cBs_op.cd hr hc (asymptoticUnitVec i)) x) j))

end AsymptoticField.MovingDomain

end

end OAI.Analysis
