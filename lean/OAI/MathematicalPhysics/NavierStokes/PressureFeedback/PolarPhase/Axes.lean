module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
public import OAI.Analysis.AsymptoticField.Arctan
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Polar bundle

On the annulus, volume-unit frame and coframe. Algebra of both
emission systems' frames, prices of the basic axes; polar chart atlas.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PolarPhase

open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] [p : Params]

namespace Polar

variable {x : AsymptoticVector3}

/-! ## Scalar radius and frame -/

section
omit p

lemma rad_sq (x : AsymptoticVector3) : 2 * rad x = x 0 ^ 2 + x 1 ^ 2 := by rw [rad]; ring

lemma rad_eq (x : AsymptoticVector3) : 2 * rad x = hor x ⬝ᵥ hor x := by
  simp [rad_sq, dotProduct, Fin.sum_univ_two, sq]

lemma norm_rad (x : AsymptoticVector3) : ‖rad x‖ = ‖hor x‖ ^ 2 := by
  rw [← norm_dotProduct_self, ← rad_eq]
  trop []

lemma regular_rad : Regular rad :=
  let l := RegularOn.id (S := (univ : Set AsymptoticVector3))
  (((l.apply 0).pow 2).add ((l.apply 1).pow 2)).div (.const 2) (fun _ _ => two_ne_zero)

lemma derivative_rad (x v : AsymptoticVector3) : HasRegularDerivAlongAt x v rad (dr x ⬝ᵥ v) := by
  have l := HasRegularDerivAlongAt.id (x := x) (v := v)
  unfold rad
  convert (((l.apply 0).pow 2).add ((l.apply 1).pow 2)).div_const 2 using 1
  simp [dr, dotProduct, Fin.sum_univ_three]
  ring

end

lemma rad_pos (hx : x ∈ zone) : 0 < rad x := by
  refine (mul_pos_iff_of_pos_left (show (0 : 𝓡) < 2 by norm_num)).mp ?_
  rw [rad_eq]
  exact asymptoticVector_dot_self_pos (norm_pos_iff.mp ((inv_pos.mpr (Real.exp_pos _)).trans_le hx.1))

lemma denom_ne (hx : x ∈ zone) : 2 * rad x ≠ 0 := mul_ne_zero two_ne_zero (rad_pos hx).ne'

lemma det (hx : x ∈ zone) :
    dr x 0 * dφ x 1 - dr x 1 * dφ x 0 = 1 := by
  simp [dr, dφ, D]
  linear_combination
    (inv_mul_cancel₀ (denom_ne hx)) - (2 * rad x)⁻¹ * rad_sq x

lemma dual (hx : x ∈ zone) (u v) :
    cov x u ⬝ᵥ vec x v = u ⬝ᵥ v := by
  have h := det hx
  simp [cov, vec, dotProduct, Fin.sum_univ_three, R, dφ, dr, D, Z, asymptoticUnitVec] at h ⊢
  linear_combination (u 0 * v 0 + u 1 * v 1) * h

omit p in
lemma cov_two (x u) : cov x u 2 = u 2 := by
  simp [cov, dφ, dr, D, Z, asymptoticUnitVec]

omit p in
lemma vec_two (x v) : vec x v 2 = v 2 := by
  simp [vec, R, dr, D, Z, asymptoticUnitVec]

/-! ### Cross products; orientation -/

private lemma RD (hx : x ∈ zone) : R x ⨯₃ D x = Z := by
  ext i
  fin_cases i
  · simp [cross_apply, R, dr, D, Z, asymptoticUnitVec]
  · simp [cross_apply, R, dr, D, Z, asymptoticUnitVec]
  · change R x 0 * D x 1 - R x 1 * D x 0 = 1
    simpa only [R, dφ, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm] using det hx

section

omit p

private lemma DZ (x : AsymptoticVector3) : D x ⨯₃ Z = dr x := by
  ext i; fin_cases i <;> simp [cross_apply, dr, D, Z, asymptoticUnitVec]

private lemma ZR (x : AsymptoticVector3) : Z ⨯₃ R x = dφ x := by
  ext i; fin_cases i <;> simp [cross_apply, R, dφ, dr, D, Z, asymptoticUnitVec]

private lemma ZZ : Z ⬝ᵥ Z = 1 := by simp [Z, asymptoticUnitVec]

end

private lemma frameE (hx : x ∈ zone) :
    let t := E.frame x
    t.Ω = -1 ∧ t.kx = Z ∧ t.ky = -dr x ∧ t.kd = dφ x := by
  simp [E.frame, GramTriple.kx, GramTriple.ky, GramTriple.kd, GramTriple.Ω,
    GramTriple.x, GramTriple.y, GramTriple.d, RD hx, DZ, ZR, ZZ]

private lemma frameP (hx : x ∈ zone) (c : 𝓡) :
    let t := P.frame c x
    t.Ω = -1 ∧ t.kx = dr x - c • t.kd ∧ t.ky = Z - P.α • t.kx ∧ t.kd = dφ x - dr x := by
  let d := D x + c • P.A x
  have hA : P.A x ⨯₃ d = Z := by
    rw [map_add, map_smul, cross_self, smul_zero, add_zero]
    simp [P.A, RD hx]
  have zA : Z ⨯₃ P.A x = dφ x - dr x := by
    rw [P.A, map_add, ZR, ← cross_anticomm (D x), DZ]
    rfl
  intro t
  have h : t.Ω = -1 := by
    change (P.A x + P.α • Z) ⬝ᵥ (Z ⨯₃ d) = -1
    rw [add_dotProduct, triple_product_permutation, ← cross_anticomm (P.A x),
      hA, dotProduct_neg, ZZ, smul_dotProduct, ← cross_anticomm d, dotProduct_neg,
      dot_cross_self]
    simp
  have kd : t.kd = dφ x - dr x := by
    rw [GramTriple.kd, h, neg_one_smul, cross_anticomm]
    change Z ⨯₃ (P.A x + P.α • Z) = _
    simp [zA]
  refine ⟨h, ?_, ?_, kd⟩
  · rw [GramTriple.kx, h, kd, neg_one_smul]
    change -(Z ⨯₃ d) = _
    rw [map_add, map_smul, zA, ← cross_anticomm (D x), DZ]
    abel
  · rw [GramTriple.ky, GramTriple.kx, h, neg_one_smul, neg_one_smul, cross_anticomm t.y]
    change -(d ⨯₃ (P.A x + P.α • Z)) = _
    rw [map_add, map_smul, ← cross_anticomm (P.A x), hA]
    change _ = Z - P.α • (d ⨯₃ Z)
    abel

/-! ## Axis prices -/

open Metric

lemma zone_near (hx : x ∈ zone) {y : AsymptoticVector3} (hy : ‖y - x‖ < (pr 290)⁻¹) :
    y ∈ zone := by
  show ‖hor y‖ ∈ Icc (pr 290)⁻¹ (pr 290)
  have h := norm_hor_le (y - x)
  rw [map_sub] at h
  rw [show ‖hor y‖ = ‖hor x‖ by trop [hy, h, hx.1]]
  exact hx

lemma zone_open : IsOpen zone :=
  Metric.isOpen_iff.mpr fun _ hx => ⟨_, inv_pos.mpr (Real.exp_pos _),
    fun _ hy => zone_near hx (mem_ball_iff_norm.mp hy)⟩

lemma mem_elbow {v} : v ∈ elbow ↔ ‖v‖ ≤ (pr 291)⁻¹ := by simp [elbow]

variable [Separated p]

lemma elbow_len (hx : x ∈ zone) {v} (hv : v ∈ elbow) :
    ‖hor v‖ ≤ ‖hor x‖ :=
  (norm_hor_le _).trans ((mem_elbow.mp hv).trans (by trop [hx.1]))

private lemma jet_hor (hx : x ∈ zone) : JetBound elbow hor x ‖hor x‖ :=
  (JetBound.id le_rfl (fun _ hv => hv)).comp_linear hor (fun _ hv => elbow_len hx hv)

private lemma jet_dr (hx : x ∈ zone) : JetBound elbow dr x ‖hor x‖ :=
  CJet.inj2 (jet_hor hx)

private lemma jet_D (hx : x ∈ zone) : JetBound elbow D x ‖hor x‖ :=
  CJet.inj2 (CJet.spin2 (jet_hor hx))

lemma jet_denom (hx : x ∈ zone) :
    JetBound elbow (fun y => 2 * rad y) x (‖hor x‖ ^ 2) := by
  simp only [rad_eq, sq]
  exact (jet_hor hx).dot (jet_hor hx)

private lemma jet_inv (hx : x ∈ zone) :
    JetBound elbow (fun y => (2 * rad y)⁻¹) x (‖hor x‖ ^ 2)⁻¹ :=
  (jet_denom hx).inv (denom_ne hx) (by trop [norm_rad x])

theorem axes : Axes := by
  have inv : RegularOn (fun x => (2 * rad x)⁻¹) zone :=
    ((RegularOn.const 2).mul (regular_rad.mono (subset_univ _))).inv (fun _ hx => denom_ne hx)
  have dr : Priced dr := ⟨(RegularOn.id.clm hor).clm inj2,
    fun _ hx => (jet_dr hx).mono (by trop [hx.2])⟩
  have D : Priced D := ⟨RegularOn.id.clm O2.spin,
    fun _ hx => (jet_D hx).mono (by trop [hx.2])⟩
  refine ⟨zone_open, ⟨inv.smul dr.reg, ?_⟩, D, dr, ⟨inv.smul D.reg, ?_⟩,
    fun _ => dual, fun _ => frameE, fun _ => frameP⟩
  · exact fun _ hx => ((jet_inv hx).smul (jet_dr hx)).mono (by trop [hx.1])
  · exact fun _ hx => ((jet_inv hx).smul (jet_D hx)).mono (by trop [hx.1])

private lemma bundle {a b} (ha : Priced a) (hb : Priced b) {u : AsymptoticVector3} (hu : ‖u‖ ≤ 1) :
    Priced (fun x => u 0 • a x + u 1 • b x + u 2 • Z) :=
  ⟨(((RegularOn.const _).smul ha.reg).add ((RegularOn.const _).smul hb.reg)).add (.const _),
   fun x hx => ((((JetBound.const _).smul (ha.jet x hx)).add
     ((JetBound.const _).smul (hb.jet x hx))).add (.const _)).mono
     (by trop [norm_le_pi_norm u 0, norm_le_pi_norm u 1, norm_le_pi_norm u 2,
       show ‖Z‖ = 1 from norm_asymptoticUnitVec _, hu])⟩

lemma price_cov {u} (hu : ‖u‖ ≤ 1) : Priced (fun x => cov x u) :=
  bundle axes.dr_price axes.phi_price hu

lemma price_vec {u} (hu : ‖u‖ ≤ 1) : Priced (fun x => vec x u) :=
  bundle axes.R_price axes.D_price hu

end Polar

/-! ## Emission identities

Each mode's coefficients combine the slot's polar covectors.
Here we verify this bookkeeping for both emission systems.
-/

section
open NonlinearStack Polar

section
omit [Scale] p

private def eEnum : (ES ⊕ Fin 10 ⊕ Unit) ≃ KE where
  toFun := Sum.elim KE.main (Sum.elim KE.key (fun _ => .tilt))
  invFun
    | .main i => .inl i
    | .key j => .inr (.inl j)
    | .tilt => .inr (.inr ())
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

private def pEnum : (PS ⊕ Fin 5) ≃ KP where
  toFun := Sum.elim KP.main ![.keyI, .tilt, .key, .base, .mixed]
  invFun
    | .main i => .inl i
    | .keyI => .inr 0
    | .tilt => .inr 1
    | .key => .inr 2
    | .base => .inr 3
    | .mixed => .inr 4
  left_inv := by
    rintro (i | i)
    · rfl
    · fin_cases i <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl

lemma KE.card : Fintype.card KE = 22 := by
  simp [← Fintype.card_congr eEnum]
lemma KP.card : Fintype.card KP = 11 := by
  simp [← Fintype.card_congr pEnum]

variable {M : Type} [AddCommMonoid M]

private lemma KE.sum (f : KE → M) :
    ∑ k, f k = ∑ i, f (.main i) + ((∑ j, f (.key j)) + f .tilt) := by
  rw [← eEnum.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_unique (fun k => f (eEnum (.inr (.inr k))))]
  rfl

private lemma KP.sum (f : KP → M) :
    ∑ k, f k = (∑ i, f (.main i)) +
      (f .keyI + f .tilt + f .key + f .base + f .mixed) := by
  rw [← pEnum.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_five]
  rfl

end

omit p in
private lemma slot_pitch {I : Type} [Fintype I] {J : ℕ}
    {s : Plan I J} {b} (h : s.Uses b)
    (he : ∀ n, 0 < s.terms.ell n)
    (i : Slot J) (m) (hm : ∀ k, s.slot k ≠ i → m k = (0 : 𝓡)) (x) :
    LayerMatching.pitch b i m x = ∑ k, m k • cov x (s.wave k) := by
  rw [LayerMatching.pitch, h.ell, h.grad, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases g : s.slot k = i
  · subst i
    rw [smul_comm, Plan.grad, smul_inv_smul₀ (he _).ne']
  · rw [hm k g, zero_smul, smul_zero, zero_smul]

variable [Separated p]

section
omit p [Separated p]

variable (x u v : AsymptoticVector3) (a : 𝓡)

private lemma cov_neg : cov x (-u) = -cov x u := by simp [cov]; abel

private lemma cov_sub : cov x (u - v) = cov x u - cov x v := by
  simp [cov, sub_smul]; abel

lemma Polar.cov_smul : cov x (a • u) = a • cov x u := by
  simp [cov, mul_smul]

private lemma cov_Z : cov x Z = Z := by simp [cov, Z, asymptoticUnitVec]
private lemma cov_r : cov x (asymptoticUnitVec 0) = dr x := by simp [cov, asymptoticUnitVec]
private lemma cov_φ : cov x (asymptoticUnitVec 1) = dφ x := by simp [cov, asymptoticUnitVec]

end

namespace E

set_option backward.isDefEq.respectTransparency false in
private lemma signal_eq (i j c) {x} (hx : x ∈ zone) :
    ∑ k, mode i j c k • cov x (wave k) = signal i j c x := by
  rw [KE.sum]
  simp [mode, slot, ite_smul]
  obtain ⟨_, bx, by', bd⟩ := axes.frameE x hx
  simp [wave, cov_neg, cov_smul, cov_sub, cov_Z, cov_r, cov_φ, signal, bx, by', bd,
    @eq_comm _ 10 i]
  induction i using Fin.cases with
  | zero => simp
  | succ l =>
    simp [div_eq_mul_inv, mul_smul, smul_sub]
    abel

end E

namespace P

set_option backward.isDefEq.respectTransparency false in
private lemma signal_eq (i j c) {x} (hx : x ∈ zone) :
    ∑ k, mode i j c k • cov x (wave k) = signal i j c x := by
  rw [KP.sum]
  obtain ⟨_, bx, by', bd⟩ := axes.frameP x hx (select i c)
  simp [mode, slot, ite_smul, signal, by', bx, bd]
  rw [← show cov x β = dφ x - dr x from by rw [β, cov_sub, cov_r, cov_φ]]
  simp [wave, apply_ite (cov x), k₀, cov_smul, cov_sub, cov_r, cov_Z]
  fin_cases i <;> simp [select, mul_smul] <;> module

lemma signalP {b} (h : Surface plan b) (i j c) :
    ∀ x ∈ b.W, LayerMatching.pitch b i (mode i j c) x = signal i j c x :=
  fun x hx => (slot_pitch h.uses ell_pos i _ (fun _ ne => ite_eq_right ne) x).trans
    (signal_eq i j c (h.annulus.zone hx))

end P

namespace EP

variable {b} (h : Surface plan b)
include h

lemma signalE (i j c) :
    ∀ x ∈ b.W, LayerMatching.pitch b (embE i) (eAngles (E.mode i j c)) x = E.signal i j c x := by
  intro x hx
  rw [slot_pitch h.uses ell_pos, Fintype.sum_sum_type]
  · simp only [eAngles, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact E.signal_eq _ _ _ (h.annulus.zone hx)
  · rintro (k | k) ne
    · exact ite_eq_right (fun e => ne (congrArg embE e))
    · rfl

lemma signalP (i j c) :
    ∀ x ∈ b.W, LayerMatching.pitch b (embP i) (pAngles (P.mode i j c)) x = P.signal i j c x := by
  intro x hx
  rw [slot_pitch h.uses ell_pos, Fintype.sum_sum_type]
  · simp only [pAngles, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      zero_add]
    exact P.signal_eq _ _ _ (h.annulus.zone hx)
  · rintro (k | k) ne
    · rfl
    · exact ite_eq_right (fun e => ne (congrArg embP e))

end EP
end

/-!
## Polar angle charts

Angle branches on half-space sectors of annuli, with inverse
coordinates transverse to the axis. Angle in radians; four
sectors suffice. Compare Manuscript III, annular recipes and RP.

The sector is defined just by positive projection onto a fixed
ray. This ensures regularity throughout, and near points well
inside the sector we have our usual sharp norm jet prices.
-/

namespace Polar

namespace Arg

section
omit p

/-- Projection onto the sector ray. -/
def s (a : 𝓡) (x : AsymptoticVector3) := ccos a * x 0 + csin a * x 1
/-- Projection onto its perpendicular. -/
def t (a : 𝓡) (x : AsymptoticVector3) := ccos a * x 1 - csin a * x 0

/-- Half-space with good angle branch. -/
def sector (a : 𝓡) : Set AsymptoticVector3 := {x | 0 < s a x}

/-- Branch centered at `a`. -/
def arg (a : 𝓡) (x : AsymptoticVector3) := a + catan (t a x / s a x)

/-- Polar chart. -/
def polar (a : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 := ![rad x, arg a x, x 2]

private lemma identity (a x) :
    (s a x) ^ 2 + (t a x) ^ 2 = 2 * rad x := by
  rw [rad_sq, s, t]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * csin_sq_add_ccos_sq a

private lemma s_regular (a) : Regular (s a) :=
  let h := RegularOn.id (S := (univ : Set AsymptoticVector3))
  ((RegularOn.const _).mul (h.apply 0)).add ((RegularOn.const _).mul (h.apply 1))

lemma sector_open (a) : OpenRep (sector a) :=
  (OpenRep.Ioi 0).preimage (s_regular a).ni

private lemma arg_reg (a) : RegularOn (arg a) (sector a) :=
  let h := RegularOn.id (S := sector a)
  have ht : RegularOn (t a) (sector a) :=
    ((RegularOn.const _).mul (h.apply 1)).sub ((RegularOn.const _).mul (h.apply 0))
  (RegularOn.const _).add (catan_regular.after
    (ht.div ((s_regular a).mono (subset_univ _)) (fun _ hx => ne_of_gt hx)))

lemma regular (a) : RegularOn (polar a) (sector a) := by
  refine RegularOn.pi fun i => ?_
  fin_cases i
  · exact regular_rad.mono (subset_univ _)
  · exact arg_reg a
  · exact (RegularOn.id (S := sector a)).apply 2

variable {x : AsymptoticVector3} {a : 𝓡}

private lemma pos (hx : x ∈ sector a) : 0 < 2 * rad x := by
  change 0 < s a x at hx
  rw [← identity a]
  positivity

private lemma ratio (hx : x ∈ sector a) :
    1 + (t a x / s a x) ^ 2 = (2 * rad x) / (s a x) ^ 2 := by
  change 0 < s a x at hx
  rw [← identity a]
  field_simp

private lemma arg_cd (hx : x ∈ sector a) (v) :
    HasRegularDerivAlongAt x v (arg a) (dφ x ⬝ᵥ v) := by
  have aux i c : HasRegularDerivAlongAt x v (fun y => c * y i) (c * v i) := by
    simpa only [zero_mul, zero_add] using (HasRegularDerivAlongAt.const c).mul
      ((HasRegularDerivAlongAt.id (x := x) (v := v)).apply i)
  have hs : HasRegularDerivAlongAt x v (s a) (s a v) := (aux ..).add (aux ..)
  have ht : HasRegularDerivAlongAt x v (t a) (t a v) := (aux ..).sub (aux ..)
  have h : t a v * s a x - t a x * s a v = D x ⬝ᵥ v := by
    simp [s, t, D, dotProduct, Fin.sum_univ_three]
    linear_combination (v 1 * x 0 - v 0 * x 1) * csin_sq_add_ccos_sq a
  unfold arg
  convert (HasRegularDerivAlongAt.const a).add ((catan_cd ..).comp (ht.div hs (ne_of_gt hx))) using 1
  rw [dφ, smul_dotProduct, smul_eq_mul, zero_add, h, ratio hx]
  change 0 < s a x at hx
  field_simp

lemma polar_cd (hx : x ∈ sector a) (v) :
    HasRegularDerivAlongAt x v (polar a) ![dr x ⬝ᵥ v, dφ x ⬝ᵥ v, v 2] := by
  refine HasRegularDerivAlongAt.pi fun i => ?_
  fin_cases i
  · exact derivative_rad x v
  · exact arg_cd hx v
  · exact HasRegularDerivAlongAt.id.apply 2

lemma left (hx : x ∈ sector a) : toCart (polar a x) = x := by
  let r := csqrt (2 * rad x)
  have hr : 0 < r := csqrt_pos.mpr (pos hx)
  have hs : 0 < s a x := hx
  have sqrt : csqrt (1 + (t a x / s a x) ^ 2) = r / s a x := by
    apply (sq_eq_sq₀ (csqrt_nonneg _) (div_pos hr hs).le).mp
    rw [sq_csqrt (by positivity), div_pow r, sq_csqrt (pos hx).le, ratio hx]
  let v := catan (t a x / s a x)
  have c : r * ccos v = s a x := by
    rw [(catan_trig _).1, sqrt]
    field_simp
  have d : r * csin v = t a x := by
    rw [(catan_trig _).2, sqrt]
    field_simp
  unfold s at c
  unfold t at d
  ext i
  fin_cases i
  · change r * ccos (a + v) = x 0
    rw [ccos_add]
    linear_combination ccos a * c - csin a * d + x 0 * csin_sq_add_ccos_sq a
  · change r * csin (a + v) = x 1
    rw [csin_add]
    linear_combination csin a * c + ccos a * d + x 1 * csin_sq_add_ccos_sq a
  · rfl

/-! Descent on overlap -/

private lemma toCart_rad {q : AsymptoticVector3} (hq : 0 < q 0) : rad (toCart q) = q 0 := by
  simp only [rad, toCart, cons_val_zero, cons_val_one, mul_pow]
  rw [sq_csqrt (show 0 ≤ 2 * q 0 by positivity)]
  linear_combination q 0 * csin_sq_add_ccos_sq (q 1)

private lemma angle_diff (hx : x ∈ sector a) {q : AsymptoticVector3} (hq : q 0 = rad x)
    (h : toCart q = x) : (q 1 - arg a x) / (2 * cpi) ∈ cInt := by
  let g := h.trans (left hx).symm
  have c := congrFun g 0
  have s := congrFun g 1
  simp [toCart, polar, hq] at c s
  have n := (csqrt_pos.mpr (pos hx)).ne'
  rw [← wave_eq_wave, wave_trig, wave_trig, c.resolve_right n, s.resolve_right n]

lemma phi_diff (hx : x ∈ sector a) : (phi x - arg a x) / (2 * cpi) ∈ cInt :=
  angle_diff hx (q := coord x) rfl
    (Classical.epsilon_spec (show ∃ v, toCart ![rad x, v, x 2] = x from ⟨_, left hx⟩))

lemma polar_gradient (hx : x ∈ sector a) (u : AsymptoticVector3) (j) :
    dirDerivWithin univ (asymptoticUnitVec j) (fun y => u ⬝ᵥ polar a y) x = cov x u j := by
  rw [((HasRegularDerivAlongAt.const u).dot (polar_cd hx _)).eqn]
  simp [cov, dotProduct, Fin.sum_univ_three, Z, asymptoticUnitVec]
  fin_cases j <;> simp

end

lemma vol {x : AsymptoticVector3} {a} (hx : x ∈ sector a) (hz : x ∈ zone) :
    (jacobianWithin univ (polar a) x).det = 1 := by
  simp only [Matrix.det_fin_three, jacobianWithin_apply, (polar_cd hx _).eqn]
  simpa [asymptoticUnitVec] using det hz

/-! ## Finite cover -/

/-- Countable cover by sector rays (just four directions). -/
def rays (n : ℕ) : 𝓡 :=
  match n with
  | 0 => 0
  | 1 => cpi
  | 2 => fixed (Real.pi / 2)
  | _ => -fixed (Real.pi / 2)

omit p in
lemma rays_bound (n) : ‖rays n‖ ≤ 1 := by
  have h := norm_fixed (show (Real.pi / 2) ≠ 0 by positivity)
  unfold rays
  split <;> simp [h, norm_cpi]

variable {x : AsymptoticVector3}

/-- Point well inside a sector. -/
structure Inner (x : AsymptoticVector3) (a : 𝓡) : Prop where
  memZone : x ∈ zone
  bound : ‖a‖ ≤ 1
  mem : x ∈ sector a
  width : (pr 290)⁻¹ ≤ ‖s a x‖

lemma cover (hx : x ∈ zone) : ∃ n, Inner x (rays n) := by
  have h := hx.1
  rw [norm_asymptoticVector2, hor_zero, hor_one, le_max_iff] at h
  have hp : 0 < (pr 290)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  have aux (n) (v : 𝓡) (hv : 0 < v) (h : (pr 290)⁻¹ ≤ ‖v‖) (he : s (rays n) x = v) :
      Inner x (rays n) := ⟨hx, rays_bound n, hv.trans_eq he.symm, he.symm ▸ h⟩
  rcases h with h | h
  · rcases (norm_pos_iff.mp (hp.trans_le h)).lt_or_gt with h' | h'
    · exact ⟨1, aux _ _ (neg_pos.mpr h') (by simpa) (by simp [rays, s])⟩
    · exact ⟨0, aux _ _ h' h (by simp [rays, s])⟩
  · rcases (norm_pos_iff.mp (hp.trans_le h)).lt_or_gt with h' | h'
    · exact ⟨3, aux _ _ (neg_pos.mpr h') (by simpa) (by simp [rays, s, ccos_fixed, csin_fixed])⟩
    · exact ⟨2, aux _ _ h' h (by simp [rays, s, ccos_fixed, csin_fixed])⟩

variable {a : 𝓡}

lemma Inner.halo (h : Inner x a) {y : AsymptoticVector3} (hy : ‖y - x‖ < (pr 290)⁻¹) :
    y ∈ sector a := by
  refine col_pos (show 0 < s a x from h.mem).le (lt_of_lt_of_le ?_ h.width)
  refine lt_of_le_of_lt ?_ hy
  rw [show s a y - s a x = s a (y - x) by simp [s]; ring, s]
  trop [norm_ccos_le_one a, norm_csin_le_one a, norm_le_pi_norm (y - x) 0, norm_le_pi_norm (y - x) 1]

/-! ## Prices on local charts -/

open Metric
variable [Separated p]

omit p [Separated p] in
private lemma arg_bound (ha : ‖a‖ ≤ 1) (x) : ‖arg a x‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha (catan_bound _))

private lemma polar_jet (hx : x ∈ sector a) (hz : x ∈ zone) (ha : ‖a‖ ≤ 1)
    (height : ‖x 2‖ ≤ pr 290) : JetBound elbow (polar a) x (pr 300) := by
  have ox := (sector_open a).isOpen.mem_nhds hx
  apply JetBound.of_dirDerivWithin ((regular a).regAt ox)
  · rw [norm_asymptoticVector3, norm_asymptoticVector2, hor_zero, hor_one]
    change max (max ‖rad x‖ ‖arg a x‖) ‖x 2‖ ≤ _
    trop [height, arg_bound ha x, norm_rad x, hz.2]
  · intro v hv
    refine (show JetBound elbow (fun x => ![dr x ⬝ᵥ v, dφ x ⬝ᵥ v, v 2]) x (pr 300) from
      JetBound.pi (Real.exp_pos _).le fun i => ?_).congr
        (Filter.eventually_of_mem ox fun y hy => (polar_cd hy _).eqn)
    fin_cases i
    · exact ((axes.dr_price.jet x hz).dot (.const v)).mono (by trop [mem_elbow.mp hv])
    · exact ((axes.phi_price.jet x hz).dot (.const v)).mono (by trop [mem_elbow.mp hv])
    · exact (JetBound.const (v 2)).mono (by trop [mem_elbow.mp hv, norm_le_pi_norm v 2])

omit p [Separated p] in
private lemma cart_reg (S) (hq : ∀ q ∈ S, 0 < q 0) : RegularOn toCart S := by
  have g := RegularOn.id (S := S)
  have r := ((RegularOn.const 2).mul (g.apply 0)).csqrt
    (fun q h => mul_pos (by norm_num) (hq _ h))
  refine RegularOn.pi fun i => ?_
  fin_cases i
  · exact r.mul (g.apply 1).ccos
  · exact r.mul (g.apply 1).csin
  · exact g.apply 2

private lemma cart_jet {q : AsymptoticVector3} (hq : 0 < q 0)
    (h₀ : ‖q 0‖ ∈ Icc (pr 291)⁻¹ (pr 291))
    (h₁ : ‖q 1‖ ≤ 1)
    (h₂ : ‖q 2‖ ≤ pr 290) : JetBound elbow toCart q (pr 300) := by
  have proj (i) {r} (h : ‖q i‖ ≤ r) (hr : (pr 291)⁻¹ ≤ r) :
      JetBound elbow (fun v => v i) q r :=
    (JetBound.id h (fun _ hv => hv)).comp_linear (ContinuousLinearMap.proj i)
      (fun v hv => (norm_le_pi_norm v i).trans ((mem_elbow.mp hv).trans hr))
  have pos := mul_pos (show (0 : 𝓡) < 2 by norm_num) hq
  have r := ((JetBound.const 2).mul (proj 0 le_rfl h₀.1)).csqrt pos (norm_mul ..).ge
  have c := proj 1 h₁ (by trop [])
  have size : ‖csqrt (2 * q 0)‖ * 1 ≤ pr 300 := by
    rw [norm_csqrt pos.le]
    trop [h₀.2]
  refine JetBound.pi (Real.exp_pos _).le fun i => ?_
  fin_cases i
  · exact (r.mul (c.ccos le_rfl)).mono size
  · exact (r.mul (c.csin le_rfl)).mono size
  · exact (proj 2 h₂ (by trop [])).mono (by trop [])

/-- Local chart certificate with two footprints; see also `left` and `vol`. -/
structure Patch (x : AsymptoticVector3) (a : 𝓡) : Prop where
  front : ∀ y ∈ ball x (pr 290)⁻¹, y ∈ sector a ∧ y ∈ zone
  jet : ∀ y ∈ ball x (pr 290)⁻¹, JetBound elbow (polar a) y (pr 300)
  back : RegularOn toCart (ball (polar a x) (pr 303)⁻¹)
  jet' : ∀ q ∈ ball (polar a x) (pr 303)⁻¹, JetBound elbow toCart q (pr 300)
  right : ∀ q ∈ ball (polar a x) (pr 303)⁻¹, polar a (toCart q) = q

omit p [Separated p] in
private lemma small {y r} (hy : y ∈ ball x r) (j) : ‖y j - x j‖ < r :=
  (norm_le_pi_norm (y - x) j).trans_lt (mem_ball_iff_norm.mp hy)

private lemma lip {r} {f : AsymptoticVector3 → AsymptoticVector3} (h : RegularOn f (ball x r))
    (hj : ∀ y ∈ ball x r, JetBound elbow f y (pr 300)) {y} (hy : y ∈ ball x r) :
    ‖f y - f x‖ ≤ ‖y - x‖ * pr 301 :=
  (h.lip_of_cjet isOpen_ball (fun _ => seg_ball hy) (inv_pos.mpr (Real.exp_pos _)) hj).trans
    (by trop [])

lemma patch (h : Inner x a) (height : ‖x 2‖ ≤ pr 290) : Patch x a := by
  have front : ∀ y ∈ ball x (pr 290)⁻¹, y ∈ sector a ∧ y ∈ zone := by
    intro y hy
    rw [mem_ball_iff_norm] at hy
    exact ⟨h.halo hy, zone_near h.memZone hy⟩
  have jet := fun y hy => polar_jet (front y hy).1 (front y hy).2 h.bound
    (by trop [height, small hy 2])
  let B := ball (polar a x) (pr 303)⁻¹
  have back (q) (hq : q ∈ B) : 0 < q 0 ∧ JetBound elbow toCart q (pr 300) := by
    have s : (pr 291)⁻¹ ≤ ‖rad x‖ ∧ ‖rad x‖ ≤ pr 291 := by
      constructor <;> trop [norm_rad x, h.memZone.1, h.memZone.2]
    have s₀ : ‖q 0 - rad x‖ < _ := small hq 0
    have s₁ : ‖q 1 - arg a x‖ < _ := small hq 1
    have s₂ : ‖q 2 - x 2‖ < _ := small hq 2
    have pos : 0 < q 0 := col_pos (rad_pos h.memZone).le (by trop [s, s₀])
    exact ⟨pos, cart_jet pos ⟨by trop [s, s₀], by trop [s, s₀]⟩
      (by trop [arg_bound h.bound x, s₁]) (by trop [height, s₂])⟩
  have reg := cart_reg B (fun q hq => (back q hq).1)
  have jet' := fun q hq => (back q hq).2
  refine ⟨front, jet, reg, jet', ?_⟩
  intro q hq
  have d : ‖q - polar a x‖ < (pr 303)⁻¹ := mem_ball_iff_norm.mp hq
  have s := lip reg jet' hq
  rw [left h.mem] at s
  have near : toCart q ∈ ball x (pr 290)⁻¹ := by
    rw [mem_ball_iff_norm]; trop [s, d]
  have g := lip ((regular a).mono (fun y hy => (front y hy).1)) jet near
  have g' : ‖q - polar a (toCart q)‖ < 1 := by
    rw [← sub_sub_sub_cancel_right q (polar a (toCart q)) (polar a x)]
    trop [g, d, s]
  have r := toCart_rad (back q hq).1
  have i := angle_diff (front _ near).1 r.symm rfl
  have sm : ‖q 1 - arg a (toCart q)‖ < 1 := (norm_le_pi_norm _ 1).trans_lt g'
  ext j
  fin_cases j
  · exact r
  · change arg a (toCart q) = q 1
    by_contra ne
    trop [sm, norm_cpi, one_le_norm_int i
      (div_ne_zero (sub_ne_zero_of_ne (Ne.symm ne)) (mul_ne_zero two_ne_zero cpi_ne_zero))]
  · rfl

end Arg
end Polar
end PressureFeedback.PolarPhase

end

end OAI.MathematicalPhysics.NavierStokes
