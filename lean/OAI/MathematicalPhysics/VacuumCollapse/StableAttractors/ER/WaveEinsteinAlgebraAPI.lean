module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Weight

-- internal

/-!
# Algebra of the reduced Einstein equations

Pointwise identities on jets.

* `Raw`: contractions, tension and conversion between wave and stress
  (`reduced_eq_stress`). A key calculation is identifying **all** terms
  with one derivative on the unknown in the linearization; here done
  in the stronger form of an exact difference (`low_dP`).
* `Inp`: variations, including `linF_decomp` giving the linearization with
  the first- and second-order terms explicit; scaling.
* Specialization with the genuine metric inverse; `accel` conversions
  on fields.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped PolyRel.Tactic Tensor Weight

variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace Raw

/-! ## Tensor algebra -/

variable {g u : Ten R}

section
omit [Algebra ℚ R]

lemma IsInv.symm (hu : IsInv g u) : IsInv u g := /-impl-/ by
  intro i j
  rw [show (if i = j then 1 else 0 : R) = (if j = i then 1 else 0) by simp [eq_comm]]
  rw [← hu j i]
  apply Finset.sum_congr rfl
  intro k _
  rw [unpack_swap u, unpack_swap g, mul_comm]

lemma IsInv.mv_mv (hu : IsInv g u) (v : Four R) : mv g (mv u v) = v := /-impl-/ by
  ext i
  simp only [mv, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, fun j => hu i j]
  simp

lemma IsInv.unique {u' : Ten R} (hu : IsInv g u) (hu' : IsInv g u') : u = u' := /-impl-/ by
  apply ext_ten
  intro i j
  let v k : R := if k = j then 1 else 0
  have : mv u v = mv u' v :=
    calc
      _ = mv u (mv g (mv u' v)) := by rw [hu'.mv_mv]
      _ = _ := hu.symm.mv_mv _
  simpa [v, mv] using congrFun this i

lemma bil_comm (g : Ten R) (v w : Four R) : bil g v w = bil g w v := /-impl-/ by
  unfold bil
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [unpack_swap]
  ring

lemma dot_mv (g : Ten R) (v w : Four R) : v ⬝ᵥ mv g w = bil g v w := /-impl-/ by
  simp [dotProduct, mv, bil, Finset.mul_sum, mul_assoc, mul_left_comm]

end

variable (u) in
lemma raiseBoth_pair (h : Ten R) (i j : Fin 4) :
    raiseBoth u h s(i, j) =
      ∑ k, ∑ l, unpack u i k * unpack u j l * unpack h k l := /-impl-/ by
  ein_tensor [raiseBoth]

lemma IsInv.rev_rev (hu : IsInv g u) (h : Ten R) : rev g u (rev g u h) = h := /-impl-/ by
  ein_tensor [rev, tr] with [hu]

lemma IsInv.withVar (hu : IsInv g u) (h : Ten R) :
    IsInv (withVar g h) (withU u h) := /-impl-/ by
  intro i j
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum, apply_ite TrivSqZeroExt.fst]
    exact hu _ _
  · rw [apply_ite TrivSqZeroExt.snd]
    ein_dual [withU, raiseBoth_pair, ite_self] with [hu]

set_option backward.isDefEq.respectTransparency.types false in
lemma mul_withR (u : Ten R) {r : R} (hr : unpack u 0 0 * r = 1) (h : Ten R) :
    unpack (withU u h) 0 0 * withR u r h = 1 := /-impl-/ by
  apply TrivSqZeroExt.ext
  · exact hr
  · ein_dual [withU, withR] with [hr]

variable (g u) in
lemma rev_linear : IsLinearMap R (rev g u) := /-impl-/ by
  polylinear

lemma pair_comm (u h k : Ten R) : pair u h k = pair u k h := /-impl-/ by
  ein_tensor [pair, tr, raiseBoth_pair]

lemma deWitt_comm (u h k : Ten R) : deWitt u h k = deWitt u k h := /-impl-/ by
  unfold deWitt
  rw [pair_comm]
  ring

lemma deWitt_symMul (u : Ten R) (ξ a : Four R) (h : Ten R) :
    deWitt u h (symMul ξ a) = bil u (symC u ξ h) a := /-impl-/ by
  ein_tensor [deWitt, pair, tr, raiseBoth_pair, symMul, bil, symC, mv]

/-! ## Connection and tension -/

section
variable (u) (p q : Four (Ten R))

lemma gamma_pair (k i j : Fin 4) :
    gamma u p k s(i, j) = half * ∑ l, unpack u k l *
      (unpack (p i) j l + unpack (p j) i l - unpack (p l) i j) := /-impl-/ by
  ein_tensor [gamma]

lemma gamma_add : gamma u (p+q) = gamma u p + gamma u q := /-impl-/ by
  ein_tensor [gamma_pair]

lemma lorenz_add : lorenz u (p+q) = lorenz u p + lorenz u q := /-impl-/ by
  ein_tensor [lorenz]

variable {u} (hu : IsInv g u)
include hu

/-- Metric compatibility. -/
lemma IsInv.compat (k i j : Fin 4) :
    unpack (p k) i j = (∑ l, unpack g i l * unpack (gamma u p l) k j) +
      ∑ l, unpack g j l * unpack (gamma u p l) k i := /-impl-/ by
  ein_tensor [gamma_pair] with [hu]

lemma IsInv.lorenz_eq : lorenz u p = mv g (fun k => tr u (gamma u p k)) := /-impl-/ by
  ein_tensor [lorenz, mv, tr, gamma_pair] with [hu]

end

lemma trConn_C (hu : IsInv g u) (p : Four (Ten R)) (a : Aux R) (k : Fin 4) :
    trConn u a (C g u p a) k = tr u (gamma u (physD g p (z a)) k) := /-impl-/ by
  rw [C, hu.lorenz_eq]
  ein_tensor [trConn, gSource, mv] with [hu]

lemma C_expand (hu : IsInv g u) (p : Four (Ten R)) (a : Aux R) :
    C g u p a = lorenz u p + gSource g u a - (2 : R) • z a := /-impl-/ by
  ein_tensor [C, lorenz, physD] with [hu]

lemma C_add_channel (hu : IsInv g u) (p : Four (Ten R)) (a : Aux R) {d : Aux R}
    (hc : conn d = 0) (ht : T d = 0) :
    C g u p (a + d) = C g u p a + (b d - (2 : R) • z d) := /-impl-/ by
  have hh : gSourceUpper u (a+d) = gSourceUpper u a := by
    ein_tensor [gSourceUpper, tr, conn, T] with [hc, ht]
  rw [C_expand hu, C_expand hu, gSource, gSource, hh]
  ein_tensor [b, z]

lemma C_add_inputs (g u : Ten R) (p q : Four (Ten R)) (a d : Aux R) :
    C g u (p+q) (a+d) = C g u p a + C g u q d := /-impl-/ by
  have h : IsLinearMap R (fun x : Four (Ten R) × Aux R => C g u x.1 x.2) := by
    polylinear
  exact h.map_add (p, a) (q, d)

lemma C_add_p (g u : Ten R) (p q : Four (Ten R)) (a : Aux R) :
    C g u (p+q) a = lorenz u q + C g u p a := /-impl-/ by
  unfold C
  rw [show physD g (p+q) (z a) =
    physD g p (z a) + q by ein_tensor [physD],
    lorenz_add, add_comm _ (lorenz _ q), add_assoc]

/-! ## Relation between wave and stress -/

/-- Wave residual = −2 trace reversal of reduced stress. -/
lemma reduced_eq_stress (hu : IsInv g u) (p : Four (Ten R)) (q : Four (Four (Ten R)))
    (a : Aux R) (da : Four (Aux R)) (lam : R) (f : Ten R) :
    reduced g u p q a da lam f =
      (-2 : R) • rev g u (stress g u p q a da lam f) := /-impl-/ by
  -- Reverse again to cancel nested trace reversals;
  -- then the pure-gauge dLorenz terms cancel directly.
  rw [reduced, low, stress, B, einPhys]
  simp only [(rev_linear g u).map_add, (rev_linear g u).map_sub, hu.rev_rev]
  ein_tensor [ricPhys, ric, dC, wave]

section
variable {r : R}

lemma stressToF_left (hu : IsInv g u) (hr : unpack u 0 0 * r = 1) (f : Ten R) :
    FToStress g u (stressToF g u r f) = f := /-impl-/ by
  rw [FToStress, stressToF, (rev_linear g u).map_smul, hu.rev_rev]
  ein_tensor with [hr]

lemma stressToF_right (hu : IsInv g u) (hr : unpack u 0 0 * r = 1) (h : Ten R) :
    stressToF g u r (FToStress g u h) = h := /-impl-/ by
  rw [stressToF, FToStress, (rev_linear g u).map_smul, hu.rev_rev]
  ein_tensor with [hr]

variable (g u r)

lemma stressToF_linear : IsLinearMap R (stressToF g u r) := /-impl-/ by
  unfold stressToF; polylinear

lemma FToStress_linear : IsLinearMap R (FToStress g u) := /-impl-/ by
  unfold FToStress; polylinear

end

/-! ## The first-order coefficient -/

section
variable (g u) (p : Four (Ten R)) (a : Aux R) (da : Four (Aux R))
  (w : Four R) (dw : Four (Four R))

lemma eFirst_linear : IsLinearMap R (eFirst g u p a) := /-impl-/ by
  polylinear

lemma xFirst_linear : IsLinearMap R (xFirst u a w) := /-impl-/ by
  polylinear

lemma xPot_linear : IsLinearMap R (xPot u a da dw) := /-impl-/ by
  polylinear

lemma cFirst_linear : IsLinearMap R (cFirst g u a w) := /-impl-/ by
  polylinear

lemma cPot_linear : IsLinearMap R (cPot g u p a da) := /-impl-/ by
  polylinear

end

section
variable (p q : Four (Ten R)) (hu : IsInv g u)
include hu

/-- Cross term in the harmonic quadratic, written using physical box
first terms (at trivial scale) and the algebraic metric correction. -/
lemma quadratic_cross :
    let G := gamma u p
    let corr := fun i =>
      mv (q i) (fun k => tr u (G k)) -
      mv g (fun k => tr (raiseBoth u (q i)) (G k))
    (-2 : R) • (quadratic u (p+q) - quadratic u p - quadratic u q) =
      boxFirst u 0 G q +
        (2 : R) • ((∑ k, lorenz u q k • G k) + pack corr) := /-impl-/ by
  -- Expand the q connection but keep the p connection opaque;
  -- trade p and its harmonic trace for the connection.
  ein_tensor [quadratic, gamma_add, lorenz_add, boxFirst, mv, tr, raiseBoth_pair]
    with [gamma_pair u q, hu.compat p, hu.lorenz_eq p, hu]

end

/-- Varying just p gives the first-order coefficient times the increment,
modulo the harmonic quadratic in the increment. -/
lemma low_dP (hu : IsInv g u) (p : Four (Ten R))
    (a : Aux R) (da : Four (Aux R)) (lam : R) (f : Ten R)
    (dh : Four (Ten R)) :
    low g u (p + dh) a da lam f = low g u p a da lam f +
      eFirst g u p a dh - (2 : R) • quadratic u dh := /-impl-/ by
  have hp : physD g (p+dh) (z a) = physD g p (z a) + dh := by
    ein_tensor [physD]
  have hc : C g u (p+dh) a = C g u p a + lorenz u dh := by
    rw [C_add_p, add_comm]
  have hr (w c d : Four R) (m : Ten R) :
      rev g u (symMul w (c+d) + m - f) =
        rev g u (symMul w c + m - f) + rev g u (symMul w d) := by
    rw [← (rev_linear g u).map_add]
    congr 1
    ein_tensor [symMul]
  -- Account for the additional first-order term from differentiating scale.
  have hb (G : Four (Ten R)) (dz : Four (Four R)) :
      boxFirst u (z a) G dh =
        boxFirst u 0 G dh +
        (wave u (physDDlow g (p+dh) (z a) dz) -
          wave u (physDDlow g p (z a) dz)) := by
    ein_tensor [boxFirst, wave, physDDlow, hp]
  dsimp only [low, eFirst]
  rw [hp, hc, hr, hb _ (fun i => z (da i))]
  -- Use quadratic_cross as a relation; the dGSource difference
  -- combines with this cross term to give the correction in eFirst.
  ein_tensor [dGSource, correction, mv, tr, raiseBoth_pair]
    with [quadratic_cross (physD g p (z a)) dh hu]

section
variable (p : Four (Ten R)) (q : Four (Four (Ten R))) (a : Aux R)
    (da : Four (Aux R)) (lam : R) (f : Ten R)

lemma reduced_add_pq (hu : IsInv g u)
    (dp : Four (Ten R)) (dq : Four (Four (Ten R))) :
    reduced g u (p+dp) (q+dq) a da lam f =
      (wave u dq + eFirst g u p a dp - (2 : R) • quadratic u dp) +
      reduced g u p q a da lam f := /-impl-/ by
  unfold reduced
  rw [low_dP hu]
  ein_tensor [wave]

variable (g u) in
lemma reduced_add_f (df : Ten R) :
    reduced g u p q a da lam (f+df) =
      reduced g u p q a da lam f + (2 : R) • rev g u df := /-impl-/ by
  unfold reduced low
  rw [← sub_sub, (rev_linear g u).map_sub]
  ein_tensor

end

end Raw

open Raw DualNumber TrivSqZeroExt

omit [Algebra ℚ R] in
lemma getVar_add {ι : Type*} (a b : ι → R[ε]) :
    getVar (a+b) = getVar a + getVar b := /-impl-/
  rfl

lemma Raw.var_stressToF (g u : Ten R) (r : R) (h w d : Ten R) :
    getVar (stressToF (withVar g h) (withU u h) (withR u r h) (withVar w d)) =
      stressToF g u r d + dStressToF g u r h w := /-impl-/ by
  -- Split the dual-number stress into variation and base.
  have e : withVar w d = (fun i => inr (d i)) + withVar w 0 := by
    funext i
    exact TrivSqZeroExt.ext (zero_add _).symm (add_zero _).symm
  rw [e, (stressToF_linear ..).map_add, getVar_add]
  apply congrArg (· + dStressToF g u r h w)
  -- On the variation, only base coefficients act: higher weights
  -- vanish. `lead` formalizes this leading-coefficient arithmetic.
  unfold stressToF
  apply Weight.lead_getVar
  poly_lead <;> rfl

namespace Inp

/-! ## Linearity in increments -/

section
variable (j : Inp R) (u : Ten R) (r : R)

lemma linF_linear : IsLinearMap R (j.linF u r) := /-impl-/ by
  polylinear

lemma linC_linear : IsLinearMap R (j.linC u) := /-impl-/ by
  polylinear

lemma linStress_linear : IsLinearMap R (j.linStress u) := /-impl-/ by
  polylinear

lemma linEin_linear : IsLinearMap R (j.linEin u) := /-impl-/ by
  polylinear

lemma linReduced_linear : IsLinearMap R (j.linReduced u) := /-impl-/ by
  polylinear

end

/-! ## Stress and acceleration -/

section
variable {j : Inp R} {u : Ten R} {r : R}

lemma F_eq (hu : IsInv j.g u) (r : R) :
    j.F u r = stressToF j.g u r (j.stress u) := /-impl-/ by
  unfold F reduced
  rw [reduced_eq_stress hu, smul_smul, mul_comm]
  rfl

lemma F_zero_iff (hu : IsInv j.g u) (hr : unpack u 0 0 * r = 1) :
    j.F u r = 0 ↔ j.stress u = 0 := /-impl-/ by
  rw [F_eq hu]
  constructor
  · intro hs
    rw [← stressToF_left hu hr (j.stress u), hs]
    exact (FToStress_linear ..).map_zero
  · intro hs
    rw [hs]
    exact (stressToF_linear ..).map_zero

/-- Varying the conversion. -/
lemma linF_eq (hu : IsInv j.g u) (r : R) (δ : Inp R) :
    j.linF u r δ = stressToF j.g u r (j.linStress u δ) +
      dStressToF j.g u r δ.g (j.stress u) := /-impl-/ by
  have h : stress (withVar j δ) (withU u δ.g) =
      withVar (j.stress u) (j.linStress u δ) := by
    funext i
    refine TrivSqZeroExt.ext ?_ rfl
    change _ = j.stress u i
    polyfst
  rw [linF, F_eq (j := withVar j δ) (hu.withVar δ.g), h]
  exact var_stressToF ..

lemma linF_eq_of_solution (hu : IsInv j.g u) (hr : unpack u 0 0 * r = 1)
    (hs : j.F u r = 0) (δ : Inp R) :
    j.linF u r δ = stressToF j.g u r (j.linStress u δ) := /-impl-/ by
  rw [linF_eq hu, (F_zero_iff hu hr).mp hs, dStressToF,
    show withVar (0 : Ten R) 0 = 0 from rfl, (stressToF_linear ..).map_zero]
  exact add_zero _

/-! ## Principal parts

`linF_decomp` separates the dependence of `linF` on variations of p
and q (metric derivatives); `linC_decomp` likewise. We also give
variations in just a single field: f (for stress source), a (for
gauge), q (even without an inverse metric pair).

Trick: split off a variation in the input to the raw formula, then
throughout that increment use leading-coefficient arithmetic, counting
the variation with weight 1.
-/

/-- Split off derivative terms, exhibiting `eFirst` as coefficient. -/
lemma linF_decomp (hu : IsInv j.g u) (r : R) (δ : Inp R) :
    j.linF u r δ =
      r • (wave u δ.q + eFirst j.g u j.p j.a δ.p) +
      j.linF u r (mk δ.g 0 0 δ.data) := /-impl-/ by
  let J := withVar j (mk δ.g 0 0 δ.data)
  let dp : Four (Ten R[ε]) := fun k i => inr (δ.p k i)
  let dq : Four (Four (Ten R[ε])) := fun k l i => inr (δ.q k l i)
  -- J contains everything except those terms.
  have hp : p (withVar j δ) = p J + dp := by
    funext k i
    exact (inl_fst_add_inr_snd_eq _).symm
  have hq : q (withVar j δ) = q J + dq := by
    funext k l i
    exact (inl_fst_add_inr_snd_eq _).symm
  have h0 : quadratic (withU u δ.g) dp = 0 := by
    funext i
    apply Weight.lead_zero (quadratic u δ.p i)
    unfold dp
    poly_lead
    rfl
  have hu' : IsInv (g (withVar j δ)) (withU u δ.g) := hu.withVar δ.g
  rw [linF, F, reduced, hp, hq, reduced_add_pq (hu := hu'), h0,
    smul_zero, sub_zero, smul_add, getVar_add]
  apply congrArg (· + j.linF u r (mk δ.g 0 0 δ.data))
  -- It remains to compute the (weight 1) dp, dq contribution.
  apply Weight.lead_getVar
  unfold dp dq
  poly_lead <;> rfl

end

lemma linF_f (j : Inp R) (u : Ten R) (r : R) (f : Ten R) :
    j.linF u r (mk 0 0 0 (Data.mk 0 0 0 f)) = -stressToF j.g u r f := /-impl-/ by
  let df : Ten R[ε] := fun i => inr (f i)
  let J := withVar j 0
  let K := withVar j (mk 0 0 0 (Data.mk 0 0 0 f))
  have hf : Inp.f K = Inp.f J + df := by
    funext i
    exact (inl_fst_add_inr_snd_eq _).symm
  rw [linF, F, reduced, hf, reduced_add_f, smul_add, getVar_add]
  change j.linF u r 0 + _ = _
  rw [(j.linF_linear u r).map_zero, zero_add]
  have ht : -stressToF j.g u r f = r • (2 : R) • rev j.g u f := by
    ein_tensor [stressToF]
  rw [ht]
  apply Weight.lead_getVar
  unfold df
  poly_lead <;> rfl

lemma linC_decomp (j : Inp R) (u : Ten R) (δ : Inp R) :
    j.linC u δ =
      lorenz u δ.p + j.linC u (mk δ.g 0 0 δ.data) := /-impl-/ by
  let J := withVar j (mk δ.g 0 0 δ.data)
  let dp : Four (Ten R[ε]) := fun k i => inr (δ.p k i)
  have hp : p (withVar j δ) = p J + dp := by
    funext k i
    exact (inl_fst_add_inr_snd_eq _).symm
  rw [linC, C, hp, Raw.C_add_p, getVar_add]
  apply congrArg (· + j.linC u (mk δ.g 0 0 δ.data))
  apply Weight.lead_getVar
  unfold dp
  poly_lead
  rfl

lemma linC_a (j : Inp R) (u : Ten R) (a : Aux R) :
    j.linC u (mk 0 0 0 (Data.mk a 0 0 0)) = Raw.C j.g u 0 a := /-impl-/ by
  let da : Aux R[ε] := fun i => inr (a i)
  let J := withVar j 0
  let K := withVar j (mk 0 0 0 (Data.mk a 0 0 0))
  have ha : Inp.a K = Inp.a J + da := by
    funext i
    exact (inl_fst_add_inr_snd_eq _).symm
  have hp : p K = p J + 0 := (add_zero _).symm
  rw [linC, C, ha, hp, Raw.C_add_inputs, getVar_add]
  change j.linC u 0 + _ = _
  rw [(j.linC_linear u).map_zero, zero_add]
  apply Weight.lead_getVar
  unfold da
  poly_lead <;> rfl

lemma F_add_q (j : Inp R) (u : Ten R) (r : R) (q : Four (Four (Ten R))) :
    F (j + mk 0 0 q 0) u r = j.F u r + r • wave u q := /-impl-/ by
  have h : j + mk 0 0 q 0 = mk j.g j.p (j.q + q) j.data := by
    funext i
    cases i with
    | q => rfl
    | _ => exact add_zero _
  rw [h]
  unfold F reduced
  change r • Raw.reduced j.g u j.p (j.q + q) j.a j.da j.lam j.f = _
  ein_tensor [Raw.reduced, wave]

lemma linF_add_q (j : Inp R) (u : Ten R) (r : R) (δ : Inp R)
    (q : Four (Four (Ten R))) :
    j.linF u r (δ + mk 0 0 q 0) = j.linF u r δ + r • wave u q := /-impl-/ by
  let dq : Four (Four (Ten R[ε])) := fun k l i => inr (q k l i)
  have h : withVar j (δ + mk 0 0 q 0) = withVar j δ + mk 0 0 dq 0 := by
    funext i
    cases i <;> exact TrivSqZeroExt.ext (add_zero _).symm rfl
  have hg : (δ + mk 0 0 q 0).g = δ.g := add_zero _
  rw [linF, h, hg, F_add_q, getVar_add]
  apply congrArg (j.linF u r δ + ·)
  apply Weight.lead_getVar
  unfold dq
  poly_lead <;> rfl

/-! ## Scaling -/

section
variable (j : Inp R) (u : Ten R) (r : R) (δ : Inp R) (s : R)

omit [Algebra ℚ R] in
lemma scale_g : (j.scale s).g = j.g := /-impl-/ by
  funext i
  exact show s^0 * j.g i = j.g i by rw [pow_zero, one_mul]

lemma F_scale :
    (j.scale s).F u r = (s^2) • j.F u r := /-impl-/ by
  apply Weight.smul2; poly_scaling

lemma linF_scale :
    (j.scale s).linF u r (δ.scale s) = (s^2) • j.linF u r δ := /-impl-/ by
  apply Weight.smul2; poly_scaling

lemma C_scale :
    (j.scale s).C u = s • j.C u := /-impl-/ by
  apply Weight.smul1; poly_scaling

lemma linC_scale :
    (j.scale s).linC u (δ.scale s) = s • j.linC u δ := /-impl-/ by
  apply Weight.smul1; poly_scaling

lemma stress_scale :
    (j.scale s).stress u = (s^2) • j.stress u := /-impl-/ by
  apply Weight.smul2; poly_scaling

lemma linStress_scale :
    (j.scale s).linStress u (δ.scale s) = (s^2) • j.linStress u δ := /-impl-/ by
  apply Weight.smul2; poly_scaling

lemma ein_scale :
    (j.scale s).ein u = (s^2) • j.ein u := /-impl-/ by
  apply Weight.smul2; poly_scaling

lemma linEin_scale :
    (j.scale s).linEin u (δ.scale s) = (s^2) • j.linEin u δ := /-impl-/ by
  apply Weight.smul2; poly_scaling

lemma reduced_scale :
    (j.scale s).reduced u = (s^2) • j.reduced u := /-impl-/ by
  apply Weight.smul2; poly_scaling

lemma linReduced_scale :
    (j.scale s).linReduced u (δ.scale s) = (s^2) • j.linReduced u δ := /-impl-/ by
  apply Weight.smul2; poly_scaling

end
end Inp

/-! ## Concrete conversions -/

lemma invTen_unpack (g : Ten ℝ) : unpack (invTen g) = Mat.inv (unpack g) := /-impl-/
  unpack_pack_eq (Mat.Symm.inv (unpack_swap g))

lemma invTen_isInv {g : Ten ℝ} (hg : Mat.det (unpack g) ≠ 0) :
    IsInv g (invTen g) := /-impl-/ by
  intro i j
  rw [invTen_unpack]
  exact Mat.mm_inv_sum hg i j

lemma invTen_isInv_temporal {g : Ten ℝ} (hg : Temporal (unpack g)) :
    IsInv g (invTen g) := /-impl-/
  invTen_isInv hg.lorentz.det

lemma mul_normalizer {g : Ten ℝ} (hg : Temporal (unpack g)) :
    unpack (invTen g) 0 0 * normalizer g = 1 := /-impl-/ by
  rw [normalizer, invTen_unpack]
  exact mul_inv_cancel₀ hg.inv_zero_neg.ne

lemma normalizer_neg {g : Ten ℝ} (hg : Temporal (unpack g)) :
    normalizer g < 0 := /-impl-/ by
  rw [normalizer, invTen_unpack]
  exact inv_neg''.mpr hg.inv_zero_neg

lemma normalizer_ne {g : Ten ℝ} (hg : Temporal (unpack g)) :
    normalizer g ≠ 0 := /-impl-/
  (normalizer_neg hg).ne

lemma density_pos {g : Ten ℝ} (hg : Mat.det (unpack g) ≠ 0) :
    0 < density g := /-impl-/
  Real.sqrt_pos.2 (abs_pos.mpr hg)

lemma unaccel_accel {g : Ten ℝ} (ht : Temporal (unpack g)) (f : Ten ℝ) :
    unaccel g (accel g f) = f := /-impl-/
  stressToF_left (invTen_isInv_temporal ht) (mul_normalizer ht) f

lemma accel_unaccel {g : Ten ℝ} (ht : Temporal (unpack g)) (f : Ten ℝ) :
    accel g (unaccel g f) = f := /-impl-/
  stressToF_right (invTen_isInv_temporal ht) (mul_normalizer ht) f

lemma accel_linear (g : Ten ℝ) : IsLinearMap ℝ (accel g) := /-impl-/
  stressToF_linear _ _ _

lemma unaccel_linear (g : Ten ℝ) : IsLinearMap ℝ (unaccel g) := /-impl-/
  FToStress_linear _ _

variable {g : TenF} {x : X 4}

namespace Frozen

lemma F_eq_accel (s : Frozen) (ht : Temporal (unpack (g x))) :
    s.F g x = accel (g x) (s.stress g x) := /-impl-/
  Inp.F_eq (j := s.input g x) (invTen_isInv_temporal ht) (normalizer (g x))

lemma F_zero_iff (s : Frozen) (ht : Temporal (unpack (g x))) :
    s.F g x = 0 ↔ s.stress g x = 0 := /-impl-/
  Inp.F_zero_iff (j := s.input g x) (invTen_isInv_temporal ht) (mul_normalizer ht)

lemma linF_eq_accel {s : Frozen} (ht : Temporal (unpack (g x)))
    (hs : s.F g x = 0) (h : TenF) :
    s.linF g h x = accel (g x) (s.linStress g h x) := /-impl-/
  Inp.linF_eq_of_solution (j := s.input g x)
    (invTen_isInv_temporal ht) (mul_normalizer ht) hs ((0 : Frozen).input h x)

end Frozen

namespace Law

lemma F_eq_accel (s : Law) (ht : Temporal (unpack (g x))) :
    s.F g x = accel (g x) (s.stress g x) := /-impl-/
  (s.freeze g).F_eq_accel ht

lemma F_zero_iff (s : Law) (ht : Temporal (unpack (g x))) :
    s.F g x = 0 ↔ s.stress g x = 0 := /-impl-/
  (s.freeze g).F_zero_iff ht

lemma linF_eq_accel {s : Law} (ht : Temporal (unpack (g x)))
    (hs : s.F g x = 0) (h : TenF) :
    s.linF g h x = accel (g x) (s.linStress g h x) := /-impl-/
  Inp.linF_eq_of_solution (j := (s.freeze g).input g x)
    (invTen_isInv_temporal ht) (mul_normalizer ht) hs ((s.varFreeze g h).input h x)

end Law

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
