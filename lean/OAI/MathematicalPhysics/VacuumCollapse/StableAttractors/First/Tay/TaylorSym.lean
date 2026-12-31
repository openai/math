module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Symbol algebra in frozen coefficients

We use the densitized contravariant symbol. A key algebraic calculation
(`diagonal` below) simultaneously gives formal symmetry through subprincipal
order — used to normalize the transport — and identifies the resonant response
of the quadratic interactions at the sum frequency zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped ER.Tensor Est

open ER ER.Raw
open Filter Topology

/-! ## Principal symbol as packed tensor -/

section
variable {g : Mat 4} (hg : g.IsMetric)
include hg

public lemma dsym_eq (ξ : X 4) (h : Mat 4) :
    dsym g ξ h =
      let u := invTen (pack g)
      Real.sqrt |g.det| • unpack (raiseBoth u (symEin (pack g) u ξ (pack h))) := /-impl-/ by
  let j := base g + acc ξ h
  have H : ∀ i, deg i ≤ 1 → base g i = j i := by
    rintro ⟨_|_|_, i, k⟩ <;> simp [j, deg, Dr.word, acc]
  have e := quasilinear (det_base hg) H
  rw [E_base, zero_sub, met_base hg.symm, show base g - j = -acc ξ h from by dsimp [j]; abel,
      (dE_linear _).map_neg, dE_base_acc (det_base hg), neg_neg] at e
  have m : ten j .val = pack g := by ein_tensor [ten, j, mat, acc, base]
  have n : met j = g := by rw [met, m, unpack_pack_sym, sym_eq hg.symm]
  have v : inv j = invTen (pack g) := by rw [inv, n, invTen, unpack_pack_sym, sym_eq hg.symm]
  have a : p1 j = 0 := by ein_tensor [p1, ten, mat, j, acc, base]
  have b : p2 j = fun i k => (ξ i * ξ k) • pack h := by
    ein_tensor [p2, ten, mat, j, acc, base]
  rw [← e]
  unfold E
  dsimp only
  rw [a, b, n, v, m, ric_symbol, ← neg_sub, Linear.map_neg (rev_linear (pack g) (invTen (pack g)))]
  ein_tensor [symEin, raiseBoth]

-- begin internal

omit hg in
lemma dot_raise (h : Mat 4) (u k : Ten ℝ) :
    dot h (unpack (raiseBoth u k)) = Raw.pair u (pack h) k := by
  rw [pair_comm]
  ein_tensor [dot, Raw.pair, tr]

omit hg in
lemma half_real : (half : ℝ) = 1/2 := by norm_num [half]

lemma up : unpack (pack g) = g := (unpack_pack_sym g).trans (sym_eq hg.symm)

lemma up_inv : unpack (invTen (pack g)) = g.inv := by rw [invTen_unpack, up hg]

lemma ui : IsInv (pack g) (invTen (pack g)) :=
  invTen_isInv (by rw [up hg]; exact hg.det)

-- end internal

public lemma dot_dsym_eq (ξ : X 4) (h k : Mat 4) :
    dot h (dsym g ξ k) =
      let u := invTen (pack g)
      Real.sqrt |g.det| *
        (ER.Raw.quad u ξ / 2 * deWitt u (pack h) (pack k)
          - bil u (symC u ξ (pack h)) (symC u ξ (pack k))) := /-impl-/ by
  rw [dsym_eq hg]
  dsimp only
  rw [(dot_linear₂ _).map_smul, smul_eq_mul, dot_raise, pair_symEin (ui hg), half_real]
  ring

public lemma dot_dsym (ξ : X 4) (h k : Mat 4) :
    dot h (dsym g ξ k) = dot k (dsym g ξ h) := /-impl-/ by
  rw [dot_dsym_eq hg, dot_dsym_eq hg]
  dsimp only
  rw [deWitt_comm, bil_comm]

omit hg in
public lemma lsym_eq (g : Mat 4) (ξ : X 4) (h : Mat 4) :
    lsym g ξ h =
    dsym g ξ h + unpack (symMul ξ (mv (pack h) ξ)) +
    (len ξ ^ 2) • skew h := /-impl-/ by
  rw [lsym, lin_eq, dsym, neg_add, add_assoc]
  congr 1
  rw [gc, gamma_zero, len_sq]
  ein_tensor [sym, skew, p2, ten, mat, expo, Dr.word, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, symMul, mv]

-- begin internal

omit hg in
lemma dot_lsym_eq (g h k : Mat 4) (ξ : X 4) :
    dot h (lsym g ξ k) =
    dot h (dsym g ξ k) + dotProduct (mv (pack h) ξ) (mv (pack k) ξ) +
      (len ξ ^ 2) * dot h (skew k) := by
  rw [lsym_eq, (dot_linear₂ _).map_add, (dot_linear₂ _).map_add,
    (dot_linear₂ _).map_smul, smul_eq_mul]
  congr 2
  ein_tensor [dot, symMul, mv, dotProduct]

-- end internal

public lemma dot_lsym (ξ : X 4) (h k : Mat 4) :
    dot h (lsym g ξ k) = dot k (lsym g ξ h) := /-impl-/ by
  rw [dot_lsym_eq, dot_lsym_eq, dot_dsym hg, dotProduct_comm,
    dot_skew h k, dot_comm (skew h)]

end

-- begin internal

/-! Frequency derivatives through polarization of `acc`. -/

section

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma polarized {f : V → W} {x v : V} (hf : DifferentiableAt ℝ f x)
    (h : ∀ t : ℝ, f (x + t • v) =
         f x + t • (f (x+v) - f x - f v) + t^2 • f v) :
    fderiv ℝ f x v = f (x+v) - f x - f v := by
  refine (der_line hf v).unique ?_
  simp_rw [h]
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const
    (f (x+v) - f x - f v)).const_add (f x)).fun_add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).smul_const (f v))

lemma via_acc (ξ η : X 4) (k : Mat 4)
    {f : X 4 → V} {l : Jt ℝ → V} (hl : Linear ℝ l)
    (h : ∀ y, f y = l (acc y k)) :
    fderiv ℝ f ξ η = f (η+ξ) - f η - f ξ := by
  have hf : DifferentiableAt ℝ f ξ := by
    rw [funext h]
    refine (hl.mk' _).toContinuousLinearMap.differentiableAt.comp _ ?_
    rw [differentiableAt_pi]
    rintro ⟨_|_|_, i, j⟩ <;> simp only [acc] <;> fun_prop
  rw [add_comm, sub_right_comm]
  apply polarized hf
  intro t
  rw [h, h, h, h, ← hl.map_sub, ← hl.map_sub, ← hl.map_smul, ← hl.map_smul,
    ← hl.map_add, ← hl.map_add]
  congr 1; funext ⟨d, i, j⟩; cases d <;> ein_tensor [acc]

end

lemma mv_add (h : Ten ℝ) (ξ η : X 4) :
    mv h (ξ+η) = mv h ξ + mv h η := by ein_tensor [mv]

lemma symC_add (u : Ten ℝ) (ξ η : X 4) (h : Ten ℝ) :
    symC u (ξ+η) h = symC u ξ h + symC u η h := by
  rw [symC, mv_add, mv_add]
  ein_tensor [symC]

lemma quad_add (u : Ten ℝ) (ξ η : X 4) :
    Raw.quad u (η+ξ) = Raw.quad u η + Raw.quad u ξ + 2 * bil u ξ η := by
  ein_tensor [Raw.quad, bil]

lemma bil_zero (u : Ten ℝ) : bil u 0 0 = 0 := by ein_tensor [bil]

-- end internal

section
variable {g : Mat 4} (hg : g.IsMetric)
include hg

/-- Test the ξ derivative on polarizations. The constraint (`ch`), Euclidean
gauge (`mh`) terms etc drop out; here we don't even need ξ null. -/
public lemma crossing {ξ : X 4} {h k : Mat 4}
    (ch : symC (invTen (pack g)) ξ (pack h) = 0)
    (ck : symC (invTen (pack g)) ξ (pack k) = 0)
    (mh : mv (pack h) ξ = 0) (mk : mv (pack k) ξ = 0)
    (hh : h.Symm) (η : X 4) :
    dot h (fderiv ℝ (fun y => lsym g y k) ξ η) =
      Real.sqrt |g.det| * g.inv.bil ξ η * deWitt (invTen (pack g)) (pack h) (pack k) := /-impl-/ by
  have hs : dot h (skew k) = 0 := by
    rw [dot_skew, skew, sym_eq hh, sub_self, (dot_linear₁ _).map_zero]
  have be : bil (invTen (pack g)) ξ η = g.inv.bil ξ η := by rw [bil, up_inv hg]; rfl
  rw [via_acc ξ η k (lin_linear 0 (base g)).neg
         (f := fun y => lsym g y k)
         (fun y => by rw [lin_base_acc (det_base hg), neg_neg]),
    (dot_linear₂ _).map_sub, (dot_linear₂ _).map_sub]
  simp only [dot_lsym_eq, dot_dsym_eq hg, quad_add, be, symC_add, ch, ck, bil_zero,
    hs, mv_add, mh, mk, add_zero, zero_dotProduct]
  ring

end

-- begin internal

/-! ## Metric derivative of paired principal symbol -/

lemma Linear.der {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {l : V → W} (hl : Linear ℝ l) {f : ℝ → V} {f' : V} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun y => l (f y)) (l f') t :=
  (hl.mk' _).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

section
variable {u : ℝ → Ten ℝ} {v : Ten ℝ} (hu : HasDerivAt u v 0)
include hu

lemma deWitt_der (h : Ten ℝ) :
    HasDerivAt (fun y => deWitt (u y) h h)
      (deWitt (u 0+v) h h - deWitt (u 0) h h - deWitt v h h) 0 := by
  have d : DifferentiableAt ℝ (fun x => deWitt x h h) (u 0) := by
    simp only [deWitt, Raw.pair, raiseBoth, tr, unpack, ER.Tensor.pack_apply_pair]
    fun_prop
  rw [← polarized d]
  · exact d.hasFDerivAt.comp_hasDerivAt 0 hu
  · ein_tensor [deWitt, Raw.pair, raiseBoth, tr]

lemma quad_der {c : ℝ → X 4} {c' : X 4} (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun y => Raw.quad (u y) (c y))
      (Raw.quad v (c 0) + 2 * bil (u 0) (c 0) c') 0 := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_pi.mp hu s(i, j)).fun_mul (hasDerivAt_pi.mp hc i)).fun_mul
        (hasDerivAt_pi.mp hc j)).congr_deriv ?_
  ein_tensor [Raw.quad, bil]

lemma psi_der (ξ : X 4) (h : Ten ℝ) :
    HasDerivAt (fun y => psi (u y) ξ h) (dPsi (u 0) v ξ h) 0 := by
  have c : Linear ℝ (fun x => symC x ξ h) := by
    constructor <;> ein_tensor [symC, mv, tr]
  have q : Linear ℝ (fun x => Raw.quad x ξ) := by constructor <;> ein_tensor [Raw.quad, bil]
  refine ((((q.der hu).const_mul half).fun_mul (deWitt_der hu h)).fun_sub
            (quad_der hu (c.der hu))).congr_deriv ?_
  unfold dPsi; ring

end

section
variable {g : Mat 4} (hg : g.IsMetric)
include hg

lemma dens_der (k : Mat 4) :
    HasDerivAt (fun t : ℝ => Mat.dens (g+t • sym k))
      (g.dens * half * tr (invTen (pack g)) (pack k)) 0 := by
  have d : CAt ⊤ (fun y => y) g := by est
  refine (der_line ((d.dens hg.det).diff le_top) (sym k)).congr_deriv ?_
  rw [Mat.fderiv_dens hg.det, ← up_inv hg]
  ein_tensor [sym, Mat.tr, Mat.mm, tr]

lemma inv_der (k : Mat 4) :
    HasDerivAt (fun t : ℝ => pack (Mat.inv (g+t • sym k)))
      (-raiseBoth (invTen (pack g)) (pack k)) 0 := by
  refine (pack_linear.der (der_line ((Mat.smoothAt_inv hg.det).diff le_top)
    (sym k))).congr_deriv ?_
  rw [Mat.fderiv_inv hg.det, Mat.dInv, ← up_inv hg]
  ein_tensor [sym, Mat.mm, raiseBoth]

end

/-- Variation of symbol with the metric. -/
def varSym (g k : Mat 4) (ξ : X 4) (h : Mat 4) : Mat 4 :=
  -(quad (base g) (base k) (acc ξ h) + quad (base g) (base k) (acc ξ h))

lemma dE_diff {j : Jt ℝ} (hj : (met j).det ≠ 0) (u : Jt ℝ) :
    DifferentiableAt ℝ (fun y => dE y u) j :=
  ((dE_smooth hj u).diff le_top).comp j (f := fun y => (y, u)) (by fun_prop)

lemma line_cont {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x v : V) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
  simpa [ContinuousAt] using (show ContinuousAt (fun t : ℝ => x + t • v) 0 from by fun_prop)

section
variable {g : Mat 4} (hg : g.IsMetric)
include hg

lemma dsym_der (k : Mat 4) (ξ : X 4) (h : Mat 4) :
    HasDerivAt (fun t : ℝ => dsym (g+t • k) ξ h) (varSym g k ξ h) 0 := by
  have m := det_base hg
  have d := der_line (dE_diff m (acc ξ h)) (base k)
  rw [fderiv_dE m, two_smul, cxj_real] at d
  refine d.neg.congr_of_eventuallyEq ?_
  filter_upwards [(line_cont (base g) (base k)).eventually (det_open m)] with t ht
  rw [← base_linear.map_smul, ← base_linear.map_add] at ht
  change _ = -dE _ _
  rw [← base_linear.map_smul, ← base_linear.map_add, dE_base_acc ht, neg_neg]

lemma lsym_der (k : Mat 4) (ξ : X 4) (h : Mat 4) :
    fderiv ℝ (fun y => lsym y ξ h) g k = varSym g k ξ h := by
  have d : DifferentiableAt ℝ (fun y => lsym y ξ h) g :=
    ((lsym_smooth (det_base hg) ξ h).diff le_top).comp g
      (f := fun y => (y, ξ, h)) (by fun_prop)
  apply (der_line d k).unique
  simp_rw [lsym_eq]
  exact ((dsym_der hg k ξ h).add_const _).add_const _

lemma pair_der (k : Mat 4) (ξ : X 4) (a b : Mat 4) :
    HasDerivAt (fun t : ℝ => dot a (dsym (g+t • sym k) ξ b))
      (dot a (varSym g k ξ b)) 0 := by
  have h := (dot_linear₂ a).der (dsym_der hg (sym k) ξ b)
  unfold varSym at h
  rw [← symj_base, quad_symj₁] at h
  exact h

lemma line_metric (k : Mat 4) :
    ∀ᶠ t : ℝ in 𝓝 0, Mat.IsMetric (g+t • sym k) := by
  filter_upwards [(line_cont g (sym k)).eventually
    (Mat.continuous_det.continuousAt.eventually_ne hg.det)]
    with t ht
  refine ⟨fun i j => ?_, ht⟩
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [hg.symm i j, sym_swap k i j]

lemma pair_symm (k : Mat 4) (ξ : X 4) (a b : Mat 4) :
    dot a (varSym g k ξ b) = dot b (varSym g k ξ a) := by
  refine (pair_der hg k ξ a b).unique ((pair_der hg k ξ b a).congr_of_eventuallyEq ?_)
  filter_upwards [line_metric hg k] with t ht using dot_dsym ht ξ a b

lemma psi_eq (ξ : X 4) (h : Mat 4) :
    dot h (dsym g ξ h) = g.dens * psi (pack g.inv) ξ (pack h) := by
  rw [dot_dsym_eq hg, psi, invTen, up hg]
  dsimp only [Mat.dens, Raw.quad]
  rw [half_real]
  ring

lemma pair_val (k : Mat 4) (ξ : X 4) (h : Mat 4) :
    dot h (varSym g k ξ h) =
      let u := invTen (pack g)
      g.dens * (dPsi u (-raiseBoth u (pack k)) ξ (pack h)
          + half * tr u (pack k) * psi u ξ (pack h)) := by
  apply (pair_der hg k ξ h h).unique
  have d := (dens_der hg k).fun_mul (psi_der (inv_der hg k) ξ (pack h))
  refine (d.congr_of_eventuallyEq (f₁ := fun t : ℝ => dot h (dsym (g+t • sym k) ξ h))
    ((line_metric hg k).mono fun _ ht => psi_eq ht ξ h)).congr_deriv ?_
  simp only [zero_smul, add_zero, invTen, up hg]
  ring

end

/-! ## First-jet terms are exactly quadratic -/

/-- Support in slots of one degree. -/
def Pure (u : Jt ℝ) (m : ℕ) : Prop := ∀ i, deg i ≠ m → u i = 0

lemma vel_pure (ξ : X 4) (h : Mat 4) : Pure (vel ξ h) 1 := by
  rintro ⟨_|_|_, i, j⟩ <;> simp [vel, deg, Dr.word]

lemma Pure.met {u : Jt ℝ} (hu : Pure u 1) : met u = 0 := by
  have h : mat u .val = 0 := by funext i j; exact hu _ (by simp [deg, Dr.word])
  rw [met_eq, h, sym_linear.map_zero]

section
variable {g u v : Jt ℝ} (hg : (met g).det ≠ 0) (hu : Pure u 1) (hv : Pure v 1)
include hg hu hv

-- Hessian of E w.r.t. velocities is independent of these velocities.
-- Integrate this twice (`dE_sub`, `E_sub`).

lemma quad_top : quad g u v = quad (base (met g)) u v := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : deg i = 1
  · by_cases hj : deg j = 1
    · rw [q_top hg (i := i) (j := j) (by omega)]
    · rw [hv j hj, mul_zero, zero_smul, zero_smul]
  · rw [hu i hi, zero_mul, zero_smul, zero_smul]

omit hg hv in
lemma met_line (t : ℝ) : met (g+t • u) = met g := by
  rw [met_linear.map_add, met_linear.map_smul, hu.met, smul_zero, add_zero]

lemma dE_sub : dE (g+u) v - dE g v = (2 : ℝ) • quad (base (met g)) u v := by
  suffices ∀ t : ℝ, HasDerivAt (fun r => dE (g+r • u) v)
      ((2 : ℝ) • quad (base (met g)) u v) t by simpa using jump this
  intro t
  have hd : (met (g+t • u)).det ≠ 0 := by rw [met_line hu]; exact hg
  refine ((dE_diff hd v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affine g u t)).congr_deriv ?_
  rw [fderiv_dE hd, cxj_real, quad_top hd hu hv, met_line hu]

omit hg hu hv in
lemma E_der {f : ℝ → Jt ℝ} {d : Jt ℝ} {t : ℝ} (h : HasDerivAt f d t)
    (hd : (met (f t)).det ≠ 0) : HasDerivAt (fun y => E (f y)) (dE (f t) d) t := by
  rw [← fderiv_E]
  exact ((E_smooth hd).diff le_top).hasFDerivAt.comp_hasDerivAt t h

lemma E_sub : E (g+u+v) - E (g+u) - E (g+v) + E g = (2 : ℝ) • quad (base (met g)) u v := by
  suffices ∀ t : ℝ, HasDerivAt (fun r => E (g+r • v+u) - E (g+r • v))
      ((2 : ℝ) • quad (base (met g)) u v) t by
    rw [← jump this, zero_smul, add_zero, one_smul, add_right_comm g u v]
    abel
  intro t
  have hd : (met (g+t • v)).det ≠ 0 := by rw [met_line hv]; exact hg
  have hd' : (met (g+t • v+u)).det ≠ 0 := by
    rw [met_linear.map_add, hu.met, add_zero]; exact hd
  refine ((E_der ((hasDerivAt_affine g v t).add_const u) hd').fun_sub
    (E_der (hasDerivAt_affine g v t) hd)).congr_deriv ?_
  rw [dE_sub hd hu hv, met_line hv]

end

lemma dE_vel {g : Jt ℝ} (hg : (met g).det ≠ 0) (ξ : X 4) (h : Mat 4) :
    dE g (vel ξ h) =
      ∑ i, (2 : ℝ) • quad (base (met g)) (vel (axis (X 4) i) (mat g (.one i))) (vel ξ h) := by
  -- Subtract the value at velocity sign-flip (where dE evaluates to
  -- the negative by scaling symmetry); use `dE_sub`.
  let p := fun i => vel (axis (X 4) i) (mat g (.one i))
  have e : g+(-2 : ℝ) • (∑ i, p i) = scale (-1) g := by
    funext ⟨d, i, j⟩
    cases d <;> simp [scale, deg, Dr.word, p, vel, mat, two_mul]
  have hp : Pure ((-2 : ℝ) • (∑ i, p i)) 1 := by
    intro i hi
    simp [p, vel_pure _ _ i hi]
  have s := dE_sub hg hp (vel_pure ξ h)
  have d := dE_scale hg (-1) (vel ξ h)
  rw [scale_vel, neg_one_smul, (dE_linear _).map_neg, neg_one_sq, one_smul, neg_eq_iff_eq_neg] at d
  rw [e, d, (quad_linear₁ _ _).map_smul, (quad_linear₁ _ _).map_sum] at s
  rw [← Finset.smul_sum]
  apply smul_right_injective _ (show (-2 : ℝ) ≠ 0 from by norm_num)
  beta_reduce
  rw [smul_comm (-2 : ℝ) (2 : ℝ), ← s]
  module

/-! ## Subprincipal identity

We test the velocity-velocity quadratic on two simple tensors `η⊗k`,
`ξ⊗h` and pair output with `h`. `Raw.subprincipal` is the polynomial
calculation: in our notation,

`2⟨h,Q(η⊗k,ξ⊗h)⟩ = -1/2 ∂η ⟨h, varSym(g,k,ξ,h)⟩`.
-/

section
variable {g : Mat 4} (hg : g.IsMetric)
include hg

lemma dot_E_vel {v : Jt ℝ} (hv : Pure v 1) (h : Mat 4) :
    dot h (E (base g + v)) =
      let u := invTen (pack g)
      g.dens * deWitt u (pack h) (Raw.ric u (p1 v) 0) := by
  have e₀ : ten (base g + v) .val = pack g := by
    unfold ten; congr 1; funext i j
    simp only [mat, Pi.add_apply, base, hv (.val, i, j) (by simp [deg, Dr.word]), add_zero]
  have e₁ : p1 (base g + v) = p1 v := by ein_tensor [p1, ten, mat, base]
  have e₂ : p2 (base g + v) = 0 := by
    funext i j
    ein_tensor [p2, ten, mat, base, hv (.mk (.two i j) _) (by simp [deg, Dr.word])]
  rw [E, inv, met, e₀, e₁, e₂]
  change dot h (_ • unpack (raiseBoth (invTen (pack g)) (rev _ (invTen (pack g)) _))) = _
  -- avoid changing u when rewriting density
  rw [(dot_linear₂ _).map_smul, dot_raise, pair_rev (ui hg)]
  congr 1
  rw [up hg]; rfl

def cross (g k : Mat 4) (η ξ : X 4) (h : Mat 4) : Mat 4 :=
  varSym g k (η + ξ) h - varSym g k η h - varSym g k ξ h

lemma diagonal (η ξ : X 4) (k h : Mat 4) :
    2 * dot h (quad (base g) (vel η k) (vel ξ h)) =
      -(1/2) * dot h (cross g k η ξ h) := by
  have vp : ∀ α a, p1 (vel α a) = fun i => α i • pack a := by
    ein_tensor [p1, ten, mat, vel]
  have va : p1 (vel η k + vel ξ h) = p1 (vel η k) + p1 (vel ξ h) := by
    ein_tensor [p1, ten, mat]
  have p := vel_pure η k
  have q := vel_pure ξ h
  have b : Pure (vel η k + vel ξ h) 1 := by
    intro i hi; rw [Pi.add_apply, p i hi, q i hi, add_zero]
  have e := E_sub (det_base hg) p q
  rw [met_base hg.symm, E_base, add_zero, add_assoc] at e
  rw [← smul_eq_mul, ← (dot_linear₂ _).map_smul, ← e, cross]
  simp only [(dot_linear₂ _).map_sub, pair_val hg, dot_E_vel hg b, dot_E_vel hg p,
    dot_E_vel hg q, va, vp]
  rw [← mul_sub, ← mul_sub, Raw.subprincipal, half_real]
  ring

omit hg in
lemma cross_add (g k : Mat 4) (η ξ : X 4) (a b : Mat 4) :
    cross g k η ξ (a+b) = cross g k η ξ a + cross g k η ξ b := by
  simp only [cross, varSym, (acc_linear _).map_add, (quad_linear₂ _ _).map_add]
  abel

lemma cross_symm (k : Mat 4) (η ξ : X 4) (a b : Mat 4) :
    dot b (cross g k η ξ a) = dot a (cross g k η ξ b) := by
  simp only [cross, (dot_linear₂ _).map_sub, pair_symm hg k _ b a]

lemma mixed (k : Mat 4) (η ξ : X 4) (a b : Mat 4) :
    2 * dot a (quad (base g) (vel η k) (vel ξ b)) +
    2 * dot b (quad (base g) (vel η k) (vel ξ a)) =
      -dot a (cross g k η ξ b) := by
  have e := diagonal hg η ξ k (a+b)
  simp only [(vel_linear _).map_add, (quad_linear₂ _ _).map_add,
    (dot_linear₁ _).map_add, (dot_linear₂ _).map_add, cross_add,
    cross_symm hg k η ξ a b] at e
  linear_combination e - diagonal hg η ξ k a - diagonal hg η ξ k b

omit hg in
lemma cross_der (g k : Mat 4) (η ξ : X 4) (h : Mat 4) :
    fderiv ℝ (fun y => varSym g k y h) ξ η = cross g k η ξ h := by
  unfold cross
  refine via_acc _ _ h ?_ (l := fun u =>
      -(quad (base g) (base k) u + quad (base g) (base k) u)) (fun _ => rfl)
  constructor
  · intros; rw [(quad_linear₂ _ _).map_add]; abel
  · intros; rw [(quad_linear₂ _ _).map_smul, smul_neg, smul_add]

end

-- end internal

/-- Subprincipal formal symmetry for the ungauged linearization.
On the RHS one can use the gauged principal symbol: gauge part is independent
of g so drops out when differentiated. -/
public lemma subprincipal {g : Jt ℝ} (hg : (met g).det ≠ 0) (ξ : X 4) (h k : Mat 4) :
    dot h (dE g (vel ξ k)) + dot k (dE g (vel ξ h)) =
      -dot h (∑ i, pd i (fun η =>
        fderiv ℝ (fun a => lsym a η k) (met g) (mat g (.one i))) ξ) := /-impl-/ by
  have m : (met g).IsMetric := ⟨met_symm _, hg⟩
  simp only [dE_vel hg, (dot_linear₂ _).map_sum, (dot_linear₂ _).map_smul, smul_eq_mul,
    ← Finset.sum_add_distrib, pd, lsym_der m, cross_der, mixed m, Finset.sum_neg_distrib]

section
variable {g : Mat 4} (hg : g.IsMetric)
include hg

-- begin internal

/-! ## Zero-output quadratic resonance -/

lemma sq_zero {m : ℕ} (hm : m ≠ 1) {u : Jt ℝ} (hu : Pure u m) :
    quad (base g) u u = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : deg i = m
  · by_cases hj : deg j = m
    · rw [cx_real, q_base_zero hg (by omega), smul_zero]
    · rw [hu j hj, mul_zero, zero_smul]
  · rw [hu i hi, zero_mul, zero_smul]

lemma qsym_diag (ξ : X 4) (h : Mat 4) :
    qsym g ξ h (-ξ) h =
      varSym g h ξ h + quad (base g) (vel ξ h) (vel ξ h) := by
  have v : vel (-ξ) h = -vel ξ h := by
    funext ⟨d, i, j⟩; cases d <;> simp [vel]
  have a : acc (-ξ) h = acc ξ h := by
    funext ⟨d, i, j⟩; cases d <;> simp [acc]
  have p : Pure (base h) 0 := by rintro ⟨_|_|_, i, j⟩ <;> simp [deg, Dr.word, base]
  have q : Pure (acc ξ h) 2 := by rintro ⟨_|_|_, i, j⟩ <;> simp [deg, Dr.word, acc]
  simp only [qsym, varSym, expo_eq, v, a, (quad_linear₁ _ _).map_add,
    (quad_linear₂ _ _).map_add, (quad_linear₂ _ _).map_neg,
    sq_zero hg (by decide) p, sq_zero hg (by decide) q]
  simp only [quad_comm (det_base hg)]
  abel

omit hg in
lemma cross_self (g k : Mat 4) (ξ : X 4) (h : Mat 4) :
    cross g k ξ ξ h = varSym g k ξ h + varSym g k ξ h := by
  have a : acc (ξ+ξ) h = (4 : ℝ) • acc ξ h := by
    funext ⟨d, i, j⟩; cases d <;> ein_tensor [acc]
  rw [cross]
  simp only [varSym, a, (quad_linear₂ _ _).map_smul]
  module

lemma qsym_pair (ξ : X 4) (h k : Mat 4) :
    dot k (qsym g ξ h (-ξ) h) = dot h (varSym g k ξ h) / 2 := by
  have m := mixed hg h ξ ξ k h
  have d := diagonal hg ξ ξ k h
  rw [cross_self, (dot_linear₂ _).map_add] at m d
  rw [quad_comm (det_base hg)] at d
  rw [qsym_diag hg, (dot_linear₂ _).map_add]
  linear_combination m / 2 - d / 2

omit hg in
lemma ext_dot {a b : Mat 4} (h : ∀ k, dot k a = dot k b) : a = b := by
  funext i j
  specialize h (fun x y => if x=i then if y=j then 1 else 0 else 0)
  simpa [dot, ite_mul, Finset.sum_ite_irrel] using h

omit hg in
lemma bil_zero_left (u : Ten ℝ) (v : X 4) : bil u 0 v = 0 := by ein_tensor [bil]

omit hg in
lemma quad_zero (u : Ten ℝ) : Raw.quad u 0 = 0 := bil_zero _

omit hg in
lemma quad_neg (u : Ten ℝ) (ξ : X 4) : Raw.quad (-u) ξ = -Raw.quad u ξ := by
  ein_tensor [Raw.quad, bil]

omit hg in
lemma dot_rank (k : Mat 4) (c : ℝ) (v : X 4) :
    dot k (fun i j => c * (v i * v j)) = c * Raw.quad (pack k) v := by
  ein_tensor [dot, Raw.quad, bil]

-- end internal

/-- Quadratic output at zero sum frequency, on constrained inputs
and null characteristic. A multiple of null dust. -/
public lemma qsym_null {ξ : X 4} {h : Mat 4}
    (hn : g.inv.bil ξ ξ = 0)
    (ch : symC (invTen (pack g)) ξ (pack h) = 0) :
    qsym g ξ h (-ξ) h =
      fun i j => -(Real.sqrt |g.det| / 4 * deWitt (invTen (pack g)) (pack h) (pack h)) *
        (g.inv.mv ξ i * g.inv.mv ξ j) := /-impl-/ by
  refine ext_dot fun k => ?_
  have n : Raw.quad (invTen (pack g)) ξ = 0 := by
    rw [Raw.quad, bil, up_inv hg]; exact hn
  have j : g.inv.mv ξ = mv (invTen (pack g)) ξ := by unfold mv; rw [up_inv hg]; rfl
  rw [qsym_pair hg, pair_val hg, dot_rank, j]
  simp only [dPsi, psi, n, ch, quad_zero, bil_zero_left, quad_neg, quad_raiseBoth,
    half_real, Mat.dens]
  ring

end

-- begin internal

/-! ## Linear changes of variables -/

def Lift (A : Mat 4) (j j' : Jt ℝ) : Prop :=
  ∃ f f' : X 4 → Mat 4, (∀ x, (f x).Symm) ∧ f' = pullMetric A.mv f ∧
    CAt 2 f 0 ∧ CAt 2 f' 0 ∧ j = jet 1 f 0 ∧ j' = jet 1 f' 0

section
variable {A : Mat 4} {j j' k k' : Jt ℝ}

lemma Lift.line (hj : Lift A j j') (hk : Lift A k k') (t : ℝ) :
    Lift A (j+t • k) (j'+t • k') := by
  obtain ⟨f, f', sf, ef, hf, hf', rfl, rfl⟩ := hj
  obtain ⟨g, g', sg, eg, hg, hg', rfl, rfl⟩ := hk
  refine ⟨f+t • g, f'+t • g', fun x => (sf x).add ((sg x).smul t), ?_,
    hf.add (hg.const_smul t), hf'.add (hg'.const_smul t), ?_, ?_⟩
  · funext x
    simp only [ef, eg, Pi.add_apply, Pi.smul_apply, pullMetric, Mat.add_pull, Mat.smul_pull]
  · rw [jet_add hf (v := t • g) (hg.const_smul t), jet_smul hg]
  · rw [jet_add hf' (v := t • g') (hg'.const_smul t), jet_smul hg']

lemma E_f_pair {f : X 4 → Mat 4} (hf : MetricAt 2 f 0) (v : Mat 4) :
    dot v (E (jet 1 f 0)) = (f 0).dens * (f 0).pair (ein f 0) v := by
  rw [E_jet hf, one_pow, one_mul]
  ein_tensor [dot, Mat.dens, Mat.pair, Mat.pull_apply]

variable (hA : A.det^2 = 1) (hj : Lift A j j') (hd : (met j).det ≠ 0)
include hA hj hd

lemma E_eq (v : Mat 4) : dot (v.pull A) (E j') = dot v (E j) := by
  have d : A.det ≠ 0 := by intro h; simp [h] at hA
  have hm : CAt 3 A.mv 0 := by est
  have n : (jac A.mv 0).det ≠ 0 := by rw [jac_mat]; exact d
  obtain ⟨f, _, sf, rfl, hf, _, rfl, rfl⟩ := hj
  rw [met_jet (sf _)] at hd
  have b : MetricAt 2 f 0 := ⟨hf, .of_forall sf, hd⟩
  have c : MetricAt 2 f (A.mv 0) := by simpa using b
  rw [E_f_pair b, E_f_pair (c.pull hm n), ein_pull c hm n,
    pullMetric, jac_mat, Mat.mv_zero, Mat.pair_pull _ _ _ d]
  rw [Mat.dens, Mat.det_pull, hA, mul_one]
  rfl

variable (hd' : (met j').det ≠ 0) (hk : Lift A k k')
include hd' hk

lemma dE_eq (v : Mat 4) :
    dot (v.pull A) (dE j' k') = dot v (dE j k) := by
  rw [← fderiv_E, ← fderiv_E]
  have a := (dot_linear₂ v).der (der_line ((E_smooth hd).diff le_top) k)
  have b := (dot_linear₂ (v.pull A)).der (der_line ((E_smooth hd').diff le_top) k')
  refine b.unique (a.congr_of_eventuallyEq ?_)
  filter_upwards [(line_cont j k).eventually (det_open hd)] with t ht
  exact E_eq hA (hj.line hk t) ht v

lemma quad_eq {l l' : Jt ℝ} (hl : Lift A l l') (v : Mat 4) :
    dot (v.pull A) (quad j' k' l') = dot v (quad j k l) := by
  have a := (dot_linear₂ v).der (der_line (dE_diff hd l) k)
  have b := (dot_linear₂ (v.pull A)).der (der_line (dE_diff hd' l') k')
  rw [fderiv_dE hd, cxj_real, (dot_linear₂ _).map_smul, smul_eq_mul] at a
  rw [fderiv_dE hd', cxj_real, (dot_linear₂ _).map_smul, smul_eq_mul] at b
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 from by norm_num)
  refine b.unique (a.congr_of_eventuallyEq ?_)
  filter_upwards [(line_cont j k).eventually (det_open hd),
    (line_cont j' k').eventually (det_open hd')] with t ht ht'
  exact dE_eq hA (hj.line hk t) ht ht' hl v

end

def waveField (ξ : X 4) (h : Mat 4) (x : X 4) := Real.exp (ξ ⬝ᵥ x) • h

lemma wave_reg (ξ : X 4) (h : Mat 4) (x : X 4) : CAt 2 (waveField ξ h) x := by
  unfold CAt waveField dotProduct
  fun_prop

lemma wave_pd (ξ : X 4) (h : Mat 4) (i : Fin 4) :
    pd i (waveField ξ h) = waveField ξ (ξ i • h) := by
  funext x
  refine (der_line ((wave_reg ξ h x).diff (by decide)) _).unique ?_
  have a : HasDerivAt (fun r : ℝ => ξ ⬝ᵥ (x+r • axis _ i)) (ξ i) 0 := by
    rw [show axis (X 4) i = Pi.single i 1 from rfl]
    simp only [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (ξ i)).const_add (ξ ⬝ᵥ x))
  simpa only [waveField, zero_smul, add_zero, mul_smul] using a.exp.smul_const h

lemma wave_jet (ξ : X 4) (h : Mat 4) : jet 1 (waveField ξ h) 0 = expo ξ h := by
  funext ⟨d, i, j⟩
  have z : ∀ a, waveField ξ a 0 = a := by simp [waveField]
  cases d <;> simp [jet, scale_one, Dr.word, pds, wave_pd, z, expo, mul_assoc]

lemma wave_lift (A : Mat 4) (ξ : X 4) {h : Mat 4} (hh : h.Symm) :
    Lift A (expo ξ h) (expo (A.tp.mv ξ) (h.pull A)) := by
  refine ⟨_, _, ?_, ?_, wave_reg _ _ _, wave_reg _ _ _, (wave_jet _ _).symm,
    (wave_jet _ _).symm⟩
  · exact fun _ => hh.smul _
  · funext x
    have e : A.tp.mv ξ ⬝ᵥ x = ξ ⬝ᵥ A.mv x := by ein_tensor [Mat.mv, Mat.tp, dotProduct]
    rw [waveField, pullMetric, jac_mat, waveField, Mat.smul_pull, e]

lemma expo_zero (h : Mat 4) : expo 0 h = base h := by
  funext ⟨d, i, j⟩; cases d <;> simp [expo, Dr.word, base]

-- end internal

section
variable {g : Mat 4} (hg : g.IsMetric)
include hg

/-- Covariance under linear isometry of the frozen metric. -/
public lemma qsym_pull {A h k : Mat 4} (hA : g.pull A = g)
    (hh : h.Symm) (hk : k.Symm) (ξ η : X 4) (v : Mat 4) :
    dot (v.pull A) (qsym g (A.tp.mv ξ) (h.pull A) (A.tp.mv η) (k.pull A)) =
      dot v (qsym g ξ h η k) := /-impl-/ by
  have d : A.det^2 = 1 := by
    apply mul_left_cancel₀ hg.det
    rw [mul_one, ← Mat.det_pull, hA]
  have a := wave_lift A 0 hg.symm
  rw [hA, Mat.mv_zero, expo_zero] at a
  rw [qsym, qsym, (dot_linear₂ _).map_neg, (dot_linear₂ _).map_neg,
    quad_eq d a (det_base hg) (det_base hg) (wave_lift A ξ hh) (wave_lift A η hk)]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay
