module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

-- end internal

/-!
# The semilinear constraint formula

[V] Q1. `phi_encode` is the identity; zero set correspondence in
`phi_encode_eq_zero` and `phi_eq_zero`. Three parts:

1. Matrix algebra of the coordinate change.
2. Regularity and homogeneity of the quadratic term.
   We bundle its polarization via differentiation, giving
   bilinearity and smoothness together. By homogeneity it's
   just the explicit expression (`Q_apply`).
3. Field identities. In particular `scal_encode`: to isolate
   the double-divergence term in scalar curvature, first express
   a single divergence of H in terms of Christoffel symbols
   (`flux`), then differentiate that identity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK

set_option autoImplicit false
open scoped Accelerate FastAdditive

open CAt.Extensions
open scoped Est TensRing

open Filter Topology Mat Function

variable {h k H K : Mat 3}

public theorem det_encH (h : Mat 3) : (encH h).det = h.det ^ 2 := /-impl-/ by
  rw [encH, det_smul, det_inv]
  by_cases hh : h.det = 0
  · simp [hh]
  · field_simp

public theorem det_decH (hp : 0 < H.det) : (decH H).det = Real.sqrt H.det := /-impl-/ by
  rw [decH, det_smul, det_inv, pow_succ, Real.sq_sqrt hp.le]
  field_simp

public theorem posDef_encH (hp : h.PosDef) : (encH h).PosDef := /-impl-/ hp.inv.smul hp.det_pos

public theorem posDef_decH (hp : H.PosDef) : (decH H).PosDef := /-impl-/
  hp.inv.smul (Real.sqrt_pos.mpr hp.det_pos)

public theorem symm_encH (hs : h.Symm) : (encH h).Symm := /-impl-/ hs.inv.smul _

public theorem symm_decH (hs : H.Symm) : (decH H).Symm := /-impl-/ hs.inv.smul _

-- begin internal

theorem sandwich {a b : Mat 3} (ha : a.Symm) (hb : b.Symm) : (a.mm (b.mm a)).Symm := by
  have := hb.pull a
  rwa [pull, ha.tp_eq] at this

-- end internal

public theorem symm_encK (hs : h.Symm) (ks : k.Symm) : (encK h k).Symm := /-impl-/
  sandwich hs.inv (ks.sub (hs.smul _))

public theorem symm_decK (hs : H.Symm) (ks : K.Symm) : (decK H K).Symm := /-impl-/
  (sandwich (symm_decH hs) ks).sub ((symm_decH hs).smul _)

public theorem decH_encH (hp : 0 < h.det) : decH (encH h) = h := /-impl-/ by
  rw [decH, det_encH, Real.sqrt_sq hp.le, encH, inv_smul, Mat.inv_inv hp.ne', smul_smul,
    mul_inv_cancel₀ hp.ne', one_smul]

public theorem encH_decH (hp : 0 < H.det) : encH (decH H) = H := /-impl-/ by
  rw [encH, det_decH hp, decH, inv_smul, Mat.inv_inv hp.ne', smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_smul]

public theorem decK_encK (hp : h.PosDef) (k : Mat 3) : decK (encH h) (encK h k) = k := /-impl-/ by
  have s : h.mm ((encK h k).mm h) = k - h.trace k • h := by
    rw [encK, mm_assoc, mm_assoc, inv_mm_self hp.det, mm_one,
      ← mm_assoc, mm_inv hp.det, one_mm]
  unfold decK
  simp only [decH_encH hp.det_pos, s, trace_sub, trace_smul, hp.isMetric.trace_self, Nat.cast_ofNat]
  module

public theorem encK_decK (hp : H.PosDef) (K : Mat 3) : encK (decH H) (decK H K) = K := /-impl-/ by
  let g := decH H
  have hg := posDef_decH hp
  have s : decK H K - g.trace (decK H K) • g = g.mm (K.mm g) := by
    simp only [g, decK, trace_sub, trace_smul, hg.isMetric.trace_self, Nat.cast_ofNat]
    module
  rw [encK, s, mm_assoc, mm_assoc, mm_inv hg.det, mm_one,
    ← mm_assoc, inv_mm_self hg.det, one_mm]

-- Statements for geometric variables; some nondegeneracy
-- hypotheses aren't needed for the algebra with totalized inverses.

public theorem encH_pull (_hp : h.PosDef) {A : Mat 3} (_hA : A.det ≠ 0) :
    encH (h.pull A) = A.det ^ 2 • (encH h).pull A.inv.tp := /-impl-/ by
  rw [encH, encH, det_pull, inv_pull, smul_pull, smul_smul, mul_comm]

public theorem encK_pull (_hp : h.PosDef) (k : Mat 3) {A : Mat 3} (hA : A.det ≠ 0) :
    encK (h.pull A) (k.pull A) = (encK h k).pull A.inv.tp := /-impl-/ by
  rw [encK, encK, trace_pull _ _ hA, inv_pull, ← smul_pull, ← sub_pull]
  have e : A.inv.tp.mm A.tp = one 3 := by rw [← tp_mm, mm_inv hA, tp_one]
  simp only [pull, tp_tp, mm_assoc]
  rw [← mm_assoc A.inv.tp, e, one_mm, ← mm_assoc A, mm_inv hA, one_mm]

/-! ## Regularity -/

public theorem smooth_encH (hh : h.det ≠ 0) : CAt ⊤ encH h := /-impl-/
  Mat.smooth_det.contDiffAt.smul (smoothAt_inv hh)

public theorem smooth_decH (hp : 0 < H.det) : CAt ⊤ decH H := /-impl-/
  (Mat.smooth_det.contDiffAt.sqrt hp.ne').smul (smoothAt_inv hp.ne')

-- begin internal

section Param

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : E → Mat 3} {x : E} {n : ℕ∞}

theorem encK_reg (hu : CAt n u x) (hv : CAt n v x) (hp : (u x).det ≠ 0) :
    CAt n (fun y => encK (u y) (v y)) x := by
  unfold encK
  est

theorem decK_reg (hu : CAt n u x) (hv : CAt n v x) (hp : 0 < (u x).det) :
    CAt n (fun y => decK (u y) (v y)) x := by
  have hh : CAt n (fun y => decH (u y)) x :=
    hu.thenPost ((smooth_decH hp).lower le_top)
  have hd : (decH (u x)).det ≠ 0 := by rw [det_decH hp]; positivity
  dsimp only [decK]
  est

attribute [local est] decK_reg

variable {a b : E → Polar}

theorem rawQ_reg (hu : CAt ⊤ u x) (ha : CAt ⊤ a x) (hb : CAt ⊤ b x)
    (hp : 0 < (u x).det) :
    CAt ⊤ (fun y => rawQ (u y) (a y) (b y)) x := by
  have hd : (decH (u x)).det ≠ 0 := by rw [det_decH hp]; positivity
  have hh : CAt ⊤ (fun y => decH (u y)) x := hu.thenPost (smooth_decH hp)
  have hg (p : E → Arr3 3) (hp' : CAt ⊤ p x) :
      CAt ⊤ (fun y => gamma (u y) (p y)) x := by
    have hfd : CAt ⊤ (fun y => fderiv ℝ decH (u y)) x :=
      hu.thenPost ((smooth_decH hp).fderiv_right (by simp))
    dsimp only [gamma]
    est
  dsimp only [rawQ, curvQ, extrQ, momQ, expansion]
  est

def RQ (H : Mat 3) (p : Polar) := fderiv ℝ (rawQ H p) 0

theorem RQ_reg (hu : CAt ⊤ u x) (ha : CAt ⊤ a x) (hp : 0 < (u x).det) :
    CAt ⊤ (fun y => RQ (u y) (a y)) x := by
  have h : CAt ⊤ (uncurry (fun y => rawQ (u y) (a y))) (x, 0) :=
    rawQ_reg (contDiffAt_fst.thenPost hu) (contDiffAt_fst.thenPost ha) contDiffAt_snd hp
  exact h.fderiv contDiffAt_const (by simp)

end Param

-- end internal

public theorem smooth_encK (hh : h.det ≠ 0) (k : Mat 3) :
    CAt ⊤ (uncurry encK) (h, k) := /-impl-/
  encK_reg contDiffAt_fst contDiffAt_snd hh

public theorem smooth_decK (hp : 0 < H.det) (K : Mat 3) :
    CAt ⊤ (uncurry decK) (H, K) := /-impl-/
  decK_reg contDiffAt_fst contDiffAt_snd hp

public theorem smooth_Q (hp : 0 < H.det) : CAt ⊤ Q H := /-impl-/ by
  have h : CAt ⊤ (uncurry RQ) (H, 0) := RQ_reg contDiffAt_fst contDiffAt_snd hp
  exact h.fderiv contDiffAt_const (by simp)

public theorem smooth_N (hp : 0 < H.det) (Λ : ℝ) (p : Polar) :
    CAt ⊤ (fun x : ℝ × Mat 3 × Polar => N x.1 x.2.1 x.2.2) (Λ, H, p) := /-impl-/ by
  unfold N
  est_core [smooth_Q hp]
  exact hp.ne'

/-! ## Bilinear homogeneity -/

-- begin internal

theorem rawQ_scale (s t : ℝ) (H : Mat 3) (p q : Polar) :
    rawQ H (s • p) (t • q) = (s*t) • rawQ H p q := by
  have g (r : ℝ) (D : Arr3 3) : gamma H (r • D) = r • gamma H D := by
    funext a i j
    simp only [gamma, Pi.smul_apply, map_smul]
    tens_ring
  have k (r : ℝ) (K : Mat 3) : decK H (r • K) = r • decK H K := by
    simp only [decK, smul_mm, mm_smul, trace_smul]
    module
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals
    simp only [rawQ, curvQ, momQ, extrQ, expansion, pair, Prod.smul_fst, Prod.smul_snd,
      g, k, trace_smul, Pi.smul_apply]
    tens_ring

theorem homogeneous {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : CAt ⊤ f 0) (x : E) (h : ∀ t : ℝ, f (t • x) = t • f x) :
    fderiv ℝ f 0 x = f x := by
  have hd := (hf.diff le_top).hasFDerivAt.comp_hasDerivAt_of_eq _
    ((hasDerivAt_id' (0 : ℝ)).smul_const x) (by simp)
  simpa [comp_def, h, deriv_smul_const] using hd.deriv.symm

theorem RQ_apply (hp : 0 < H.det) (p q : Polar) : RQ H p q = rawQ H p q :=
  homogeneous (rawQ_reg contDiffAt_const contDiffAt_const contDiffAt_id hp) q
    (fun t => by simpa using rawQ_scale 1 t H p q)

-- end internal

public theorem Q_apply (hp : 0 < H.det) (p q : Polar) :
    Q H p q = rawQ H p q := /-impl-/ by
  have he : Q H p = RQ H p := by
    apply homogeneous (RQ_reg contDiffAt_const contDiffAt_id hp) p
    intro t
    refine ContinuousLinearMap.ext fun r => ?_
    rw [smul_apply, RQ_apply hp, RQ_apply hp]
    simpa using rawQ_scale t 1 H p r
  rw [he, RQ_apply hp]

/-! ## Coordinate fields -/

section
open scoped PD
variable {g l : X 3 → Mat 3} {x : X 3}

public theorem gamma_encode (hp : 0 < (g x).det) (hg : CAt 1 g x) :
    gamma (encH (g x)) (fun i => pd i (encH ∘ g) x) = christ g x := /-impl-/ by
  have he : (fun y => decH ((encH ∘ g) y)) =ᶠ[𝓝 x] g :=
    (hg.det.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ => decH_encH
  have hd : DifferentiableAt ℝ (encH ∘ g) x :=
    hg.diff1.thenPost ((smooth_encH hp.ne').diff le_top)
  have hp' : 0 < (encH (g x)).det := by rw [det_encH]; positivity
  have h (i) : fderiv ℝ decH (encH (g x)) (pd i (encH ∘ g) x) = pd i g x :=
    (pd_chain i (f := encH ∘ g) ((smooth_decH hp').diff le_top) hd).symm.trans
      (pd_congr i he)
  simp only [gamma, h, decH_encH hp]
  rfl

-- begin internal

/-- Determinant weight is twice the density weight. -/
theorem pd_weight (h : MetricAt 1 g x) (j : Fin 3) :
    pd j (fun y => (g y).det) x = 2 * (g x).det * ∑ a, christ g x a j a := by
  rw [pd_det j h.reg.diff1 h.det, christ_trace h]
  unfold tr mm trace
  tens_ring [pd_symm h.symm j]

/-- Single divergence identity near the point. -/
theorem flux (m : MetricAt 1 g x) (i : Fin 3) :
    let H := encH ∘ g
    let G := christ g
    (fun y => ∑ j, pd j H y i j) =ᶠ[𝓝 x]
    (fun y => ∑ j, ∑ a, (G y a a j * H y i j - G y i a j * H y a j)) := by
  dsimp only
  filter_upwards [m.ev (by decide)] with y h
  simp only [comp_def, encH,
    fun j => pd_smul j h.reg.det.diff1 (h.reg.matInv h.det).diff1,
    Pi.add_apply, Pi.smul_apply]
  tens_ring [christ_symm h, pd_metric_inv h, pd_weight h]

/-- Scalar curvature identity. -/
theorem scal_encode (hg : MetricAt 2 g x) (hp : 0 < (g x).det) :
    (∑ i, ∑ j, pd i (pd j (encH ∘ g)) x i j) +
      curvQ (encH (g x)) (fun i => pd i (encH ∘ g) x) (fun i => pd i (encH ∘ g) x)
      = -(g x).det * scal g x := by
  have m : MetricAt 1 g x := hg.lower (by decide)
  have hH : CAt 2 (encH ∘ g) x := hg.reg.thenPost ((smooth_encH m.det).lower le_top)
  have hG : CAt 1 (christ g) x := christ_reg hg.reg m.det
  have eq i := pd_congr i (flux m i)
  -- Freeze H and Γ: when differentiating the flux identity,
  -- only apply sum/product/component rules.
  generalize eH : encH ∘ g = H at eq hH
  generalize eG : christ g = G at eq hG
  pdiff at eq
  subst H G
  simp only [eq, curvQ, gamma_encode hp m.reg, expansion, comp_apply]
  unfold scal trace ric curvature
  have e i j : encH (g x) i j = (g x).det * (g x).inv i j := rfl
  tens_ring [m.isMetric.inv.symm, e]

/-- Divergence identity. -/
theorem momentum_encode (m : MetricAt 1 g x) (hp : 0 < (g x).det)
    (hs : ∀ᶠ y in 𝓝 x, (l y).Symm) (hl : CAt 1 l x) :
    (fun i => ∑ j, pd j (fun y => encK (g y) (l y)) x i j) +
      momQ (encH (g x)) (fun i => pd i (encH ∘ g) x) (encK (g x) (l x))
      = (g x).inv.mv (momentum g l x) := by
  let T y := l y - (g y).trace (l y) • g y
  let K y := encK (g y) (l y)
  have hT : CAt 1 T x := hl.sub ((m.reg.trace m.det hl).smul m.reg)
  have hK : CAt 1 K x := encK_reg m.reg hl m.det
  have sk : ∀ᶠ y in 𝓝 x, (K y).Symm :=
    (m.symm.and hs).mono fun _ h => symm_encK h.1 h.2
  funext i
  apply mul_left_cancel₀ (dens_pos m.det).ne'
  refine Eq.trans ?_ (dens_div2_raise m hT i).symm
  change (g x).dens * ((∑ j, pd j K x i j) + momQ _ _ (K x) i) = _
  have e y : (g y).inv.mm ((T y).mm (g y).inv) = K y := rfl
  simp only [momQ, gamma_encode hp m.reg, e,
    fun j => pd_smul j (m.reg.dens m.det).diff1 hK.diff1, Pi.add_apply, Pi.smul_apply]
  tens_ring [sk.self_of_nhds, pd_symm sk, christ_symm m, pd_dens_christ m]

-- end internal

end

/-- Constraint operator in (H,K) has constant-coefficient principal part
and quadratic nonlinearity (plus a Λ term). -/
public theorem phi_encode (Λ : ℝ) {d : CData (X 3)} {x : X 3}
    (hp : ∀ᶠ y in 𝓝 x, (d.1 y).PosDef ∧ (d.2 y).Symm)
    (hh : CAt 2 d.1 x) (hk : CAt 1 d.2 x) :
    phi Λ (encode d) x =
    (-(d.1 x).det * (hamilton d.1 d.2 x - 2 * Λ), (d.1 x).inv.mv (momentum d.1 d.2 x)) := /-impl-/ by
  have hv := hp.self_of_nhds.1
  have m : MetricAt 2 d.1 x := ⟨hh, hp.mono fun _ h => h.1.symm, hv.det⟩
  simp only [phi, encode, jet, L, N, Q_apply (posDef_encH hv).det_pos,
    rawQ, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  constructor
  · rw [← comp_def encH d.1, add_assoc (curvQ ..), ← add_assoc, scal_encode m hv.det_pos]
    simp only [extrQ, decK_encK hv, decH_encH hv.det_pos, det_encH, Real.sqrt_sq hv.det_pos.le,
      hamilton]
    ring
  · exact momentum_encode (m.lower (by decide)) hv.det_pos (hp.mono fun _ => And.right) hk

public theorem phi_encode_eq_zero (Λ : ℝ) {d : CData (X 3)} {x : X 3}
    (hp : ∀ᶠ y in 𝓝 x, (d.1 y).PosDef ∧ (d.2 y).Symm)
    (hh : CAt 2 d.1 x) (hk : CAt 1 d.2 x) :
    phi Λ (encode d) x = 0 ↔ ConstraintsAt Λ d.1 d.2 x := /-impl-/ by
  have hv := hp.self_of_nhds.1
  rw [phi_encode Λ hp hh hk, Prod.mk_eq_zero, mul_eq_zero, neg_eq_zero,
    or_iff_right hv.det, sub_eq_zero, ConstraintsAt]
  refine and_congr_right fun _ => ?_
  exact (mv_injective hv.inv.det).eq_iff' (mv_zero _)

public theorem phi_eq_zero (Λ : ℝ) {v : CData (X 3)} {x : X 3}
    (hp : ∀ᶠ y in 𝓝 x, (v.1 y).PosDef ∧ (v.2 y).Symm)
    (hh : CAt 2 v.1 x) (hk : CAt 1 v.2 x) :
    phi Λ v x = 0 ↔ ConstraintsAt Λ (decode v).1 (decode v).2 x := /-impl-/ by
  have he : phi Λ (encode (decode v)) x = phi Λ v x :=
    phi_congr Λ (hp.mono fun _ h => encH_decH h.1.det_pos)
      (hp.mono fun _ h => encK_decK h.1 _)
  have hv := hp.self_of_nhds.1.det_pos
  rw [← he]
  exact phi_encode_eq_zero Λ (d := decode v)
    (hp.mono fun _ h => ⟨posDef_decH h.1, symm_decK h.1.symm h.2⟩)
    (hh.thenPost ((smooth_decH hv).lower le_top))
    (decK_reg (hh.lower (by decide)) hk hv)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK
