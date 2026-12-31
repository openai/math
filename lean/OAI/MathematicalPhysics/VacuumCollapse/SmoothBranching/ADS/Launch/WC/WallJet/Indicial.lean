module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Division
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# The indicial operator

The calculation at the heart of formal vacuum correction
(ADS launch theorem; SB ADg2). Work in the given compact coordinates
without changing to FG gauge. Use the compact operator on weighted
jets; conjugating through the weight `z^j` gives operator `L j`.
At the wall, on tangential tensors, it is a simple algebraic
operator (`indicial`). Analyze its range via Bianchi, including a
trick to determine mixed defects even at resonance (see "Resolving
the resonance", `Face.flux`). This allows us to solve one order
at a time at the wall: `Layer.launch` and `Layer.advance`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped TensorLinear

open Filter Canvas Ext
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ### Indicial algebra

At the wall, `N = dz` is its own dual for the empty compact metric `g`.
We need the indicial operator only on *tangential* tensors (`h *ᵥ N = 0`).
The transverse/transverse equation will fix the trace. The mixed
equations put a compatibility condition on any error we intend to
cancel.
-/

/-- The transverse-traceless multiplier. -/
def α (j : ℝ) : ℝ := j * (3 - j) / 2

/-- Auxiliary coefficient (`α j + β j = j`). -/
def β (j : ℝ) : ℝ := j * (j - 1) / 2

/-- Indicial operator on tangential tensors. -/
def indicial (j : ℝ) (g : Mat 4 4) (N : V 4) (h : Mat 4 4) : Mat 4 4 :=
  let t := EE.pair g⁻¹ h
  α j • (h - t • g) - (β j * t) • Matrix.vecMulVec N N

/-- The correction solving `indicial … h = -r`. -/
def repair (j : ℝ) (g : Mat 4 4) (N : V 4) (r : Mat 4 4) : Mat 4 4 :=
  let t := (N ⬝ᵥ (r *ᵥ N)) / j
  t • g + (α j)⁻¹ • ((β j * t) • Matrix.vecMulVec N N - r)

/-- Algebraic hypotheses on the empty compact metric and (co)normal. -/
structure WallPair (g : Mat 4 4) (N : V 4) : Prop extends EE.IsMetric g where
  unit : N ⬝ᵥ N = 1
  normal : g *ᵥ N = N

section Algebra

variable {j : ℝ} {g h r : Mat 4 4} {N : V 4}

lemma dyad_mulVec (a b v : V 4) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  tensor_linear

lemma pair_dyad (g : Mat 4 4) (a b : V 4) :
    EE.pair g (Matrix.vecMulVec a b) = a ⬝ᵥ (g *ᵥ b) := by
  tensor_linear unfolding [EE.pair]

lemma WallPair.trace_metric (w : WallPair g N) : EE.pair g⁻¹ g = 4 := by
  rw [w.toIsMetric.pair_inv_self, Fintype.card_fin, Nat.cast_ofNat]

lemma WallPair.normal_inv (w : WallPair g N) : g⁻¹ *ᵥ N = N :=
  calc
    _ = g⁻¹ *ᵥ (g *ᵥ N) := by rw [w.normal]
    _ = N := by rw [Matrix.mulVec_mulVec, w.toIsMetric.inv_mul, Matrix.one_mulVec]

lemma WallPair.trace_normal (w : WallPair g N) : EE.pair g⁻¹ (Matrix.vecMulVec N N) = 1 := by
  rw [pair_dyad, w.normal_inv, w.unit]

lemma α_add_β (j : ℝ) : α j + β j = j := by unfold α β; ring

lemma α_ne (hj : 3 < j) : α j ≠ 0 :=
  div_ne_zero (mul_ne_zero (ne_of_gt (lt_trans (by norm_num) hj)) (sub_ne_zero.mpr hj.ne))
    (by norm_num)

lemma repair_symm (hg : g.IsSymm) (hr : r.IsSymm) : (repair j g N r).IsSymm := by
  have hn : (Matrix.vecMulVec N N).IsSymm := Matrix.transpose_vecMulVec ..
  exact (hg.smul _).add (((hn.smul _).sub hr).smul _)

lemma WallPair.solves (w : WallPair g N) (hj : 3 < j)
    (trace : EE.pair g⁻¹ r = (4 - j) * (N ⬝ᵥ (r *ᵥ N)))
    (mixed : r *ᵥ N = (N ⬝ᵥ (r *ᵥ N)) • N) :
    repair j g N r *ᵥ N = 0 ∧ indicial j g N (repair j g N r) = -r := by
  let t := (N ⬝ᵥ (r *ᵥ N)) / j
  have hj₀ : j ≠ 0 := ne_of_gt (lt_trans (by norm_num) hj)
  have ht : N ⬝ᵥ (r *ᵥ N) = j * t := (mul_div_cancel₀ _ hj₀).symm
  have hα := α_ne hj
  have defn : repair j g N r =
      t • g + (α j)⁻¹ • ((β j * t) • Matrix.vecMulVec N N - r) := rfl
  constructor
  · rw [defn, Matrix.add_mulVec, Matrix.smul_mulVec, w.normal, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dyad_mulVec, w.unit, one_smul,
      mixed, ht, ← sub_smul]
    have e : β j * t - j * t = α j * -t := by
      linear_combination t * α_add_β j
    rw [e, smul_smul, inv_mul_cancel_left₀ hα, neg_smul, add_neg_cancel]
  · have et : EE.pair g⁻¹ (repair j g N r) = t := by
      rw [defn, EE.pair_add, EE.pair_smul, w.trace_metric, EE.pair_smul, EE.pair_sub,
        EE.pair_smul, w.trace_normal, trace, ht]
      field_simp
      unfold α β
      ring
    rw [indicial, et, defn, add_sub_cancel_left, smul_inv_smul₀ hα,
      sub_sub_cancel_left]

/-- First-jet direction at the wall, from differentiating a `z^j` weight. -/
def rising (j : ℝ) (N : V 4) (h : Mat 4 4) (a : Fin 4) : Mat 4 4 :=
  (j * N a) • h

/-- Likewise the second-jet direction. -/
def rising₂ (j : ℝ) (N : V 4) (h : Mat 4 4) : Fin 4 → Fin 4 → Mat 4 4 :=
  (-(j * (j - 1))) • EE.plane N h

private lemma half : (EE.half : ℝ) = 1/2 := by norm_num [EE.half]

private lemma rise_connection (w : WallPair g N) (hh : h *ᵥ N = 0)
    (j t : ℝ) (a b : Fin 4) :
    ∑ i, EE.christ g⁻¹ (t • rising j N h) i a b * N i = -(t * j / 2) * h a b := by
  have hN : N ᵥ* g⁻¹ = N := by
    rw [← Matrix.mulVec_transpose, w.toIsMetric.inv_isSymm.eq, w.normal_inv]
  simp only [EE.christ, half]
  tensor_linear unfolding [rising] [hh, hN, w.unit]

private lemma rise_symbol (w : WallPair g N) (hh : h *ᵥ N = 0) :
    EE.rev g g⁻¹ (EE.ricciSymbol g⁻¹ N h) =
      h + EE.pair g⁻¹ h • Matrix.vecMulVec N N - EE.pair g⁻¹ h • g := by
  have e : EE.ricciSymbol g⁻¹ N h = h + EE.pair g⁻¹ h • Matrix.vecMulVec N N := by
    rw [EE.ricciSymbol, EE.gaugeSymbol, half, w.normal_inv, w.unit, hh]
    tensor_linear unfolding [EE.sym]
  rw [e, EE.rev, half, EE.pair_add, EE.pair_smul, w.trace_normal]
  module

private lemma einstein_scale (g : Mat 4 4) (d : Fin 4 → Mat 4 4) (t : ℝ) :
    EE.einstein 0 g g⁻¹ (t • d) 0 = t ^ 2 • EE.einstein 0 g g⁻¹ d 0 := by
  simpa only [mul_zero, one_smul, one_mul, smul_zero] using
    EE.einstein_rescale (mul_one (1 : ℝ)) t 0 g g⁻¹ d 0

private lemma rise_ricci (w : WallPair g N) (hh : h *ᵥ N = 0) (hs : h.IsSymm)
    (j t : ℝ) (d : Fin 4 → Mat 4 4) :
    EE.einstein 0 g g⁻¹ (t • d) (t • rising₂ j N h) =
      t ^ 2 • EE.einstein 0 g g⁻¹ d 0 +
        (-(t * β j)) • (h + EE.pair g⁻¹ h • Matrix.vecMulVec N N - EE.pair g⁻¹ h • g) := by
  rw [← zero_add (t • rising₂ j N h), EE.einstein_dd_add, einstein_scale,
    rising₂, smul_smul]
  congr 1
  have e (a : ℝ) := (EE.linEinstein_linear 0 g g⁻¹ (t • d) 0).smul a 0 0 (EE.plane N h)
  simp only [smul_zero] at e
  rw [e, EE.linEinstein_plane _ _ w.toIsMetric.inv_isSymm _ _ _ hs,
    rise_symbol w hh, half, smul_smul]
  congr 1
  unfold β
  ring

end Algebra

/-! ### Linearization on the weighted jets

At the wall the background weighted jet is `(g, 0, 0)`.
Compute in two directions separately.
-/

section Linearize

variable {g h : Mat 4 4} {p : V 4}

/-- The value on jets with vanishing derivative slots (at the wall). -/
private lemma op_rest (hz : z p = 0) (w : WallPair g (dz p)) :
    op p (g, 0, 0) = 0 := by
  have he : EE.einstein 0 g g⁻¹ 0 0 = 0 := by
    simpa using einstein_scale g 0 0
  have ht : hess p (g, 0, 0) = 0 := by
    ext a b
    simp [hess, hz, (EE.christ_linear g⁻¹).map_zero]
  simp [op, he, ht, w.normal_inv, w.unit, EE.pair_zero]

/-- Value slot varied tangentially: still zero. -/
private lemma op_rest_deriv (hz : z p = 0) (w : WallPair g (dz p))
    (hs : h.IsSymm) (hh : h *ᵥ dz p = 0) :
    HasDerivAt (fun t : ℝ => op p (g + t • h, 0, 0)) 0 0 := by
  have hc : Continuous (fun t : ℝ => (g + t • h).det) :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.eventually_ne (by simpa using w.isUnit_det.ne_zero)]
    with t ht
  refine op_rest hz ⟨⟨w.isSymm.add (hs.smul _), isUnit_iff_ne_zero.mpr ht⟩, w.unit, ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, w.normal, hh, smul_zero, add_zero]

/-- Derivative slots varied: a quadratic polynomial. -/
private lemma op_rising (hz : z p = 0) (w : WallPair g (dz p))
    (hs : h.IsSymm) (hh : h *ᵥ dz p = 0) (j t : ℝ) :
    op p (g, t • rising j (dz p) h, t • rising₂ j (dz p) h) =
      t • indicial j g (dz p) h +
        t ^ 2 • EE.einstein 0 g g⁻¹ (rising j (dz p) h) 0 := by
  have ht : hess p (g, t • rising j (dz p) h, t • rising₂ j (dz p) h) =
      (t * j / 2) • h := by
    ext a b
    simp only [hess, Matrix.of_apply, hz, zero_mul, rise_connection w hh,
      zero_sub, neg_mul, neg_neg]
    rfl
  simp only [op, rise_ricci w hh hs, ht, w.normal_inv, w.unit, EE.pair_smul,
    sub_self, mul_zero, indicial, α, β]
  module

private lemma op_rising_deriv (hz : z p = 0) (w : WallPair g (dz p))
    (hs : h.IsSymm) (hh : h *ᵥ dz p = 0) (j : ℝ) :
    HasDerivAt (fun t : ℝ => op p (g, t • rising j (dz p) h, t • rising₂ j (dz p) h))
      (indicial j g (dz p) h) 0 := by
  simp_rw [op_rising hz w hs hh]
  simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const (indicial j g (dz p) h)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (EE.einstein 0 g g⁻¹ (rising j (dz p) h) 0))

private lemma along {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) {y : F}
    (hd : HasDerivAt (fun t : ℝ => f (x + t • v)) y 0) :
    fderiv ℝ f x v = y := by
  have he : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  apply HasDerivAt.unique _ hd
  exact HasFDerivAt.comp_hasDerivAt _ (by simpa using hf.hasFDerivAt) he

lemma linear_indicial [CoreAPI] (hz : z p = 0) (w : WallPair g (dz p))
    (hs : h.IsSymm) (hh : h *ᵥ dz p = 0) (j : ℝ) :
    fderiv ℝ (Function.uncurry op) (p, g, 0, 0)
      (0, h, rising j (dz p) h, rising₂ j (dz p) h) = indicial j g (dz p) h := by
  have hd := (CoreAPI.smooth_op p (g, 0, 0) w.isUnit_det.ne_zero).diff
  let u : V 4 × J := (0, h, 0, 0)
  let v : V 4 × J := (0, 0, rising j (dz p) h, rising₂ j (dz p) h)
  have eu := along hd u (y := 0) (by simpa [u] using! op_rest_deriv hz w hs hh)
  have ev := along hd v (y := indicial j g (dz p) h)
    (by simpa [v] using! op_rising_deriv hz w hs hh j)
  have e : (0, h, rising j (dz p) h, rising₂ j (dz p) h) = u + v := by simp [u, v]
  erw [e, map_add, eu, ev, zero_add]

end Linearize

section Weighted
open SmoothBranching.Extensions

/-! ### The weighted linearization

Conjugate through `z^j`. After removing the weight the operator
depends polynomially on `j`, degree at most two. We'll only need
a single interpolation (at 3, from 4, 5, 6).
-/

/-- Add a power of z. -/
def weight (j : ℕ) (h : Tensor) : Tensor := fun p => z p ^ j • h p

/-- First derivative, through the weight. -/
def slot (j : ℝ) (a : Fin 4) (h : Tensor) : Tensor :=
  (fun p => z p • pd a h p) + j • (fun p => dz p a • h p)

/-- Weighted jet, with `z^j` also through the input/output. -/
def jetZ (j : ℝ) (h : Tensor) (p : V 4) : J :=
  (h p, fun a => slot j a h p,
    fun a b => slot (j - 1) a (slot j b h) p)

/-- The weighted linearized operator on a perturbation `z^j h`,
with the weight then taken out. -/
def L (j : ℕ) (h : Tensor) : Tensor :=
  fun p => fderiv ℝ (Function.uncurry op) (pack emptyMetric p) (0, jetZ j h p)

variable {p : V 4} {h : Tensor} {j : ℕ}

lemma slot_at {r : ℝ} (hz : z p = 0) (a : Fin 4) :
    slot r a h p = (r * dz p a) • h p := by
  rw [slot, Pi.add_apply, Pi.smul_apply, hz, zero_smul, zero_add, smul_smul]

lemma jetZ_at {r : ℝ} (hz : z p = 0) :
    jetZ r h p = (h p, rising r (dz p) (h p), rising₂ r (dz p) (h p)) := by
  refine Prod.ext rfl (Prod.ext (funext fun a => slot_at hz a)
    (funext fun a => funext fun b => ?_))
  change slot _ _ _ _ = rising₂ _ _ _ a b
  rw [slot_at hz, slot_at hz, rising₂, Pi.smul_apply, Pi.smul_apply, EE.plane]
  module

section Wall

variable [CoreAPI] [Canvas.EmptyAPI]

lemma wallPair (hp : rad (sp p) = π / 2) : WallPair (emptyMetric p) (dz p) := by
  have he := empty_metric hp.le
  have hne : sp p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ Real.pi_div_two_pos)
  exact ⟨⟨he.isSymm, isUnit_iff_ne_zero.mpr he.det⟩, dz_dot_wall hp, empty_dz hne⟩

lemma L_wall (hp : rad (sp p) = π / 2) (hs : (h p).IsSymm) (hh : h p *ᵥ dz p = 0) :
    L j h p = indicial j (emptyMetric p) (dz p) (h p) := by
  have hz := z_wall hp
  have e : pack emptyMetric p = (p, emptyMetric p, 0, 0) := by
    simp only [pack, jet, hz, zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rfl
  rw [L, e, jetZ_at hz]
  exact linear_indicial hz (wallPair hp) hs hh j

end Wall

variable [Canvas.API]

lemma weight_thick (hh : Smooth h p) : Thick j (weight j h) p :=
  Thick.smul_z hh

lemma weight_tensor (hh : IsTensor h p) : IsTensor (weight j h) p :=
  hh.smul (smooth_z.pow _)

lemma slot_smooth (hh : Smooth h p) (r : ℝ) (a : Fin 4) : Smooth (slot r a h) p :=
  (smooth_z.smul (hh.pd a)).add (((smooth_z.pd a).smul hh).const_smul r)

lemma jetZ_smooth (hh : Smooth h p) (r : ℝ) : Smooth (jetZ r h) p :=
  hh.prodMk ((Smooth.pi (slot_smooth hh r)).prodMk
    (Smooth.pi fun a => Smooth.pi fun b => slot_smooth (slot_smooth hh r b) _ a))

lemma pd_z_pow (a : Fin 4) :
    pd a (z ^ j) p = j * z p ^ (j - 1) * dz p a := by
  rw [pd, fderiv_pow _ smooth_z.diff, nsmul_eq_mul]
  rfl

lemma pd_weight (hh : Smooth h p) (a : Fin 4) (k : ℕ) :
    pd a (weight (k + 1) h) p = weight k (slot (k + 1 : ℕ) a h) p := by
  change pd a (z ^ (k + 1) • h) p = _
  erw [pd_smul (smooth_z.pow (k + 1)).diff hh.diff, pd_z_pow, Nat.add_sub_cancel]
  rw [weight, slot, Pi.add_apply, Pi.smul_apply]
  change _ + z p ^ (k + 1) • pd a h p =
    z p ^ k • (z p • pd a h p + _)
  module

lemma jet_weight (hh : Smooth h p) (hj : 2 ≤ j) :
    jet (weight j h) p = z p ^ j • jetZ j h p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine Prod.ext rfl (Prod.ext (funext fun a => ?_) (funext fun a => funext fun b => ?_))
  · change z p • pd a _ p = z p ^ (k + 2) • slot _ _ _ _
    rw [pd_weight hh a (k+1), weight, smul_smul, ← pow_succ']
  · change z p ^ 2 • pd a (pd b _) p =
      z p ^ (k + 2) • slot (↑(k + 2) - 1) a (slot (k + 2 : ℕ) b h) p
    have he : pd b (weight (k + 2) h) =ᶠ[𝓝 p] weight (k + 1) (slot (k + 2 : ℕ) b h) :=
      hh.eventually.mono fun _ hh => pd_weight hh b (k+1)
    erw [(he.pd a).self_of_nhds, pd_weight (slot_smooth hh _ _), weight,
      smul_smul, ← pow_add, Nat.add_comm 2 k]
    rw [show ((k + 2 : ℕ) : ℝ) - 1 = (k+1 : ℕ) by push_cast; ring]

private lemma slot_slot (hh : Smooth h p) (r : ℝ) (a b : Fin 4) :
    slot (r - 1) a (slot r b h) p =
      z p • (pd a (fun q => z q • pd b h q) p +
        r • pd a (fun q => dz q b • h q) p) +
      (r - 1) • dz p a • (z p • pd b h p + r • dz p b • h p) := by
  have h₀ := smooth_z.smul (hh.pd b)
  have h₁ : Smooth (fun q => dz q b • h q) p := (smooth_z.pd b).smul hh
  erw [slot, slot, Pi.add_apply, pd_add h₀.diff (h₁.const_smul r).diff, pd_const_smul]
  rfl

lemma jetZ_interp (hh : Smooth h p) :
    jetZ 3 h p = (3 : ℝ) • jetZ 4 h p - (3 : ℝ) • jetZ 5 h p + jetZ 6 h p := by
  unfold jetZ
  simp_rw [slot_slot hh]
  simp only [slot, Pi.add_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk_sub_mk,
    Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, funext fun a => ?_, funext fun a => funext fun b => ?_⟩
  · module
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    module
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    module

lemma L_interp (hh : Smooth h p) :
    L 3 h p = (3 : ℝ) • L 4 h p - (3 : ℝ) • L 5 h p + L 6 h p := by
  unfold L
  erw [← map_smul, ← map_smul, ← map_sub, ← map_add]
  push_cast
  rw [jetZ_interp hh]
  congr 1
  simp

variable [CoreAPI]

lemma lin_weight (hg : MetricHere emptyMetric p) (hh : Smooth h p) (hj : 2 ≤ j) :
    lin emptyMetric (weight j h) p = weight j (L j h) p := by
  rw [lin_eq hg.pack_op, increment, jet_weight hh hj, weight, L]
  erw [← map_smul]
  congr 1
  exact Prod.ext (smul_zero _).symm rfl

lemma lin_split (hg : MetricHere emptyMetric p) (hh : Smooth h p) (hj : 2 ≤ j) :
    lin emptyMetric (weight j h) =ᶠ[𝓝 p] weight j (L j h) :=
  (hg.eventually.and hh.eventually).mono fun _ a => lin_weight a.1 a.2 hj

lemma L_smooth (hg : MetricHere emptyMetric p) (hh : Smooth h p) :
    Smooth (L j h) p :=
  (hg.pack_op.fderiv.comp hg.smooth.pack).clm_apply
    (smooth_zero.prodMk (jetZ_smooth hh j))

lemma L_tensor (hg : MetricHere emptyMetric p) (hh : IsTensor h p) (hj : 2 ≤ j) :
    IsTensor (L j h) p := by
  have h₁ := Thick.vary hg (weight_thick (j := j) hh.smooth)
  have h₂ := h₁.tensor_peel (CoreAPI.tensor_lin hg (weight_tensor hh))
  exact h₂.congr
    (Thick.peel_split (L_smooth hg hh.smooth) (lin_split hg hh.smooth hj)).symm

end Weighted

/-! ### Bianchi and indicial compatibility

`weightedBalance` is the balance expression on a tensor divided out by a power of z.
-/

variable {p : V 4} {g h k : Tensor} {j : ℕ}

section Divergence

lemma div_add (hh : Smooth h p) (hk : Smooth k p) :
    Coord.div g (h + k) p = Coord.div g h p + Coord.div g k p := by
  have e (a b c) : Coord.nabla g (h + k) p a b c =
      Coord.nabla g h p a b c + Coord.nabla g k p a b c := by
    erw [Coord.nabla, pd_add hh.diff hk.diff]
    have : (h + k) p = h p + k p := rfl
    rw [this]
    simp only [Coord.nabla, Matrix.add_apply]
    rw [sub_add_sub_comm]
    congr 1
    tensor_linear
  unfold Coord.div
  simp_rw [e, mul_add, Finset.sum_add_distrib]
  rfl

lemma div_smul {f : V 4 → ℝ} (hg : MetricHere g p) (hh : IsTensor h p) (hf : Smooth f p) :
    Coord.div g (f • h) p =
      f p • Coord.div g h p + h p *ᵥ (g p)⁻¹ *ᵥ (fun i => pd i f p) := by
  have e (a b c) : Coord.nabla g (f • h) p a b c =
      pd a f p * h p b c + f p * Coord.nabla g h p a b c := by
    erw [Coord.nabla, pd_smul hf.diff hh.smooth.diff]
    have : (f • h) p = f p • h p := rfl
    rw [this]
    simp only [Coord.nabla, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_sub, Finset.mul_sum]
    rw [add_sub_assoc]
    congr 2
    tensor_linear
  unfold Coord.div
  simp_rw [e]
  tensor_linear [hh.isSymm.eq, hg.isSymm.inv.eq]

lemma div_cont (hg : MetricHere g p) (hh : Smooth h p) :
    ContinuousAt (Coord.div g h) p := by
  exact (hg.metric.div_contDiffAt (s := ∞) (by simp) (by simpa using hh.cd)).continuousAt

lemma balance_congr (he : h =ᶠ[𝓝 p] k) :
    balance g h p = balance g k p := by
  rw [balance, balance, Coord.div_congr (EventuallyEq.refl ..) he, he.self_of_nhds]

/-- Balance expression at weight `j`. -/
def weightedBalance (j : ℕ) (g r : Tensor) (p : V 4) : V 4 :=
  z p • Coord.div g r p +
    ((j : ℝ) - 4) • (r p *ᵥ (g p)⁻¹ *ᵥ dz p) +
    EE.pair (g p)⁻¹ (r p) • dz p

lemma mulVec_cont {f : Tensor} {u : V 4 → V 4}
    (hf : ContinuousAt f p) (hu : ContinuousAt u p) :
    ContinuousAt (fun q => f q *ᵥ u q) p := by
  have := (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (hf.prodMk_nhds hu)
  exact this

lemma pair_cont {f h : Tensor} (hf : ContinuousAt f p) (hh : ContinuousAt h p) :
    ContinuousAt (fun q => EE.pair (f q) (h q)) p := by
  suffices hc : Continuous (fun t : Mat 4 4 × Mat 4 4 => EE.pair t.1 t.2) by
    have := hc.continuousAt.comp (hf.prodMk_nhds hh)
    exact this
  unfold EE.pair
  fun_prop

variable [Canvas.API]

lemma dz_smooth : Smooth dz p :=
  Smooth.pi fun _ => smooth_z.pd _

lemma weightedBalance_cont (hg : MetricHere g p) (hh : Smooth h p) :
    ContinuousAt (weightedBalance j g h) p := by
  have hz := dz_smooth (p := p) |>.continuousAt
  have hr := hh.continuousAt
  have hu := hg.metric.inv_contDiffAt.continuousAt
  exact ((smooth_z.continuousAt.smul (div_cont hg hh)).add
    ((continuousAt_const (y := (j : ℝ) - 4)).smul (mulVec_cont hr (mulVec_cont hu hz)))).add
    ((pair_cont hu hr).smul hz)

lemma balance_weight (hg : MetricHere g p) (hh : IsTensor h p) (hj : 1 ≤ j) :
    balance g (weight j h) p = z p ^ j • weightedBalance j g h p := by
  have e : Coord.div g (weight j h) p =
      z p ^ j • Coord.div g h p +
        (j * z p ^ (j - 1)) • (h p *ᵥ (g p)⁻¹ *ᵥ dz p) := by
    have ed : (fun a => pd a (z ^ j) p) = (j * z p ^ (j - 1)) • dz p :=
      funext fun _ => pd_z_pow _
    have hd : Smooth (z ^ j) p := smooth_z.pow _
    change Coord.div g (z ^ j • h) p = _
    rw [div_smul hg hh hd, ed, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.pow_apply]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [balance, e, weight, Matrix.smul_mulVec, EE.pair_smul, weightedBalance,
    Nat.add_sub_cancel]
  module

lemma weightedBalance_zero (hg : MetricHere g p) (hh : IsTensor h p) (hj : 1 ≤ j)
    (hz : z p ≠ 0) (e : k =ᶠ[𝓝 p] weight j h) (hb : balance g k p = 0) :
    weightedBalance j g h p = 0 := by
  rw [balance_congr e, balance_weight hg hh hj] at hb
  exact (smul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hz)

variable [CoreAPI]

lemma balance_peel (hg : MetricHere g p) (hq : Thick j (Q g) p) (hj : 1 ≤ j) :
    weightedBalance j g (peel j (Q g)) p = 0 := by
  apply eq_of_z_ne (weightedBalance_cont hg hq.smooth_peel) continuousAt_const
  filter_upwards [hg.eventually, hq.eventually] with q hg hq hz
  exact weightedBalance_zero hg (hq.tensor_peel hg.Q_tensor) hj hz hq.split
    (CoreAPI.balance_Q hg hz)

variable [Canvas.EmptyAPI]

lemma balance_L (hp : rad (sp p) < π / 2) (hh : IsTensor h p) (hj : 2 ≤ j) :
    weightedBalance j emptyMetric (L j h) p = 0 := by
  have hg := empty_metric hp.le
  have hz := (z_pos hp).ne'
  refine weightedBalance_zero hg (L_tensor hg hh hj) (by omega) hz
    (lin_split hg hh.smooth hj) (CoreAPI.balance_lin hg (weight_tensor hh) hz ?_)
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  exact CoreAPI.Q_empty (le_of_lt hq)

end Divergence

/-! ### Resolving the resonance

Here is a convenient way of computing the mixed (tangent × normal)
part of the defect one order beyond the indicial calculation.

Write `P` for an extension of the tangential trace-free leading term.
We permit it to "leak" slightly into the normal direction in a collar:

```
P · grad z = z · F modulo dz.
```

Write `D = div P − F`, modulo `dz`; thus morally a divergence
along the wall itself. Suppose `h = P` at the wall. For `j ≥ 3`, by
the indicial calculation

```
Lⱼ h = αⱼ P + z Uⱼ.
```

Expand the mixed part of the linearized Bianchi identity at the
wall, after one division by z. Modulo `dz`,

```
div (Lⱼ h) + (j−4) (αⱼ F + Uⱼ · grad z) = 0,
αⱼ D + (j−3) (αⱼ F + Uⱼ · grad z) = 0.
```

This gives `αⱼ F + Uⱼ · grad z = (j/2) D` unless `j = 3`.
But the equality is quadratic in `j`, so also holds at 3.
In other words, at resonance we get a formula for the mixed part
of `(L₃ h)/z`.
-/

/-- At the wall (`N` unit normal), projection modulo normal covectors.
The same map still annihilates the conormal when we apply in a collar. -/
def tangent (N : V 4) : V 4 →ₗ[ℝ] V 4 where
  toFun v := (N ⬝ᵥ N) • v - (N ⬝ᵥ v) • N
  map_add' v w := by rw [smul_add, dotProduct_add, add_smul, sub_add_sub_comm]
  map_smul' c v := by
    rw [smul_comm, dotProduct_smul, smul_assoc, ← smul_sub]
    rfl

lemma tangent_apply (N v : V 4) :
    tangent N v = (N ⬝ᵥ N) • v - (N ⬝ᵥ v) • N := rfl

lemma tangent_self (N : V 4) : tangent N N = 0 := sub_self _

lemma tangent_cont {n u : V 4 → V 4} (hn : ContinuousAt n p) (hu : ContinuousAt u p) :
    ContinuousAt (fun q => tangent (n q) (u q)) p := by
  have hc : Continuous (fun r : V 4 × V 4 => tangent r.1 r.2) := by
    simp_rw [tangent_apply]
    fun_prop
  have := hc.continuousAt.comp (hn.prodMk_nhds hu)
  exact this

/-- Hypotheses near a wall point, for the mixed-part formula. -/
structure Face (h P : Tensor) (F : V 4 → V 4) (p : V 4) : Prop where
  wall : rad (sp p) = π / 2
  tensor : IsTensor h p
  extension : IsTensor P p
  continuous : ContinuousAt F p
  on_wall : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 →
    h q = P q ∧ P q *ᵥ dz q = 0 ∧ EE.pair (emptyMetric q)⁻¹ (P q) = 0
  leak : ∀ᶠ q in 𝓝 p,
    tangent (dz q) (P q *ᵥ (emptyMetric q)⁻¹ *ᵥ dz q) =
      z q • tangent (dz q) (F q)

namespace Face

variable [Canvas.API] [Canvas.EmptyAPI] [CoreAPI]

variable {P : Tensor} {F : V 4 → V 4} (w : Face h P F p)

include w

private theorem expansion (hj : 2 ≤ j) :
    ∃ U : Tensor, IsTensor U p ∧ L j h =ᶠ[𝓝 p] α j • P + z • U := by
  have hg := empty_metric w.wall.le
  have hd := (L_tensor hg w.tensor hj).sub (w.extension.const_smul (α j))
  have ht : Thick 1 (L j h - α j • P) p := by
    apply Thick.of_val hd.smooth
    have hr : rad (sp p) < π := w.wall.trans_lt (half_lt_self Real.pi_pos)
    filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hr),
      w.on_wall, w.tensor.symm] with q hr hw hs hz
    have hq := (z_zero_iff (le_of_lt hr)).mp hz
    obtain ⟨e, tan, trace⟩ := hw hq
    rw [Pi.sub_apply, L_wall hq hs (by rwa [e]), e, indicial, trace,
      zero_smul, sub_zero, mul_zero, zero_smul, sub_zero, Pi.smul_apply, sub_self]
  refine ⟨_, ht.tensor_peel hd, ?_⟩
  filter_upwards [ht.split] with q hq
  rw [Pi.sub_apply, pow_one, sub_eq_iff_eq_add'] at hq
  exact hq

private theorem limit_balance (hj : 2 ≤ j) {U : Tensor} (hU : IsTensor U p)
    (e : L j h =ᶠ[𝓝 p] α j • P + z • U) :
    tangent (dz p) (Coord.div emptyMetric (L j h) p) +
      ((j : ℝ) - 4) • (α j • tangent (dz p) (F p) +
        tangent (dz p) (U p *ᵥ dz p)) = 0 := by
  have hg := empty_metric w.wall.le
  let b (q : V 4) :=
    α j • tangent (dz q) (F q) + tangent (dz q) (U q *ᵥ (emptyMetric q)⁻¹ *ᵥ dz q)
  let r (q : V 4) :=
    tangent (dz q) (Coord.div emptyMetric (L j h) q) + ((j : ℝ) - 4) • b q
  have hz := dz_smooth (p := p) |>.continuousAt
  have hb : ContinuousAt b p :=
    ((tangent_cont hz w.continuous).const_smul (α j)).add
      (tangent_cont hz (mulVec_cont hU.smooth.continuousAt
        (mulVec_cont hg.metric.inv_contDiffAt.continuousAt hz)))
  have hr : ContinuousAt r p :=
    (tangent_cont hz (div_cont hg (L_smooth (j := j) hg w.tensor.smooth))).add
      (hb.const_smul ((j : ℝ) - 4))
  suffices he : r p = 0 by simpa only [r, b, (wallPair w.wall).normal_inv] using he
  refine tendsto_nhds_unique_of_frequently_eq hr tendsto_const_nhds ?_
  refine ((frequently_interior w.wall.le).and_eventually
    (w.tensor.eventually.and (e.and w.leak))).mono ?_
  rintro q ⟨hq, hh, eq, hF⟩
  have he : tangent (dz q) (L j h q *ᵥ (emptyMetric q)⁻¹ *ᵥ dz q) = z q • b q := by
    change L j h q = α j • P q + z q • U q at eq
    rw [eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      map_add, map_smul, map_smul, hF, smul_comm, ← smul_add]
  have ha := congrArg (tangent (dz q)) (balance_L hq hh hj)
  rw [weightedBalance, map_add, map_add, map_smul, map_smul, map_smul, tangent_self,
    smul_zero, add_zero, he, smul_comm ((j : ℝ) - 4), ← smul_add, map_zero] at ha
  exact (smul_eq_zero.mp ha).resolve_left (z_pos hq).ne'

private theorem beyond (hj : 4 ≤ j) :
    ∃ U : Tensor, IsTensor U p ∧ L j h =ᶠ[𝓝 p] α j • P + z • U ∧
      tangent (dz p) (U p *ᵥ dz p) =
        ((j : ℝ) / 2) • tangent (dz p) (Coord.div emptyMetric P p - F p) -
        α j • tangent (dz p) (F p) := by
  have hj' : 2 ≤ j := by omega
  obtain ⟨U, hu, e⟩ := expansion w hj'
  refine ⟨U, hu, e, ?_⟩
  have hg := empty_metric w.wall.le
  have hp := w.extension.const_smul (α j)
  have dc : Coord.div emptyMetric (α j • P) p =
      α j • Coord.div emptyMetric P p := by
    have ed : (fun i => pd i (fun _ => α j) p) = 0 := by
      ext i
      rw [pd, fderiv_fun_const]
      rfl
    have := div_smul hg w.extension (f := fun _ => α j) smooth_const
    rw [ed, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at this
    exact this
  have dzU : Coord.div emptyMetric (z • U) p = U p *ᵥ dz p := by
    rw [div_smul hg hu smooth_z, z_wall w.wall, zero_smul, zero_add]
    change U p *ᵥ (emptyMetric p)⁻¹ *ᵥ dz p = _
    rw [(wallPair w.wall).normal_inv]
  have ha := limit_balance w hj' hu e
  have hzU : Smooth (z • U) p := smooth_z.smul hu.smooth
  erw [Coord.div_congr (EventuallyEq.refl ..) e, div_add hp.smooth hzU,
    dc, dzU, map_add, map_smul] at ha
  rw [map_sub]
  have hj₀ : (j : ℝ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show j ≠ 3 by omega))
  apply smul_right_injective _ hj₀
  unfold α at ha ⊢
  linear_combination (norm := module) ha

theorem resonant :
    ∃ U : Tensor, IsTensor U p ∧ L 3 h =ᶠ[𝓝 p] z • U ∧
      tangent (dz p) (U p *ᵥ dz p) =
        (3 / 2 : ℝ) • tangent (dz p) (Coord.div emptyMetric P p - F p) := by
  obtain ⟨r, hr, er, tr⟩ := beyond (j := 4) w le_rfl
  obtain ⟨s, hs, es, ts⟩ := beyond (j := 5) w (by decide)
  obtain ⟨t, ht, et, tt⟩ := beyond (j := 6) w (by decide)
  refine ⟨_, ((hr.const_smul 3).sub (hs.const_smul 3)).add ht, ?_, ?_⟩
  · filter_upwards [er, es, et, w.tensor.smooth.eventually] with q er es et hh
    rw [L_interp hh, er, es, et]
    change
      (3 : ℝ) • (α _ • P q + z q • r q) -
      (3 : ℝ) • (α _ • P q + z q • s q) +
      (α _ • P q + z q • t q) =
        z q • ((3 : ℝ) • r q - (3 : ℝ) • s q + t q)
    unfold α
    module
  · rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Matrix.add_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, map_add, map_sub, map_smul,
      map_smul, tr, ts, tt]
    unfold α
    module

/-- The mixed defect formula, formulated directly for a perturbation
equal to `z^3 h` as germs. -/
theorem flux (e : k =ᶠ[𝓝 p] weight 3 h) :
    Thick 4 (lin emptyMetric k) p ∧
    tangent (dz p) (peel 4 (lin emptyMetric k) p *ᵥ dz p) =
      (3 / 2 : ℝ) • tangent (dz p) (Coord.div emptyMetric P p - F p) := by
  obtain ⟨U, hu, eu, he⟩ := resonant w
  have e₃ := lin_split (empty_metric w.wall.le) w.tensor.smooth (j := 3) (by decide)
  have e₄ : lin emptyMetric k =ᶠ[𝓝 p] (fun q => z q ^ 4 • U q) := by
    filter_upwards [e.eventually_nhds, e₃, eu] with q e e₃ eu
    rw [lin_congr (EventuallyEq.refl ..) e, e₃, weight, eu, pow_succ _ 3, mul_smul]
    rfl
  refine ⟨Thick.mk_split hu.smooth e₄, ?_⟩
  rw [(Thick.peel_split hu.smooth e₄).self_of_nhds]
  exact he

end Face

/-! ### Advancing the formal solution -/

/-- Read the next coefficient, on the wall. -/
def fill (j : ℕ) (g : Tensor) : Tensor :=
  fun p => repair j (emptyMetric p) (dz p) (peel j (Q g) p)

/-- Inductive invariant. Roughly, Q vanishes to order j.
Used for j≥4; at 4 with mixed-component compatibility. -/
structure Layer (j : ℕ) (g : Tensor) (p : V 4) : Prop where
  wall : rad (sp p) = π / 2
  metric : MetricHere g p
  hem : Thick 3 (g - emptyMetric) p
  residual : Thick j (Q g) p
  resonance : j = 4 → tangent (dz p) (peel j (Q g) p *ᵥ dz p) = 0

namespace Layer

lemma z_zero (l : Layer j g p) : z p = 0 :=
  z_wall l.wall

lemma value (l : Layer j g p) : g p = emptyMetric p :=
  sub_eq_zero.mp (l.hem.val l.z_zero)

variable [Canvas.API] [Canvas.EmptyAPI] [CoreAPI]

lemma fill_symm (l : Layer j g p) : (fill j g p).IsSymm :=
  repair_symm (empty_metric l.wall.le).isSymm (l.residual.symm_peel l.metric.Q_tensor)

private lemma solves (l : Layer j g p) (hj : 4 ≤ j) :
    fill j g p *ᵥ dz p = 0 ∧
    indicial j (emptyMetric p) (dz p) (fill j g p) = -peel j (Q g) p := by
  have h := balance_peel l.metric l.residual (by omega)
  have w := wallPair l.wall
  rw [weightedBalance, l.z_zero, zero_smul, zero_add, l.value, w.normal_inv] at h
  have ht : tangent (dz p) (peel j (Q g) p *ᵥ dz p) = 0 := by
    by_cases he : j = 4
    · exact l.resonance he
    have hn : (j : ℝ) - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    have e := congrArg (tangent (dz p)) h
    rw [map_add, map_smul, map_smul, tangent_self, smul_zero, add_zero, map_zero] at e
    exact (smul_eq_zero.mp e).resolve_left hn
  apply w.solves (by exact_mod_cast (show 3 < j from hj))
  · have e := congrArg (dotProduct (dz p)) h
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, w.unit, dotProduct_zero,
      smul_eq_mul, smul_eq_mul, mul_one] at e
    linear_combination e
  · rwa [tangent_apply, w.unit, one_smul, sub_eq_zero] at ht

private lemma vary {n : ℕ} (l : Layer j g p) (hn : 3 ≤ n)
    (hk : IsTensor k p) (ho : Thick n k p) :
    MetricHere (g + k) p ∧ Thick 3 (g + k - emptyMetric) p ∧
      Thick (3 + n) (Q (g + k) - Q g - lin emptyMetric k) p := by
  have hm : MetricHere (g + k) p := by
    refine ⟨l.metric.toIsTensor.add hk, ?_⟩
    rw [Pi.add_apply, (ho.of_le hn).val l.z_zero, add_zero]
    exact l.metric.det
  have hh : Thick 3 (g + k - emptyMetric) p := by
    rw [add_sub_right_comm]
    exact l.hem.add (ho.of_le hn)
  refine ⟨hm, hh, ?_⟩
  simpa only [add_sub_cancel_left] using Thick.remainder hm l.metric
    (empty_metric l.wall.le) hh l.hem (by decide) (k := n) (by rwa [add_sub_cancel_left])

/-- Step at the special third order. We may start from `Layer 5`.
After adding the cubic term there is a new error of order 4.
The mixed-part calculation gives the necessary resonance condition. -/
theorem launch (l : Layer 5 g p) {F : V 4 → V 4}
    (w : Face h h F p)
    (ht : tangent (dz p) (Coord.div emptyMetric h p - F p) = 0) :
    Layer 4 (g + weight 3 h) p := by
  let k := weight 3 h
  obtain ⟨hm, hh, he⟩ := l.vary le_rfl (weight_tensor w.tensor) (weight_thick w.tensor.smooth)
  have hs : Thick 5 (Q (g + k) - lin emptyMetric k) p := by
    rw [← sub_add_cancel (Q (g + k)) (Q g), add_sub_right_comm]
    exact (he.of_le (by decide)).add l.residual
  obtain ⟨hf, hf'⟩ := w.flux (k := k) (EventuallyEq.refl ..)
  have hd : Thick 4 (Q (g + k)) p := by
    rw [← sub_add_cancel (Q (g + k)) (lin emptyMetric k)]
    exact (hs.of_le (by decide)).add hf
  refine ⟨w.wall, hm, hh, hd, fun _ => ?_⟩
  rw [(hd.peel_eq_iff hf l.z_zero).mpr (hs.order l.z_zero), hf', ht, smul_zero]

/-- Ordinary step. The hypothesis means that along the wall we have the
existing formal solution at level j, and `h` is its next coefficient. -/
theorem advance (hj : 4 ≤ j) (hp : rad (sp p) = π / 2) (hh : IsTensor h p)
    (hw : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 →
      Layer j g q ∧ h q = fill j g q) :
    Layer (j + 1) (g + weight j h) p := by
  have l := (hw.self_of_nhds hp).1
  obtain ⟨hm, ht, he⟩ := l.vary (n := j) (by omega) (weight_tensor hh) (weight_thick hh.smooth)
  refine ⟨hp, hm, ht, ?_, fun h => False.elim (by omega)⟩
  suffices hs : Thick (j + 1) (Q g + lin emptyMetric (weight j h)) p by
    rw [← sub_add_cancel (Q (g + weight j h)) (Q g + lin emptyMetric (weight j h)),
      ← sub_sub]
    exact (he.of_le (by omega)).add hs
  have hg := empty_metric hp.le
  have hv : Thick 1 (peel j (Q g) + L j h) p := by
    refine Thick.of_val (l.residual.smooth_peel.add (L_smooth hg hh.smooth)) ?_
    have hr := hp.trans_lt (half_lt_self Real.pi_pos)
    filter_upwards [hw, hh.symm,
      continuous_radius.continuousAt.eventually (gt_mem_nhds hr)] with q hw hs hr hz
    obtain ⟨lq, e⟩ := hw ((z_zero_iff (le_of_lt hr)).mp hz)
    obtain ⟨he, hc⟩ := lq.solves hj
    rw [Pi.add_apply, L_wall lq.wall hs (by rwa [e]), e, hc, add_neg_cancel]
  refine ((Thick.factor_pow (k := j)).smul hv).congr ?_
  filter_upwards [l.residual.split, lin_split hg hh.smooth (j := j) (by omega)]
    with q h₁ h₂
  rw [Pi.add_apply, h₁, h₂, weight, Pi.add_apply, smul_add]

end Layer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet
