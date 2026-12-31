module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Division
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Basic identities for the compact Einstein operator

Provider for `WC.CoreAPI`. See ADS, `aexit`, launch theorem, constraint
correction; also SB ADg2.

For smoothness of the operator on weighted jets we use compatibility
of curvature polynomials with relations closed under ring operations.

For its geometric identities we compare with another weighting convention.
Our Q uses ordinary derivatives of the compact metric multiplied by powers
of z. In `WAction`, B uses *regularized* derivatives of the physical metric
(which still make sense at z = 0). We identify them via the
pointwise conformal law; this works throughout, including at z = 0.
The latter notation lets us invoke the variational and Bianchi results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.CoreProof

set_option autoImplicit false

noncomputable section

open Filter Canvas Ext Cal
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

local notation "M" => Mat 4 4
local notation "ι" => Fin 4

variable {p : V 4} {g h : Tensor}

/-! ## Smoothness -/

section Regularity
open SmoothBranching.Extensions

/-- Algebraic formula for `op`, with in particular `u` standing for the inverse. -/
def formula {R : Type} [CommRing R] [Algebra ℚ R]
    (v : ι → R) (a g u : Matrix ι ι R)
    (d : ι → Matrix ι ι R) (e : ι → ι → Matrix ι ι R) : Matrix ι ι R :=
  let μ := v ⬝ᵥ (u *ᵥ v)
  let t := EE.hess (EE.christ u d) v a
  EE.einstein 0 g u d e +
    ((2 : R) • t + (3 * (μ - 1) - 2 * EE.pair u t) • g)

def zeta (p : V 4) : M :=
  Matrix.of fun i j => z p * pd i (pd j z) p

lemma op_eq (p : V 4) (j : J) :
    op p j = formula (dz p) (zeta p) j.1 j.1⁻¹ j.2.1 j.2.2 := rfl

lemma compatible {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (P : EE.Rel R S) {v v' a a' g g' u u' d d' e e'}
    (hv : P.vec 0 v v') (ha : P.mat 0 a a') (hg : P.mat 0 g g') (hu : P.mat 0 u u')
    (hd : ∀ i, P.mat 0 (d i) (d' i)) (he : ∀ i j, P.mat 0 (e i j) (e' i j)) :
    P.mat 0 (formula v a g u d e) (formula v' a' g' u' d' e') := by
  have ht : P.mat 0 (EE.hess (EE.christ u d) v a) (EE.hess (EE.christ u' d') v' a') :=
    fun i j => P.sub (ha i j) (P.sum fun k => P.mul (P.christ hu hd k i j) (hv k))
  exact P.add_mat (P.einstein P.zero hg hu hd he) (P.add_mat
    (P.smul_mat P.two ht)
    (P.smul_mat (P.sub
      (P.mul P.three (P.sub (P.dotProduct hv (P.mulVec hu hv)) P.one))
      (P.mul P.two (P.pair hu ht))) hg))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Test smoothness, with evaluation to track the pointwise formula. -/
def test (x y : X) : EE.Rel (X → ℝ) ℝ where
  r _ f a := ContDiffAt ℝ ∞ f x ∧ f y = a
  mono h _ := h
  add h k := ⟨h.1.add k.1, congrArg₂ _ h.2 k.2⟩
  mul h k := ⟨h.1.mul k.1, congrArg₂ _ h.2 k.2⟩
  neg h := ⟨h.1.neg, congrArg _ h.2⟩
  zero := ⟨contDiffAt_const, rfl⟩
  one := ⟨contDiffAt_const, rfl⟩
  half := ⟨contDiffAt_const, rfl⟩

def pack (g : X → M) : Matrix ι ι (X → ℝ) :=
  Matrix.of fun i j x => g x i j

lemma test_pack {x : X} (y : X) {g : X → M} (hg : ContDiffAt ℝ ∞ g x) :
    (test x y).mat 0 (pack g) (g y) :=
  fun i j => ⟨hg.matrix_elem i j, rfl⟩

lemma test_result {x : X} {G : Matrix ι ι (X → ℝ)} {g : X → M}
    (h : ∀ y, (test x y).mat 0 G (g y)) :
    ContDiffAt ℝ ∞ g x :=
  contDiffAt_matrix.mpr fun i j => by
    have e : (fun y => g y i j) = G i j := funext fun y => (h y i j).2.symm
    exact e.symm ▸ (h x i j).1

/-- To prove smoothness (here C^∞ at a point) of the entries, instantiate
compatibility with `test` and do the algebra in the ring of functions. -/
lemma cd_formula {x : X} {v : X → V 4} {a g u : X → M}
    {d : X → ι → M} {e : X → ι → ι → M}
    (hv : ContDiffAt ℝ ∞ v x) (ha : ContDiffAt ℝ ∞ a x)
    (hg : ContDiffAt ℝ ∞ g x) (hu : ContDiffAt ℝ ∞ u x)
    (hd : ContDiffAt ℝ ∞ d x) (he : ContDiffAt ℝ ∞ e x) :
    ContDiffAt ℝ ∞ (fun y => formula (v y) (a y) (g y) (u y) (d y) (e y)) x :=
  test_result (G := formula (fun i y => v y i) (pack a) (pack g) (pack u)
      (fun i => pack fun y => d y i) (fun i j => pack fun y => e y i j)) fun y =>
    compatible _ (fun i => ⟨contDiffAt_pi.mp hv i, rfl⟩)
      (test_pack y ha) (test_pack y hg) (test_pack y hu)
      (fun i => test_pack y (contDiffAt_pi.mp hd i))
      (fun i j => test_pack y (contDiffAt_pi.mp (contDiffAt_pi.mp he i) j))

lemma cd_op [Canvas.API] {x : V 4 × J} (hu : x.2.1.det ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry op) x := by
  have hv : ContDiffAt ℝ ∞ dz x.1 := contDiffAt_pi.mpr fun i => (smooth_z.pd i).cd
  have ha : ContDiffAt ℝ ∞ zeta x.1 :=
    contDiffAt_matrix.mpr fun i j => smooth_z.cd.mul ((smooth_z.pd j).pd i).cd
  have hj := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := x)
  exact cd_formula (hv.comp _ contDiffAt_fst) (ha.comp _ contDiffAt_fst)
    hj.fst (hj.fst.matrix_inv hu) hj.snd.fst hj.snd.snd

lemma smooth_op [Canvas.API] (p : V 4) (j : J) (hu : j.1.det ≠ 0) :
    Smooth (Function.uncurry op) (p, j) :=
  have hc : ContinuousAt (fun x : V 4 × J => x.2.1.det) (p, j) :=
    continuous_snd.fst.matrix_det.continuousAt
  (hc.eventually_ne hu).mono fun _ => cd_op

lemma smooth_jet [Canvas.API] (hg : Smooth g p) :
    Smooth (jet g) p :=
  hg.prodMk ((Smooth.pi fun i => smooth_z.smul (hg.pd i)).prodMk
    (Smooth.pi fun i => Smooth.pi fun j => (smooth_z.pow 2).smul ((hg.pd j).pd i)))

end Regularity

/-! ## Weighted jets and operator identification -/

section Weighted

lemma dim : Fintype.card ι = 4 := Fintype.card_fin _

lemma adjust_adjust {g : M} (hs : g.IsSymm) (hu : g.det ≠ 0) (t : M) :
    adjust g (adjust g t) = t :=
  EE.IsMetric.rev_rev ⟨hs, hu.isUnit⟩ dim t

lemma niceM_of (hg : Smooth g p) : niceM g p :=
  niceM_real.mpr hg

lemma metric_of (hg : MetricHere g p) : EE.Spot.IsMetricAt g p :=
  ⟨niceM_of hg.smooth, hg.symm, hg.det⟩

lemma sym_of (hg : IsTensor g p) : WAction.SymAt g p :=
  ⟨niceM_of hg.smooth, hg.symm⟩

lemma z_nice [Canvas.API] : nice z p :=
  smooth_z

lemma dz_eq (p : V 4) : WAction.dz ℝ z p = dz p := rfl

lemma zeta_eq (p : V 4) : zeta p = z p • WAction.ddz ℝ z p := rfl

lemma zeta_symm [Canvas.API] : (zeta p).IsSymm := by
  have h : ContDiffAt ℝ 2 z p := smooth_z.cd.of_le (by decide)
  exact Matrix.IsSymm.ext fun i j => congrArg _ (pd_comm h j i)

def scaled (c : ℝ) : J →ₗ[ℝ] J where
  toFun j := (j.1, c • j.2.1, c ^ 2 • j.2.2)
  map_add' _ _ := Prod.ext rfl (Prod.ext (smul_add ..) (smul_add ..))
  map_smul' _ _ := Prod.ext rfl (Prod.ext (smul_comm ..) (smul_comm ..))

lemma jet_eq (hg : Smooth g p) :
    jet g p = scaled (z p) (WAction.jet g p) := by
  have hn := niceM_of hg
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · exact congrArg ((z p) • ·) (EE.Spot.dm_real hn i).symm
  · exact congrArg ((z p ^ 2) • ·) (EE.Spot.ddm_real hn i j).symm

lemma jet_add (hg : Smooth g p) (hh : Smooth h p) :
    jet (g + h) p = jet g p + jet h p := by
  rw [jet_eq (hg.add hh), jet_eq hg, jet_eq hh, ← map_add]
  exact congrArg _ ((WAction.jet_slot _).add (niceM_of hg) (niceM_of hh))

lemma jet_smul (hg : Smooth g p) (a : ℝ) :
    jet (a • g) p = a • jet g p := by
  rw [jet_eq (hg.const_smul a), jet_eq hg, ← map_smul]
  exact congrArg _ ((WAction.jet_slot _).smul a (niceM_of hg))

lemma jet_metric (hg : MetricHere g p) :
    EE.IsMetricJet (jet g p).1 (jet g p).2.1 (jet g p).2.2 := by
  rw [jet_eq hg.smooth]
  have hn := niceM_of hg.smooth
  exact {
    isUnit_det := hg.det.isUnit
    isSymm := hg.isSymm
    d_symm := fun i => (EE.Spot.dm_isSymm hn hg.symm i).smul (z p)
    dd_symm := fun i j => (EE.Spot.ddm_isSymm hn hg.symm i j).smul (z p ^ 2)
    comm := fun i j => congrArg ((z p ^ 2) • ·) (EE.Spot.ddm_comm hn i j)
  }

/-- Accounting for the weights before conformal change. On
the right-hand side `weight` is evaluated at unit conformal factor,
so it just implements the product rule for a conformal change. -/
lemma weight_scaled (c : ℝ) (v : V 4) (a : M) (j : J) :
    WAction.Raw.weight c v a j = WAction.Raw.weight 1 v (c • a) (scaled c j) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun k => ?_))
  · exact (congrArg (· - _) (one_smul ℝ _)).symm
  · simp only [WAction.Raw.weight, one_pow, one_smul, mul_one, Matrix.smul_apply, smul_eq_mul]
    rw [mul_smul, smul_add c, smul_add c, ← mul_smul c, smul_comm c (v k), smul_comm c (v i)]
    rfl

def ein (j : J) : M :=
  EE.einstein (-3) j.1 j.1⁻¹ j.2.1 j.2.2

lemma weight_formula [EE.Theory] (v : V 4) {a : M} (ha : a.IsSymm)
    {j : J} (hj : EE.IsMetricJet j.1 j.2.1 j.2.2) :
    ein (WAction.Raw.weight 1 v a j) = formula v a j.1 j.1⁻¹ j.2.1 j.2.2 := by
  refine ((hj.weightFacts 1 v ha).einstein_weight dim (-3)).trans ?_
  simp only [EE.conformalTerm, one_smul, EE.pair_sub, EE.pair_smul, hj.isMetric.pair_inv_self,
    dim, Nat.cast_ofNat, one_pow, formula]
  rw [EE.Spot.half_real, add_assoc, smul_sub, sub_add_eq_add_sub, smul_smul]
  rw [add_sub_assoc, ← sub_smul]
  congr 3
  ring

variable [Canvas.API] [EE.Theory]

lemma Q_B (hg : MetricHere g p) :
    Q g p = WAction.B z g p := by
  have w : WAction.wjet z g p =
      WAction.Raw.weight 1 (dz p) (zeta p) (jet g p) := by
    rw [jet_eq hg.smooth, zeta_eq]
    exact weight_scaled ..
  change op _ _ = ein (WAction.wjet _ _ _)
  rw [op_eq, w, weight_formula _ zeta_symm (jet_metric hg)]

lemma Q_B_near (hg : MetricHere g p) : Q g =ᶠ[𝓝 p] WAction.B z g :=
  hg.eventually.mono fun _ => Q_B

lemma tensor_Q [WAction.Theory] (hg : MetricHere g p) : IsTensor (Q g) p :=
  ⟨(smooth_op p (jet g p) hg.det).comp (f := fun q => (q, jet g q))
    (smooth_id.prodMk (smooth_jet hg.smooth)),
    hg.eventually.mono fun _ h => by
      rw [Q_B h]
      exact (WAction.Theory.regular dim z_nice (metric_of h)).symm_T .ein 0⟩

end Weighted

/-! ## Variation -/

section Variation

def run (g h : Tensor) (t : ℝ) := g + t • h

lemma run_zero (g h : Tensor) : run g h 0 = g := by rw [run, zero_smul, add_zero]

lemma near_run (hg : MetricHere g p) (hh : IsTensor h p) :
    ∀ᶠ t in 𝓝 0, MetricHere (run g h t) p := by
  have hc : ContinuousAt (fun t => (run g h t p).det) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det.continuousAt
  have hd : (run g h 0 p).det ≠ 0 := by rw [run_zero]; exact hg.det
  exact (hc.eventually_ne hd).mono fun _ ht => ⟨hg.toIsTensor.add (hh.const_smul _), ht⟩

lemma has_dot {f : ℝ → M} (hf : niceAtM f 0) :
    HasDerivAt f (dotM f 0) 0 := by
  rw [dotM_real hf]
  exact (niceAtM_real.mp hf).differentiableAt.hasDerivAt

lemma has_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x

lemma vel_run (g h : Tensor) : WAction.vel (run g h) 0 = h := by
  funext p
  have hn : Smooth (fun t => run g h t p) 0 :=
    smooth_const.add (smooth_id.smul smooth_const)
  exact (has_dot (niceAtM_real.mpr hn)).unique (has_line (g p) (h p))

variable [Canvas.API]

lemma variation_T (hg : MetricHere g p) (hh : IsTensor h p) (o : WAction.Kind) :
    HasDerivAt (fun t => WAction.T o z 0 (run g h t) p) (WAction.dT o z 0 g h p) 0 := by
  have hs : Smooth Prod.snd ((0 : ℝ), p) := smooth_of contDiff_snd
  have hn : niceJointM (run g h) 0 p := niceJointM_real.mpr
    ((hg.smooth.comp (f := Prod.snd) hs).add ((smooth_of contDiff_fst).smul
      (hh.smooth.comp (f := Prod.snd) hs)))
  have hd : (run g h 0 p).det ≠ 0 := by rw [run_zero]; exact hg.det
  have hm := WAction.dotM_T o z (WAction.moves_zero hn hd)
  have he := WAction.niceJoint_T (μ := 0) o z_nice
    (niceJoint_real.mpr (smooth_const (a := (0 : ℝ)))) hn hd
  have hf := has_dot he.time
  rw [hm, vel_run, run_zero] at hf
  exact hf

lemma variation (hg : MetricHere g p) (hh : IsTensor h p) :
    HasDerivAt (fun t => Q (run g h t) p) (lin g h p) 0 := by
  have ho : Smooth (op p) (jet g p) :=
    (smooth_op p (jet g p) hg.det).comp (smooth_const.prodMk smooth_id)
  have hj : HasDerivAt (fun t => jet (run g h t) p) (jet h p) 0 := by
    simp only [run, jet_add hg.smooth (hh.smooth.const_smul _), jet_smul hh.smooth]
    exact has_line ..
  exact HasFDerivAt.comp_hasDerivAt_of_eq _ ho.diff.hasFDerivAt hj (by rw [run_zero])

variable [EE.Theory]

/-- Identify the linearized operators by taking the derivative on a line. -/
lemma lin_dB (hg : MetricHere g p) (hh : IsTensor h p) :
    lin g h p = WAction.dB z g h p :=
  (variation hg hh).unique ((variation_T hg hh .ein).congr_of_eventuallyEq
    ((near_run hg hh).mono fun _ h => Q_B h))

lemma lin_dB_near (hg : MetricHere g p) (hh : IsTensor h p) :
    lin g h =ᶠ[𝓝 p] WAction.dB z g h :=
  (hg.eventually.and hh.eventually).mono fun _ a => lin_dB a.1 a.2

lemma tensor_lin [WAction.Theory] (hg : MetricHere g p) (hh : IsTensor h p) :
    IsTensor (lin g h) p := by
  refine IsTensor.congr ⟨?_, ?_⟩ (lin_dB_near hg hh)
  · exact niceM_real.mp (WAction.nice_dB z_nice (metric_of hg).nice hg.det (sym_of hh).nice)
  · exact (hg.eventually.and hh.eventually).mono fun _ a =>
      (WAction.Theory.regular dim z_nice (metric_of a.1)).symm_dT .ein 0 (sym_of a.2)

lemma Q_N (hg : MetricHere g p) :
    adjust (g p) (Q g p) = WAction.N z g p := by
  rw [Q_B hg, WAction.B_rev z dim (metric_of hg).isMetric]
  exact adjust_adjust hg.isSymm hg.det _

lemma lin_dN (hg : MetricHere g p) (hh : IsTensor h p) (hv : Q g p = 0) :
    adjust (g p) (lin g h p) = WAction.dN z g h p := by
  have hn : WAction.N z g p = 0 := by rw [← Q_N hg, hv, adjust, EE.rev_zero]
  rw [lin_dB hg hh, WAction.dB,
    WAction.convert_dT _ _ _ dim (metric_of hg).isMetric hh.isSymm hn]
  exact adjust_adjust hg.isSymm hg.det _

end Variation

/-! ## Transferring physical and Bianchi identities -/

lemma basic_metric (hg : Basic 1 ∞ g p) : MetricHere g p :=
  ⟨⟨hg.near_cd, hg.near_sliced.mono fun _ h => h.isSymm⟩, hg.sliced.det_ne⟩

lemma zero_of (hg : MetricHere g p) {t : M} (ht : adjust (g p) t = 0) : t = 0 :=
  ((metric_of hg).isMetric.rev_zero_iff dim t).mp ht

/-- Bridge conservation using a local identity of tensors. -/
lemma conserve {a b : Tensor} (hg : MetricHere g p) (ha : IsTensor a p)
    (e : a =ᶠ[𝓝 p] b) (hb : WAction.BalanceC z g p b) :
    balance g a p = 0 := by
  have h : WAction.BalanceC z g p a := by
    rw [WAction.BalanceC, WAction.divC_congr (sym_of ha).nice e, e.eq_of_nhds]
    exact hb
  have hdiv := EE.Spot.divCov_real (metric_of hg).nice (sym_of ha).nice
  rw [WAction.BalanceC, WAction.divC, hdiv, dz_eq] at h
  simp only [balance, sub_add_eq_add_sub, h, sub_self]

variable [Canvas.API] [WAction.Theory]

lemma inside (hg : MetricHere g p) (hz : z p ≠ 0) :
    WAction.Interior z g p :=
  WAction.Theory.interior dim z_nice (metric_of hg) hz

lemma err_N (hg : MetricHere g p) (hz : z p ≠ 0) :
    z p ^ 2 • err g p = WAction.N z g p := by
  have i := inside hg hz
  rw [i.phys_N, EE.Spot.ricci_real i.phys_metric.nice i.phys_metric.det_ne]
  rfl

variable [EE.Theory]

lemma phys_Q (hg : MetricHere g p) (hz : z p ≠ 0) :
    Q g p = z p ^ 2 • (Coord.einstein (phys 1 g) p - (3 : ℝ) • phys 1 g p) := by
  have i := inside hg hz
  rw [Q_B hg, i.phys_B, EE.Spot.einstein_real i.phys_metric.nice i.phys_metric.det_ne,
    neg_smul]
  rfl

lemma ricci_Q (hg : MetricHere g p) (hz : z p ≠ 0) :
    adjust (g p) (Q g p) = z p ^ 2 • err g p :=
  (Q_N hg).trans (err_N hg hz).symm

lemma ricci_lin (hg : MetricHere g p) (hh : IsTensor h p)
    (hz : z p ≠ 0) (hv : Q g p = 0) :
    HasDerivAt (fun t : ℝ => z p ^ 2 • err (g + t • h) p) (adjust (g p) (lin g h p)) 0 := by
  rw [lin_dN hg hh hv]
  exact (variation_T hg hh .ric).congr_of_eventuallyEq
    ((near_run hg hh).mono fun _ ht => err_N ht hz)

lemma balance_Q (hg : MetricHere g p) (hz : z p ≠ 0) :
    balance g (Q g) p = 0 :=
  conserve hg (tensor_Q hg) (Q_B_near hg) (inside hg hz).bianchiB.base

lemma balance_lin (hg : MetricHere g p) (hh : IsTensor h p)
    (hz : z p ≠ 0) (hv : Q g =ᶠ[𝓝 p] 0) :
    balance g (lin g h) p = 0 :=
  conserve hg (tensor_lin hg hh) (lin_dB_near hg hh)
    ((inside hg hz).bianchiB.first (sym_of hh) ((Q_B_near hg).symm.trans hv))

lemma valid_Q (hg : Valid 1 ∞ g p) (hp : rad (sp p) < π / 2) :
    Q g p = 0 := by
  have hm := basic_metric hg.toBasic
  apply zero_of hm
  rw [ricci_Q hm (z_pos hp).ne', err, hg.ricci (by rwa [one_mul]), one_pow, mul_one, neg_smul,
    neg_add_cancel, smul_zero]

variable [Canvas.EmptyAPI]

lemma Q_empty (hp : rad (sp p) ≤ π / 2) : Q emptyMetric p = 0 :=
  have hm := basic_metric (EmptyAPI.valid hp).toBasic
  tendsto_nhds_unique_of_frequently_eq (tensor_Q hm).cd.continuousAt tendsto_const_nhds
    ((frequently_interior hp).mono fun _ h => valid_Q (EmptyAPI.valid h.le) h)

lemma lin_empty (hh : Pencil h p) (hp : rad (sp p) < π / 2) :
    lin emptyMetric h p = 0 := by
  have hm := basic_metric (EmptyAPI.valid hp.le).toBasic
  have hv := ricci_lin hm hh.toIsTensor (z_pos hp).ne' (Q_empty hp.le)
  apply zero_of hm
  simpa only [smul_zero] using hv.unique ((hh.equation hp).const_smul (z p ^ 2))

public theorem supply : CoreAPI where
  smooth_z := cd_z
  smooth_op := smooth_op
  smooth_jet := smooth_jet
  jet_add := jet_add
  jet_smul := jet_smul
  adjust_adjust := adjust_adjust
  tensor_Q := tensor_Q
  phys_Q := phys_Q
  ricci_Q := ricci_Q
  tensor_lin := tensor_lin
  variation := variation
  ricci_lin := ricci_lin
  balance_Q := balance_Q
  balance_lin := balance_lin
  basic_metric := basic_metric
  valid_Q := valid_Q
  Q_empty := Q_empty
  lin_empty := lin_empty

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.WC.CoreProof.supply

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.CoreProof
