module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordVariation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Full Hamilton equations, null propagation and conformal invariance

Here `p` normally denotes the full momentum (including temporal
component). No need for temporal coordinates. `hamAt_iff` and
`fullRhs_snd_inv` exhibit the canonical Hamilton equations for
half the squared momentum, times a scalar factor.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est TensRing

open Function Set Filter Topology

variable {d : ℕ} {G : X d → Mat d}
variable {x y v A : ℝ → X d} {I J : Set ℝ} {s t : ℝ}

variable {p q : ℝ → X d} {a b : ℝ}

/-- Full geodesic Hamiltonian vector field in raised-velocity formulation. -/
def fullRhs (G : X d → Mat d) (z : X d × X d) : X d × X d :=
  let v := (G z.1).inv.mv z.2
  (v, (conn G z.1 v).tp.mv z.2)

-- begin internal

open Mat

private lemma ham_iff : HamAt G x p a I t ↔
    HasDerivWithinAt x (a • (G (x t)).inv.mv (p t)) I t ∧
    CoAt G (x t) (a • (G (x t)).inv.mv (p t)) p 0 I t :=
  ⟨fun h => ⟨h.deriv, h.momentum⟩, fun h => ⟨h.1, h.2⟩⟩

private lemma null_iff : NullAt G x p a I t ↔
    HamAt G x p a I t ∧ (G (x t)).inv.bil (p t) (p t) = 0 :=
  ⟨fun h => ⟨h.toHamAt, h.null⟩, fun h => ⟨h.1, h.2⟩⟩

-- end internal

lemma hamAt_iff :
    HamAt G x p a I t ↔
      HasDerivWithinAt (fun u => (x u, p u)) (a • fullRhs G (x t, p t)) I t := /-impl-/ by
  rw [ham_iff, CoAt, conn_smul, tp_smul, smul_mv, zero_add]
  exact ⟨fun h => h.1.prodMk h.2, fun h => ⟨h.fst, h.snd⟩⟩

lemma fullRhs_snd_dot {x : X d} (hg : MetricAt 1 G x) (p v : X d) :
    v ⬝ᵥ (fullRhs G (x, p)).2 =
      (fderiv ℝ G x v).bil ((G x).inv.mv p) ((G x).inv.mv p) / 2 := /-impl-/ by
  simp only [fullRhs, dot_tp_mv, metric_compat hg, add_mv, dotProduct_add, bil_eq_dot, mm_mv,
    mv_inv_mv hg.det]
  rw [conn_symm hg, ← bil_eq_dot (G x), hg.isMetric.bil_inv_mv_left]
  ring

lemma fullRhs_snd {x : X d} (hg : MetricAt 1 G x) (p : X d) (i : Fin d) :
    (fullRhs G (x, p)).2 i =
      (pd i G x).bil ((G x).inv.mv p) ((G x).inv.mv p) / 2 := /-impl-/ by
  simpa [pd, dotProduct] using (fullRhs_snd_dot hg p (axis _ i))

lemma fullRhs_snd_inv {x : X d} (hg : MetricAt 1 G x) (p : X d) (i : Fin d) :
    (fullRhs G (x, p)).2 i = -(pd i (fun y => (G y).inv) x).bil p p / 2 := /-impl-/ by
  rw [fullRhs_snd hg, pd_mat_inv _ hg.reg.diff1 hg.det, dInv, neg_bil, neg_neg]
  simp only [bil_eq_dot, mm_mv]
  rw [← bil_eq_dot (G x).inv, hg.isMetric.symm.inv.bil, bil_eq_dot, dotProduct_comm]

lemma fullRhs_reg {k : ℕ∞} {z : X d × X d} (hg : MetricAt (k+1) G z.1) :
    CAt k (fullRhs G) z := /-impl-/ by
  let v := fun q : X d × X d => (G q.1).inv.mv q.2
  have hv : CAt k v z := by
    unfold v
    est [hg.reg]
    exact hg.det
  have hc : CAt k (fun q => conn G q.1 (v q)) z :=
    ContDiffAt.comp (f := fun q => (q.1, v q)) z (conn_reg hg (v z))
      (contDiffAt_fst.prodMk hv)
  change CAt k (fun q => (v q, (conn G q.1 (v q)).tp.mv q.2)) z
  est

/-! ## Locality, reparametrization and chart changes -/

namespace HamAt

lemma mono (h : HamAt G x p a I t) (hJI : J ⊆ I) : HamAt G x p a J t := /-impl-/
  ⟨h.deriv.mono hJI, HasDerivWithinAt.mono h.momentum hJI⟩

lemma congr (h : HamAt G x p a I t) (ht : t ∈ I)
    (hx : x =ᶠ[𝓝[I] t] y) (hp : p =ᶠ[𝓝[I] t] q) :
    HamAt G y q a I t := /-impl-/ by
  rw [hamAt_iff, ← hx.self_of_nhdsWithin ht, ← hp.self_of_nhdsWithin ht]
  have e := (hx.prodMk hp).symm
  exact (hamAt_iff.mp h).congr_of_eventuallyEq e (e.self_of_nhdsWithin ht)

lemma congr_metric {G' : X d → Mat d} (h : HamAt G x p a I t)
    (he : G (x t) = G' (x t)) (hf : fderiv ℝ G (x t) = fderiv ℝ G' (x t)) :
    HamAt G' x p a I t := /-impl-/ by
  rw [ham_iff, CoAt, ← he, ← conn_congr he hf]
  exact ⟨h.deriv, h.momentum⟩

lemma comp {f : ℝ → ℝ} (h : HamAt G x p a I (f t))
    (hf : HasDerivWithinAt f b J t) (hm : MapsTo f J I) :
    HamAt G (x ∘ f) (p ∘ f) (b * a) J t := /-impl-/ by
  rw [hamAt_iff, mul_smul]
  exact (hamAt_iff.mp h).scomp _ hf hm

lemma smul (h : HamAt G x p a I t) (hb : b ≠ 0) :
    HamAt G x (fun u => b • p u) (a / b) I t := /-impl-/ by
  rw [ham_iff, CoAt, mv_smul, smul_smul, div_mul_cancel₀ _ hb, mv_smul]
  refine ⟨h.deriv, ?_⟩
  simpa using! HasDerivWithinAt.const_smul b h.momentum

lemma map {F : X d → X d} (h : HamAt (pullMetric F G) x p a I t)
    (hf : CAt 2 F (x t)) (hd : (jac F (x t)).det ≠ 0)
    (hg : MetricAt 1 G (F (x t))) :
    HamAt G (F ∘ x) (fun u => (jac F (x u)).inv.tp.mv (p u)) a I t := /-impl-/ by
  have e : (jac F (x t)).mv (a • (pullMetric F G (x t)).inv.mv (p t)) =
      a • (G ((F ∘ x) t)).inv.mv ((jac F (x t)).inv.tp.mv (p t)) := by
    rw [pullMetric, inv_pull, pull, mm_mv, mm_mv, tp_tp, mv_smul, mv_inv_mv hd]
    rfl
  rw [ham_iff, ← e]
  constructor
  · rw [jac_mv]
    exact (hf.diff (by decide)).hasFDerivAt.comp_hasDerivWithinAt t h.deriv
  · simpa using (coAt_pull hf hd hg h.deriv).mp h.momentum

end HamAt

namespace NullAt

lemma mono (h : NullAt G x p a I t) (hJI : J ⊆ I) : NullAt G x p a J t := /-impl-/
  ⟨h.toHamAt.mono hJI, h.null⟩

lemma congr (h : NullAt G x p a I t) (ht : t ∈ I)
    (hx : x =ᶠ[𝓝[I] t] y) (hp : p =ᶠ[𝓝[I] t] q) :
    NullAt G y q a I t := /-impl-/ by
  refine ⟨h.toHamAt.congr ht hx hp, ?_⟩
  rw [← hx.self_of_nhdsWithin ht, ← hp.self_of_nhdsWithin ht, h.null]

lemma congr_metric {G' : X d → Mat d} (h : NullAt G x p a I t)
    (he : G (x t) = G' (x t)) (hf : fderiv ℝ G (x t) = fderiv ℝ G' (x t)) :
    NullAt G' x p a I t := /-impl-/
  ⟨h.toHamAt.congr_metric he hf, he ▸ h.null⟩

lemma comp {f : ℝ → ℝ} (h : NullAt G x p a I (f t))
    (hf : HasDerivWithinAt f b J t) (hm : MapsTo f J I) :
    NullAt G (x ∘ f) (p ∘ f) (b * a) J t := /-impl-/
  ⟨h.toHamAt.comp hf hm, h.null⟩

lemma smul (h : NullAt G x p a I t) (hb : b ≠ 0) :
    NullAt G x (fun u => b • p u) (a / b) I t := /-impl-/ by
  exact ⟨h.toHamAt.smul hb, by simp [h.null]⟩

lemma map {F : X d → X d} (h : NullAt (pullMetric F G) x p a I t)
    (hf : CAt 2 F (x t)) (hd : (jac F (x t)).det ≠ 0)
    (hg : MetricAt 1 G (F (x t))) :
    NullAt G (F ∘ x) (fun u => (jac F (x u)).inv.tp.mv (p u)) a I t := /-impl-/ by
  refine ⟨h.toHamAt.map hf hd hg, ?_⟩
  simpa [pullMetric] using h.null

/-- Reverse of `map`, pulling the momentum back as well. -/
lemma pull {F : X d → X d} (h : NullAt G (F ∘ x) p a univ t)
    (hx : DifferentiableAt ℝ x t) (hf : CAt 2 F (x t)) (hd : (jac F (x t)).det ≠ 0)
    (hg : MetricAt 1 G (F (x t))) :
    NullAt (pullMetric F G) x (fun s => (jac F (x s)).tp.mv (p s)) a univ t := /-impl-/ by
  have e : (jac F (x t)).mv (deriv x t) = a • (G (F (x t))).inv.mv (p t) := by
    rw [jac_mv]
    exact ((hf.diff (by decide)).hasFDerivAt.comp_hasDerivAt _ hx.hasDerivAt).unique
      (hasDerivWithinAt_univ.mp h.deriv)
  rw [null_iff, ham_iff]
  constructor
  · rw [pullMetric, inv_pull_mv _ hd, ← mv_smul, ← e, inv_mv_mv hd]
    refine ⟨hx.hasDerivAt.hasDerivWithinAt,
      (coAt_pull hf hd hg hx.hasDerivAt.hasDerivWithinAt).mpr ?_⟩
    rw [e, mv_zero]
    have l : (fun s => (jac F (x s)).inv.tp.mv ((jac F (x s)).tp.mv (p s))) =ᶠ[𝓝 t] p := by
      filter_upwards [hx.continuousAt.eventually (ev_jac_det (hf.lower (by decide)) hd)]
        with s ds
      rw [← mm_mv, ← tp_mm, mm_inv ds, tp_one, one_mv]
    rw [← l.self_of_nhds]
    exact (h.congr trivial .rfl (l.symm.filter_mono nhdsWithin_le_nhds)).momentum
  · rw [pullMetric, inv_pull_bil _ hd]
    exact h.null

end NullAt

/-! ## Parallel fields and geodesics -/

lemma HamAt.parallel (h : HamAt G x p a I t) (hg : MetricAt 1 G (x t)) :
    CovAt G (x t) (a • (G (x t)).inv.mv (p t))
      (fun u => (G (x u)).inv.mv (p u)) 0 I t := /-impl-/ by
  simpa using (coAt_iff_covAt hg h.deriv).mp h.momentum

lemma hamAt_mv (hg : MetricAt 1 G (x t)) :
    HamAt G x (fun u => (G (x u)).mv (v u)) a I t ↔
      HasDerivWithinAt x (a • v t) I t ∧ CovAt G (x t) (a • v t) v 0 I t := /-impl-/ by
  rw [ham_iff, inv_mv_mv hg.det]
  exact and_congr_right fun hd => by rw [covAt_iff_coAt hg hd, mv_zero]

lemma geodesic_iff_ham (hg : ∀ t ∈ I, MetricAt 1 G (x t)) :
    Geodesic G x v I ↔
      ∀ t ∈ I, HamAt G x (fun u => (G (x u)).mv (v u)) 1 I t := /-impl-/ by
  have e (t) (ht : t ∈ I) := hamAt_mv (x := x) (a := 1) (I := I) (v := v) (hg t ht)
  simp only [one_smul] at e
  exact ⟨fun h _ ht => (e _ ht).mpr ⟨h.deriv _ ht, h.parallel _ ht⟩,
    fun h => ⟨fun _ ht => ((e _ ht).mp (h _ ht)).1, fun _ ht => ((e _ ht).mp (h _ ht)).2⟩⟩

lemma inv_bil_const {a : ℝ → ℝ} (h : ∀ t ∈ I, HamAt G x p (a t) I t)
    (hg : ∀ t ∈ I, MetricAt 1 G (x t))
    (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) :
    (G (x t)).inv.bil (p t) (p t) = (G (x s)).inv.bil (p s) (p s) := /-impl-/ by
  refine PathInt.const (fun r => (G (x r)).inv.bil (p r) (p r)) hI hs ht (fun r hr => ?_)
  simpa [bil_eq_dot] using (h _ hr).momentum.dot ((h _ hr).parallel (hg _ hr))

/-! ## Conservation for null variations -/

-- begin internal

private lemma orth_D {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x p v : P → X d} {y : P} (hx : CAt 1 x y) (hp : CAt 1 p y) (hv : CAt 1 v y)
    (hg : MetricAt 1 G (x y)) (a : P → ℝ)
    (hne : ∀ᶠ z in 𝓝 y, (G (x z)).inv.bil (p z) (p z) = 0 ∧
      v z = a z • (G (x z)).inv.mv (p z))
    (w : P) : p y ⬝ᵥ D G x w v y = 0 := by
  let u z := (G (x z)).inv.mv (p z)
  have hu : CAt 1 u y := by
    unfold u
    est [hg.reg]
    exact hg.det
  have e : (fun z => (G (x z)).bil (u z) (u z)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hne, hx.continuousAt.eventually hg.ev_isMetric] with z hz hm
    exact (hm.bil_inv_mv _ _).trans hz.1
  have f : (fun z => (G (x z)).bil (u z) (v z)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hne, e] with z hz ez
    rw [show v z = a z • u z from hz.2, bil_smul_right, ez, smul_zero]
  have h0 : (G (x y)).bil (D G x w u y) (u y) = 0 := by
    rw [hg.isMetric.symm.bil]; exact D_orthogonal hg hx.diff1 hu.diff1 e w
  have k := D_bil hx.diff1 hu.diff1 hv.diff1 hg w
  rw [f.fderiv_eq, fderiv_const_apply, zero_apply,
    show v y = a y • u y from hne.self_of_nhds.2, bil_smul_right, h0, smul_zero, zero_add] at k
  exact (hg.isMetric.bil_inv_mv_left _ _).symm.trans k.symm

-- end internal

set_option linter.unusedVariables false in -- keep API hypothesis ha
/-- In a family of null Hamilton trajectories, the pairing of momentum
with variation of position is conserved (tautological one-form). Factor
`a` allows non-affine parametrization. In fact `ha` isn't needed. -/
lemma momentum_const {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x p : P → ℝ → X d} {a : P → ℝ → ℝ} {y : P}
    (hI : OrdConnected I)
    (hg : ∀ t ∈ I, MetricAt 1 G (x y t))
    (h : ∀ t ∈ I, ∀ᶠ z in 𝓝 y, NullAt G (x z) (p z) (a z t) I t)
    (hx : ∀ t ∈ I, CAt 2 (uncurry x) (y, t))
    (hp : ∀ t ∈ I, CAt 1 (uncurry p) (y, t))
    (ha : ∀ t ∈ I, CAt 1 (uncurry a) (y, t))
    (hs : s ∈ I) (ht : t ∈ I) (w : P) :
    p y t ⬝ᵥ fderiv ℝ (fun z => x z t) y w =
    p y s ⬝ᵥ fderiv ℝ (fun z => x z s) y w := /-impl-/ by
  clear ha
  rcases eq_or_ne s t with rfl | hst
  · rfl
  have hU := uniqueDiffOn_convex hI.convex
    (hI.convex.nontrivial_iff_nonempty_interior.mp ⟨s, hs, t, ht, hst⟩)
  refine PathInt.const (fun r => p y r ⬝ᵥ fderiv ℝ (fun z => x z r) y w) hI hs ht ?_
  intro r hr
  -- v is actual velocity in a neighborhood, using C² extension across endpoints.
  let u r z := x z r
  let v r z := fderiv ℝ (uncurry u) (r, z) (1, 0)
  have hu : CAt 2 (uncurry u) (r, y) :=
    ContDiffAt.comp (f := Prod.swap) (r, y) (hx r hr) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hv : CAt 1 (uncurry v) (r, y) := by
    change CAt 1 (fun q => fderiv ℝ (uncurry u) q (1, 0)) _
    est
  have hd : ∀ᶠ q in 𝓝 (r, y), HasDerivAt (fun s => u s q.2) (v q.1 q.2) q.1 := by
    filter_upwards [hu.ev (by simp)] with ⟨b, z⟩ hb
    exact (hb.diff (by decide)).hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_id' b).prodMk (hasDerivAt_const b z))
  have hu' := hu.lower (show 1 ≤ (2 : ℕ∞) by decide)
  -- Covariant time derivative of variation of position equals covariant
  -- variation of v. Thus pairing with (parallel) p has derivative zero:
  -- nearby in parameter space v is proportional to raised p, so its
  -- variation pairs to zero with p by nullness and metric compatibility.
  have hc := (covAt_variation (hg r hr) hu' hv hd w).mono (subset_univ I)
  have e : ∀ᶠ z in 𝓝 y, v r z = a z r • (G (x z r)).inv.mv (p z r) := by
    have ct : Tendsto (fun z => (r, z)) (𝓝 y) (𝓝 (r, y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ct.eventually hd, h r hr] with z hz hxz
    exact (hU r hr).eq_deriv I hz.hasDerivWithinAt hxz.deriv
  rw [e.self_of_nhds] at hc
  refine ((h r hr).self_of_nhds.momentum.dot hc).congr_deriv ?_
  rw [zero_dotProduct, zero_add]
  exact orth_D hu'.right (hp r hr).left hv.right (hg r hr)
    (fun z => a z r) (((h r hr).mono fun _ h => h.null).and e) w

/-! ## Conformal rescaling -/

lemma conn_conf {f : X d → ℝ} {x : X d} (hg : MetricAt 1 G x)
    (hf : CAt 1 f x) (hne : f x ≠ 0) (v w : X d) :
    (conn (fun y => f y • G y) x v).mv w =
      (conn G x v).mv w + (2 * f x)⁻¹ •
        (fderiv ℝ f x v • w + fderiv ℝ f x w • v -
         (G x).bil v w • (G x).inv.mv (fun i => pd i f x)) := /-impl-/ by
  funext i
  unfold conn mv christ
  simp only [inv_smul, pd_smul _ hf.diff1 hg.reg.diff1, fderiv_eq_sum, mul_inv_rev]
  dsimp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Axes.coord_pi, bil, Pi.sub_apply]
  tens_ring [hg.isMetric.symm, inv_mm_sum hg.det, inv_mul_cancel₀ hne]

-- begin internal

private lemma rhs_conf {f : X d → ℝ} {x : X d} (hg : MetricAt 1 G x)
    (hf : CAt 1 f x) (hne : f x ≠ 0) (p : X d) (hz : (G x).inv.bil p p = 0) :
    f x • fullRhs (fun y => f y • G y) (x, p) = fullRhs G (x, p) := by
  have hm : MetricAt 1 (fun y => f y • G y) x := ⟨hf.smul hg.reg,
    hg.symm.mono (fun _ h => h.smul _), (hg.isMetric.smul hne).det⟩
  apply Prod.ext
  · simp [fullRhs, smul_smul, hne]
  · funext i
    rw [Prod.smul_snd, Pi.smul_apply, fullRhs_snd hg, fullRhs_snd hm]
    simp only [pd_smul _ hf.diff1 hg.reg.diff1, inv_smul, smul_mv, bil_smul_right, bil_smul_left,
      add_bil, smul_bil, hg.isMetric.bil_inv_mv, hz, smul_eq_mul, mul_zero, zero_add]
    field_simp

-- end internal

lemma nullAt_conf {f : X d → ℝ} (hg : MetricAt 1 G (x t))
    (hf : CAt 1 f (x t)) (hne : f (x t) ≠ 0) :
    NullAt (fun y => f y • G y) x p (f (x t) * a) I t ↔ NullAt G x p a I t := /-impl-/ by
  rw [null_iff, null_iff, inv_smul, smul_bil, smul_eq_mul,
    mul_eq_zero_iff_left (inv_ne_zero hne)]
  refine and_congr_left fun hz => ?_
  rw [hamAt_iff, hamAt_iff, mul_comm, mul_smul, rhs_conf hg hf hne _ hz]

/-- Transformation of screen transport along null curves:
after rescaling the vector to preserve lengths, parallelism is preserved
modulo the tangent. (Pointwise result for any curve.) -/
lemma screen_conf {f : X d → ℝ} {v : X d} (hg : MetricAt 1 G (x t))
    (hf : CAt 1 f (x t)) (hp : 0 < f (x t))
    (hx : HasDerivWithinAt x v I t)
    (h : CovAt G (x t) v A 0 I t) (ho : (G (x t)).bil v (A t) = 0) :
    CovAt (fun y => f y • G y) (x t) v
      (fun s => (Real.sqrt (f (x s)))⁻¹ • A s)
      ((fderiv ℝ f (x t) (A t) / (2 * f (x t) * Real.sqrt (f (x t)))) • v) I t := /-impl-/ by
  have hs := Real.sqrt_pos.mpr hp
  have df := hf.diff1.hasFDerivAt.comp_hasDerivWithinAt t hx
  unfold CovAt at h ⊢
  refine (((df.sqrt hp.ne').inv hs.ne').smul h).congr_deriv ?_
  rw [mv_smul, conn_conf hg hf hp.ne', ho, zero_smul, sub_zero]
  funext i
  dsimp only [comp_apply, Pi.inv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Pi.zero_apply]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

/-! ## Eliminating the temporal momentum equation -/

lemma CoAt.inv_sq {v w : X d} (h : CoAt G (x t) v p w I t) (hg : MetricAt 1 G (x t))
    (hx : HasDerivWithinAt x v I t) :
    HasDerivWithinAt (fun u => (G (x u)).inv.bil (p u) (p u))
      (2 * (w ⬝ᵥ (G (x t)).inv.mv (p t))) I t := /-impl-/ by
  have z := h.dot ((coAt_iff_covAt hg hx).mp h)
  simp_rw [← bil_eq_dot] at z
  rw [two_mul, ← bil_eq_dot]
  rwa [hg.isMetric.symm.inv.bil (p t) w] at z

section
variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {x p : ℝ → X (n+1)}

/-- The spatial momentum equations plus conservation of the squared
momentum imply the omitted equation (including for within-derivatives). -/
lemma hamAt_of_space (hg : MetricAt 1 G (x t))
    (hx : HasDerivWithinAt x (a • (G (x t)).inv.mv (p t)) I t)
    (hs : HasDerivWithinAt (X.tail ∘ p) (a • X.tail (fullRhs G (x t, p t)).2) I t)
    (hp : DifferentiableWithinAt ℝ p I t)
    (he : HasDerivWithinAt (fun u => (G (x u)).inv.bil (p u) (p u)) 0 I t)
    (ht : (G (x t)).inv.mv (p t) 0 ≠ 0) :
    HamAt G x p a I t := /-impl-/ by
  refine ⟨hx, ?_⟩
  by_cases hu : ¬UniqueDiffWithinAt ℝ I t
  · rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin, not_neBot] at hu
    rw [CoAt, hasDerivWithinAt_iff_tendsto_slope, hu]
    exact tendsto_bot
  rw [not_not] at hu
  have dp := hp.hasDerivWithinAt
  let w := derivWithin p I t - a • (fullRhs G (x t, p t)).2
  have hw : CoAt G (x t) (a • (G (x t)).inv.mv (p t)) p w I t := by
    simpa [CoAt, conn_smul, w, fullRhs] using dp
  have wt : X.tail w = 0 := by
    rw [show X.tail w = _ from X.tail_sub _ _, sub_eq_zero, X.tail_smul]
    exact hu.eq_deriv _ ((X.tailL _).hasFDerivAt.comp_hasDerivWithinAt t dp) hs
  have e := hu.eq_deriv _ (hw.inv_sq hg hx) he
  rw [X.dot_tail, wt] at e
  have wz : w = 0 := X.ext_tail (by simpa [ht] using e) (by simpa)
  exact wz ▸ hw

lemma nullAt_of_space (hg : MetricAt 1 G (x t))
    (hx : HasDerivAt x (a • (G (x t)).inv.mv (p t)) t)
    (hs : HasDerivAt (X.tail ∘ p) (a • X.tail (fullRhs G (x t, p t)).2) t)
    (hp : DifferentiableAt ℝ p t)
    (he : ∀ᶠ u in 𝓝 t, (G (x u)).inv.bil (p u) (p u) = 0)
    (ht : (G (x t)).inv.mv (p t) 0 ≠ 0) :
    NullAt G x p a univ t := /-impl-/ by
  have de : HasDerivAt (fun u => (G (x u)).inv.bil (p u) (p u)) 0 t :=
    (hasDerivAt_const t 0).congr_of_eventuallyEq he
  exact ⟨hamAt_of_space hg hx.hasDerivWithinAt hs.hasDerivWithinAt hp.differentiableWithinAt
    de.hasDerivWithinAt ht, he.self_of_nhds⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord
