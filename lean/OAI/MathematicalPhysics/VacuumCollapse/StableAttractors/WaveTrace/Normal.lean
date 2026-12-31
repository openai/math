module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicExp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kirchhoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Normal-coordinate geometry

Representation of a wave field, then quantitative geometry of the
intersection of two smeared light cones.

For `Second.Drift.API`.

* `Region.normal`: get local normal coordinates for the normalized metric.
* `Panel.representation`: represent a wave field via a cone integral, via
  a variant of Kirchhoff's formula (see `Calc.Sphere.Kirchhoff`). The two
  crucial identities are in `Flux.gauss` and `Flux.divergence`.
* `Region.patch`: normal coordinates on a patch, with sharp geometry for
  smeared-cone intersections (the `Sharp` property). The proof is via
  divided differences and the `area_band` estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open Extensions

open ER Set _root_.Filter Topology _root_.Function MeasureTheory

/-! ### Normal coordinates -/

public abbrev PairFn := X 4 → X 4 → X 4

variable {g : TenF} {Ω T : Set (X 4)} {E L : PairFn} {p z v : X 4} {R : ℝ}
  {u : X 4 → ℝ}

@[expose] public section

/-- Conformal metric with zeroth coordinate normalized. -/
def G (g : TenF) (x : X 4) := (wp (g x)).metric

structure Region (g : TenF) (Ω : Set (X 4)) : Prop where
  compact : IsCompact Ω
  reg : COn 200 g Ω
  temp : ∀ x ∈ Ω, Temporal (unpack (g x))

/-- Normal coordinates applied to `z`, based at `p`, and inverse germ. -/
structure Clean (g : TenF) (Ω : Set (X 4)) (E L : PairFn) (p z : X 4) : Prop where
  reg : CAt 5 (uncurry E) (p, z)
  inv : CAt 5 (uncurry L) (p, E p z)
  mem : E p z ∈ Ω
  left : ∀ᶠ w in 𝓝 z, L p (E p w) = w
  gauss (v : X 4) :
    (G g (E p z)).bil (fderiv ℝ (E p) z z) (fderiv ℝ (E p) z v) = (mink 3).bil z v

/-- Suitable normal coordinates locally, varying with base point. -/
structure Normal (g : TenF) (Ω : Set (X 4)) (E L : PairFn) (o : X 4) : Prop where
  fixed : ∀ᶠ p in 𝓝 o, E p 0 = p
  clean : ∀ᶠ x in 𝓝 (o, (0 : X 4)), Clean g Ω E L x.1 x.2

/-- And on a small patch: for base points in `T`, normal coordinates of radius `2*R`. -/
structure Panel (g : TenF) (Ω : Set (X 4)) (E L : PairFn)
    (T : Set (X 4)) (R : ℝ) : Prop where
  small : R ∈ Ioc 0 1
  compact : IsCompact T
  fixed : ∀ p ∈ T, E p 0 = p
  clean : ∀ p ∈ T, ∀ z, ‖z‖ ≤ 2*R → Clean g Ω E L p z

lemma Region.good (h : Region g Ω) (hp : p ∈ Ω) : (wp (g p)).Good :=
  (h.temp p hp).wpOf_good

lemma Region.wp_reg (h : Region g Ω) (hp : p ∈ Ω) :
    CAt 200 (fun x => wp (g x)) p := by
  have := h.reg p hp
  have hu : CAt 200 (fun x => unpack (g x)) p := by
    exact ContDiffAt.comp p (show CAt 200 unpack (g p) by
      unfold CAt unpack; fun_prop) this
  exact ContDiffAt.comp p ((h.temp p hp).cAt_wpOf.lower le_top) hu

lemma Region.G_reg (h : Region g Ω) (hp : p ∈ Ω) :
    CAt 6 (G g) p :=
  ContDiffAt.comp p ((h.good hp).cAt_metric.lower le_top) ((h.wp_reg hp).lower (by decide))

private abbrev space (g : TenF) (Ω : Set (X 4)) := ST.coord (interior Ω) (G g)

private lemma space_reg (h : Region g Ω) {k} (hk : k ≤ 6) :
    (space g Ω).Regular k :=
  ST.regular_coord_temporal (thick_of_isOpen isOpen_interior) fun _ hp =>
    ⟨(h.G_reg (interior_subset hp)).lower hk,
      (eventually_nhds_iff.mpr ⟨_, fun _ hx => (h.good (interior_subset hx)).temporal,
        isOpen_interior, hp⟩)⟩

private lemma tan_plot (hp : p ∈ interior Ω) :
    (space g Ω).tan.PlotAt 5 (fun x => ⟨x.1, x.2⟩) univ (p, v) :=
  (Atlas.plotAt_tan_euclid (thick_of_isOpen isOpen_interior) (mem_univ _)).mpr
    ⟨(continuousWithinAt_fst.eventually (isOpen_interior.eventually_mem hp)),
      .of_cAt contDiffAt_fst (by decide), .of_cAt contDiffAt_snd (by decide)⟩

private lemma exp_reg (h : Region g Ω) (hp : p ∈ interior Ω)
    (hs : (space g Ω).Shot p v 1) :
    CAt 5 (uncurry (space g Ω).exp) (p, v) := by
  have gd := Atlas.good_euclid (k := 6) (thick_of_isOpen (isOpen_interior (s := Ω)))
  have htan := gd.tan (k := 5) (by decide)
  have hplot := ((hs.mapAt_pairExp (k := 5) (space_reg h le_rfl) (by decide)).comp_plot
    (x := (p, v)) (u := fun x => (⟨x.1, x.2⟩ : (space g Ω).tan)) (M := (space g Ω).tan)
    (tan_plot (g := g) hp) htan (gd.prod gd) (mem_univ _)).snd gd trivial
  exact contDiffWithinAt_univ.mp
    (((Atlas.plotAt_euclid (mem_univ _)).mp hplot).2.contDiffWithinAt trivial)

private lemma vel (h : Region g Ω) (hp : p ∈ interior Ω)
    (hs : (space g Ω).Shot p v 1) (w) :
    (space g Ω).vel univ ((space g Ω).exp p) v w =
      fderiv ℝ ((space g Ω).exp p) v w := by
  have he : (space g Ω).exp p v ∈ interior Ω :=
    interior_subset (Atlas.interior_euclid.mp hs.finish)
  exact (Atlas.vel_euclid (s := univ) (x := v) (u := (space g Ω).exp p) he w).trans
    (DFunLike.congr_fun (eDeriv_of_cAt (thick_of_isOpen isOpen_univ) (mem_univ _)
      ((exp_reg h hp hs).right.lower (by decide))) w)

/-- Obtaining normal coordinates and Gauss identity via geodesic exponential.
We use a coframe to identify each tangent space with Minkowski space. -/
theorem Region.normal (h : Region g Ω) (hp : p ∈ interior Ω) :
    ∃ E L, Normal g Ω E L p := by
  let S := space g Ω
  have reg : S.Regular 2 := space_reg h (by decide)
  have hi : S.Interior p := Atlas.interior_euclid.mpr (by simpa)
  have shot := ST.Shot.const reg hi 1
  let A := fun x => (G g x).coframe.inv
  let f := fun x : X 4 × X 4 => (x.1, (A x.1).mv x.2)
  let E : PairFn := fun q z => S.exp q ((A q).mv z)
  have temp x (hx : x ∈ interior Ω) : Temporal (G g x) :=
    (h.good (interior_subset hx)).temporal
  have det := (temp p hp).det_coframe_pos.ne'
  have frame : CAt 6 (fun q => (G g q).coframe) p :=
    ContDiffAt.comp p ((temp p hp).coframe_reg.lower le_top) (h.G_reg (interior_subset hp))
  have af : CAt 5 (fun x : X 4 × X 4 => A x.1) (p, 0) :=
    ContDiffAt.comp (p, 0) (g := A) (f := Prod.fst)
      ((frame.matInv det).lower (by decide)) contDiffAt_fst
  have rf : CAt 5 f (p, 0) := contDiffAt_fst.prodMk (af.mv contDiffAt_snd)
  have f0 : f (p, 0) = (p, 0) := by simp [f]
  have re : CAt 5 (uncurry E) (p, 0) := ContDiffAt.comp _
    (f := f) (g := uncurry S.exp) (by rw [f0]; exact exp_reg h hp shot) rf
  have de q z (hq : q ∈ interior Ω) (s : S.Shot q ((A q).mv z) 1) (w) :
      fderiv ℝ (E q) z w = S.vel univ (S.exp q) ((A q).mv z) ((A q).mv w) := by
    have rd := (exp_reg h hq s).right.diff (by decide)
    exact ((rd.hasFDerivAt.comp z (f := (A q).clm) (A q).clm.hasFDerivAt).fderiv_apply w).trans
      (vel h hq s _).symm
  have dz w : fderiv ℝ (E p) 0 w = (A p).mv w := by
    rw [de p 0 hp (by rw [Mat.mv_zero]; exact shot), Mat.mv_zero]
    exact reg.vel_exp_zero hi _
  have det' : (A p).det ≠ 0 := by simpa [A, Mat.det_inv] using inv_ne_zero det
  obtain ⟨left, rl⟩ := paramInv_spec (re.ev (by decide)) (by decide) fun x y e =>
    Mat.mv_injective det' (by rw [← dz, ← dz]; exact e)
  refine ⟨E, Function.curry (paramInv (uncurry E) 0), ?_, ?_⟩
  · filter_upwards [isOpen_interior.eventually_mem hp] with q hq
    simp only [E, Mat.mv_zero]
    exact reg.exp_zero hq
  have st : ∀ᶠ x in 𝓝 (p, (0 : X 4)), S.Shot x.1 ((A x.1).mv x.2) 1 := by
    have c := (tan_plot (g := g) (v := 0) hp).cont.continuousAt univ_mem
    have d : Tendsto f (𝓝 (p, 0)) (𝓝 (p, 0)) := by simpa [ContinuousAt, f0] using rf.continuousAt
    exact ((c.tendsto.comp d).prodMk_nhds tendsto_const_nhds).eventually
      (shot.eventually reg)
  filter_upwards [re.ev (by decide),
    (continuousAt_fst.prodMk_nhds re.continuousAt).eventually rl,
    left.eventually_nhds, st, continuousAt_fst.eventually (isOpen_interior.eventually_mem hp)]
    with ⟨q, z⟩ hE hL hleft hs hq
  exact ⟨hE, hL.1,
    interior_subset (interior_subset (Atlas.interior_euclid.mp hs.finish)),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hleft, fun w => by
      rw [de q z hq hs, de q z hq hs, hs.radial reg,
        ← (temp q hq).pull_coframe_inv, Mat.pull_bil]
      exact hs.gauss reg _⟩

namespace Clean

variable (hc : Clean g Ω E L p z)

include hc

lemma de : DifferentiableAt ℝ (E p) z := hc.reg.right.diff (by decide)
lemma dl : DifferentiableAt ℝ (L p) (E p z) := hc.inv.right.diff (by decide)
lemma back : L p (E p z) = z := hc.left.self_of_nhds

lemma inv_left : LeftInverse (fderiv ℝ (L p) (E p z)) (fderiv ℝ (E p) z) := by
  have eq := EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (show L p ∘ E p =ᶠ[𝓝 z] id from hc.left)
  rw [fderiv_comp z hc.dl hc.de, fderiv_id] at eq
  exact DFunLike.congr_fun eq

lemma onto : Surjective (fderiv ℝ (E p) z) :=
  (LinearMap.injective_iff_surjective (f := (fderiv ℝ (E p) z).toLinearMap)).mp
    hc.inv_left.injective

lemma inv_right : RightInverse (fderiv ℝ (L p) (E p z)) (fderiv ℝ (E p) z) :=
  hc.inv_left.rightInverse_of_surjective hc.onto

lemma det : (fderiv ℝ (E p) z).det ≠ 0 :=
  (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ (E p) z).toLinearMap
    ⟨hc.inv_left.injective, hc.onto⟩)).ne_zero

end Clean

/-! ### Calculus on the forcing term -/

lemma force_eq (hu : CAt 2 u p) :
    force g u p = ∑ i, ∑ j, (wp (g p)).ell i j * pd i (pd j u) p :=
  (wp (g p)).acc_eq_trace hu

lemma grad_reg {k l} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X 4 → Y}
    (hf : CAt k f p) (hl : l+1 ≤ k) : CAt l (grad4 f) p :=
  contDiffAt_pi.mpr fun i => hf.pd i hl

lemma Region.bundle_reg (h : Region g Ω) (hp : p ∈ Ω) (hu : CAt 20 u p) :
    CAt 3 (bundle g u) p := by
  have co := h.wp_reg hp
  have el : CAt 3 (fun x => (wp (g x)).ell) p := ContDiffAt.comp p
    ((Wave.WP.cAt_ell _).lower le_top) (co.lower (by decide))
  apply ContDiffAt.prodMk (hu.lower (by decide))
  apply ContDiffAt.prodMk (grad_reg hu (by decide))
  refine ContDiffAt.congr_of_eventuallyEq ?_
    ((hu.ev (by decide)).mono (fun _ hx => force_eq (hx.lower (by decide))))
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp el i) j).mul
      ((hu.pd j (l := 4) (by decide)).pd i le_rfl)

lemma Region.data_cont (h : Region g Ω) (hu : COn 20 u Ω) (s) :
    ContinuousOn (data g s u) Ω := by
  intro x hx
  have b := h.bundle_reg hx (hu _ hx)
  exact (b.continuousAt.prodMk
    ((continuousAt_const (y := s⁻¹)).smul (grad_reg (l := 2) b le_rfl).continuousAt)).continuousWithinAt

end

/-! ### Kirchhoff formula

Multiply the field in normal coordinates by the simple cutoff `(R-t)^2`.
The companion flux is the pullback contravariant gradient times cutoff
plus a pure time component from the cutoff derivative. Gauss gives
the required identity exactly. Its coordinate divergence is the
forcing term (times minus cutoff), up to lower order.
-/

namespace Flux

def cut (R : ℝ) (z : X 4) := (R - z 0)^2

def B (R : ℝ) (z : X 4) : X 4 := (2*(R-z 0)) • axis _ 0

def M (g : TenF) (E L : PairFn) (R : ℝ) (p z : X 4) : Mat 4 :=
  cut R z • (jac (L p) (E p z)).mm (G g (E p z)).inv

/-- Companion flux for `field`. -/
def flux (g : TenF) (E L : PairFn) (R : ℝ) (u : X 4 → ℝ) (p z : X 4) : X 4 :=
  (M g E L R p z).mv (grad4 u (E p z)) + u (E p z) • B R z

def field (E : PairFn) (R : ℝ) (u : X 4 → ℝ) (p z : X 4) :=
  cut R z * u (E p z)

lemma cut_reg : CAt 3 (cut R) z := by unfold CAt cut; fun_prop

lemma B_reg : CAt 2 (B R) z := by unfold CAt B; fun_prop

lemma M_reg (h : Region g Ω) (c : Clean g Ω E L p z) :
    CAt 2 (uncurry (M g E L R)) (p, z) := by
  have hj : CAt 2 (fun y : X 4 × X 4 => jac (L y.1) y.2) (p, E p z) :=
    ContDiffAt.comp _ (g := Mat.clmEquiv.symm)
      (Mat.clmEquiv.symm.contDiff.contDiffAt) (c.inv.fderiv_snd (by decide))
  have hj' : CAt 2 (fun y : X 4 × X 4 => jac (L y.1) (E y.1 y.2)) (p, z) :=
    ContDiffAt.comp (p, z) (f := fun y => (y.1, uncurry E y))
      hj (contDiffAt_fst.prodMk (c.reg.lower (by decide)))
  have hg : CAt 2 (G g ∘ uncurry E) (p, z) :=
    ContDiffAt.comp _ ((h.G_reg c.mem).lower (by decide)) (c.reg.lower (by decide))
  exact (ContDiffAt.comp _ (cut_reg.lower (by decide)) contDiffAt_snd).smul
    (hj'.mm (hg.matInv (h.good c.mem).temporal.lorentz.det))

lemma cut_deriv (w : X 4) : fderiv ℝ (cut R) z w = -(2*(R-z 0))*w 0 := by
  let L : X 4 →L[ℝ] ℝ := .proj 0
  refine ((((hasFDerivAt_const R z).sub L.hasFDerivAt).pow 2).fderiv_apply w).trans ?_
  simp [L]

variable (h : Region g Ω) (c : Clean g Ω E L p z) (hu : CAt 20 u (E p z))

include c hu in
lemma field_reg : CAt 2 (field E R u p) z :=
  (cut_reg.lower (by decide)).mul (ContDiffAt.comp z (hu.lower (by decide))
    (c.reg.right.lower (by decide)))

include c hu in
lemma field_deriv (w : X 4) : fderiv ℝ (field E R u p) z w =
    cut R z * (fderiv ℝ (E p) z w ⬝ᵥ grad4 u (E p z)) +
      u (E p z) * (-(2*(R-z 0))*w 0) := by
  have d := ((cut_reg (R := R)).diff (by decide)).hasFDerivAt.mul
    ((hu.diff (by decide)).hasFDerivAt.comp z c.de.hasFDerivAt)
  refine (d.fderiv_apply w).trans ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, cut_deriv]
  rw [fderiv_eq_sum u]
  rfl

include h c hu

/-- Radial identity for the Kirchhoff formula. -/
lemma gauss :
    X.cons (-z 0) z.tail ⬝ᵥ flux g E L R u p z = fderiv ℝ (field E R u p) z z := by
  rw [field_deriv c hu, flux, dotProduct_add, M, Mat.smul_mv, Mat.mm_mv]
  congr 1
  · rw [dotProduct_smul, ← mink_mv, dotProduct_comm, ← Mat.bil_eq_dot,
      (temporal_mink 3).lorentz.symm.bil, ← c.gauss, jac_mv, c.inv_right,
      Mat.bil_eq_dot, Mat.mv_inv_mv (show (G g (E p z)).det ≠ 0 from
        (h.good c.mem).temporal.lorentz.det), smul_eq_mul]
  · rw [B, dotProduct_smul, dotProduct_smul, dot_axis, X.cons_zero]
    simp

abbrev Pack := ℝ × X 4 × ℝ

/-- Lower order part in a diagonal entry of flux Jacobian. -/
def row (g : TenF) (E L : PairFn) (R : ℝ) (p z : X 4) (f : Pack) (i : Fin 4) :=
  pd i (M g E L R p) z i ⬝ᵥ f.2.1 +
    ((pd i (E p) z ⬝ᵥ f.2.1) * B R z i + f.1 * pd i (B R) z i)

lemma diagonal (i : Fin 4) : CAt 1 (flux g E L R u p) z ∧
    pd i (flux g E L R u p) z i =
      (∑ j, M g E L R p z i j * ∑ k, pd i (E p) z k * pd k (pd j u) (E p z)) +
      row g E L R p z (bundle g u (E p z)) i := by
  -- PD certificates for the derivative and regularity.
  have dE := PD.leaf (i := i) (c.reg.right.lower (by decide))
  have dM := PD.leaf (i := i) ((M_reg (R := R) h c).right.lower (by decide))
  have dB := PD.leaf (i := i) ((B_reg (R := R) (z := z)).lower (by decide))
  have dW := PD.comp (fun _ => PD.leaf (hu.lower (by decide))) dE
  have dG := PD.pi fun j => PD.comp (fun _ => PD.leaf (hu.pd j (by decide))) dE
  have d := PD.pi fun n => ((dM.apply (j := n)).dot dG).add (dW.mul (dB.apply (j := n)))
  refine ⟨d.reg, (congrFun d.eq i).trans ?_⟩
  rw [add_assoc, add_left_comm]
  rfl

omit hu in
lemma principal (k j : Fin 4) :
    (∑ i, M g E L R p z i j * pd i (E p) z k) =
      (-cut R z) * (wp (g (E p z))).ell k j := by
  have eq : (jac (E p) z).mm (M g E L R p z) =
      cut R z • (G g (E p z)).inv := by
    apply Mat.ext_mv
    intro x
    rw [Mat.mm_mv, M, Mat.smul_mv, Mat.mv_smul, Mat.mm_mv, jac_mv, jac_mv,
      c.inv_right, Mat.smul_mv]
  have e := congrArg (fun A : Mat 4 => A k j) eq
  rw [G, (h.good c.mem).metric_inv, smul_neg, ← neg_smul] at e
  refine Eq.trans ?_ e
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Total divergence, written in terms of the bundled data. -/
def bill (g : TenF) (E L : PairFn) (R : ℝ) (p z : X 4) : Pack →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun f := (-cut R z) * f.2.2 + ∑ i, row g E L R p z f i
    map_add' f f' := by
      simp only [row, Prod.fst_add, Prod.snd_add, dotProduct_add, mul_add, add_mul,
        Finset.sum_add_distrib]
      abel
    map_smul' a f := by
      simp only [RingHom.id_apply, row, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
        mul_add, Finset.mul_sum, mul_assoc]
      rw [mul_left_comm]
  }

lemma divergence : CAt 1 (flux g E L R u p) z ∧
    (∑ i, pd i (flux g E L R u p) z i) =
      bill g E L R p z (bundle g u (E p z)) := by
  have d := diagonal (R := R) h c hu
  refine ⟨(d 0).1, ?_⟩
  change _ = (-cut R z) * force g u (E p z) + ∑ i, row g E L R p z _ i
  simp only [fun i => (d i).2, Finset.sum_add_distrib]
  congr 1
  rw [force_eq (hu.lower (by decide))]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, principal h c]

omit hu

lemma bill_reg (f : Pack) : CAt 1 (fun x => bill g E L R x.1 x.2 f) (p, z) := by
  have cs : CAt 1 Prod.snd (p, z) := contDiffAt_snd
  have cc := ((cut_reg (R := R)).lower (by decide)).chain cs
  refine (cc.neg.mul contDiffAt_const).add (ContDiffAt.sum fun i _ => ?_)
  have cb := contDiffAt_pi.mp (((B_reg (R := R)).lower (by decide)).chain cs) i
  have db := contDiffAt_pi.mp (((B_reg (R := R)).pd i le_rfl).chain cs) i
  have dm := contDiffAt_pi.mp ((M_reg (R := R) h c).pd_snd i (l := 1) le_rfl) i
  have de := c.reg.pd_snd i (l := 1) (by decide)
  exact (CAt.Rules.dot dm contDiffAt_const).add
    (((CAt.Rules.dot de contDiffAt_const).mul cb).add (contDiffAt_const.mul db))

omit c in
lemma bound (P : Panel g Ω E L T R) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ T, ∀ z, ‖z‖ ≤ 2*R → ∀ f : Pack,
      |bill g E L R p z f| ≤ C * ‖f‖ := by
  obtain ⟨b, hb⟩ := (P.compact.prod (isCompact_closedBall 0 (2*R))).exists_bound_of_continuousOn
    (f := fun x => bill g E L R x.1 x.2) fun ⟨p, z⟩ hx =>
      continuousWithinAt_clm_apply.mpr fun f =>
        (bill_reg h (P.clean p hx.1 z (mem_closedBall_zero_iff.mp hx.2)) f).continuousAt.continuousWithinAt
  refine ⟨max b 1, by positivity, fun p hp z hz f => ?_⟩
  exact (bill g E L R p z).le_of_opNorm_le
    ((hb (p, z) ⟨hp, mem_closedBall_zero_iff.mpr hz⟩).trans (le_max_left _ _)) f

end Flux

@[expose] public section

/-! ### Integral estimate -/

def ray (r : ℝ) (n : X 3) : X 4 := r • X.cons 1 n

variable {r : ℝ} {n : X 3}

lemma ray_norm (hr : 0 ≤ r) (hn : n ∈ shell 3) : ‖ray r n‖ = r := by
  rw [ray, norm_smul, X.norm_cons, norm_one,
    max_eq_left ((norm_le_len n).trans (le_of_eq hn)), mul_one, Real.norm_of_nonneg hr]

lemma set_cont {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    {B : Type} [MeasurableSpace B] [TopologicalSpace B] [OpensMeasurableSpace B] [T2Space B]
    {μ : Measure B} [IsFiniteMeasureOnCompacts μ] {s : Set A} {K : Set B}
    (hs : IsCompact s) (hk : IsCompact K) {f : A → B → ℝ}
    (hf : ContinuousOn (uncurry f) (s ×ˢ K)) :
    ContinuousOn (fun x => ∫ y in K, f x y ∂μ) s := by
  obtain ⟨b, hb⟩ := (hs.prod hk).exists_bound_of_continuousOn hf
  exact continuousOn_of_dominated
    (fun x hx => (hf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hy => ⟨hx, hy⟩)).aestronglyMeasurable hk.measurableSet)
    (fun x hx => (ae_restrict_mem hk.measurableSet).mono fun y hy => hb (x, y) ⟨hx, hy⟩)
    (integrableOn_const hk.measure_ne_top)
    ((ae_restrict_mem hk.measurableSet).mono fun y hy =>
      hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx, hy⟩))

lemma sky_cont {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    {s : Set A} (hs : IsCompact s) {f : A → X 3 → ℝ}
    (hf : ContinuousOn (uncurry f) (s ×ˢ shell 3)) :
    ContinuousOn (fun x => ∫ n, f x n ∂area 3) s := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_area 3)]
  exact set_cont hs (isCompact_shell 3) hf

namespace Panel
variable (P : Panel g Ω E L T R)
include P

lemma ray_lt (hr : r ∈ Icc 0 R) (hn : n ∈ shell 3) : ‖ray r n‖ < 2*R := by
  rw [ray_norm hr.1 hn]
  linarith [hr.2, P.small.1]

lemma ray_clean (hp : p ∈ T) (hr : r ∈ Icc 0 R) (hn : n ∈ shell 3) :
    Clean g Ω E L p (ray r n) :=
  P.clean p hp _ (P.ray_lt hr hn).le

omit P in
/-- Cone integral's radial integrand. -/
def mass (g : TenF) (E : PairFn) (u : X 4 → ℝ) (p : X 4) (r : ℝ) :=
  ∫ n, r * ‖bundle g u (E p (ray r n))‖ ∂area 3

variable (h : Region g Ω) (hu : COn 20 u Ω)
include h hu

lemma ray_cont (hp : p ∈ T) :
    ContinuousOn (fun x => x.1 * ‖bundle g u (E p (ray x.1 x.2))‖)
      (Icc 0 R ×ˢ shell 3) := by
  rintro ⟨r, n⟩ ⟨hr, hn⟩
  have c := P.ray_clean hp hr hn
  have cr : ContinuousAt (uncurry ray) (r, n) := by
    unfold uncurry ray; fun_prop
  exact (continuousAt_fst.mul (((h.bundle_reg c.mem (hu _ c.mem)).continuousAt.comp
    (f := E p) c.de.continuousAt).comp (f := uncurry ray) (x := (r, n)) cr).norm).continuousWithinAt

lemma mass_cont (hp : p ∈ T) : ContinuousOn (mass g E u p) (Icc 0 R) :=
  sky_cont isCompact_Icc (P.ray_cont h hu hp)

open Flux

private lemma formula (hp : p ∈ T) :
    4 * Real.pi * (R^2 * u p) =
    -(∫ r in Ioc 0 R, ∫ n, r * (∑ i, pd i (flux g E L R u p) (ray r n) i) ∂area 3) := by
  have eq : field E R u p 0 = R^2 * u p := by simp [field, cut, P.fixed p hp]
  rw [← eq]
  apply Kirchhoff.formula P.small.1.le
  · intro r hr n hn
    have c := P.ray_clean hp hr hn
    refine ⟨(divergence h c (hu _ c.mem)).1, field_reg c (hu _ c.mem), ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (P.ray_lt hr hn))]
      with y hy
    have cy := P.clean p hp y (le_of_lt hy)
    exact Flux.gauss h cy (hu _ cy.mem)
  · intro n hn
    let z := ray R n
    have c : Clean g Ω E L p z := P.ray_clean hp (right_mem_Icc.mpr P.small.1.le) hn
    have ez : z 0 = R := by simp [z, ray]
    change field E R u p z = 0 ∧ pd 0 (field E R u p) z = 0 ∧ flux g E L R u p z = 0
    rw [pd, field_deriv c (hu _ c.mem)]
    simp [field, flux, M, cut, B, ez]

omit hu

/-- Representation bound by the cone integral of bundled wave data. -/
theorem representation :
    ∃ C : ℝ, 0 < C ∧ ∀ u, COn 20 u Ω → ∀ p ∈ T,
      |u p| ≤ C * ∫ r in Icc 0 R, mass g E u p r := by
  have hr := P.small.1
  have pos : 0 < 4 * Real.pi * R^2 := by positivity
  obtain ⟨B, hB, hb⟩ := Flux.bound h P
  refine ⟨(4*Real.pi*R^2)⁻¹ * B, by positivity, fun u hu p hp => ?_⟩
  rw [mul_assoc, le_inv_mul_iff₀ pos,
    ← abs_of_pos pos, ← abs_mul, mul_assoc, P.formula h hu hp, abs_neg,
    integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
  · exact ((P.mass_cont h hu hp).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul B
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr'
  have hr'' : r ∈ Icc 0 R := Ioc_subset_Icc_self hr'
  rw [mass, ← integral_const_mul]
  apply norm_integral_le_of_norm_le
  · exact (integrable_area ((P.ray_cont h hu hp).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hn => ⟨hr'', hn⟩))).const_mul B
  filter_upwards [ae_area 3] with n hn
  have c := P.ray_clean hp hr'' hn
  rw [(divergence h c (hu _ c.mem)).2, norm_mul, Real.norm_of_nonneg hr''.1, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hb p hp _ (P.ray_lt hr'' hn).le _) hr''.1

end Panel

/-! ### Overlap geometry

If cones based at p and q, smeared in normal-coordinate time by h, intersect,
we estimate the area of directions giving such an intersection.
We arrange an ordering by orienting the time component of p−q as
measured in a fixed coframe A. For d=‖A(p−q)‖ much larger than h,
intersection forces the spatial component of the separation to be
comparable to d. The difference between Minkowski norm squares in
the two normal coordinate systems, divided by d, then serves as
phase. As a function of angle (ball-variable n), after dividing
further by radius, the phase has a gradient lower bound at zero
and small Hessian: the inputs needed for `area_band`.
-/

abbrev Frame := X 4 ≃L[ℝ] X 4

def gap (A : Frame) (p q : X 4) := ‖A (p-q)‖

def rad (z : X 4) := len z.tail

/-- In the smeared cone (without radial bounds), in normal coordinates. -/
def Hazy (h : ℝ) (z : X 4) := z 0 ∈ Icc (rad z) (rad z + h)

def spoke (t r : ℝ) (n : X 3) : X 4 := X.cons t (r • n)

/-- Transition between the two coordinate systems on a spoke point. -/
def other (E L : PairFn) (p q : X 4) (t r : ℝ) (n : X 3) :=
  L q (E p (spoke t r n))

def overlap (E L : PairFn) (p q : X 4) (h t r : ℝ) :=
  {n ∈ shell 3 | Hazy h (other E L p q t r n)}

/-- Radial and angular estimates on the overlap of smeared cones.
The base points must be ordered (by the reference time component) and
far apart compared to smear width. -/
def Sharp (E L : PairFn) (A : Frame) (p q : X 4) (R : ℝ) : Prop :=
  ∀ h ∈ Ioc 0 R, 100*h ≤ gap A p q → 0 ≤ A (p-q) 0 →
  ∀ r ∈ Ioc 0 R, ∀ t ∈ Icc r (r+h),
    (∀ n ∈ overlap E L p q h t r, r + gap A p q ≤ 20 * rad (other E L p q t r n)) ∧
    (area 3).real (overlap E L p q h t r) ≤
      1200 * Real.pi * h * (r + gap A p q) / (r * gap A p q)

structure Patch (g : TenF) (Ω : Set (X 4)) (E L : PairFn)
    (T : Set (X 4)) (R : ℝ) (A : Frame) : Prop extends Panel g Ω E L T R where
  sharp : ∀ p ∈ T, ∀ q ∈ T, Sharp E L A p q R

variable {A : Frame} {q : X 4} {t : ℝ}

lemma gap_nonneg : 0 ≤ gap A p q := norm_nonneg _
lemma gap_comm : gap A p q = gap A q p := by
  unfold gap
  rw [← neg_sub q p, map_neg, norm_neg]

lemma rad_spoke (hr : 0 ≤ r) (hn : n ∈ shell 3) : rad (spoke t r n) = r := by
  rw [rad, spoke, X.tail_cons, len_smul, abs_of_nonneg hr, len_of_mem_shell hn, mul_one]

lemma Hazy.norm {h : ℝ} (hz : Hazy h z) (hh : h ≤ R) (hr : rad z ≤ R) :
    ‖z‖ ≤ 2*R := by
  have time : 0 ≤ z 0 := (show 0 ≤ rad z from len_nonneg _).trans hz.1
  rw [← X.cons_tail z, X.norm_cons, Real.norm_of_nonneg time]
  exact (max_le le_rfl ((norm_le_len _).trans hz.1)).trans (by linarith [hz.2])

end

/-! ### Achieving sharp geometry locally

* `prepared`: regularity of divided differences implies they
  are uniformly well-prepared (`Clear`) after shrinking.
* `ready_sharp`: once prepared we have `Sharp`. Uses only local algebra
  of coordinates, overlap geometry (`Pair`), and angular band estimate.
-/

variable {d t r : ℝ} {A : Frame} {o q : X 4} {x : X 3}

namespace Phase

/-- `((p, d), v, t)`, with `A(p-q) = d • v`. -/
abbrev Settings := (X 4 × ℝ) × X 4 × ℝ

/-- Difference of normal coordinates, divided by `d`. Spatial argument last. -/
def tilt (E L : PairFn) (A : Frame) (y : Settings) (x : X 3) :=
  slopeAt (uncurry L) (y.1.1, E y.1.1 (X.cons y.2.2 x)) (-A.symm y.2.1, 0) y.1.2

/-- Difference of Minkowski norm squares, divided by `d`. -/
def phi (E L : PairFn) (A : Frame) (y : Settings) (x : X 3) :=
  let z := X.cons y.2.2 x
  (mink 3).bil (tilt E L A y x) (z + z + y.1.2 • tilt E L A y x)

structure Origin (E L : PairFn) (A : Frame) (o : X 4) : Prop where
  fixed : E o 0 = o
  reg : CAt 5 (uncurry E) (o, 0)
  inv : CAt 5 (uncurry L) (o, o)
  tilt_zero (v : X 4) : tilt E L A ((o, 0), v, 0) 0 = v

/-- Take reference coframe at `o`. To evaluate `tilt` at the origin,
differentiate along the diagonal where `L` vanishes. -/
lemma origin (h : Normal g Ω E L o) : ∃ A, Origin E L A o := by
  have fix := h.fixed.self_of_nhds
  have c := h.clean.self_of_nhds
  have il : CAt 5 (uncurry L) (o, o) := by simpa only [fix] using c.inv
  let F : Frame := (LinearEquiv.ofBijective (fderiv ℝ (E o) 0).toLinearMap
    ⟨c.inv_left.injective, c.onto⟩).toContinuousLinearEquiv
  have hz : (fun x => L x x) =ᶠ[𝓝 o] fun _ => 0 := by
    filter_upwards [h.fixed, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.clean]
      with p hp cp
    simpa only [id, hp] using cp.back
  have dl := il.diff (by decide)
  have e := (dl.hasFDerivAt.comp o (f := fun x => (x, x))
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_id _))).congr_of_eventuallyEq hz.symm
  refine ⟨F.symm, fix, c.reg, il, fun v => ?_⟩
  have diag : fderiv ℝ (uncurry L) (o, o) (F v, F v) = 0 :=
    DFunLike.congr_fun (e.unique (hasFDerivAt_const _ _)) (F v)
  simp only [tilt, X.cons_zero_zero, fix, ContinuousLinearEquiv.symm_symm, slopeAt_zero]
  rw [show (-F v, 0) = (0, F v)-(F v, F v) by simp, map_sub, diag, sub_zero,
    ← fderiv_right dl]
  simpa only [fix] using! c.inv_left v

namespace Origin
variable (h : Origin E L A o)
include h

lemma tilt_reg :
    CAt 4 (uncurry (tilt E L A)) (((o, 0), v, 0), 0) := by
  unfold uncurry tilt
  refine contDiffAt_slopeAt ?_ (by fun_prop) (by fun_prop) ?_ ?_
  · refine contDiffAt_fst.fst.fst.prodMk (ContDiffAt.comp (((o, 0), v, 0), 0)
      (g := uncurry E) (f := fun a => (a.1.1.1, X.cons a.1.2.2 a.2)) ?_ (by fun_prop))
    simpa using! h.reg.lower (l := 4) (by decide)
  · simpa [h.fixed] using! h.inv
  · simpa [h.fixed] using! h.inv

lemma phi_reg :
    CAt 4 (uncurry (phi E L A)) (((o, 0), v, 0), 0) :=
  CAt.bil contDiffAt_const h.tilt_reg
    (.add (by fun_prop) (contDiffAt_fst.fst.snd.smul h.tilt_reg))

lemma phi_grad :
    fderiv ℝ (phi E L A ((o, 0), v, 0)) 0 v.tail = 2 * len v.tail ^ 2 := by
  let y : Settings := ((o, 0), v, 0)
  have ht : DifferentiableAt ℝ (fun x => X.tail (tilt E L A y x)) 0 :=
    X.differentiable_tail.differentiableAt.comp _ (h.tilt_reg.right.diff (by decide))
  have e : phi E L A y = fun x => X.tail (tilt E L A y x) ⬝ᵥ (x + x) := by
    funext x
    simp [phi, y, mink_bil]
  rw [e, fderiv_dot ht (by fun_prop), h.tilt_zero]
  rw [fderiv_fun_add (by fun_prop) (by fun_prop)]
  simp [dotProduct_add, two_mul, len_sq_dot]

end Origin

/-- Consequences of continuity at the limit settings.
The Hessian estimate has a factor `t` (an upper bound on radius). -/
structure Clear (E L : PairFn) (A : Frame) (y : Settings) (x : X 3) : Prop where
  near : len (tilt E L A y x - y.2.1) ≤ 1/100
  reg : CAt 2 (phi E L A y) x
  grad : 2 * len y.2.1.tail ^ 2 - fderiv ℝ (phi E L A y) x y.2.1.tail ≤ 1/100
  hess : y.2.2 * ‖fderiv ℝ (fderiv ℝ (phi E L A y)) x‖ ≤ 1/1000

lemma Origin.clear (h : Origin E L A o) :
    ∀ᶠ a in 𝓝 ((((o, 0), v, 0) : Settings), (0 : X 3)), Clear E L A a.1 a.2 := by
  let y : Settings := ((o, 0), v, 0)
  have one := (h.phi_reg (v := v)).fderiv_snd (l := 3) le_rfl
  have two := one.fderiv_snd (l := 2) le_rfl
  have cv : ContinuousAt (fun a : Settings × X 3 => a.1.2.1) (y, 0) := continuousAt_fst.snd.fst
  have cx := X.continuous_tail.continuousAt.comp cv
  have cn := continuous_len.continuousAt.comp (h.tilt_reg.continuousAt.sub cv)
  have cg := (continuousAt_const (y := 2) |>.mul ((continuous_len.continuousAt.comp cx).pow 2)).sub
    (one.continuousAt.clm_apply cx)
  have ch := continuousAt_fst.snd.snd.mul two.continuousAt.norm
  filter_upwards [h.phi_reg.ev (by decide),
    cn.eventually (ge_mem_nhds (a := 1/100) (by simp [h.tilt_zero])),
    cg.eventually (ge_mem_nhds (a := 1/100) (by simp [y, h.phi_grad])),
    ch.eventually (ge_mem_nhds (a := 1/1000) (by simp))]
    with ⟨y', x⟩ hr hn hg hh using ⟨hn, hr.right.lower (by decide), hg, hh⟩

/-- Prepared on all directions and with normal-coordinate properties. -/
structure Ready (g : TenF) (Ω : Set (X 4)) (E L : PairFn) (A : Frame) (p q z : X 4) : Prop where
  fixed : E p 0 = p
  clean : Clean g Ω E L p z
  clear : ∀ v, ‖v‖ = 1 → Clear E L A ((p, gap A p q), v, z 0) z.tail

lemma prepared (h : Normal g Ω E L o) :
    ∃ A, ∀ᶠ a : X 4 × X 4 × X 4 in 𝓝 (o, o, 0), Ready g Ω E L A a.1 a.2.1 a.2.2 := by
  obtain ⟨A, ha⟩ := origin h
  refine ⟨A, ?_⟩
  let S := X 4 × X 4 × X 4
  have core : ∀ᶠ a : S in 𝓝 (o, o, 0), ∀ v ∈ Metric.sphere 0 1,
      Clear E L A ((a.1, gap A a.1 a.2.1), v, a.2.2 0) a.2.2.tail := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun v _ => ?_
    let f (b : S × X 4) :=
      (((b.1.1, gap A b.1.1 b.1.2.1), b.2, b.1.2.2 0), b.1.2.2.tail)
    have hf : Tendsto f (𝓝 ((o, o, 0), v)) (𝓝 (((o, 0), v, 0), 0)) := by
      have : ContinuousAt f ((o, o, 0), v) := by unfold f gap S; fun_prop
      simpa [ContinuousAt, f, gap] using this
    exact hf.eventually ha.clear
  filter_upwards [continuousAt_fst.eventually h.fixed,
    (continuousAt_fst.prodMk_nhds continuousAt_snd.snd).eventually h.clean, core]
    with a hp hc ha using ⟨hp, hc, fun v hv => ha v (mem_sphere_zero_iff_norm.mpr hv)⟩

/-! Geometry when both points lie on hazy cones. -/

def square (z : X 4) := (mink 3).bil z z

lemma square_bound {h : ℝ} (hz : Hazy h z) :
    |square z| ≤ h * (2*rad z + h) := by
  have r0 : 0 ≤ rad z := len_nonneg _
  have eq : square z = -((z 0 - rad z)*(z 0 + rad z)) := by
    rw [square, mink_bil, ← len_sq_dot, rad]
    ring
  rw [eq, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hz.1)
    (add_nonneg (r0.trans hz.1) r0))]
  apply mul_le_mul <;> linarith [hz.1, hz.2]

/-- Geometry of two points on a hazy cone separated by `d • b` with `b ≈ v`. -/
structure Pair (d h : ℝ) (v b z w : X 4) : Prop where
  pos : 0 < d
  far : 100*h ≤ d
  norm : ‖v‖ = 1
  oriented : 0 ≤ v 0
  near : len (b-v) ≤ 1/100
  shift : w = z + d • b
  hazy : Hazy h z
  hazy' : Hazy h w

namespace Pair
variable {h : ℝ} {b w : X 4} (H : Pair d h v b z w)
include H

lemma time : b 0 ∈ Icc (-(1/100)) (101/100) := by
  have a : |v 0| ≤ 1 := (norm_le_pi_norm v 0).trans H.norm.le
  have c := abs_le.mp ((abs_apply_le_len (b-v) 0).trans H.near)
  rw [Pi.sub_apply] at c
  constructor <;> linarith [H.oriented, le_trans (le_abs_self _) a]

lemma h_nonneg : 0 ≤ h := by linarith [H.hazy.1, H.hazy.2]

lemma shift_rad : |rad w - rad z - d*b 0| ≤ h := by
  have t : w 0 = z 0 + d*b 0 := by rw [H.shift]; rfl
  exact abs_le.mpr ⟨by linarith [H.hazy.1, H.hazy'.2], by linarith [H.hazy.2, H.hazy'.1]⟩

lemma gap_len : len (w.tail - z.tail) = d * len b.tail := by
  rw [H.shift, X.tail_add, add_sub_cancel_left, X.tail_smul, len_smul, abs_of_pos H.pos]

lemma robust : 1/2 ≤ len b.tail := by
  have bound : b 0 ≤ len b.tail + 1/100 := by
    have r := (le_abs_self _).trans (abs_len_sub_len_le w.tail z.tail)
    rw [H.gap_len] at r
    change rad w - rad z ≤ _ at r
    apply le_of_mul_le_mul_left _ H.pos
    linarith [H.far, (abs_le.mp H.shift_rad).1]
  have upper : ‖b‖ ≤ len b.tail + 1/100 := by
    conv_lhs => rw [← X.cons_tail b, X.norm_cons]
    exact max_le (abs_le.mpr ⟨by linarith [H.time.1, len_nonneg b.tail], bound⟩)
      ((norm_le_len _).trans (by linarith))
  linarith [norm_sub_norm_le v b, H.norm, (norm_le_len _).trans
    ((len_sub_rev v b).le.trans H.near)]

lemma spatial : 1/3 ≤ len v.tail := by
  have a := (le_abs_self _).trans (abs_len_sub_len_le b.tail v.tail)
  rw [← X.tail_sub] at a
  linarith [X.len_tail_le (b-v), H.near, H.robust]

lemma apart : rad z + d ≤ 20 * rad w := by
  have a : d*(1/2) ≤ rad w + rad z := calc
    _ ≤ d * len b.tail := mul_le_mul_of_nonneg_left H.robust H.pos.le
    _ = _ := H.gap_len.symm
    _ ≤ _ := len_sub_le _ _
  linarith [mul_le_mul_of_nonneg_left H.time.1 H.pos.le, H.far, H.pos, (abs_le.mp H.shift_rad).1]

lemma band :
    |(mink 3).bil b (z + z + d • b)| ≤ 5*h*(rad z + d)/d := by
  have identity : d * (mink 3).bil b (z + z + d • b) = square w - square z := by
    rw [H.shift]
    simp only [square, Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left,
      Mat.bil_smul_right, smul_eq_mul]
    rw [(temporal_mink 3).lorentz.symm.bil z b]
    ring
  rw [le_div_iff₀' H.pos, show ∀ x, d * |x| = |d*x| by simp [abs_of_pos H.pos],
    identity]
  refine (abs_sub _ _).trans ((add_le_add (square_bound H.hazy') (square_bound H.hazy)).trans ?_)
  rw [← mul_add, mul_comm 5 h, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ H.h_nonneg
  linarith only [mul_le_mul_of_nonneg_left H.time.2 H.pos.le, H.far, H.pos,
    (abs_le.mp H.shift_rad).2, show 0 ≤ rad z from len_nonneg _]

end Pair

/-! Combination: from preparedness to sharp geometry. -/

lemma tilt_eq (c : Clean g Ω E L p (X.cons t x)) (shift : d • v = A (p-q)) :
    L q (E p (X.cons t x)) = X.cons t x + d • tilt E L A ((p, d), v, t) x := by
  have add : (p, E p (X.cons t x)) + d • (-A.symm v, 0) = (q, E p (X.cons t x)) := by
    simp [← map_smul, shift]
  rw [tilt, smul_slopeAt, add]
  simp [c.back]

private lemma dilate_le {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Y) (hr : 0 < r) (ht : r ≤ t) : ‖r • b‖ ≤ t * ‖b‖ := by
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- Angular band after scaling the phase, if spatial component is not small. -/
lemma Clear.area {y : Settings} (hc : ∀ n, len n ≤ 1 → Clear E L A y (r • n))
    (hs : 1/3 ≤ len y.2.1.tail) (hr : 0 < r) (ht : r ≤ y.2.2)
    {ε : ℝ} (he : 0 ≤ ε) :
    (area 3).real {n | |r⁻¹ * phi E L A y (r • n)| ≤ ε} ≤ 24 * Real.pi * ε / (1/10) := by
  let f := phi E L A y
  have d : fderiv ℝ (r⁻¹ • (fun n => f (r • n))) = fun n => fderiv ℝ f (r • n) := by
    funext n
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, inv_smul_smul₀ hr.ne']
  apply area_band (f := r⁻¹ • (fun n => f (r • n))) (by norm_num)
    (fun n h => contDiffAt_const.mul ((hc n h).reg.comp n (by fun_prop))) _ _ he
  · let b := y.2.1.tail
    have pos : 0 < len b := lt_of_lt_of_le (by norm_num) hs
    refine ⟨ang b, ang_mem (len_pos.mp pos), ?_⟩
    simp only [d, smul_zero]
    apply le_of_mul_le_mul_left _ pos
    rw [← smul_eq_mul (len b) ((fderiv ℝ f 0) _), ← map_smul, len_smul_ang]
    have g := (hc 0 (by simp)).grad
    rw [smul_zero] at g
    nlinarith only [g, hs]
  · intro n hn
    rw [d, fderiv_comp_smul]
    refine (dilate_le (fderiv ℝ (fderiv ℝ f) (r • n)) hr ht).trans ?_
    exact (hc n hn).hess.trans (by norm_num)

lemma ready_sharp (hs : ∀ z, ‖z‖ ≤ 2*R → Ready g Ω E L A p q z) :
    Sharp E L A p q R := by
  intro h hh far spin r hr t ht
  have h0 := hh.1
  have lr := hr.1
  let d := gap A p q
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) far
  let v := d⁻¹ • A (p-q)
  have unit : ‖v‖ = 1 := by
    rw [show ‖v‖ = _ from norm_smul _ _, norm_inv, Real.norm_of_nonneg d0.le]
    exact inv_mul_cancel₀ d0.ne'
  have ori : 0 ≤ v 0 := mul_nonneg (by positivity) spin
  let y : Settings := ((p, d), v, t)
  have ready (n) (hn : len n ≤ 1) : Ready g Ω E L A p q (spoke t r n) := by
    apply hs
    rw [spoke, X.norm_cons, Real.norm_of_nonneg (lr.le.trans ht.1),
      norm_smul, Real.norm_of_nonneg lr.le]
    have := mul_le_of_le_one_right lr.le ((norm_le_len _).trans hn)
    exact max_le (by linarith only [ht.2, hr.2, hh.2]) (this.trans (by linarith only [lr, hr.2]))
  have hc (n) (hn : len n ≤ 1) : Clear E L A y (r • n) := by
    simpa only [spoke, X.tail_cons, X.cons_zero] using (ready n hn).clear v unit
  have hpairs n (hn : n ∈ overlap E L p q h t r) :
      let z := spoke t r n
      Pair d h v (tilt E L A y (r • n)) z (other E L p q t r n) := by
    intro z
    have ln := (len_of_mem_shell hn.1).le
    have hz : Hazy h z := by
      rw [Hazy, rad_spoke lr.le hn.1]
      simpa only [z, spoke, X.cons_zero] using ht
    refine ⟨d0, far, unit, ori, (hc n ln).near, ?_, hz, hn.2⟩
    exact tilt_eq (ready n ln).clean (smul_inv_smul₀ d0.ne' _)
  refine ⟨fun n hn => ?_, ?_⟩
  · simpa only [rad_spoke lr.le hn.1] using (hpairs n hn).apart
  change _ ≤ 1200 * Real.pi * h * (r + d) / (r*d)
  rcases (overlap E L p q h t r).eq_empty_or_nonempty with hem | ⟨n0, hn0⟩
  · rw [hem, measureReal_empty]
    positivity
  let ε := r⁻¹ * (5*h*(r+d)/d)
  -- On overlap: spatial separation (`spatial`); bound scaled phase (`band`).
  have sub : overlap E L p q h t r ⊆ {n | |r⁻¹ * phi E L A y (r • n)| ≤ ε} := by
    intro n hn
    simp only [mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.mpr lr)]
    have b := (hpairs n hn).band
    rw [rad_spoke lr.le hn.1] at b
    exact mul_le_mul_of_nonneg_left b (by positivity)
  refine (measureReal_mono sub).trans ((Clear.area hc (hpairs n0 hn0).spatial lr ht.1
    (by unfold ε; positivity)).trans ?_)
  exact le_of_eq (by unfold ε; ring)

end Phase

/-- Getting both normal coordinates and sharp geometry by shrinking. -/
public lemma Region.patch (h : Region g Ω) (ho : o ∈ interior Ω) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ E L R A, ∀ T, IsCompact T → T ⊆ Metric.closedBall o ρ →
      Patch g Ω E L T R A := by
  obtain ⟨E, L, hn⟩ := h.normal ho
  obtain ⟨A, ha⟩ := Phase.prepared hn
  obtain ⟨ρ, pos, hready⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ha
  let R := min (ρ/2) 1
  have rs : R ∈ Ioc 0 1 := ⟨by unfold R; positivity, min_le_right _ _⟩
  have two : 2*R ≤ ρ := by linarith only [show R ≤ ρ/2 from min_le_left _ _]
  refine ⟨ρ, pos, E, L, R, A, fun T kc sub => ?_⟩
  have hc p (hp : p ∈ T) q (hq : q ∈ T) z (hz : ‖z‖ ≤ 2*R) : Phase.Ready g Ω E L A p q z := by
    refine hready (x := (p, q, z)) ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, dist_zero_right]
    exact max_le (sub hp) (max_le (sub hq) (hz.trans two))
  have R0 : 0 < R := rs.1
  exact {
    small := rs
    compact := kc
    fixed p hp := (hc p hp p hp 0 (by rw [norm_zero]; positivity)).fixed
    clean p hp z hz := (hc p hp p hp z hz).clean
    sharp p hp q hq := Phase.ready_sharp (hc p hp q hq)
  }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTrace
