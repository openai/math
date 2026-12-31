module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolySolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# TT contraction in the packet solver

Pair the principal density against a transverse traceless tester.
It kills the auxiliary corrections; on a mixed second variation,
with the wave itself transverse traceless, only the variation of
the scalar characteristic quadratic contributes.

Compare the computation of single-leg phase variation (ADS jfabric;
F E5).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Det
open scoped Matrix ComplexConjugate

namespace TT
open scoped TensorRing.Gen

open EE

section
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

theorem pair_symbol {g : Matrix ι ι R} (hg : IsMetric g) (p : ι → R)
    {H : Matrix ι ι R} (hs : H.IsSymm) (h : Matrix ι ι R) :
    pair H (symbol g g⁻¹ p h) =
      (p ⬝ᵥ (g⁻¹ *ᵥ p)) * pair H (raise g⁻¹ (EE.rev g g⁻¹ h)) -
        2 * (gaugeSymbol g⁻¹ p H ⬝ᵥ (g⁻¹ *ᵥ gaugeSymbol g⁻¹ p h)) := by
  rw [symbol, ricciSymbol, rev_sub, rev_smul, raise_sub, raise_smul, pair_sub, pair_smul]
  congr 1
  generalize gaugeSymbol _ p h = w
  rw [EE.rev, raise_sub, raise_smul, hg.raise_self]
  have hu := hg.inv_isSymm
  generalize g⁻¹ = u at *
  simp only [pair, raise, Matrix.mul_apply, sym, gaugeSymbol, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply]
  tensor_ring over ℚ [hs.apply, hu.apply]

open Series

omit [Algebra ℚ R] in
private theorem mul_basis (x y : Series Bool R) (b : Bool) :
    (x * y) (MI.basis b) = x 0 * y (MI.basis b) + x (MI.basis b) * y 0 :=
  congrArg TrivSqZeroExt.snd (map_mul (Invoice.tip b) x y)

omit [Algebra ℚ R] in
private theorem C_zero (x : R) : (C x : Series Bool R) 0 = x := by
  rw [C_apply, ite_eq_left rfl]

omit [Algebra ℚ R] [DecidableEq ι] in
private theorem null_coeff (u : Matrix ι ι (Series Bool R)) (p : ι → R)
    (v : Matrix ι ι R) (n : MI Bool) (h : ∀ i j, u i j n = v i j) :
    let pc := fun i => (C (p i) : Series Bool R)
    (pc ⬝ᵥ (u *ᵥ pc)) n = p ⬝ᵥ (v *ᵥ p) := by
  simp only [Matrix.mulVec, dotProduct, Series.sum_apply, C_mul_apply, mul_comm _ (C _), h,
    mul_comm (v _ _)]

private theorem paired_coeff {G : Matrix ι ι (Series Bool R)} (hG : IsMetric G)
    (μ : Series Bool R) {g d : Matrix ι ι R} (hg : IsMetric g)
    (g0 : ∀ i j, G i j 0 = g i j) (gd : ∀ i j, G i j (MI.basis false) = d i j)
    {p : ι → R} (nul : p ⬝ᵥ (g⁻¹ *ᵥ p) = 0)
    {H h : Matrix ι ι R} (hs : H.IsSymm)
    (tH : gaugeSymbol g⁻¹ p H = 0) (th : gaugeSymbol g⁻¹ p h = 0) :
    (μ * pair (H.map C) (symbol G G⁻¹ (fun i => C (p i)) (h.map C))) (MI.basis false) =
      μ 0 * ((p ⬝ᵥ (linInv g⁻¹ d *ᵥ p)) * pair H (raise g⁻¹ (EE.rev g g⁻¹ h))) := by
  let π := Invoice.tip (R := R) false
  have gt : π.mapMatrix G = duoM g d := by
    refine Matrix.ext fun i j => ?_
    change duo _ _ = duo _ _
    rw [g0, gd]
  have ut : π.mapMatrix G⁻¹ = duoM g⁻¹ (linInv g⁻¹ d) := by
    rw [← inv_duoM hg.isUnit_det, ← gt]
    symm
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, hG.mul_inv, map_one]
  have u0 (i j) : G⁻¹ i j 0 = g⁻¹ i j :=
    congrArg TrivSqZeroExt.fst (Matrix.ext_iff.mpr ut i j)

  have ud (i j) : G⁻¹ i j (MI.basis false) = linInv g⁻¹ d i j :=
    congrArg TrivSqZeroExt.snd (Matrix.ext_iff.mpr ut i j)
  have half0 : (half : Series Bool R) 0 = half := map_half (Series.head (σ := Bool))
  have bottom : pair (H.map C) (raise G⁻¹ (EE.rev G G⁻¹ (h.map C))) 0 =
      pair H (raise g⁻¹ (EE.rev g g⁻¹ h)) := by
    simp only [pair, raise, EE.rev, Matrix.mul_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Series.sum_apply, Series.sub_apply, mul_apply_zero,
        half0, u0, g0, C_zero]
  have gc {x : Matrix ι ι R} (hx : gaugeSymbol g⁻¹ p x = 0) (i : ι) :
      gaugeSymbol G⁻¹ (fun i => C (p i)) (x.map C) i 0 = 0 := by
    rw [← show gaugeSymbol g⁻¹ p x i = 0 by rw [hx]; rfl]
    simp only [gaugeSymbol, pair, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Series.sum_apply, Series.sub_apply,
      mul_apply_zero, half0, u0, C_zero]
  rw [pair_symbol hG _ (hs.map _)]
  simp only [mul_basis, Series.sub_apply, mul_apply_zero, null_coeff _ p _ _ u0,
    null_coeff _ p _ _ ud,
    bottom, nul, zero_mul, zero_add]

  simp only [Matrix.mulVec, dotProduct, Series.sum_apply, mul_basis, mul_apply_zero, gc tH, gc th,
    zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, add_zero]

open Invoice

local notation "M" => Matrix (Fin 4) (Fin 4)

omit [Algebra ℚ R] in
private theorem unfold_cube (r : Base R) (v w : Jet R) (a : Port) :
    cube r (Invoice.duo v w) a =
      C (r a) + Series.X false * C (base 0 0 0 v a) + Series.X true * C (base 0 0 0 w a) := by
  ext n
  rw [Series.add_apply, Series.add_apply, mul_C_apply, mul_C_apply, X_apply, X_apply, C_apply]
  by_cases e : n = 0
  · subst n; rw [cube_zero]; simp [Ne.symm (MI.basis_ne_zero _)]
  rw [ite_eq_right e]
  by_cases h : ∃ i, MI.basis i = n
  · obtain ⟨i, rfl⟩ := h
    rw [cube_basis]
    cases i <;> simp [MI.basis_inj, Invoice.duo]
  rw [cube_other _ _ e h]
  simp [(show ∀ i, n ≠ MI.basis i from fun i g => h ⟨i, g.symm⟩)]

/-- Perturbing the second derivative alone adds the principal symbol. -/
private theorem cube_change (r : Base R) (v : Jet R) (p : Fin 4 → R)
    {h : M R} (hs : h.IsSymm)
    {w : Jet R} (wv : w.v = 0) (wd : w.d = 0) (we : w.dd = plane p h)
    (hu : (cube r (Invoice.duo v 0)).inv.IsSymm) :
    let f := cube r (Invoice.duo v 0)
    let g := cube r (Invoice.duo v w)
    g.density = f.density + (Series.X true * f.mu) •
      symbol f.g.v f.inv (fun i => C (p i)) (h.map C) := by
  intro f g
  have same (a : Port) (e : base 0 0 0 w a = base 0 0 0 (0 : Jet R) a) : g a = f a := by
    simp only [f, g, unfold_cube, e]
  have gv : g.g.v = f.g.v := Matrix.ext fun i j =>
    same _ (congrArg (fun m=>m i j) wv)
  have gd : g.g.d = f.g.d := funext fun k => Matrix.ext fun i j =>
    same _ (congrArg (fun m=>m k i j) wd)
  have ge : g.g.dd = f.g.dd +
      plane (fun i => C (p i)) ((Series.X true : Series Bool R) • h.map C) := by
    ext k l i j : 3
    have val : w (.dd k l i j) = -(p k * p l)* h i j :=
      congrArg (fun m=>m k l i j) we
    simp only [g, f, File.g, Jet.dd, unfold_cube, base, Pi.add_apply, Pi.zero_apply,
      plane, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      val, map_mul, map_neg, map_zero]
    ring

  have gi : g.inv = f.inv := by
    simp only [File.inv, File.delta, gv, same .di rfl]
  have gm : g.mu = f.mu := by
    simp only [File.mu, File.delta, gv, same .di rfl, same .vol rfl]
  rw [File.density, gv, gd, ge, gi, gm, same .lam rfl, density_dd_add]
  change f.inv.IsSymm at hu
  rw [linDensity_plane _ _ _ hu _ _ _ ((hs.map _).smul _), (symbol_linear ..).map_smul,
    smul_smul, mul_comm f.mu]
  rfl

private theorem pair_cube (r : Base R) (v w : Jet R) (H : M R) :
    pair H (B r v w) =
      pair (H.map C) (cube r (Invoice.duo v w)).density (MI.basis false + MI.basis true) := by
  simp only [pair, B, Matrix.of_apply, Matrix.map_apply, Series.sum_apply, C_mul_apply]

/-- The TT-tested mixed variation at any metric and variation jet. -/
theorem pair_B (lam vol : R) {di : R} {g v : Jet R} (hg : IsMetric g.v)
    (hdi : di * g.v.det = 1) (hv : v.v.IsSymm)
    {p : Fin 4 → R} (nul : p ⬝ᵥ (g.v⁻¹ *ᵥ p) = 0)
    {H h : M R} (Hs : H.IsSymm) (hs : h.IsSymm)
    (tH : gaugeSymbol g.v⁻¹ p H = 0) (th : gaugeSymbol g.v⁻¹ p h = 0)
    {w : Jet R} (wv : w.v = 0) (wd : w.d = 0) (we : w.dd = plane p h) :
    pair H (B (base lam di vol g) v w) =
      vol * ((p ⬝ᵥ (linInv g.v⁻¹ v.v *ᵥ p)) * pair H (raise g.v⁻¹ (EE.rev g.v g.v⁻¹ h))) := by
  let r := base lam di vol g
  let f := cube r (Invoice.duo v 0)
  have head (i j) : f.g.v i j 0 = g.v i j := cube_zero ..
  have first (i j) : f.g.v i j (MI.basis false) = v.v i j := cube_basis ..

  have ready : f.Ready := by
    have g0 : Series.head.mapMatrix f.g.v = g.v := Matrix.ext head
    rw [File.Ready, ← head_apply, ← head_apply, RingHom.map_det, g0]
    have di0 : Series.head (f .di) = di := cube_zero ..
    rwa [di0]
  have mul : f.g.v * f.inv = 1 := by rw [ready.inv_eq, mul_invM ready]
  have inv : f.inv = f.g.v⁻¹ := (Matrix.inv_eq_right_inv mul).symm
  have metric : IsMetric f.g.v := by
    constructor
    · refine Matrix.ext fun i j => ?_
      rw [Matrix.transpose_apply]
      change cube _ (Invoice.duo v _) _ = cube _ _ _
      rewrite [unfold_cube, unfold_cube]
      change (C (g.v j i) : Series Bool R) + _ * C (v.v j i) + _ * C (0 : R) =
        C (g.v i j) + _ * C (v.v i j) + _ * C (0 : R)
      rw [hv.apply, hg.isSymm.apply]
    · exact isUnit_iff_exists_inv.mpr ⟨f.inv.det, by rw [← Matrix.det_mul, mul, Matrix.det_one]⟩
  have hu : f.inv.IsSymm := by rw [inv]; exact metric.inv_isSymm
  have mu : f.mu 0 = vol := by rw [ready.mu_eq, volM_zero]; exact cube_zero ..
  have z : B r v 0 = 0 := by ext; simp [expand_B]
  have q := pair_cube r v 0 H
  rewrite [z, pair_zero] at q
  have val := cube_change r v p hs wv wd we hu
  dsimp only at val
  subst f r
  rewrite [inv] at val
  rewrite [pair_cube, val, pair_add, Series.add_apply, ← q, zero_add, pair_smul, mul_assoc,
    X_mul_apply]

  rw [ite_eq_left (by simp [MI.basis_apply]), add_tsub_cancel_right,
    paired_coeff metric _ hg head first nul Hs tH th, mu]

end

variable [Zoom] {p : Plane}

/-! ## Momentum and polarization on the plane -/

section
variable {w : ℝ} (hp : p.Valid w) (z : PathPoint)
include hp

theorem mast_eq :
    mast p z =
      ![(z.y - p.B z.t * radialX p z) / p.A z.t ^ 2,
        -(px p z ^ 2 + z.y ^ 2 / p.A z.t ^ 2 - p.k z.t * radialX p z ^ 2) / 2,
        px p z, 1] := by
  have e : px p z = difZ p.ρ z.t 1 * z.X + (z.V + p.D z.t * z.y) / p.ρ z.t := by
    have a := (hp.ρ_pos z.t).ne'
    unfold px drift ζ Plane.d Plane.D
    field_simp
    ring
  rw [e]
  rfl

theorem momentum_mast :
    p.cometric (there p z) *ᵥ momentum p z = mast p z := by
  rw [mast_eq hp]
  have a := (hp.A_pos z.t).ne'
  funext i
  fin_cases i <;>
    simp [Plane.cometric, there, section4, Plane.f, momentum, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
  · ring
  unfold pt potential transverse Plane.k
  field_simp
  ring

theorem momentum_null :
    momentum p z ⬝ᵥ mast p z = 0 := by
  rw [mast_eq hp]
  simp [momentum, dotProduct, Fin.sum_univ_four]
  unfold pt potential transverse Plane.k
  ring

theorem pol_trans (τ : K) :
    polarization p τ z ⬝ᵥ (fun i => (mast p z i : KC)) = 0 := by
  have a : (p.A z.t : KC) ≠0 := by simpa using (hp.A_pos z.t).ne'
  rw [mast_eq hp]
  simp [polarization, dotProduct, Fin.sum_univ_four, last, endRatio, Plane.pol,
    transverse, KC.smul_def]
  field_simp
  ring

theorem pol_norm (τ σ : K) :
    polarization p τ z ⬝ᵥ ((p.cometric (there p z)).map KC.ofK *ᵥ polarization p σ z) =
      1 - τ * (σ : KC) := by
  have a : (p.A z.t : KC) ≠0 := by simpa using (hp.A_pos z.t).ne'
  simp [polarization, dotProduct, Fin.sum_univ_four, last, Plane.pol, Matrix.mulVec, Plane.cometric,
    there, section4, KC.smul_def]
  field_simp
  linear_combination (τ : KC) * (σ : KC) * KC.I_sq

end

theorem sym (p : Plane) (τ : K) (z : PathPoint) :
    (principalWave p τ z).IsSymm :=
  Matrix.ext fun i j => congrArg (· / 2) (mul_comm (polarization p τ z j) (polarization p τ z i))

def G (p : Plane) (z : PathPoint) : KM := p.rest.gc (there p z)
def mom (p : Plane) (z : PathPoint) (i : Fin 4) : KC := momentum p z i

variable [PlaneTheory] {w : ℝ} (hp : p.Valid w) (z : PathPoint)
include hp

theorem metric : IsMetric (G p z) := by
  have g := (PlaneTheory.geometry hp).valid
  refine ⟨(g.sym _).map (algebraMap K KC), ?_⟩
  unfold G Rest.gc
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (isUnit_iff_ne_zero.mpr (g.neg _).ne).map _

theorem di : (G p z).det⁻¹ * (G p z).det = 1 :=
  inv_mul_cancel₀ (metric hp z).isUnit_det.ne_zero

theorem cometric : (G p z)⁻¹ = (p.cometric (there p z)).map KC.ofK := by
  have g := PlaneTheory.geometry hp
  have m : IsUnit (p.metric (there p z)).det := isUnit_iff_ne_zero.mpr (g.valid.neg _).ne
  rw [← g.metric_inv]
  apply Matrix.inv_eq_right_inv
  let f := (algebraMap K KC).mapMatrix (m := Fin 4)
  change f (p.metric (there p z)) * f _ = _
  rw [← map_mul, Matrix.mul_nonsing_inv _ m, map_one]

theorem up : (G p z)⁻¹ *ᵥ mom p z = fun i => (mast p z i : KC) := by
  rw [cometric hp, ← momentum_mast hp]
  exact funext fun i => ((algebraMap K KC).map_mulVec _ _ i).symm

theorem nul : mom p z ⬝ᵥ ((G p z)⁻¹ *ᵥ mom p z) = 0 := by
  rw [up hp]
  have e := (algebraMap K KC).map_dotProduct (momentum p z) (mast p z)
  rw [momentum_null hp, map_zero] at e
  exact e.symm

theorem pol (τ σ : K) :
    polarization p τ z ⬝ᵥ ((G p z)⁻¹ *ᵥ polarization p σ z) = 1 - τ * (σ : KC) := by
  rw [cometric hp, pol_norm hp]

theorem tr {τ : K} (ht : UnitSign τ) :
    pair (G p z)⁻¹ (principalWave p τ z) = 0 := by
  trans polarization p τ z ⬝ᵥ ((G p z)⁻¹ *ᵥ polarization p τ z) / 2
  · simp only [pair, principalWave, Matrix.of_apply, Matrix.mulVec, dotProduct]
    tensor_ring
  rw [pol hp]
  rcases ht with rfl|rfl <;> simp

theorem gauge {τ : K} (ht : UnitSign τ) :
    gaugeSymbol (G p z)⁻¹ (mom p z) (principalWave p τ z) = 0 := by
  rw [gaugeSymbol, tr hp z ht, mul_zero, zero_smul, sub_zero, up hp]
  funext i
  trans polarization p τ z i * (polarization p τ z ⬝ᵥ (fun i => (mast p z i : KC))) / 2
  · simp only [principalWave, Matrix.mulVec, dotProduct, Matrix.of_apply]
    tensor_ring
  rw [pol_trans hp, mul_zero, zero_div]; rfl

theorem test {τ σ : K} (ht : UnitSign τ) (hs : UnitSign σ) :
    pair (principalWave p (-τ) z)
      (raise (G p z)⁻¹ (EE.rev (G p z) (G p z)⁻¹ (principalWave p σ z))) =
      if τ = σ then 1 else 0 := by
  rw [EE.rev, tr hp z hs, mul_zero, zero_smul, sub_zero]
  trans (polarization p (-τ) z ⬝ᵥ ((G p z)⁻¹ *ᵥ polarization p σ z)) ^ 2 / 4
  · have hu := (metric hp z).inv_isSymm
    generalize (G p z)⁻¹ = u at *
    simp only [principalWave, pair, raise, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    tensor_ring [hu.apply]
  rw [pol hp]
  rcases ht with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num

theorem variation (L : MF) :
    mom p z ⬝ᵥ (linInv (G p z)⁻¹ (L (there p z)) *ᵥ mom p z) = -castOn p L z := by
  trans -(((G p z)⁻¹ *ᵥ mom p z) ⬝ᵥ (L (there p z) *ᵥ ((G p z)⁻¹ *ᵥ mom p z)))
  · have hu := (metric hp z).inv_isSymm
    generalize (G p z)⁻¹ = u at *
    simp only [linInv, raise, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply]
    tensor_ring [hu.apply]
  rw [up hp]
  simp only [there, radialX, Matrix.mulVec, dotProduct, castOn, KC.smul_def, KC.ofK_mul]
  tensor_ring

theorem principal_eq {A : KM} (hs : A.IsSymm) :
    principal p z A = p.rest.mu (there p z) • symbol (G p z) (G p z)⁻¹ (mom p z) A := by
  rw [principal, Rest.base, Invoice.L_eq]
  · exact linDensity_plane (p.rest.lam : KC) (p.rest.mu _) (G p z)
      (metric hp z).inv_isSymm ((jet4 p.rest.gc (there p z)).d)
      ((jet4 p.rest.gc (there p z)).dd) (mom p z) hs
  · exact di hp z
  · exact (metric hp z).isSymm

theorem pair_principal {τ} (ht : UnitSign τ) {A : KM} (hs : A.IsSymm) :
    pair (principalWave p τ z) (principal p z A) = 0 := by
  rw [principal_eq hp z hs, pair_smul, pair_symbol (metric hp z) _ (sym ..), nul hp, gauge hp z ht]
  simp

theorem pair_mixed {τ σ} (ht : UnitSign τ) (hs : UnitSign σ) {L : MF} (hL : SymF L) :
    pair (principalWave p (-τ) z) (mixed p z L (principalWave p σ z)) =
      p.A z.t * (-castOn p L z * if τ = σ then 1 else 0) := by
  have mu : p.rest.mu (there p z) = p.A z.t :=
    congrArg KC.ofK ((PlaneTheory.geometry hp).vol _)
  rw [← mu, ← test hp z ht hs, ← variation hp]
  unfold mixed Rest.base
  exact pair_B (g := jet4 p.rest.gc (there p z)) (v := jet4 L (there p z))
    _ _ (metric hp z) (di hp z) (hL _) (nul hp z) (sym ..) (sym ..)
    (gauge hp z ht.neg) (gauge hp z hs) (w := spike p z (principalWave p σ z)) rfl rfl rfl

end TT

variable [Zoom]

def mixedSource (p : Plane) (σ : K) (L : MF) : PathPoint → KM :=
  fun z => mixed p z L (principalWave p σ z)

/-- The effective source for same-spin transport, in the solver's normalization. -/
def resonant (p : Plane) (L : MF) : PathPoint → KC :=
  fun z => -castOn p L z / p.clockRate z.t

variable [Request] [Design] [Forecast] [PlaneTheory]

theorem effective_mixed (g : Setup) {L : MF} (hL : SymF L) {A : PathPoint → KM}
    (hA : ∀ z, (A z).IsSymm) {τ} (ht : UnitSign τ) :
    effective g τ (mixedSource g.p g.σ L) A =
      if τ = g.σ then resonant g.p L else 0 := by
  funext z
  rw [effective, readout, mixedSource, EE.pair_add,
    TT.pair_principal g.hp z ht.neg (hA z), zero_add, TT.pair_mixed g.hp z ht g.spin hL]
  split
  · have a : (g.p.A z.t : KC) ≠0 := by simpa using (g.hp.A_pos z.t).ne'
    rw [KC.ofK_inv, KC.ofK_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ a, mul_one, resonant,
      div_eq_inv_mul]
  · simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
