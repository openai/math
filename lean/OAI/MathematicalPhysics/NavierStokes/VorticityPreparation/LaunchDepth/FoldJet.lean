module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Loading
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Band
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Carrying data through the triangular fold

Basic geometric formulas; estimates for passage through the fold.

Jacobian, determinant and action on vectors and one-forms. The
axial offset column has cost `factor^2`. The derivative of this
column in turn costs `factor^4`, but its base only varies axially,
allowing us to recover the necessary cheaper estimates later on.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set Filter
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {p : Pass} {e : EvalParams} {x : AsymptoticVector3}

namespace Pass

lemma half_core : tube (1 / 2) ⊆ tube (3 / 5) := tube_mono (by norm_num)

lemma core_load : tube (3 / 5) ⊆ tube (17 / 20) := tube_mono (by norm_num)

lemma load_zero_core {Z : Type} [Zero Z] {f : AsymptoticVector3 → Z}
    (hf : InTube f (1 / 2)) (hx : x ∉ Fold.Sat p.E (tube (3 / 5))) :
    p.load f x = 0 :=
  Fold.load_zero_off (fun _ h => half_core (hf h.1)) hx

lemma OK.sat_E (h : p.OK e) (hx : x ∈ tube (17 / 20)) : p.E x ∈ tube (1 / 2) :=
  h.sat_tube ⟨_, hx, .refl _⟩

lemma OK.diff (h : p.OK e) : Differentiable 𝓡 p.E :=
  fun _ => (h.good.reg.regAt univ_mem).diff

/-! ## Bend and wrap -/

section

/-- Change of displacement under conjugation by E. -/
def bend (p : Pass) (f : AsymptoticVector3 → AsymptoticVector3)
    (q : AsymptoticVector3) : AsymptoticVector3 :=
  p.E (q + f q) - p.E q

/-- Change of one-form. -/
def wrap (p : Pass) (f : AsymptoticVector3 → AsymptoticVector3)
    (q : AsymptoticVector3) : AsymptoticVector3 :=
  p.cov q *ᵥ f q

variable {f : AsymptoticVector3 → AsymptoticVector3} {a : 𝓡}

lemma bend_supp (p : Pass) (hf : InTube f a) : InTube (p.bend f) a :=
  InTube.of_zero fun _ h => by rw [bend, hf.eq_zero h, add_zero, sub_self]

lemma wrap_supp (p : Pass) (hf : InTube f a) : InTube (p.wrap f) a :=
  InTube.of_zero fun _ h => by rw [wrap, hf.eq_zero h, Matrix.mulVec_zero]

lemma OK.bend_repeats (h : p.OK e) (hf : Repeats f) : Repeats (p.bend f) := by
  intro n hn q
  rw [bend, bend, hf _ hn, ← Fold.shift_add_vec, h.E_shift hn,
    h.E_shift hn, shift_asymptoticUnitVec, shift_asymptoticUnitVec,
    add_sub_add_right_eq_sub]

end

/-! ## Shear of the fold -/

/-- Transverse offset of the fold; only varies axially. -/
def shear (p : Pass) : AsymptoticVector3 → AsymptoticVector2 :=
  fun q => p.E.c (q 2)

def shear' (p : Pass) : AsymptoticVector3 → AsymptoticVector2 :=
  dirDerivWithin univ (asymptoticUnitVec 2) p.shear

lemma E_formula (p : Pass) (q : AsymptoticVector3) :
    p.E q = mk3 (p.h • hor q + p.shear q) (p.m * q 2) := rfl

lemma bend_formula (p : Pass) (f) (q) :
    p.bend f q =
      mk3 (p.h • hor (f q) + (p.shear (q + f q) - p.shear q)) (p.m * f q 2) := by
  rw [bend, E_formula, E_formula, ← mk3_sub, map_add, Pi.add_apply, smul_add,
    add_assoc, add_sub_add_left_eq_sub, add_sub_assoc, mul_add, add_sub_cancel_left]

variable {q r v : AsymptoticVector3}

/-! ## Linear action -/

namespace OK

variable (h : p.OK e)
include h

lemma shear'_eq (q) : p.shear' q = dirDerivWithin univ 1 p.E.c (q 2) := by
  let π : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2
  have hd : DifferentiableAt 𝓡 p.E.c (π q) := (h.good.regular_c.regAt univ_mem).diff
  rw [shear', show p.shear = p.E.c ∘ π from rfl, dirDerivWithin, dirDerivWithin, fderivWithin_univ,
    fderivWithin_univ, fderiv_comp q hd π.differentiableAt, π.fderiv]
  rfl

lemma shear'_congr (hz : q 2 = r 2) : p.shear' q = p.shear' r := by
  rw [h.shear'_eq, h.shear'_eq, hz]

lemma jac_mul (q v) :
    jacobianWithin univ p.E q *ᵥ v = mk3 (p.h • hor v + v 2 • p.shear' q) (p.m * v 2) := by
  have hx : dirDerivWithin univ (v 2) p.E.h (q 2) = 0 := dirDerivWithin_const p.h _
  have hc : dirDerivWithin univ (v 2) p.E.c (q 2) = v 2 • p.shear' q := by
    rw [h.shear'_eq, dirDerivWithin, dirDerivWithin, ← map_smul, smul_eq_mul, mul_one]
  rw [jacobianWithin_mulVec, h.good.dirDerivWithin_apply,
    hx, zero_smul, zero_add, hc, h_apply, g_apply]

lemma jac_transverse (q) (hz : v 2 = 0) :
    jacobianWithin univ p.E q *ᵥ v = p.h • v := by
  rw [jacobianWithin_mulVec]
  exact h.good.dirDerivWithin_horizontal q hz

lemma norm_det (q) : ‖(jacobianWithin univ p.E q).det‖ = 1 := by
  rw [h.good.det, norm_mul, norm_pow]
  exact h.good.match_norm _ (Fold.subset_box _ trivial)

lemma unit_det (q) : IsUnit (jacobianWithin univ p.E q).det :=
  isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp ((h.norm_det q).trans_ne one_ne_zero))

lemma inv_mul (q v) :
    (jacobianWithin univ p.E q)⁻¹ *ᵥ v =
      mk3 (p.h⁻¹ • (hor v - (p.m⁻¹ * v 2) • p.shear' q)) (p.m⁻¹ * v 2) := by
  refine Eq.trans ?_ (inv_mulVec _ (h.unit_det q) _)
  rw [h.jac_mul, hor_mk3, mk3_two, smul_inv_smul₀ h.h_pos.ne', sub_add_cancel,
    mul_inv_cancel_left₀ h.m_pos.ne']
  rw [show mk3 (hor v) (v 2) = v from ext_hor (hor_mk3 _ _) rfl]

lemma cov_congr (hz : q 2 = r 2) : p.cov q = p.cov r := by
  have k : jacobianWithin univ p.E q = jacobianWithin univ p.E r :=
    Matrix.ext_of_mulVec_single fun _ => by rw [h.jac_mul, h.jac_mul, h.shear'_congr hz]
  rw [cov, cov, k]

lemma cov_left (q) :
    (jacobianWithin univ p.E q)ᵀ * p.cov q = 1 := by
  rw [cov, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (h.unit_det q), Matrix.transpose_one]

lemma cov_right (q) :
    p.cov q * (jacobianWithin univ p.E q)ᵀ = 1 := by
  rw [cov, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (h.unit_det q), Matrix.transpose_one]

/-! ## Shear estimates -/

lemma width_pos : 0 < p.factor⁻¹ ^ 2 := pow_pos (inv_pos.mpr h.factor_pos) _

lemma R_width : e.R⁻¹ ≤ p.factor⁻¹ ^ 2 := by
  trop [h.le, h.ge, e.large]

lemma band_shear : Band (p.factor⁻¹ ^ 2) p.shear 1 where
  pos := h.width_pos
  periodic := by
    intro q
    exact h.c_periodic (one_mem _) (q 2)
  ni := h.good.regular_c.ni.comp (NearlyInternalOn.id.apply 2) (mapsTo_univ ..)
  line q v hv := by
    have box : q 2 ∈ Fold.box univ := Fold.subset_box _ trivial
    refine h.good.rig_c box (((Disc.const q).add (Disc.id.smul (Disc.const v))).apply 2)
      (fun t ht => ?_)
    rw [Metric.mem_ball, dist_eq_norm, Pi.add_apply, add_sub_cancel_left,
      p.g_apply, h.norm_m, ← inv_pow]
    exact (norm_le_pi_norm _ 2).trans_lt (Fold.disc_small h.width_pos hv ht)
  bound q := (h.good.c_jet (q 2) (Fold.subset_box _ trivial)).bound [] (by simp)

lemma band_shear' : Band (p.factor⁻¹ ^ 2) p.shear' (p.factor ^ 2) :=
  (h.band_shear.dirDerivWithin_asymptoticUnitVec 2).weaken (by rw [mul_one, inv_pow, inv_inv])

omit h in
private lemma Lips_axial {F : AsymptoticVector3 → AsymptoticVector2} {a b}
    (hf : Band a F b) (he : ∀ {x y : AsymptoticVector3}, x 2 = y 2 → F x = F y) :
    ‖F q - F r‖ ≤ ‖q 2 - r 2‖ / a * b := by
  have k := hf.norm_sub_le (mk3 0 (q 2)) (mk3 0 (r 2))
  rw [← mk3_sub, sub_zero, norm_mk3, norm_zero, max_eq_right (norm_nonneg _),
    he (y := q) (mk3_two _ _), he (y := r) (mk3_two _ _)] at k
  exact k

lemma shear_diff (q r) :
    ‖p.shear q - p.shear r‖ ≤ p.factor ^ 2 * ‖q 2 - r 2‖ :=
  (Lips_axial h.band_shear (fun e => congrArg p.E.c e)).trans (by trop [h.ge])

lemma shear'_diff (q r) :
    ‖p.shear' q - p.shear' r‖ ≤ p.factor ^ 4 * ‖q 2 - r 2‖ :=
  (Lips_axial h.band_shear' h.shear'_congr).trans (by trop [h.ge])

lemma jac_bound (q v) :
    ‖jacobianWithin univ p.E q *ᵥ v‖ ≤ max (p.factor⁻¹ * ‖v‖) (p.factor ^ 2 * ‖v 2‖) := by
  rw [h.jac_mul, norm_mk3, norm_mul, h.norm_m]
  exact max_le (by trop [h.ge, h.band_shear'.bound q, p.norm_h, norm_hor_le v])
    (le_max_right ..)

lemma bend_bound (f q) :
    ‖p.bend f q‖ ≤ max (p.factor⁻¹ * ‖f q‖) (p.factor ^ 2 * ‖f q 2‖) := by
  have k := h.shear_diff (q + f q) q
  rw [Pi.add_apply, add_sub_cancel_left] at k
  rw [bend_formula, norm_mk3, norm_mul, h.norm_m]
  exact max_le (by trop [h.ge, k, p.norm_h, norm_hor_le (f q)]) (le_max_right ..)

lemma bend_le (f q) : ‖p.bend f q‖ ≤ p.factor ^ 2 * ‖f q‖ :=
  (h.bend_bound f q).trans (by trop [h.ge, norm_le_pi_norm (f q) 2])

lemma jac_diff (q r v) :
    ‖(jacobianWithin univ p.E q - jacobianWithin univ p.E r) *ᵥ v‖ ≤
      p.factor ^ 4 * ‖q 2 - r 2‖ * ‖v 2‖ := by
  rw [Matrix.sub_mulVec, h.jac_mul, h.jac_mul, ← mk3_sub, add_sub_add_left_eq_sub,
    ← smul_sub, sub_self, norm_mk3, norm_zero, max_eq_left (norm_nonneg _)]
  trop [h.ge, h.shear'_diff q r]

/-!
## Columns of the inverse

Each column costs a factor in sup norm (better vertically, inverse
factor squared), so we can also control the transpose pairing
anisotropically on covectors.
-/

/-- The inverse columns are bandlimited too. -/
lemma inv_col (v) (hv : ‖v‖ ≤ 1) :
    Band (p.factor⁻¹ ^ 2) (fun q => (jacobianWithin univ p.E q)⁻¹ *ᵥ v) p.factor ∧
      ∀ q, ‖((jacobianWithin univ p.E q)⁻¹ *ᵥ v) 2‖ ≤ p.factor⁻¹ ^ 2 := by
  simp only [h.inv_mul, mk3_two]
  have v₂ : ‖p.m⁻¹ * v 2‖ ≤ p.factor⁻¹ ^ 2 := by
    rw [norm_mul, norm_inv, h.norm_m, ← inv_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((norm_le_pi_norm v 2).trans hv)
  refine ⟨?_, fun _ => v₂⟩
  have t := (Band.const h.width_pos ((norm_hor_le v).trans hv)).sub
    (((Band.const h.width_pos v₂).smul h.band_shear').weaken (by trop [h.ge]))
  have x := ((Band.const h.width_pos (x := p.h⁻¹) le_rfl).smul t).weaken
    (show ‖p.h⁻¹‖ * 1 ≤ p.factor by rw [mul_one, norm_inv, norm_h, inv_inv])
  have z := Band.const h.width_pos (v₂.trans (show _ ≤ p.factor by trop [h.ge]))
  exact (x.prodMk z).map pair3.toContinuousLinearMap fun q => by
    change ‖mk3 _ _‖ ≤ _
    rw [norm_mk3]
    exact max_le (x.bound q) (z.bound q)

lemma band_cov : Band (p.factor⁻¹ ^ 2) p.cov p.factor :=
  Band.of_entry fun i j => ((h.inv_col _ (norm_asymptoticUnitVec i).le).1.apply j).congr fun _ =>
    congrFun (Matrix.mulVec_single_one _ i) j

omit h in
private lemma cov_row (p : Pass) (q v) (i : Fin 3) :
    (p.cov q *ᵥ v) i = ((jacobianWithin univ p.E q)⁻¹ *ᵥ asymptoticUnitVec i) ⬝ᵥ v := by
  rw [asymptoticUnitVec, Matrix.mulVec_single_one]
  rfl

lemma cov_hor (q v : AsymptoticVector3) {i : Fin 3} (hi : i ≠ 2) :
    (p.cov q *ᵥ v) i = p.h⁻¹ * v i := by
  have e : jacobianWithin univ p.E q *ᵥ (p.h⁻¹ • asymptoticUnitVec i) = asymptoticUnitVec i := by
    rw [Matrix.mulVec_smul, h.jac_transverse
      (v := asymptoticUnitVec i) q (Pi.single_eq_of_ne hi.symm _),
      inv_smul_smul₀ h.h_pos.ne']
  rw [cov_row, ← e, inv_mulVec _ (h.unit_det q), smul_dotProduct,
    asymptoticUnitVec_dotProduct, smul_eq_mul]

lemma cov_bound (q v) :
    ‖p.cov q *ᵥ v‖ ≤ max (p.factor * ‖hor v‖) (p.factor⁻¹ ^ 2 * ‖v‖) := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by positivity))).mpr fun i => ?_
  obtain ⟨b, s⟩ := h.inv_col _ (norm_asymptoticUnitVec i).le
  rw [cov_row, dotProduct_hor]
  exact um_add ((norm_dotProduct_le ..).trans
    ((mul_le_mul_of_nonneg_right ((norm_hor_le _).trans (b.bound q))
      (norm_nonneg _)).trans (le_max_left ..)))
    ((norm_mul_le ..).trans ((mul_le_mul (s q) (norm_le_pi_norm v 2)
      (norm_nonneg _) (sq_nonneg _)).trans (le_max_right ..)))

/-! ## Disc and band transport (before loading) -/

omit h in
private lemma probe {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
    {f : AsymptoticVector3 → X} {a b} (hf : Band a f b)
    (q : AsymptoticVector3) {u : 𝓡 → AsymptoticVector3} (hu : Disc u)
    (hb : ∀ z, ‖z‖ < 1 → ‖u z - q‖ ≤ a) :
    Disc (fun z => f (u z)) := by
  simpa only [add_sub_cancel] using
    (hf.disc_eval q ((hu.sub (Disc.const q)).bdisc hb)).disc

lemma cov_disc (q : AsymptoticVector3) {u : 𝓡 → AsymptoticVector3} (hu : Disc u)
    (hb : ∀ z, ‖z‖ < 1 → ‖u z - q‖ ≤ p.factor⁻¹ ^ 2) :
    Disc (fun z => p.cov (u z)) :=
  probe h.band_cov q hu hb

lemma E_disc (q : AsymptoticVector3) {u : 𝓡 → AsymptoticVector3} (hu : Disc u)
    (hb : ∀ z, ‖z‖ < 1 → ‖u z - q‖ ≤ p.factor⁻¹ ^ 2) :
    Disc (fun z => p.E (u z)) :=
  ((((Disc.const p.h).smul (hu.map hor)).add (probe h.band_shear q hu hb)).prodMk
    ((Disc.const p.m).mul (hu.apply 2))).map pair3.toContinuousLinearMap

lemma bend_disc (q : AsymptoticVector3) {u v : 𝓡 → AsymptoticVector3} (hu : Disc u) (hv : Disc v)
    (hb : ∀ z, ‖z‖ < 1 → ‖u z - q‖ ≤ p.factor⁻¹ ^ 2)
    (hb' : ∀ z, ‖z‖ < 1 → ‖v z‖ ≤ p.factor⁻¹ ^ 2) :
    Disc (fun z => p.E (u z + v z) - p.E (u z)) :=
  (h.E_disc q (hu.add hv) fun z hz => by
    rw [add_sub_right_comm]
    exact um_add (hb z hz) (hb' z hz)).sub (h.E_disc q hu hb)

variable {A : ℝ} {f : AsymptoticVector3 → AsymptoticVector3}

lemma wrap_band (hf : Band e.R⁻¹ f A) :
    Band e.R⁻¹ (p.wrap f) (p.factor * A) :=
  (h.band_cov.shrink hf.pos h.R_width).mulVec hf

lemma bend_band (hf : Band e.R⁻¹ f A) (ha : A ≤ p.factor⁻¹ ^ 2) :
    Band e.R⁻¹ (p.bend f) (p.factor ^ 2 * A) where
  pos := hf.pos
  periodic := (h.bend_repeats hf.repeats).periodic_asymptoticUnitVec
  ni := (h.good.reg.ni.comp (NearlyInternalOn.id.add hf.ni) (mapsTo_univ ..)).sub h.good.reg.ni
  line q _ hv := h.bend_disc q ((Disc.const q).add (Disc.id.smul (Disc.const _)))
    (hf.line q hv)
    (fun t ht => by
      rw [add_sub_cancel_left]
      exact um_smul_left ht.le (hv.trans h.R_width))
    (fun _ _ => (hf.bound _).trans ha)
  bound q := (h.bend_le f q).trans
    (mul_le_mul_of_nonneg_left (hf.bound q) (sq_nonneg _))

end OK

end Pass

/-! ## Data formulas -/

namespace State

lemma carried_x (p : Pass) (w : State) (b) :
    (w.carried p).x b = p.load (p.bend (w.x b)) :=
  funext fun _ => (Fold.load_map Prod.fst rfl).symm

lemma carried_N (p : Pass) (w : State) (b) :
    (w.carried p).N b = p.load (p.wrap (w.N b)) :=
  funext fun _ => (Fold.load_map Prod.snd rfl).symm

variable {w : State}

lemma OK.carried_x_at (hw : w.OK e) (hp : p.OK e) (b) (hx : x ∈ tube (17 / 20)) :
    (w.carried p).x b (p.E x) = p.bend (w.x b) x := by
  rw [carried_x]
  exact hp.load_at (hp.bend_repeats (hw.bx b).repeats) hx

lemma OK.carried_N_at (hw : w.OK e) (hp : p.OK e) (b) (hx : x ∈ tube (17 / 20)) :
    (w.carried p).N b (p.E x) = p.cov x *ᵥ w.N b x := by
  rw [carried_N]
  exact hp.load_at (hp.wrap_band (hw.bN b)).repeats hx

lemma OK.carried_X_at (hw : w.OK e) (hp : p.OK e) (b) (hx : x ∈ tube (17 / 20)) :
    (w.carried p).X b (p.E x) = p.E (w.X b x) := by
  rw [X, hw.carried_x_at hp b hx, Pass.bend, add_sub_cancel]
  rfl

end State

/-- A spool and its exact carry certainly match. -/
lemma Spool.Fit.match_carried {δ : ℝ} {s : Spool} (hs : s.Fit e δ) (hp : p.OK e) :
    s.Match p (s.carried p) where
  carried_F := rfl
  N b _ hx := hs.state.carried_N_at hp b (Pass.core_load hx)
  N_off b {x} hx := by
    change (s.w.carried p).N b x = 0
    rw [State.carried_N]
    exact Pass.load_zero_core (p.wrap_supp (hs.supp_N b)) hx
  X b _ hx := hs.state.carried_X_at hp b (Pass.core_load hx)

namespace Force

lemma carried_a (p : Pass) (F : Force) (b) :
    (F.carried p).a b = p.h • p.load (F.a b) :=
  funext fun _ => Fold.load_map (p.h * ·) (mul_zero _)

lemma carried_W (p : Pass) (F : Force) (b) :
    (F.carried p).W b = p.load (F.W b) := rfl

lemma carried_d (p : Pass) (F : Force) (b) :
    (F.carried p).d b = p.load (F.d b - 1) + 1 := rfl

end Force

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
