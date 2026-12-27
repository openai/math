module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Wiring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Gradient

/-!
# Signal on a fixed lattice

After taking gradients and the signed average, we
get an explicit scalar coefficient, the signal above a given base
point. The first part evaluates its mean (the desired Eisenstein
value, up to normalization) using Fourier, then uses Liouville
to show that any holomorphic extension has to be constant and equal
to that value up to normalization.

We also give the differential calculation, and check the coordinate
change on a test basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open MeasureTheory Complex Polar Filter
open scoped Real Topology

variable {t D : ℕ} [NeZero D]

namespace Token

variable (a : Token D t)
variable {M : Label D} {W : ℂ → Tor → ℂ} {z : ℂ} (G : Gradient a.h M W z)

/-- The log derivative coefficients on the plane, for edges after g. -/
def dial (g : Swirl D t) (x : Fin t → Tor) :=
  g.register (fun j => G.H (a.cord M g x j)) (fun j => G.V (a.cord M g x j))

/-- The volume form coefficient. -/
def signal (x : Fin t → Tor) :=
  avg fun g : Swirl D t =>
    ((Swirl.sign g : ℤ) : ℂ) * ((2*π*I)⁻¹ ^ (t+1) * (a.dial G g x).det)

/-- The integrand given by Fourier. -/
def hum (y : Fin t → Tor) :=
  G.H (-spot M a.R - ∑ i, y i) * ∏ i, G.V (y i)

/-- Pull the integrand along the edge coordinates, omitting one edge. -/
def wave (g : Swirl D t) (j : Fin (t+1)) (x : Fin t → Tor) :=
  a.hum G (fun i => a.cord M g x (j.succAbove i))

lemma wave_eq (g j x) :
    a.wave G g j x =
      G.H (a.cord M g x j) * ∏ i, G.V (a.cord M g x (j.succAbove i)) := by
  unfold wave hum
  rw [← a.sum_cord M g x, Fin.sum_univ_succAbove _ j, add_sub_cancel_right]

lemma dial_det (g x) :
    ((Swirl.sign g : ℤ) : ℂ) * (a.dial G g x).det = ∑ j, a.wave G g j x := by
  rw [dial, Swirl.det_register, ←mul_assoc, ←Int.cast_mul, Int.units_coe_mul_self,
    Int.cast_one, one_mul]
  simp only [wave_eq]

lemma signal_eq (x) :
    a.signal G x = (2*π*I)⁻¹ ^ (t+1) * avg (fun g => ∑ j, a.wave G g j x) := by
  rw [←smul_eq_mul, ←avg_smul]
  exact avg_congr fun g => by rw [smul_eq_mul, ←dial_det, mul_left_comm]

lemma integrable_hum : Integrable (a.hum G) := (G.conv t a.R a.off).1

lemma integrable_wave (g j) : Integrable (a.wave G g j) :=
  ((a.cord_measure M g j).integrable_comp
    (a.integrable_hum G).aestronglyMeasurable).mpr (a.integrable_hum G)

lemma integral_wave (g j) :
    ∫ x, a.wave G g j x = ∫ y, a.hum G y := by
  unfold wave
  have h := a.cord_measure M g j
  rw [←integral_map h.measurable.aemeasurable, h.map_eq]
  rw [h.map_eq]; exact (a.integrable_hum G).aestronglyMeasurable

lemma integral_signal :
    ∫ x, a.signal G x = (2*π*I)⁻¹ ^ (t+1) * (((t:ℂ)+1) * ∫ y, a.hum G y) := by
  have h (g : Swirl D t) :
      ∫ x, (∑ j, a.wave G g j x) = ((t:ℂ)+1) * ∫ y, a.hum G y := by
    rw [integral_finsetSum _ fun j _ => a.integrable_wave G g j]
    simp [integral_wave]
  simp_rw [signal_eq, avg]
  rw [integral_const_mul, integral_smul, integral_finsetSum]
  · congr 1
    simp_rw [h]
    exact avg_const _
  · exact fun g _ => integrable_finsetSum _ fun j _ => a.integrable_wave G g j

/-- After scaling by -1/s, signal has the desired Fourier average. -/
theorem crystal_signal :
    ∃ c, HasFlurry (crystal t a.h a.R M z) c ∧
      (-((t:ℂ)+1)⁻¹) * ∫ x, a.signal G x = c / (2*π*I) ^ (t+2) := by
  refine ⟨-(2*π*I) * ∫ y, a.hum G y, (G.conv t a.R a.off).2, ?_⟩
  have hp : (2*π*I) ≠ 0 := by simp [Real.pi_ne_zero]
  have ht : ((t:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  rw [a.integral_signal, pow_succ (2*π*I) (t+1), inv_pow]
  field_simp

/-- If signal extends holomorphically in the fibers, then it is constant
there and equals its torus average. -/
theorem liouville (hz : 0 < z.im) (c : (Fin t → ℂ) → ℂ) (hc : Differentiable ℂ c)
    (h : ∀ u : Fiber t, Bright M (positions u) →
      c (toHol (z,u)).2 = a.signal G (positions u)) (v : Fin t → ℂ) :
    c v = ∫ x, a.signal G x := by
  let f : C(Fiber t, ℂ) :=
    ⟨fun u => c (toHol (z,u)).2,
      hc.continuous.comp (toHol_smooth.continuous.snd.comp (continuous_const.prodMk continuous_id))⟩
  let q : C(Fiber t, Fin t → Tor) := ⟨positions, continuous_positions⟩
  have hq : Topology.IsQuotientMap q :=
    isOpenMap_positions.isQuotientMap continuous_positions positions_surjective
  have hf : Function.FactorsThrough f q := by
    intro x y e
    change positions x = positions y at e
    have hp : ∀ w, f w = f (w + (y - x)) := by
      intro w
      refine closure_minimal ?_
        (isClosed_eq f.continuous (f.continuous.comp (continuous_id.add continuous_const)))
        (dense_bright M w)
      intro u hu
      have e' : positions (u + (y-x)) = positions u := by simp [e]
      exact (h u hu).trans (by rw [← e']; exact (h _ (e'.symm ▸ hu)).symm)
    simpa using hp x
  let b := hq.lift f hf
  have bd : Bornology.IsBounded (Set.range c) := by
    refine (isCompact_range b.continuous).isBounded.subset ?_
    rintro _ ⟨w,rfl⟩
    let u := (ofHol (z,w)).2
    refine ⟨q u, ?_⟩
    change b.comp q u = _
    rw [show b.comp q = f from hq.lift_comp f hf]
    change c (toHol (ofHol (z,w))).2 = _
    rw [toHol_ofHol hz]
  calc
    c v = ∫ _ : Fin t → Tor, c v := by simp
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_bright M] with x hx
      obtain ⟨u,rfl⟩ := positions_surjective x
      exact (hc.apply_eq_apply_of_bounded bd v _).trans (h u hx)

end Token

/-! ### Derivative of the units -/

/-- Tuple of coordinate one-forms evaluated at a tangent vector. -/
def pulse (z : ℂ) (d : Plane t) : Fin (t+1) → ℂ :=
  Fin.cases d.1 (fun i => coord z (row d.2 i))

@[simp] theorem pulse_zero (z) (d : Plane t) : pulse z d 0 = d.1 := rfl
@[simp] theorem pulse_succ (z) (d : Plane t) (i) :
    pulse z d i.succ = coord z (row d.2 i) := by simp [pulse]

@[simp] theorem pulse_add (z) (d e : Plane t) :
    pulse z (d+e) = pulse z d + pulse z e := by
  ext i
  induction i using Fin.cases <;> simp

@[simp] theorem pulse_smul (z) (c : ℝ) (d : Plane t) :
    pulse z (c • d) = c • pulse z d := by
  ext i
  induction i using Fin.cases <;> simp

/-- Coordinate differential in flat coordinates. -/
def chirp (z : ℂ) (j : Fin (t+1)) : Plane t →ₗ[ℝ] ℂ where
  toFun d := pulse z d j
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem chirp_apply (z j) (d : Plane t) : chirp z j d = pulse z d j := rfl

/-- Vertical flat differential along an integer linear combination of vertices. -/
def join (v : Fin t → ℤ) : Plane t →L[ℝ] Row ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun d := ∑ i, v i • row d.2 i
    map_add' _ _ := by simp [Finset.sum_add_distrib]
    map_smul' _ _ := by simp [Finset.smul_sum, smul_comm]
  }

theorem join_apply (v : Fin t → ℤ) (d) : join v d = ∑ i, v i • row d.2 i := rfl

theorem proj_join (v : Fin t → ℤ) (d) :
    proj (join v d) = ∑ i, v i • positions d.2 i := by
  simp only [join_apply, positions_apply, map_sum, map_zsmul]

theorem tracePt_add (v : Fin t → ℤ) (P : Tile D) (M : Label D) (x d : Plane t) :
    tracePt v P M (x+d) = tracePt v P M x + proj (join v d) := by
  simp [tracePt, proj_join, Finset.sum_add_distrib, add_right_comm]

theorem coord_join (v : Fin t → ℤ) (z : ℂ) (d) :
    coord z (join v d) = ∑ i, v i * pulse z d i.succ := by
  rw [join_apply, map_sum]; simp_rw [map_zsmul, zsmul_eq_mul, pulse_succ]

namespace Token

variable (a : Token D t)

/-- Complex-valued expression of an edge unit, pulled to a chart
after a symmetry. -/
def pitch (M : Label D) (W : ℂ → Tor → ℂ) (g : Swirl D t) (j : Fin (t+1))
    (x : Plane t) :=
  let u := a.cord M g (positions x.2) j
  W x.1 (u - spot M a.h) / W x.1 u

private def tone (g : Swirl D t) (j : Fin (t+1)) :
    Plane t →L[ℝ] ℂ × Row ℝ :=
  (ContinuousLinearMap.fst ..).prod (join (g.incidence j))

variable {M : Label D} {W : ℂ → Tor → ℂ} (g : Swirl D t) (j : Fin (t+1))

theorem fderiv_pitch (x : Plane t) (G : Gradient a.h M W x.1)
    (hx : Bright M (positions x.2)) (d : Plane t) :
    fderiv ℝ (a.pitch M W g j) x d =
      a.pitch M W g j x *
        ∑ k, a.dial G g (positions x.2) j k * pulse x.1 d k := by
  obtain ⟨p,hp⟩ := proj_surjective (a.cord M g 0 j)
  let K (y : Plane t) := tone g j y + (0, p)
  have k1 y : (K y).1 = y.1 := add_zero _
  have k2 y : proj (K y).2 = a.cord M g (positions y.2) j := by
    change proj (join _ _ + _) = _
    rw [map_add, proj_join, a.cord_zero M g (positions _), hp]
    rfl
  have he : a.pitch M W g j = ratio W (spot M a.h) ∘ K := by
    funext y
    simp [pitch, ratio, k1, k2]
  have hK : HasFDerivAt K (tone g j) x := (tone g j).hasFDerivAt.add_const _
  have hu := hx.apply g
  have hd := G.diff (K x).2 (by rw [k2]; exact a.wire_ord hu j)
    (by rw [k2]; exact a.wire_ord' hu j)
  rw [show (x.1,(K x).2) = K x from Prod.ext (k1 x).symm rfl, k2] at hd
  rw [he, (hd.1.hasFDerivAt.comp x hK).fderiv, ContinuousLinearMap.comp_apply, hd.2]
  rw [Fin.sum_univ_succ, dial]
  simp [tone, coord_join, Swirl.register_zero, Swirl.register_succ,
    add_comm, Finset.mul_sum, mul_assoc]

end Token

/-! ### Holomorphic coordinates -/

/-- Complex coordinate tangent basis. -/
def keys : Fin (t+1) → HolPlane t :=
  Fin.cases (1,0) (fun i => (0, Pi.single i 1))

@[simp] lemma keys_zero : keys (t := t) 0 = (1,0) := rfl
@[simp] lemma keys_succ (i : Fin t) : keys i.succ = (0, Pi.single i 1) := by simp [keys]

lemma toHol_fst_deriv (x d : Plane t) :
    (fderiv ℝ toHol x d).1 = d.1 := by
  have h := ((toHol_smooth.differentiable (by simp)) x).hasFDerivAt.fst
  have h' := h.unique hasFDerivAt_fst
  exact DFunLike.congr_fun h' d

lemma toHol_snd_deriv (x d : Plane t) (i) :
    (fderiv ℝ toHol x d).2 i = x.2.1 i * d.1 + pulse x.1 d i.succ := by
  have h := ((toHol_smooth.differentiable (by simp)) x).hasFDerivAt.snd
  have h' := (hasFDerivAt_apply i _).comp x h
  have ha := ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_apply i _).comp x hasFDerivAt_snd.fst)
  have hb := ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_apply i _).comp x hasFDerivAt_snd.snd)
  have he := h'.unique ((ha.fun_mul hasFDerivAt_fst).add hb)
  have hd := DFunLike.congr_fun he d
  simpa [coord_apply, add_assoc, mul_comm] using hd

/-- Lifts of the keys to flat coordinates. -/
def stops (x : Plane t) : Fin (t+1) → Plane t :=
  Fin.cases (1,0,-x.2.1) (fun i => (0,0,Pi.single i 1))

@[simp] lemma stops_zero (x : Plane t) : stops x 0 = (1,0,-x.2.1) := rfl
@[simp] lemma stops_succ (x : Plane t) (i) : stops x i.succ = (0,0,Pi.single i 1) := by simp [stops]

lemma stops_image (x : Plane t) (j) : fderiv ℝ toHol x (stops x j) = keys j := by
  induction j using Fin.cases <;> refine Prod.ext (by simp [toHol_fst_deriv]) (funext fun i => ?_)
  · simp [toHol_snd_deriv, coord_apply]
  · simp [toHol_snd_deriv, coord_apply, Pi.single_apply, apply_ite ofReal]

/-- Matrix of the coframe on a tuple. -/
def track (z : ℂ) (v : Fin (t+1) → Plane t) : Matrix (Fin (t+1)) (Fin (t+1)) ℂ :=
  Matrix.of fun j k => chirp z j (v k)

lemma stops_det (x : Plane t) : (track x.1 (stops x)).det = 1 := by
  rw [_root_.Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro j _
    induction j using Fin.cases <;> simp [track, chirp_apply, coord_apply]
  · intro j k hjk
    change j < k at hjk
    induction k using Fin.cases with
    | zero => simp at hjk
    | succ k =>
      induction j using Fin.cases with
      | zero => simp [track, chirp_apply]
      | succ j =>
        have : j ≠ k := (Fin.succ_lt_succ_iff.mp hjk).ne
        simp [track, chirp_apply, coord_apply, this]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
