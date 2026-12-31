module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.One.Leaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity

/-!
# Symbol estimates and identities

Building blocks for estimating monomial coefficients.

* Consequences of symbol hypotheses for varying frequencies:
  in particular, a compact symbol can be varied at the expected
  Lipschitz cost. We use this for comparisons at opposition and
  at roots. We **don't** need smoothness in frequency of the tie
  response here: that symbol will be used at an exact exchange.
* Bounds and structure of the leaf states and currents.
* Properties of the cubic's leg test, including boundedness and a
  gain from collinearity.
* Consequences of root and reversal identities.
* Estimates around an exchange. These are key for both the
  trilinear cancellation and the quartic estimate; see `row_err`,
  `corr_err`, `corr_current`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.One

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction Ultra.Grow Ultra.VPrice

open Action Micro Ultra RM
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open scoped Topology ContDiff

/-! ## Compact symbol estimates -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma near_point [ProperSpace E] {x : Hy E} (h : ‖x‖ ≲ 1) :
    ∃ a, Ultra.Near (𝓝 a) x := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (hC.mono fun hx => le_trans (le_abs_self _) hx)

lemma near_bound {x : Hy E} {a} (h : Ultra.Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, _, hC⟩ := h.bounded
  ugrow [hC]

lemma near_diff [NormedSpace ℝ E] [NormedSpace ℝ F]
    {x y : Hy E} {a b} (hx : Ultra.Near (𝓝 a) x) (hy : Ultra.Near (𝓝 b) y)
    {f : E → F} (ha : ContDiffAt ℝ ∞ f a) (hb : ContDiffAt ℝ ∞ f b) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  by_cases h : a = b
  · subst b
    obtain ⟨K, t, ht, hK⟩ := (ha.of_le (by simp)).exists_lipschitzOnWith
    have e : Ev (‖f x - f y‖ ≤ K * ‖x - y‖) :=
      ((hx.mem ht).and (hy.mem ht)).mono fun h => by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact hK.dist_le_mul _ h.1 _ h.2
    ugrow [e]
  · have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have e := (hx.sub hy).norm.ev (lt_mem_nhds (half_lt_self hd))
    have hx' := near_bound (hx.map_nhds ha.continuousAt)
    have hy' := near_bound (hy.map_nhds hb.continuousAt)
    vgrow [hd, e, hx', hy']

end

lemma Scale.near {ξ : Hy (V 4)} {p : Hy ℝ} (h : Scale p ξ) :
    ∃ z, Ultra.Near (𝓝 z) (p⁻¹ • ξ) ∧ z ≠ 0 := by
  have hn : ‖p⁻¹ • ξ‖ ≐ 1 := by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [h.size, h.pos]
  obtain ⟨z, hz⟩ := near_point hn.1
  obtain ⟨C, -, hC⟩ := hn.2
  simp only [abs_one, abs_norm] at hC
  have hle := (Near.const 1).le ((Near.const C).mul hz.norm) hC
  refine ⟨z, hz, fun he => ?_⟩
  norm_num [he] at hle

section
variable {I J : Type} [Fintype I] [Fintype J] {f : ASym I J} {w : ℝ}

/-- Uniform size and Lipschitz estimates on annuli. -/
lemma compact (h : CompactSym w f) {H : Hy Head} (hh : Round H)
    {ξ ζ : Hy (V 4)} {p : Hy ℝ} (hx : Scale p ξ) (hy : Scale p ζ) :
    ‖f H.q H.e ξ‖ ≲ p ^ w ∧
    ‖f H.q H.e ξ - f H.q H.e ζ‖ ≲ p ^ w * (‖ξ - ζ‖ / p) := by
  let g (t : V 4 × Mat 4 4 × V 4) := f (sph.toSph t.1) t.2.1 t.2.2
  let v : Hy (V 4 → V 4 × Mat 4 4 × V 4) := fun z => (sph.incl H.q, H.e, p⁻¹ • z)
  have e {u : Hy (V 4)} (hu : Scale p u) : Ev (f H.q H.e u = p ^ w • g (v u)) := by
    filter_upwards [hu.ne, hu.pos, hh.near.ev h] with i hn hp hhom
    have hn' := smul_ne_zero (inv_ne_zero hp.ne') hn
    dsimp only [g, v]
    rw [sph.toSph_incl, ← (hhom H.q _ hn').2 p hp, smul_inv_smul₀ hp.ne']
  obtain ⟨q, hq⟩ := exists_near_of_compactSpace H.q
  have vh {u : Hy (V 4)} (hu : Scale p u) :
      ∃ t, Ultra.Near (𝓝 t) (v u) ∧ ContDiffAt ℝ ∞ g t := by
    obtain ⟨z, hz, hn⟩ := hu.near
    exact ⟨(sph.incl q, 1, z),
      (hq.map_nhds sph.isometry_incl.continuous.continuousAt).prodMk (hh.near.prodMk hz),
      (Filter.Eventually.self_of_nhds h q z hn).1⟩
  obtain ⟨x, nx, dx⟩ := vh hx
  obtain ⟨y, ny, dy⟩ := vh hy
  constructor
  · have b := near_bound (nx.map_nhds dx.continuousAt)
    vgrow [e hx, b]
  · have b := near_diff nx ny dx dy
    have ed : Ev (f H.q H.e ξ - f H.q H.e ζ = p ^ w • (g (v ξ) - g (v ζ))) :=
      ((e hx).and (e hy)).mono fun h => by rw [h.1, h.2, smul_sub]
    have en : Ev (‖v ξ - v ζ‖ = |p⁻¹| * ‖ξ - ζ‖) :=
      Ev.of_forall (by
        intro i
        simp [v, Prod.norm_def, ← smul_sub, norm_smul]
        positivity)
    vgrow [ed, b, en]

end

/-! ## Two-value estimates -/

/-- Both values bounded by a scale, discrepancy gaining an error factor. -/
structure Twin [Request] [Design] [Scene] {E : Type} [SeminormedAddCommGroup E]
    (δ s : Hy ℝ) (x y : Hy E) : Prop where
  left : ‖x‖ ≲[faint] s
  right : ‖y‖ ≲[faint] s
  diff : ‖x - y‖ ≲[faint] δ * s

section
variable [Request] [Design] [Scene] {δ r s : Hy ℝ}

namespace Twin

section
variable {E : Type} [SeminormedAddCommGroup E] {x y : Hy E}

lemma mono (h : Twin δ r x y) (hle : r ≲[faint] s) : Twin δ s x y where
  left := by ugrow [h.left, hle]
  right := by ugrow [h.right, hle]
  diff := by ugrow [h.diff, hle]

lemma same (h : ‖x‖ ≲[faint] r) : Twin δ r x x :=
  ⟨h, h, by simp only [sub_self, norm_zero]; ugrow []⟩

end

variable {I J : Type} [Fintype I] [Fintype J]

lemma act {M N : Hy (Matrix I J ℂ)} {x y : Hy (J → ℂ)}
    (h : Twin δ r M N) (k : Twin δ s x y) :
    Twin δ (r * s) (M *ᵥ x) (N *ᵥ y) where
  left := by mvgrow [h.left, k.left]
  right := by mvgrow [h.right, k.right]
  diff := by mvgrow! [h.left, k.right, h.diff, k.diff]

lemma dot {x y u v : Hy (I → ℂ)} (h : Twin δ r x y) (k : Twin δ s u v) :
    Twin δ (r * s) (x ⬝ᵥ u) (y ⬝ᵥ v) where
  left := by mvgrow [h.left, k.left]
  right := by mvgrow [h.right, k.right]
  diff := by mvgrow! [h.left, k.right, h.diff, k.diff]

lemma coord {x y : Hy (I → ℂ)} (h : Twin δ r x y) (i : I) :
    Twin δ r (x i) (y i) where
  left := by mvgrow [h.left]
  right := by mvgrow [h.right]
  diff := by mvgrow! [h.diff]

lemma mul {x y u v : Hy ℂ} (h : Twin δ r x y) (k : Twin δ s u v) :
    Twin δ (r * s) (x * u) (y * v) where
  left := by mvgrow [h.left, k.left]
  right := by mvgrow [h.right, k.right]
  diff := by mvgrow! [h.left, k.right, h.diff, k.diff]

lemma add {x y u v : Hy ℂ} (h : Twin δ r x y) (k : Twin δ r u v) :
    Twin δ r (x + u) (y + v) where
  left := by mvgrow [h.left, k.left]
  right := by mvgrow [h.right, k.right]
  diff := by mvgrow! [h.diff, k.diff]

lemma total {ι : Type} {x y : Hy (ι → ℂ)} (h : ∀ i, Twin δ r (x i) (y i)) (t : Finset ι) :
    Twin δ r (∑ i ∈ t, x i) (∑ i ∈ t, y i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact same (by simp only [norm_zero]; ugrow [])
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Twin

lemma Scale.twin {I J : Type} [Fintype I] [Fintype J] {f : ASym I J} {w : ℝ}
    {H : Hy Head} {ξ ζ : Hy (V 4)}
    (hx : Scale r ξ) (hy : Scale r ζ) (h : ‖ξ - ζ‖ ≲[faint] δ * r)
    (hh : Round H) (hf : CompactSym w f) :
    Twin δ (r ^ w) (f H.q H.e ξ) (f H.q H.e ζ) := by
  obtain ⟨hl, hd⟩ := compact hf hh hx hy
  exact
    { left := by ugrow [hl]
      right := by ugrow [(compact hf hh hy hy).1]
      diff := by ugrow [hd, h] }

end

/-! ## Leg test -/

section
variable [Pencil.API]

lemma legMatrix_symm [TensorAPI] (q : S3) (e : Mat 4 4) (a : Ix.a) :
    (legMatrix q e a)ᵀ = legMatrix q e a := by
  have hadj : (Pencil.main q)ᴴ = (Pencil.main q)ᵀ := by
    ext i j
    exact congrFun (congrFun (Pencil.API.main_real q) j) i
  have ht : (Matrix.of (triCell q e a))ᵀ = Matrix.of (triCell q e a) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, triCell, AtI.triCell]
    rw [← Action.triple, TensorAPI.triple_comm]
  rw [legMatrix, Pencil.API.dK_leg, hadj, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ht, Matrix.mul_assoc]

lemma legTest_symm [TensorAPI] (q e x u v) :
    legTest q e x u v = legTest q e x v u := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, legMatrix_symm]

lemma legMatrix_bound {H : Hy Head} (hh : Round H) (a : Ix.a) :
    ‖legMatrix H.q H.e a‖ ≲ 1 := by
  obtain ⟨q, hq⟩ := exists_near_of_compactSpace H.q
  have hI := hq.map_nhds (I₀_snd_cm (k := ∞) 0).continuous.continuousAt
  exact near_bound (((hI.prodMk (hh.near.prodMk (Near.const (legDir a)))).map_nhds
    Pencil.API.dK_smooth.continuous.continuousAt))

variable [Request] [Design] [Scene]
  {δ r s t : Hy ℝ} {H : Hy Head}

lemma Twin.test {x y : Hy (Ix.a → ℂ)} {u v w z : Hy Body}
    (hh : Round H) (h : Twin δ r x y) (k : Twin δ s u v) (l : Twin δ t w z) :
    Twin δ (r * (s * t)) (legTest H.q H.e x u w) (legTest H.q H.e y v z) := by
  apply Twin.total (ι := Ix.a)
  intro i
  apply (h.coord i).mul
  apply k.dot
  have hm : Twin δ 1 (legMatrix H.q H.e i) (legMatrix H.q H.e i) :=
    Twin.same (by ugrow [legMatrix_bound hh i])
  exact (hm.act l).mono (by ugrow [])

end

lemma Scale.conn [KitSym] [KitSymOK] {H : Hy Head} (hh : Round H)
    {p : Hy ℝ} {ξ : Hy (V 4)} (h : Scale p ξ) : ‖symConn H.q H.e ξ‖ ≲ p⁻¹ := by
  ugrow [h.pos, (compact KitSymOK.conn hh h h).1]

lemma Scale.k [KitSym] [KitSymOK] {H : Hy Head} (hh : Round H)
    {p : Hy ℝ} {ξ : Hy (V 4)} (h : Scale p ξ) : ‖symK H.q H.e ξ‖ ≲ 1 := by
  simpa only [Real.rpow_zero] using (compact KitSymOK.k hh h h).1

section
variable [Request] [Design] [Scene] [KitSym] [KitSymOK] [Pencil.API]
  {H : Hy Head} {ξ η : Hy (V 4)} {p r s t : Hy ℝ}
  {x y u v w z : Hy Body}

lemma Twin.leg_est {δ : Hy ℝ} (hh : Round H) (hξ : Scale p ξ) (hη : Scale p η)
    (he : ‖ξ - η‖ ≲[faint] δ * p)
    (h : Twin δ r x y) (k : Twin δ s u v) (l : Twin δ t w z) :
    Twin δ (p⁻¹ * r * (s * t)) (leg H ξ x u w) (leg H η y v z) :=
  have m := hξ.twin hη he hh KitSymOK.conn
  Twin.test hh ((m.mono (s := p⁻¹) (by ugrow [hξ.pos])).act h) k l

lemma leg_bound (hh : Round H) (hξ : Scale p ξ)
    (h : ‖x‖ ≲[faint] r) (k : ‖u‖ ≲[faint] s) (l : ‖w‖ ≲[faint] t) :
    ‖leg H ξ x u w‖ ≲[faint] p⁻¹ * r * (s * t) :=
  (Twin.leg_est (δ := 1) hh hξ hξ (by simp only [sub_self, norm_zero]; ugrow [])
    (.same h) (.same k) (.same l)).left

end

/-! ## The metric of a round head -/

lemma eta_sq : ESU.eta * ESU.eta = 1 := by
  rw [ESU.eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [vecT_succ]

lemma eta_vec (t : ℝ) (x : V 3) : ESU.eta *ᵥ vecT t x = vecT (-t) x := by
  funext i
  rw [ESU.eta, Matrix.mulVec_diagonal]
  cases i using Fin.cases <;> simp [vecT_succ]

def factor (H : Head) := -(solderMetric H.e) 0 0

lemma factor_eq {H : Head} (hh : H.Spherical) :
    solderMetric H.e = factor H • ESU.eta := by
  obtain ⟨c, (hc : solderMetric H.e = _)⟩ := hh.conformal
  simp [factor, hc, ESU.eta]

lemma metric_near {H : Hy Head} (hh : Round H) :
    Ultra.Near (𝓝 ESU.eta) (solderMetric H.e) := by
  have h : Continuous solderMetric := by
    unfold solderMetric
    fun_prop
  simpa only [solderMetric, Matrix.transpose_one, one_mul, mul_one] using
    hh.near.map_nhds h.continuousAt

lemma factor_close {H : Hy Head} (hh : Round H) :
    Ev (1 / 2 < factor H ∧ factor H < 2) := by
  have h : Continuous fun M : Mat 4 4 => -M 0 0 := by fun_prop
  apply ((metric_near hh).map_nhds h.continuousAt).ev (p := fun t => 1 / 2 < t ∧ t < 2)
  rw [show -ESU.eta 0 0 = 1 by simp [ESU.eta]]
  exact Ioo_mem_nhds (by norm_num) (by norm_num)

lemma metric_inv {H : Head} (hh : H.Spherical) (hp : factor H ≠ 0) :
    (solderMetric H.e)⁻¹ = (factor H)⁻¹ • ESU.eta :=
  Matrix.inv_eq_left_inv (by
    rw [factor_eq hh, Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hp, eta_sq])

lemma root_cov {H : Head} (hh : H.Spherical) (a : Leaf) :
    rootCov (solderMetric H.e) a.sign (a.sp H) = a.null H := by
  change rootCov H.metric _ _ = _
  rw [rootCov, hh.root]; rfl

lemma root_ray {H : Head} (hh : H.Spherical) (hp : factor H ≠ 0)
    (a : Leaf) (hne : a.sp H ≠ 0) :
    rootRay (solderMetric H.e) a.sign (a.sp H) = a.ray H := by
  have ht : a.length H ≠ 0 := by
    apply mul_ne_zero _ (rad_pos_iff.mpr hne).ne'
    exact fun h => by simpa [h] using Sense.abs_val a.sign
  have he : ESU.eta *ᵥ a.null H = a.length H • a.ray H := by
    rw [Leaf.null, eta_vec, neg_neg, Leaf.ray]
    have hsp := (Leaf.null_vec hne).sp
    rw [Leaf.null, space_vecT] at hsp
    funext i
    cases i using Fin.cases
    · simp
    · simp only [Pi.smul_apply, vecT_succ]
      exact congrFun hsp _
  unfold rootRay
  simp only [metric_inv hh hp, root_cov hh, Matrix.smul_mulVec, he, smul_smul]
  rw [Leaf.ray, Pi.smul_apply, vecT_zero, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero hp) ht), one_smul]

/-! ## Leaf polarizations -/

namespace Leaf

/-- Coefficient at the input of the injection symbol, for a wave leaf. -/
def polarization (a : Leaf) (H : Head) : WaveIx → ℂ :=
  a.x • bandFactor a.p (a.z H) • Pi.single a.index 1

def varied [KitSym] (a : Leaf) (H : Head) (ζ : V 4) : Body :=
  symU H.q H.e ζ *ᵥ a.polarization H

lemma varied_self [KitSym] (H : Head) {a : Leaf} (h : a.Wave) :
    a.varied H (a.z H) = a.u H := by
  rw [varied, polarization, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, u,
    show a.n.2 = .inl a.index from h]
  rfl

lemma polar_size [CutAPI] (a : Leaf) (H : Head) : ‖a.polarization H‖ ≤ ‖a.x‖ := by
  rw [polarization, norm_smul, norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    bandFactor, abs_of_nonneg (bumpBand_mem _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (bumpBand_mem _).2

end Leaf

section
variable [Request] [Design] [Scene] [KitSym]
variable {C : Hy Cell} {H : Hy Head} {a : Hy Leaf}

lemma Wave.rootCov (ha : Wave C H a) :
    Ev (rootCov (solderMetric H.e) a.sign (a.sp H) = a.null H) :=
  ha.head.spherical.mono fun h => root_cov h _

lemma Wave.rootRay (ha : Wave C H a) :
    Ev (rootRay (solderMetric H.e) a.sign (a.sp H) = a.ray H) := by
  filter_upwards [ha.head.spherical, factor_close ha.head, ha.spatial_ne] with i hh hf hs
  exact root_ray hh (by linarith [hf.1]) _ hs

lemma Wave.polar [CutAPI] (ha : Wave C H a) : ‖a.polarization H‖ ≲ a.amp / √a.p := by
  have h : Ev (‖a.polarization H‖ ≤ ‖a.x‖ ∧ a.amp = √a.p * ‖a.x‖) :=
    ha.wave.mono fun hw => ⟨Leaf.polar_size .., hw.amp_eq⟩
  ugrow [ha.pos, h]

/-- Replacement rule for a leaf state by the corresponding polarization
at a nearby frequency (such as the root). -/
lemma Wave.replace [KitSymOK] [CutAPI] (ha : Wave C H a)
    {δ : Hy ℝ} {ζ : Hy (V 4)} (hz : Scale a.p ζ)
    (he : ‖a.z H - ζ‖ ≲[faint] δ * a.p) :
    Twin δ a.amp (a.u H) (a.varied H ζ) := by
  have ht := ha.scale.twin hz he ha.head KitSymOK.u
  have hp : Twin δ (a.amp / √a.p) (a.polarization H) (a.polarization H) :=
    .same (by ugrow [ha.polar])
  have tv : Twin δ a.amp (a.varied H (a.z H)) (a.varied H ζ) :=
    (ht.act hp).mono (by aprice [ha.pos])
  have e : Ev (a.varied H (a.z H) = a.u H) := ha.wave.mono fun h => Leaf.varied_self _ h
  have e' : Ev (a.varied H (a.z H) - a.varied H ζ = a.u H - a.varied H ζ) :=
    e.mono fun h => by rw [h]
  exact ⟨by vgrow [tv.left, e], tv.right, by vgrow [tv.diff, e']⟩

lemma Live.state_bound [KitSymOK] [CutAPI] (ha : Live C H a) :
    ‖a.u H‖ ≲[faint] a.amp := by
  by_cases h : Ev a.Wave
  · exact (Wave.replace ⟨ha, h⟩ (δ := 1) ha.scale
      (by simp only [sub_self, norm_zero]; ugrow [])).left
  · have e : Ev (‖a.u H‖ ≤ a.amp) := by
      filter_upwards [ha.pos, ev_not.mpr h] with i hp hn
      obtain ⟨k, hk⟩ := Leaf.not_wave hn
      rw [Leaf.amp_eq hp hn, Leaf.u, norm_smul, norm_smul, Real.norm_eq_abs, bandFactor,
        abs_of_nonneg (bumpBand_mem _).1, hk]
      exact mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (bumpBand_mem _).2).trans (unit_le k))
    ugrow [e]
where
  unit_le (k : Ix.State) : ‖unit k‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    rw [unit]
    by_cases h : j = k <;> simp [h]

lemma Wave.seed_ne (ha : Wave C H a) :
    Ev (seed H (a.z H) (.inl a.index) ≠ 0) :=
  (ha.wave.and ha.live).mono fun h hn => h.2 (by
    have he := h.1
    unfold Leaf.Wave at he
    rw [Leaf.u, he, hn, smul_zero, smul_zero])

variable [KitSymOK]

lemma Wave.fast [CutAPI] (ha : Wave C H a) : Ev (a.fast H = 1) := by
  filter_upwards [ha.head.symbolic, ha.seed_ne, ha.ring, ha.scale.ne, ha.pos]
    with i hh hs hr hn hp
  rw [Leaf.fast, bumpLow_eq_zero, sub_zero]
  rw [abs_div, abs_of_pos hp, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
  rw [le_div_iff₀ hp]
  linarith [hr.1, (hh.seed_lower hn hs).1]

lemma Wave.cone (ha : Wave C H a) :
    Ev (|a.z H 0 + a.sign.val * rad (a.sp H)| ≤ 0.05 * rad (a.sp H)) := by
  filter_upwards [ha.head.symbolic, ha.seed_ne, ha.scale.ne] with i hh hs hn
  have h := hh.seed_cone hn hs
  dsimp only [Leaf.sp, Leaf.sign]
  cases he : a.index.1 <;>
    simp only [he, Sense.val] at * <;>
    rw [abs_lt] at h <;> rw [abs_le] <;> constructor <;> linarith

end

/-! ## Replacement by root symbols -/

-- Change spelling inside the norm (avoids expensive kernel defeq).

private lemma spell {x y : Hy ℂ} {m : Hy ℝ}
    (h : ‖x‖ ≲ m) (e : @y = @x) : ‖y‖ ≲ m := e.symm ▸ h

section
variable [Request] [Design] [Scene] [KitSym] [KitSymOK]
variable {C : Hy Cell} {H : Hy Head} {a : Hy Leaf}

lemma Wave.k_zero [DispersionAPI] (ha : Wave C H a) :
    Ev (symK H.q H.e (a.null H) *ᵥ a.varied H (a.null H) = 0) := by
  have hd := (metric_near ha.head).ev DispersionAPI.dispersion
  filter_upwards [ha.rootCov, ha.null_scale.ne, ha.head.symbolic, hd] with i he hn hh hd
  rw [Leaf.varied, Matrix.mulVec_mulVec, (hh.fiber hn).reduction, ← Matrix.mulVec_mulVec]
  suffices h : symPi H.q H.e (a.null H) *ᵥ a.polarization H = 0 from by rw [h, Matrix.mulVec_zero]
  have hz : dPi (solderMetric H.e) a.sign (a.null H) = 0 :=
    (hd.zero ..).mpr (by simpa only [Leaf.null, space_vecT] using he.symm)
  funext j
  rw [symPi, Matrix.mulVec_diagonal, Leaf.polarization]
  by_cases e : j = a.index
  · subst j
    change (dPi (solderMetric H.e) a.sign (a.null H) : ℂ) * _ = 0
    rw [hz, Complex.ofReal_zero, zero_mul]
  · simp [e]

variable [CutAPI]

lemma Wave.k_paid [DispersionAPI] (ha : Wave C H a) {δ : Hy ℝ}
    (hm : a.modn C ≲[faint] δ * a.p) :
    ‖symK H.q H.e (a.z H) *ᵥ a.u H‖ ≲[faint] δ * a.amp := by
  have he : ‖a.z H - a.null H‖ ≲[faint] δ * a.p := by ugrow [ha.err, hm]
  have hk := ha.scale.twin ha.null_scale he ha.head KitSymOK.k
  have h := (hk.act (ha.replace ha.null_scale he)).diff
  simp only [Real.rpow_zero, one_mul] at h
  have heq : Ev (symK H.q H.e (a.z H) *ᵥ a.u H =
      symK H.q H.e (a.z H) *ᵥ a.u H - symK H.q H.e (a.null H) *ᵥ a.varied H (a.null H)) :=
    ha.k_zero.mono fun hz => by rw [hz, sub_zero]
  vgrow [heq, h]

variable [TieSym] [TieSymOK] [Pencil.API]

/-- Gain from three co-linear waves. -/
lemma aligned {b c : Hy Leaf} (ha : Wave C H a) (hb : Wave C H b) (hc : Wave C H c)
    {δ : Hy ℝ}
    (ham : a.modn C ≲[faint] δ * a.p) (hbm : b.modn C ≲[faint] δ * b.p)
    (hcm : c.modn C ≲[faint] δ * c.p)
    (hab : ‖a.dir H - b.dir H‖ ^ 2 ≲[faint] δ)
    (hac : ‖a.dir H - c.dir H‖ ^ 2 ≲[faint] δ) :
    ‖leg H (a.z H) (a.u H) (b.u H) (c.u H)‖ ≲[faint]
      δ * (a.p⁻¹ * a.amp * (b.amp * c.amp)) := by
  let F : Hy (V 4 → V 4 → V 4 → ℂ) := fun x y z =>
    leg H x (a.varied H x) (b.varied H y) (c.varied H z)
  let r : Hy (Leaf → V 4) := fun d => rootCov (solderMetric H.e) d.sign (d.sp H)
  have col : ‖F (r a) (r b) (r c)‖ ≲
      (‖a.dir H - b.dir H‖ + ‖a.dir H - c.dir H‖) ^ 2 *
      √(rad (b.sp H) * rad (c.sp H) / rad (a.sp H)) *
      ‖a.polarization H‖ * ‖b.polarization H‖ * ‖c.polarization H‖ :=
    spell (TieSymOK.collinear H.q ha.head.small a.sign b.sign c.sign
      ha.spatial_ne hb.spatial_ne hc.spatial_ne
      (a.polarization H) (b.polarization H) (c.polarization H)) rfl
  have root : ‖F (r a) (r b) (r c)‖ ≲[faint] δ * (a.p⁻¹ * a.amp * (b.amp * c.amp)) := by
    ugrow [col, ha.spatial, hb.spatial, hc.spatial, ha.polar, hb.polar, hc.polar,
      ha.pos, hb.pos, hc.pos, hab, hac]
  have e : Ev (F (r a) (r b) (r c) = F (a.null H) (b.null H) (c.null H)) := by
    filter_upwards [ha.rootCov, hb.rootCov, hc.rootCov] with i wa wb wc
    dsimp only [r]
    rw [wa, wb, wc]
  have err {d : Hy Leaf} (h : Wave C H d) (hm : d.modn C ≲[faint] δ * d.p) :
      ‖d.z H - d.null H‖ ≲[faint] δ * d.p := by ugrow [h.err, hm]
  have tw := Twin.leg_est ha.head ha.scale ha.null_scale (err ha ham)
    (ha.replace ha.null_scale (err ha ham))
    (hb.replace hb.null_scale (err hb hbm))
    (hc.replace hc.null_scale (err hc hcm))
  have cost : ‖leg H (a.z H) (a.u H) (b.u H) (c.u H) -
      F (a.null H) (b.null H) (c.null H)‖ ≲[faint] δ * (a.p⁻¹ * a.amp * (b.amp * c.amp)) :=
    tw.diff
  vgrow! [cost, e, root]

end

/-! ## Current -/

def current [KitSym] [TieSym] (H : Head) (ξ : V 4) (v : V 3) : Body :=
  jHigh H.q H.e ξ (vecT 1 v)

abbrev UnitDir (v : Hy (V 3)) := Ev (rad v = 1)

section
variable [KitSym] [KitSymOK] {H : Hy Head} {ξ : Hy (V 4)}

lemma k_flip (hh : Round H) (hs : Ev (ξ ≠ 0)) :
    Ev (symK H.q H.e (-ξ) = (symK H.q H.e ξ)ᵀ) := by
  filter_upwards [hh.near.ev KitSymOK.k_equiv, hh.symbolic, hs] with i he hf hn
  rw [(he H.q ξ hn).1]
  ext j k
  exact congrFun (congrFun (hf.fiber hn).k_herm k) j

lemma conn_flip (hh : Round H) (hs : Ev (ξ ≠ 0)) :
    Ev ((symConn H.q H.e (-ξ))ᵀ = (symConn H.q H.e ξ)ᴴ) := by
  filter_upwards [hh.near.ev KitSymOK.phase_equiv, hs] with i he hn
  rw [symConn, (he H.q ξ hn).1]
  rfl

variable [TieSym]

lemma current_dot (hh : Round H) (hs : Ev (ξ ≠ 0)) :
    Ev (∀ v z, current H ξ v ⬝ᵥ z =
      (symConn H.q H.e (-ξ) *ᵥ z) ⬝ᵥ jLow H.e (vecT 1 v)) := by
  filter_upwards [conn_flip hh hs] with i hf
  intro v z
  rw [current, jHigh, ← hf, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

lemma current_flip [TieSymOK] (hh : Round H) (hs : Ev (ξ ≠ 0)) :
    Ev (∀ v, star (current H ξ v) = current H (-ξ) v) := by
  filter_upwards [conn_flip hh hs] with i hf
  intro v
  simp only [current, jHigh, ← hf, Matrix.mulVec_transpose, Matrix.star_vecMul,
    TieSymOK.jLow_real]

end

lemma unit_ray {v : Hy (V 3)} (hv : UnitDir v) : ‖vecT 1 v‖ ≲ 1 := by
  have h : Ev (rad (vecT 1 v) ^ 2 = 2) :=
    hv.mono fun h => by rw [rad_split, vecT_zero, space_vecT, h]; norm_num
  aprice [h]

section
variable [KitSym] [TieSym] [TieSymOK]
variable {v w : Hy (V 3)} {H : Hy Head}

lemma formula_low (hh : Round H) (hv : UnitDir v) :
    Ev (jLow H.e (vecT 1 v) = (factor H)⁻¹ • probe H.e (vecT 1 v) (vecT 1 v)) := by
  filter_upwards [hh.spherical, factor_close hh, hv] with i hs hf hr
  have hp : 0 < factor H := by linarith [hf.1]
  rw [TieSymOK.jLow_eq, factor_eq hs, Matrix.smul_mulVec, eta_vec, space_smul,
    space_vecT, rad_smul, hr, mul_one, abs_of_pos hp]

variable [Pencil.API]

lemma low_bound (hh : Round H) (hv : UnitDir v) : ‖jLow H.e (vecT 1 v)‖ ≲ 1 := by
  obtain ⟨a, ha⟩ := near_point (unit_ray hv)
  have h : ‖probe H.e (vecT 1 v) (vecT 1 v)‖ ≲ 1 :=
    near_bound ((hh.near.prodMk (ha.prodMk ha)).map_nhds
      Pencil.API.probe_smooth.continuous.continuousAt)
  avprice [factor_close hh, h, formula_low hh hv]

lemma low_diff (hh : Round H) (hv : UnitDir v) (hw : UnitDir w) :
    ‖jLow H.e (vecT 1 v) - jLow H.e (vecT 1 w)‖ ≲ ‖v - w‖ := by
  obtain ⟨a, ha⟩ := near_point (unit_ray hv)
  obtain ⟨b, hb⟩ := near_point (unit_ray hw)
  have h := near_diff (hh.near.prodMk (ha.prodMk ha)) (hh.near.prodMk (hb.prodMk hb))
    Pencil.API.probe_smooth.contDiffAt Pencil.API.probe_smooth.contDiffAt
  simp only [Prod.mk_sub_mk, Prod.norm_def, sub_self, norm_zero, max_self,
    max_eq_right (norm_nonneg _)] at h
  have e : Ev (jLow H.e (vecT 1 v) - jLow H.e (vecT 1 w) =
      (factor H)⁻¹ • (probe H.e (vecT 1 v) (vecT 1 v) - probe H.e (vecT 1 w) (vecT 1 w))) := by
    filter_upwards [formula_low hh hv, formula_low hh hw] with i h₁ h₂
    rw [h₁, h₂, smul_sub]
  have d : Ev (rad (vecT 1 v - vecT 1 w) = rad (v - w)) := .of_forall (rt_diff ..)
  avprice [factor_close hh, h, e, d]

variable [KitSymOK] {k : Hy ℝ} {ξ : Hy (V 4)}

lemma current_bound (hh : Round H) (hx : Scale k ξ) (hv : UnitDir v) :
    ‖current H ξ v‖ ≲ k⁻¹ := by
  unfold current jHigh
  mvgrow [hx.conn hh, low_bound hh hv]

lemma current_diff (hh : Round H) (hx : Scale k ξ) (hv : UnitDir v) (hw : UnitDir w) :
    ‖current H ξ v - current H ξ w‖ ≲ k⁻¹ * ‖v - w‖ := by
  simp only [current, jHigh, ← Matrix.mulVec_sub]
  mvgrow [hx.conn hh, low_diff hh hv hw]

end

/-!
## Estimates with an exchange frequency

Consider two high leaves and their sum (plus shift) `ξ` on scale `k`.
Recall:

* `row` tests the low state at −ξ against the cubic with the two highs.
* `corr` is the bare corrected state at ξ (before scalar factors such
  as `gate`).

We give first the raw bounds here, then improved estimates with a
gain `δ`. For the latter we use hypotheses including that the highs
are waves and have velocities close to an agreed direction v; we
extract a common leading term, using `current` for v, with the same
density `meanDensity`. The results for the cubic and for K applied
to the correction take opposite signs (`row_err`, `corr_err`).
We also get an improved estimate testing a current against the
correction (`corr_current`).
-/

abbrev Opening (α : Hy ℝ) := Ev (α ∈ Set.Ioc (0 : ℝ) 1)

def meanDensity [KitSym] [TieSym] (H : Head) (a b : Leaf) : ℂ :=
  (density H a b + density H b a) / 2

variable [Request] [Design] [Scene] [KitSym]
  {C : Hy Cell} {H : Hy Head} {k : Hy ℝ} {ξ : Hy (V 4)} {a b : Hy Leaf}
  {z : Hy Body} {r : Hy ℝ}

namespace Duet

section
variable [KitSymOK] [CutAPI] [Pencil.API]

lemma legs (D : Duet C H k ξ a b) (hz : ‖z‖ ≲[faint] r) :
    ‖leg H (-ξ) z (a.u H) (b.u H)‖ ≲[faint] k⁻¹ * r * (a.amp * b.amp) ∧
    ‖leg H (a.z H) (a.u H) (b.u H) z‖ ≲[faint] a.p⁻¹ * a.amp * (b.amp * r) ∧
    ‖leg H (b.z H) (b.u H) z (a.u H)‖ ≲[faint] b.p⁻¹ * b.amp * (r * a.amp) :=
  have l := D.fst.state_bound
  have m := D.snd.state_bound
  ⟨leg_bound D.fst.head D.scale.neg hz l m,
   leg_bound D.fst.head D.fst.scale l m hz,
   leg_bound D.fst.head D.snd.scale m hz l⟩

lemma row_bound (D : Duet C H k ξ a b) (hz : ‖z‖ ≲[faint] r) :
    ‖row H ξ a b z‖ ≲[faint] k⁻¹ * (a.amp * b.amp) * r := by
  obtain ⟨h, i, j⟩ := D.legs hz
  simp only [row, div_eq_mul_inv]
  vgrow [h, i, j, D.le_fst, D.le_snd, D.scale.pos]

end

section
variable [TieSym] [KitSymOK] [TieSymOK] [CutAPI]

lemma density_bound (D : Duet C H k ξ a b) :
    ‖density H a b‖ ≲[faint] a.amp * b.amp := by
  have s (c : Hy Leaf) : c.fast H ≲ 1 := by
    have h : Ev (0 ≤ c.fast H ∧ c.fast H ≤ 1) := by
      apply Ev.of_forall; intro i
      unfold Leaf.fast
      exact ⟨sub_nonneg.mpr (bumpLow_mem _).2, sub_le_self _ (bumpLow_mem _).1⟩
    ugrow [h]
  have h := (compact TieSymOK.gram D.fst.head D.fst.scale D.fst.scale).1
  simp only [Real.rpow_zero] at h
  unfold density
  mvgrow [h, D.fst.state_bound, D.snd.state_bound, s a, s b]

lemma mean_bound (D : Duet C H k ξ a b) :
    ‖meanDensity H a b‖ ≲[faint] a.amp * b.amp := by
  simp only [meanDensity, div_eq_mul_inv]
  vgrow [D.density_bound, D.swap.density_bound]

lemma corr_bound (D : Duet C H k ξ a b) {α : Hy ℝ} (hα : Opening α) :
    ‖corr H α ξ a b‖ ≲[faint] k⁻¹ * (a.amp * b.amp) := by
  have s {a b : Hy Leaf} (h : Duet C H k ξ a b) :
      ‖halfCorr H α ξ a b‖ ≲[faint] k⁻¹ * (a.amp * b.amp) := by
    have r := TieSymOK.size H.q h.fst.head.small hα h.scale.ne h.fst.scale.ne
    unfold halfCorr
    vgrow [r, h.density_bound, h.scale.radial]
  unfold corr
  vgrow [s D, s D.swap]

end
end Duet

/-- Conditions on either high for the opposition estimate. -/
structure InTune (C : Hy Cell) (H : Hy Head) (k δ : Hy ℝ) (v : Hy (V 3))
    (a : Hy Leaf) : Prop extends Wave C H a where
  sep : k ≲[faint] δ * a.p
  modn : a.modn C ≲[faint] δ * a.p
  unit : UnitDir v
  angle : ‖v - a.dir H‖ ≲[faint] δ

variable {δ : Hy ℝ} {v : Hy (V 3)}

namespace Duet
variable (D : Duet C H k ξ a b)
include D

/-! ### The cubic -/

lemma displacements (ha : InTune C H k δ v a) :
    ‖a.z H - a.null H‖ ≲[faint] δ * a.p ∧
    ‖b.z H - -a.null H‖ ≲[faint] δ * b.p := by
  have e : Ev (b.z H - -a.null H = (a.z H + b.z H) - (a.z H - a.null H)) :=
    Ev.of_forall (by intro i; abel)
  constructor
  · ugrow [ha.err, ha.modn]
  · vgrow [e, D.sum, ha.err, ha.modn, ha.sep, D.comparable]

variable [TieSym] [KitSymOK] [TieSymOK]

lemma opposition_exact (ha : Wave C H a) (z : Hy Body) :
    Ev (
      let x := a.varied H (a.null H)
      let y := b.varied H (-a.null H)
      leg H (-ξ) z y x =
        (current H ξ (a.dir H) ⬝ᵥ z) * (y ⬝ᵥ (rayGram H.q H.e (a.null H) *ᵥ x)) * 2) := by
  filter_upwards [ha.rootCov, ha.rootRay, ha.spatial_ne, TieSymOK.fiber ha.head.small,
    current_dot ha.head D.scale.ne] with i hc hr hn hf ht
  dsimp only
  rw [ht]
  have h := hf.opposition H.q a.sign hn (symConn H.q H.e (-ξ) *ᵥ z)
    (b.polarization H) (a.polarization H)
  dsimp only at h
  rw [hc, hr] at h
  exact h

variable [Pencil.API] [CutAPI]

lemma opposition (ha : InTune C H k δ v a) (hb : InTune C H k δ v b)
    (hz : ‖z‖ ≲[faint] r) :
    ‖leg H (-ξ) z (b.u H) (a.u H) - (current H ξ v ⬝ᵥ z) * density H a b * 2‖ ≲[faint]
      δ * k⁻¹ * (a.amp * b.amp) * r := by
  let x : Hy Body := a.varied H (a.null H)
  let y : Hy Body := b.varied H (-a.null H)
  let g : Hy ℂ := y ⬝ᵥ (rayGram H.q H.e (a.null H) *ᵥ x)
  let g₀ : Hy ℂ := b.u H ⬝ᵥ (rayGram H.q H.e (a.z H) *ᵥ a.u H)

  obtain ⟨dx, dy⟩ := D.displacements ha
  have sn : Scale b.p (-a.null H) :=
    ⟨hb.pos, by ugrow [ha.null_scale.neg.size, D.comparable]⟩
  have tx := ha.replace ha.null_scale dx
  have ty := hb.replace sn dy
  have tz : Twin δ r z z := .same hz

  have tl : Twin δ _ (leg H (-ξ) z (b.u H) (a.u H)) (leg H (-ξ) z y x) :=
    Twin.leg_est ha.head D.scale.neg D.scale.neg
      (by simp only [sub_self, norm_zero]; ugrow []) tz ty tx
  have tm := ha.scale.twin ha.null_scale dx ha.head TieSymOK.gram
  simp only [Real.rpow_zero] at tm
  have tg : Twin δ _ g₀ g := ty.dot (tm.act tx)

  have tj : Twin δ k⁻¹ (current H ξ v) (current H ξ (a.dir H)) := by
    constructor
    · ugrow [current_bound ha.head D.scale ha.unit]
    · ugrow [current_bound ha.head D.scale ha.dir_unit]
    · ugrow [current_diff ha.head D.scale ha.unit ha.dir_unit, ha.angle]
  have tr := (tj.dot tz).mul tg
  have e : Ev (leg H (-ξ) z (b.u H) (a.u H) - (current H ξ v ⬝ᵥ z) * density H a b * 2 =
      (leg H (-ξ) z (b.u H) (a.u H) - leg H (-ξ) z y x) -
      ((current H ξ v ⬝ᵥ z) * g₀ - (current H ξ (a.dir H) ⬝ᵥ z) * g) * 2) := by
    filter_upwards [D.opposition_exact ha.toWave z, ha.fast, hb.fast] with i h ha' hb'
    change leg H (-ξ) z y x = _ * g * 2 at h
    have eg : density H a b = g₀ := by rw [density, hb', ha', one_smul, one_smul]
    rw [h, eg]; ring
  vgrow [tl.diff, tr.diff, e]

lemma row_err [TensorAPI] (ha : InTune C H k δ v a) (hb : InTune C H k δ v b)
    (hz : ‖z‖ ≲[faint] r) :
    ‖row H ξ a b z - (current H ξ v ⬝ᵥ z) * meanDensity H a b‖ ≲[faint]
      δ * k⁻¹ * (a.amp * b.amp) * r := by
  have e : Ev (row H ξ a b z - (current H ξ v ⬝ᵥ z) * meanDensity H a b =
      ((leg H (-ξ) z (b.u H) (a.u H) - (current H ξ v ⬝ᵥ z) * density H a b * 2) +
        (leg H (-ξ) z (a.u H) (b.u H) - (current H ξ v ⬝ᵥ z) * density H b a * 2)) * 4⁻¹ +
      (leg H (a.z H) (a.u H) (b.u H) z + leg H (b.z H) (b.u H) z (a.u H)) * 2⁻¹) := by
    apply Ev.of_forall; intro i
    have h : leg H (-ξ) z (b.u H) (a.u H) = leg H (-ξ) z (a.u H) (b.u H) :=
      legTest_symm ..
    rw [h, row, meanDensity]
    ring
  obtain ⟨_, i, j⟩ := D.legs hz
  vgrow [D.opposition ha hb hz, D.swap.opposition hb ha hz, i, j, e, ha.sep, hb.sep, D.scale.pos]

end Duet

/-! ### The tie residual -/

/-- The additional costs for using the beat estimate are covered. -/
structure Clears (C : Hy Cell) (H : Hy Head) (k δ : Hy ℝ) (v : Hy (V 3))
    (ξ : Hy (V 4)) (α : Hy ℝ) (a : Hy Leaf) : Prop extends InTune C H k δ v a where
  beat : ξ ⬝ᵥ a.ray H ≲[faint] δ * k
  cap : Ev (axisGap ξ (a.z H) ≤ 2 * α * rad ξ) → α ^ 2 ≲[faint] δ

def resCosts [TieSym] (H : Head) (ξ : V 4) (t : Body) (n : V 4) :=
  rad ξ * ‖symK H.q H.e ξ *ᵥ t + jHigh H.q H.e ξ n‖ +
  rad ξ ^ 2 * ‖star (jHigh H.q H.e ξ n) ⬝ᵥ t‖

variable {α : Hy ℝ}

namespace Clears

lemma cap_err (ha : Clears C H k δ v ξ α a) :
    (if axisGap ξ (a.z H) ≤ 2 * α * rad ξ then α ^ 2 else 0) ≲[faint] δ := by
  by_cases h : Ev (axisGap ξ (a.z H) ≤ 2 * α * rad ξ)
  · have e := h.mono fun hn => @ite_eq_left _ (by infer_instance) hn ℝ (α ^ 2) 0
    ugrow [e, ha.cap h]
  · have e := (ev_not.mpr h).mono fun hn => @ite_eq_right _ (by infer_instance) hn ℝ (α ^ 2) 0
    ugrow [e]

variable [TieSym] [TieSymOK] [KitSymOK]
variable (ha : Clears C H k δ v ξ α a) (hξ : Scale k ξ) (hα : Opening α)
include ha hξ hα

lemma beat_here :
    resCosts H ξ (response H.q H.e α ξ (a.z H)) (a.ray H) ≲[faint] δ := by
  let t : Hy Body := response H.q H.e α ξ (a.z H)
  let n : Hy (V 4) := rootRay (solderMetric H.e) a.sign (a.sp H)
  have h : resCosts H ξ t n ≲
      |ξ ⬝ᵥ n| / rad ξ + |a.z H ⬝ᵥ n| / rad (a.z H) +
      (if axisGap ξ (a.z H) ≤ 2 * α * rad ξ then α ^ 2 else 0) :=
    TieSymOK.beat H.q ha.head.small hα hξ.ne ha.scale.ne a.sign ha.cone
  have hn : Ev (n = a.ray H) := ha.rootRay
  have e : Ev (resCosts H ξ t n = resCosts H ξ t (a.ray H) ∧
      ξ ⬝ᵥ n = ξ ⬝ᵥ a.ray H ∧ a.z H ⬝ᵥ n = a.z H ⬝ᵥ a.ray H) :=
    hn.mono fun h => by rw [h]; exact ⟨rfl, rfl, rfl⟩
  change resCosts H ξ t (a.ray H) ≲[faint] δ
  ugrow [h, e, ha.beat, ha.defect, ha.modn, ha.cap_err, hξ.radial, ha.scale.radial]

variable [Pencil.API]

omit hα in
lemma current_change :
    ‖current H ξ v - current H ξ (a.dir H)‖ ≲[faint] δ * k⁻¹ := by
  ugrow [current_diff ha.head hξ ha.unit ha.dir_unit, ha.angle]

lemma column :
    ‖symK H.q H.e ξ *ᵥ response H.q H.e α ξ (a.z H) + current H ξ v‖ ≲[faint]
      δ * k⁻¹ := by
  let t : Hy Body := response H.q H.e α ξ (a.z H)
  have c : ‖symK H.q H.e ξ *ᵥ t + current H ξ (a.dir H)‖ ≲[faint] δ * k⁻¹ := by
    have h : resCosts H ξ t (a.ray H) ≲[faint] δ := ha.beat_here hξ hα
    unfold resCosts at h
    unfold current
    ugrow [h, hξ.radial, hξ.pos, show Ev (0 ≤ rad ξ) from .of_forall (rad_nonneg _)]
  have e : Ev (symK H.q H.e ξ *ᵥ t + current H ξ v =
      symK H.q H.e ξ *ᵥ t + current H ξ (a.dir H) +
      (current H ξ v - current H ξ (a.dir H))) := Ev.of_forall (by intro i; abel)
  change ‖symK H.q H.e ξ *ᵥ t + current H ξ v‖ ≲[faint] δ * k⁻¹
  vgrow [e, c, ha.current_change hξ]

lemma scalar :
    ‖star (current H ξ v) ⬝ᵥ response H.q H.e α ξ (a.z H)‖ ≲[faint] δ * k⁻¹ ^ 2 := by
  let t : Hy Body := response H.q H.e α ξ (a.z H)
  have c : ‖star (current H ξ (a.dir H)) ⬝ᵥ t‖ ≲[faint] δ * k⁻¹ ^ 2 := by
    have h : resCosts H ξ t (a.ray H) ≲[faint] δ := ha.beat_here hξ hα
    unfold resCosts at h
    unfold current
    ugrow [h, hξ.radial, hξ.pos, show Ev (0 ≤ rad ξ) from .of_forall (rad_nonneg _)]
  have s : ‖t‖ ≲ (rad ξ)⁻¹ := TieSymOK.size H.q ha.head.small hα hξ.ne ha.scale.ne
  have e : Ev (star (current H ξ v) ⬝ᵥ t =
      star (current H ξ (a.dir H)) ⬝ᵥ t +
      star (current H ξ v - current H ξ (a.dir H)) ⬝ᵥ t) :=
    Ev.of_forall (by intro i; rw [star_sub, sub_dotProduct]; abel)
  change ‖star (current H ξ v) ⬝ᵥ t‖ ≲[faint] δ * k⁻¹ ^ 2
  mvgrow [e, s, c, ha.current_change hξ, hξ.radial]

end Clears

namespace Duet
variable [TieSym] [KitSymOK] [TieSymOK] [CutAPI] [Pencil.API]
variable (D : Duet C H k ξ a b) (hα : Opening α)
  (ha : Clears C H k δ v ξ α a) (hb : Clears C H k δ v ξ α b)
include D hα ha hb

lemma corr_column :
    ‖symK H.q H.e ξ *ᵥ corr H α ξ a b + meanDensity H a b • current H ξ v‖ ≲[faint]
      δ * k⁻¹ * (a.amp * b.amp) := by
  have e : Ev (symK H.q H.e ξ *ᵥ corr H α ξ a b + meanDensity H a b • current H ξ v =
      (2 : ℂ)⁻¹ •
      (density H a b • (symK H.q H.e ξ *ᵥ response H.q H.e α ξ (a.z H) + current H ξ v)
      + density H b a • (symK H.q H.e ξ *ᵥ response H.q H.e α ξ (b.z H) + current H ξ v))) := by
    apply Ev.of_forall; intro i
    rw [corr, Matrix.mulVec_smul, Matrix.mulVec_add, halfCorr, halfCorr, Matrix.mulVec_smul,
      Matrix.mulVec_smul, meanDensity, div_eq_inv_mul, mul_smul, ← smul_add, add_smul,
      smul_add (density H a b), smul_add (density H b a)]
    congr 1
    abel
  vgrow [e, D.density_bound, D.swap.density_bound, ha.column D.scale hα, hb.column D.scale hα]

lemma corr_err (hz : ‖z‖ ≲[faint] r) :
    ‖z ⬝ᵥ (symK H.q H.e ξ *ᵥ corr H α ξ a b) + (current H ξ v ⬝ᵥ z) * meanDensity H a b‖ ≲[faint]
      δ * k⁻¹ * (a.amp * b.amp) * r := by
  have e : Ev (z ⬝ᵥ (symK H.q H.e ξ *ᵥ corr H α ξ a b) + (current H ξ v ⬝ᵥ z) * meanDensity H a b =
      z ⬝ᵥ (symK H.q H.e ξ *ᵥ corr H α ξ a b + meanDensity H a b • current H ξ v)) :=
    Ev.of_forall (by
      intro i
      rw [dotProduct_add, dotProduct_smul, dotProduct_comm (current H ξ v), smul_eq_mul, mul_comm])
  mvgrow [e, hz, D.corr_column hα ha hb]

lemma corr_current :
    ‖current H (-ξ) v ⬝ᵥ corr H α ξ a b‖ ≲[faint] δ * k⁻¹ ^ 2 * (a.amp * b.amp) := by
  have e : Ev (current H (-ξ) v ⬝ᵥ corr H α ξ a b =
      2⁻¹ *
      (density H a b * (star (current H ξ v) ⬝ᵥ response H.q H.e α ξ (a.z H))
      + density H b a * (star (current H ξ v) ⬝ᵥ response H.q H.e α ξ (b.z H)))) :=
    (current_flip D.fst.head D.scale.ne).mono fun h => by
      simp only [h, corr, halfCorr, dotProduct_smul, dotProduct_add, smul_eq_mul]
  vgrow [e, D.density_bound, D.swap.density_bound, ha.scalar D.scale hα, hb.scalar D.scale hα]

end Duet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.One
