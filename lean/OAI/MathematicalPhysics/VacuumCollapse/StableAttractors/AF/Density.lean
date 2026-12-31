module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF.Asymptotic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
Density lemma for the AF constraint chart. `fullRange` shows that the derivative range has
trivial annihilator. Applies at any configuration with nonzero mass parameter.

Adjoint and Asymptotic have shown that an annihilator q (dual field representing the functional)
would limit at infinity to a constant spatial vector p, nonzero if nontrivial. To rule it out we
study the diagonal adjoint equation. At x = r z for r large, z unit, we find that

    r² ∂ᵢ qᵢ(x) ≈ m (p·z - 5 pᵢ zᵢ)   (no i-sum),

to o(1), where m is the mass parameter. On the line x = R (eⱼ + tan(t) eᵢ) (j ≠ i), with
r = R/cos(t), the LHS is the t-derivative of R qᵢ(x). Thus the RHS integrates to zero in the
limit R → ∞ (`space_zero` uses the mean value theorem); this gives m pⱼ = 0.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF

set_option autoImplicit false

open scoped Dominance
open Set Filter Gauge AFWeight MeasureTheory
open Global Global.HK Global.Elliptic
open AFData (g1 mass_profile_contDiff)
open scoped Accelerate FastAdditive FastFD Topology ContDiff

variable {s : State} {T : Rhs →ₗ[ℝ] ℝ} {q : X 3 → Cot}

section Encoder

public theorem det_id : 0 < Idm.det := by simp [Idm]

public theorem enc_id : encH Idm = Idm := by simp [encH, Idm]

public theorem dec_id : decH Idm = Idm := by simp [decH, Idm]

theorem enc_iso (t : ℝ) : encH (t • Idm) = t^2 • Idm := by
  by_cases hz : t = 0
  · simp [encH, hz]
  rw [encH, Mat.det_smul, Mat.inv_smul, smul_smul]
  unfold Idm
  rw [Mat.det_one, Mat.inv_one]
  congr 1
  field_simp

public theorem denc_id : fderiv ℝ encH Idm Idm = (2:ℝ) • Idm := by
  have h : HasDerivAt (fun t : ℝ => t • Idm) Idm 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const Idm
  have hd := ((smooth_encH (by simp : ((1:ℝ) • Idm).det ≠ 0)).diff
    le_top).hasFDerivAt.comp_hasDerivAt 1 h
  simp only [Function.comp_def, one_smul, enc_iso] at hd
  simpa using hd.unique (((hasDerivAt_id' (1:ℝ)).pow 2).smul_const Idm)

public theorem ddec_id : fderiv ℝ decH Idm Idm = (1/2:ℝ) • Idm := by
  have he : decH ∘ encH =ᶠ[𝓝 Idm] id := by
    filter_upwards [detPos_open.mem_nhds det_id] with _ hx
    exact decH_encH hx
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((smooth_decH (enc_id.symm ▸ det_id)).diff le_top)
    ((smooth_encH det_id.ne').diff le_top), fderiv_id, enc_id] at hd
  have hv : fderiv ℝ decH Idm (fderiv ℝ encH Idm Idm) = Idm :=
    congrArg (fun L : M →L[ℝ] M => L Idm) hd
  rw [denc_id, map_smul] at hv
  rw [one_div]
  exact (inv_smul_eq_iff₀ (by norm_num : (2:ℝ) ≠ 0)).mpr hv.symm |>.symm

end Encoder

section Dipole

section
variable {A U V : Type} [NormedAddCommGroup A]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

def polarize (b : U →L[ℝ] U →L[ℝ] V) (v u : U) := b v u + b u v

theorem quadratic_d [NormedSpace ℝ A] {f : A × U → V} {a u} (hf : DifferentiableAt ℝ f (a, u))
    (b : U →L[ℝ] U →L[ℝ] V) (he : ∀ x, f (a, x) = b x x) (v) :
    fderiv ℝ f (a, u) (0, v) = polarize b v u := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) u
  have hd := hf.hasFDerivAt.comp u ((hasFDerivAt_const a u).prodMk hi)
  simp only [Function.comp_def, he] at hd
  have hx := hd.unique (b.hasFDerivAt.clm_apply hi)
  rw [polarize, add_comm]
  exact DFunLike.congr_fun hx v

theorem polarize_cont {b : A → U →L[ℝ] U →L[ℝ] V} {a}
    (hc : ContinuousAt b a) (v u) :
    ContinuousAt (fun p => polarize (b p.1) v p.2) (a, u) :=
  (((hc.comp continuousAt_fst).clm_apply continuousAt_const).clm_apply continuousAt_snd).add
    (((hc.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_const)
end

def cross (H : M) := polarize (Q H)

theorem d_nonlin {H : M} (hh : H ∈ detPos) (v p) :
    fderiv ℝ nonlin (H, p) (0, v) = cross H v p := by
  exact quadratic_d (f := nonlin) ((smooth_nonlin (H, p) hh).diff le_top) (Q H)
    (by simp [nonlin, N]) v

theorem cross_smul (H v p) (c : ℝ) : cross H v (c • p) = c • cross H v p := by
  simp [cross, polarize, smul_add]

theorem Annihilator.coeffJ_eq (h : Annihilator s T) (v x) :
    coeffJ s x v = cross ((full s).1 x) v (jet (full s) x) := by
  change bracket x ^ (-2:ℝ) • fderiv ℝ nonlin (arg (full s) x) (0, v) = _
  have hp := Ev.const_iff.mp (Stays.mem h.ok.safe.det detPos_open)
  rw [arg, d_nonlin (hp x), cross_smul, smul_smul, ← Real.rpow_add (bracket_pos x)]
  norm_num

@[expose] public def dipole (u : X 3) : Polar := (fun i => (-4*u i) • Idm, 0)

theorem gamma_dipole (u : X 3) (a i j) :
    gamma Idm (dipole u).1 a i j =
      -(u i * Idm j a) - u j * Idm i a + u a * Idm i j := by
  simp only [gamma, dipole, map_smul, ddec_id, dec_id]
  rw [Finset.sum_eq_single a _ (by simp)]
  · have hi : Idm.inv a a = 1 := by simp [Idm, Mat.one_apply]
    rw [hi]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro j _ hj
    simp [Idm, Mat.one_apply, hj.symm]

theorem trace_gamma (u : X 3) (i) :
    ∑ j, gamma Idm (dipole u).1 j j i = -3 * u i := by
  have he (j) : gamma Idm (dipole u).1 j j i = -u i := by
    rw [gamma_dipole]
    simp [Idm, Mat.one_apply, eq_comm]
    ring
  simp [he]

theorem cross_dipole (u : X 3) (i) :
    (cross Idm (0, E i i) (dipole u)).2 = u - (5 * u i) • e i := by
  rw [cross, polarize, Q_apply det_id, Q_apply det_id]
  have hz : momQ Idm 0 (dipole u).2 = 0 := by
    funext j
    simp [momQ, dipole]
  simp only [Prod.snd_add, rawQ, hz, zero_add]
  funext k
  simp only [momQ, E, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero, e, Pi.sub_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [trace_gamma, gamma_dipole]
  by_cases h : k = i
  · subst k
    simp [Idm, Mat.one_apply]
    ring
  · simp [h, Ne.symm h, Idm, Mat.one_apply]

theorem jet_full_eq (hs : SDom 12 s 1) (x) :
    jet (full s) x = jet s.1 x +
      ((fun i => (4 * s.2 * pd i g1 x) • Idm), 0) := by
  rw [jet_full, incAt_apply]
  have hg : CAt ⊤ g1 x := mass_profile_contDiff.contDiffAt
  have hc : Reg ((4*s.2) • isotropic g1) :=
    Ev.const_iff.mp ((RDom.iso_mass (j := 12) (Dom.const _)).dataReg (by decide))
  have hw := Ev.const_iff.mp (hs.fst.dataReg (by decide))
  rw [jet_add ((hw x).1.lower (by decide)) ((hc x).1.lower (by decide)), jet_smul]
  congr 1
  apply Prod.ext
  · funext i
    have he : pd i (isotropic g1).1 x = pd i g1 x • Idm :=
      pd_clm i (ContinuousLinearMap.id ℝ ℝ |>.smulRight Idm) (hg.diff le_top)
    change (4*s.2) • pd i (isotropic g1).1 x = _
    rw [he, smul_smul]
  · exact smul_zero _

variable {R : ℋ ℝ} {z : ℋ (X 3)} {z₀ : X 3}

/-- The leading jet asymptotic in AF variables, also used to identify the ADM charges. -/
public theorem jet_dipole (hs : SDom 12 s 1)
    (hr : Large R) (hz : Cv z z₀) (hn : z₀ ≠ 0) (hu : Ev (len z = 1)) :
    Cv ((full s).1 (R • z), R^2 • jet (full s) (R • z))
      (Idm, s.2 • dipole z₀) := by
  have hl := like_scale hr.one hn hz
  apply Tendsto.prodMk_nhds
  · apply cv_of_diff
    simp only [full, fullAt, Prod.fst_add, Pi.add_apply]
    change Cv (Idm + (inc s).1 (R • z) - Idm) 0
    simp_rw [add_sub_cancel_left]
    exact (coeff_bound hs.sInc.fst (by decide) hl).cv_zero
      (by rw [cv_zero_iff]; dominance only [hr.one, hr.big])
  · have hd := coeff_bound (hs.fst.dataSup.dataJet (by decide)) (by decide) hl
    have hm := (Dom.refl (a := R^2) |>.smul hd).cv_zero
      (by rw [cv_zero_iff]; dominance only [hr.one, hr.big])
    have hc : Continuous (fun z => s.2 • dipole z) := by unfold dipole; fun_prop
    have hcv := hm.add (hz.post hc.continuousAt)
    rw [zero_add] at hcv
    apply Cv.congr_ev hcv
    have he : Ev (2 < R) := by
      by_contra hr'
      have hb : Ev (R ≤ 2) := by evt [Ev.not_iff.mpr hr']; exact le_of_not_gt (by assumption)
      exact hr.big (by dominance only [hb, hr.one])
    evt [he, hu] with hr hu
    have hp : 0 < R := by linarith only [hr]
    have hf : len (R • z) = R := by rw [len_smul, abs_of_pos hp, hu, mul_one]
    symm
    rw [jet_full_eq hs, smul_add]
    congr 1
    apply Prod.ext
    · funext i
      change R ^ 2 • (4 * s.2 * pd i g1 (R • z)) • Idm = s.2 • (-4*z i) • Idm
      rw [pd_g1_far (show 2 < len (R • z) by rw [hf]; exact hr), hf, Pi.smul_apply,
        smul_eq_mul, smul_smul, smul_smul]
      congr 1
      field_simp
    · simp [dipole]

theorem Annihilator.coeffJ_lim (h : Annihilator s T)
    (hr : Large R) (hz : Cv z z₀) (hn : z₀ ≠ 0) (hu : Ev (len z = 1)) (v) :
    Cv (R^2 • coeffJ s (R • z) v) (s.2 • cross Idm v (dipole z₀)) := by
  simp_rw [h.coeffJ_eq, ← cross_smul]
  apply (jet_dipole h.ok.dom hr hz hn hu).post (f := fun p => cross p.1 v p.2)
  exact polarize_cont (smooth_Q det_id).continuousAt ..

theorem cot_space (p : Cot) (hp : p time = 0) (y : Y) :
    p y = p (0, y.2) := by
  have he : y = y.1 • time + (0, y.2) := by simp [time]
  calc
    _ = p (y.1 • time + (0, y.2)) := congrArg p he
    _ = _ := by simp [hp]

end Dipole

/-- Pass equality of endpoint values to the limit using only uniform derivative convergence. -/
theorem endpoints {a b : ℝ} (hab : a < b) (f f' : ℋ (ℝ → ℝ)) (g g' : ℝ → ℝ)
    (hf : Ev (∀ x ∈ Ioo a b, HasDerivAt f (f' x) x))
    (he : Ev (∃ y, Tendsto f (𝓝[>] a) (𝓝 y) ∧ Tendsto f (𝓝[<] b) (𝓝 y)))
    (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    (hl : ∀ (x : ℋ ℝ) (x₀), Ev (x ∈ Ioo a b) → Cv x x₀ → Cv (f' x) (g' x₀)) :
    g a = g b := by
  have hx : Ev (∃ x ∈ Ioo a b, (b - a) * (f' x - g' x) = g a - g b) := by
    evt [hf, he]
    obtain ⟨y, ha, hb⟩ := he
    obtain ⟨x, hx, hv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope'
      (fun t => f t - g t) (fun t => f' t - g' t) hab id (fun _ => 1)
      (fun t ht => (hf t ht).sub (hg t)) (fun t _ => hasDerivAt_id _)
      (ha.sub (hg a).continuousAt.continuousWithinAt)
      continuousWithinAt_id
      (hb.sub (hg b).continuousAt.continuousWithinAt)
      continuousWithinAt_id
    exact ⟨x, hx, hv.trans (by ring)⟩
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp hx
  obtain ⟨hx, he⟩ := Ev.and_iff.mp hx
  have hk : Ev (x ∈ Icc a b) := by evt [hx]; exact Ioo_subset_Icc_self hx
  obtain ⟨_, _, hv⟩ := exists_cv_mem isCompact_Icc hk
  have hd := ((hl x _ hx hv).sub (hv.post hc.continuousAt)).const_mul (b-a)
  rw [sub_self, mul_zero] at hd
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (Cv.congr_ev hd he))

section Angle

open Real
variable {i j : Idx}

def dir (i j : Idx) (t : ℝ) := cos t • e j + sin t • e i
def line (i j : Idx) (R t : ℝ) := R • (e j + tan t • e i)

theorem dir_cont (i j) : Continuous (dir i j) := by unfold dir; fun_prop

theorem dir_len (hij : i ≠ j) (t) : len (dir i j t) = 1 := by
  apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
  rw [len_sq]
  have h (k) : dir i j t k ^ 2 =
      (if k = j then cos t ^ 2 else 0) + (if k = i then sin t ^ 2 else 0) := by
    by_cases hk : k = j
    · simp [dir, hk, e, hij.symm]
    · by_cases hi : k = i <;> simp [dir, e, hk, hi, hij]
  simp [h, Finset.sum_add_distrib]

theorem dir_ne (hij : i ≠ j) (t) : dir i j t ≠ 0 :=
  len_ne_zero.mp (by rw [dir_len hij]; exact one_ne_zero)

theorem polar (i j R) {t} (ht : 0 < cos t) :
    line i j R t = (R / cos t) • dir i j t := by
  rw [line, dir, tan_eq_sin_div_cos, smul_add, smul_smul, smul_add, smul_smul, smul_smul,
    div_mul_cancel₀ _ ht.ne', mul_div_left_comm, mul_comm (sin t)]

def potential (q : X 3 → Cot) (i j : Idx) (R t : ℝ) :=
  R * spaceComp q i (line i j R t)
def current (s : State) (q : X 3 → Cot) (i j : Idx) (R t : ℝ) :=
  q (line i j R t) ((R / cos t)^2 • coeffJ s (line i j R t) (0, E i i))

theorem Witness.deriv (h : Witness s T q) (i j R) {t} (ht : 0 < cos t) :
    HasDerivAt (potential q i j R) (current s q i j R t) t := by
  have hd : HasDerivAt (line i j R) ((R / cos t ^ 2) • axis (X 3) i) t := by
    rw [axis_pi, div_eq_mul_one_div, ← smul_smul]
    exact (((hasDerivAt_tan ht.ne').smul_const (e i)).const_add (e j)).const_smul R
  have he := (((h.comp (spaceAxis i) _).diff (by decide)).hasFDerivAt.comp_hasDerivAt t hd).const_mul R
  rw [map_smul, smul_eq_mul, ← mul_assoc, ← mul_div_assoc, ← pow_two, ← div_pow] at he
  rw [current, map_smul, smul_eq_mul]
  change HasDerivAt _ (_ * readJ s q (0, E i i) _) _
  rw [← h.diagonal]
  exact he

theorem scale_one {R t : ℋ ℝ} (hr : Ev (1 ≤ R)) (ht : Ev (0 < cos t)) :
    Ev (1 ≤ R / cos t) := by
  evt [hr, ht]
  exact (one_le_div ht).mpr ((cos_le_one t).trans hr)

variable {p : Cot}

theorem line_end (hij : i ≠ j) (hp : Limit q p)
    {R} (hr : 1 ≤ R) {l : Filter ℝ} [l.IsCountablyGenerated]
    {a} (ha : l ≤ 𝓝 a) (hc : cos a = 0) (hl : Ioo (-(π/2)) (π/2) ∈ l) :
    Tendsto (potential q i j R) l (𝓝 (R * p (spaceAxis i))) := by
  apply tendsto_of_follows
  intro t ht
  have hv : Cv t a := ht.mono_right ha
  have he : Ev (0 < cos t) := by evt [ht.ev hl] with ht; exact cos_pos_of_mem_Ioo ht
  have hz : Cv (cos t) 0 := hc ▸ hv.post continuous_cos.continuousAt
  have hr' : Large (R / cos t) :=
    ⟨scale_one (by evt []; exact hr) he, by dominance only [hr, he, cv_zero_iff.mp hz]⟩
  have hq := hp hr' (dir_ne hij _) (hv.post (dir_cont i j).continuousAt)
  have hq' : Cv (q (line i j R t)) p := hq.congr_ev (by evt [he]; rw [polar _ _ _ he])
  exact ((hq'.post (continuous_id.clm_apply continuous_const).continuousAt).const_mul R)

def model (m : ℝ) (p : Cot) (i j : Idx) (t : ℝ) :=
  m * (cos t * p (spaceAxis j) - 4 * sin t * p (spaceAxis i))

theorem model_eq (ht : p time = 0) (hij : i ≠ j) (m t) :
    model m p i j t = p (m • cross Idm (0, E i i) (dipole (dir i j t))) := by
  have he : dir i j t i = sin t := by simp [dir, e, hij]
  have hv : ((0, dir i j t - (5 * sin t) • e i) : Y) =
      cos t • spaceAxis j - (4 * sin t) • spaceAxis i := by
    apply Prod.ext
    · simp [spaceAxis]
    · change dir i j t - _ = cos t • e j - (4 * sin t) • e i
      unfold dir
      module
  rw [map_smul, cot_space p ht, cross_dipole, he, hv, map_sub, map_smul, map_smul]
  rfl

theorem Witness.current_lim (h : Witness s T q) (htime : p time = 0)
    (hij : i ≠ j) (hp : Limit q p) {R t : ℋ ℝ} (hr : Large R)
    (ht : Ev (0 < cos t)) {a} (hv : Cv t a) :
    Cv (current s q i j R t) (model s.2 p i j a) := by
  rw [model_eq htime hij]
  have hc : Continuous (fun b : Cot × Y => b.1 b.2) :=
    continuous_fst.clm_apply continuous_snd
  have hr' : Large (R / cos t) :=
    ⟨scale_one hr.one ht, by dominance only [hr.big, ht, (hv.post continuous_cos.continuousAt).dom]⟩
  have hn := dir_ne hij a
  have hz := hv.post (dir_cont i j).continuousAt
  have hq := hp hr' hn hz
  have hd := h.coeffJ_lim hr' hz hn (by evt []; exact dir_len hij _) (0, E i i)
  apply (Cv.post (hq.prodMk_nhds hd) hc.continuousAt).congr_ev
  evt [ht]
  rw [current, polar _ _ _ ht]

theorem Witness.space_zero (h : Witness s T q) (ht : p time = 0)
    (hij : i ≠ j) (hp : Limit q p) :
    p (spaceAxis j) = 0 := by
  obtain ⟨R, hr⟩ := exists_large
  have hab : -(π/2) < π/2 := by linarith only [pi_pos]
  let g (t : ℝ) := s.2 * (sin t * p (spaceAxis j) + 4 * cos t * p (spaceAxis i))
  have he : g (-(π/2)) = g (π/2) := by
    apply endpoints hab (potential q i j R) (current s q i j R) g (model s.2 p i j)
    · evt []
      exact fun _ hx => h.deriv _ _ _ (cos_pos_of_mem_Ioo hx)
    · evt [hr.one] with hr
      exact ⟨_, line_end hij hp hr nhdsWithin_le_nhds (by simp) (Ioo_mem_nhdsGT hab),
        line_end hij hp hr nhdsWithin_le_nhds (by simp) (Ioo_mem_nhdsLT hab)⟩
    · intro t
      unfold model
      rw [sub_eq_add_neg, ← neg_mul, ← mul_neg]
      exact (((hasDerivAt_sin t).mul_const _).add
        (((hasDerivAt_cos t).const_mul _).mul_const _)).const_mul _
    · unfold model; fun_prop
    · intro _ _ hx
      exact h.current_lim ht hij hp hr (by evt [hx]; exact cos_pos_of_mem_Ioo hx)
  simpa [g, neg_eq_self, h.mass] using he

end Angle

theorem Witness.eq_zero (h : Witness s T q) : q = 0 := by
  by_contra hnz
  obtain ⟨p, ht, hl, hp⟩ := h.limit hnz
  have hv (i) : p (axis Y i) = 0 := by
    cases i with
    | inl _ => exact ht
    | inr j =>
      obtain ⟨i, hij⟩ := exists_ne j
      rw [axis_inr, axis_pi]
      exact h.space_zero ht hij hl
  apply hp
  apply ContinuousLinearMap.ext
  intro y
  rw [← Axes.expansion y]
  simp only [zero_apply, map_sum, map_smul, hv, smul_zero,
    Finset.sum_const_zero]

/-- The annihilator of the derivative range (on admissible variations) vanishes. -/
public theorem fullRange (hs : OK 12 s) (hm : s.2 ≠ 0) :
    FullRange s := by
  intro T hb hk f hf
  obtain ⟨q, h⟩ := Annihilator.witness (s := s) (T := T) ⟨hs, hm, hb, hk⟩
  obtain ⟨a, hc, ha⟩ := exists_pos_cv_zero
  have he : Ev (∃ g, T g = 0 ∧ Y0.Bd a (g - f)) := by
    evt [ha]
    obtain ⟨g, hg, hgc, hd⟩ := approx le_rfl hf ha
    exact ⟨g, by simp [h.rep (smooth_has hgc hg) hgc, h.eq_zero], hd⟩
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp he
  have hl := (h.Tdom (RDom.of_bd (Ev.and_iff.mp hg).2)).cv_zero hc
  have hl' : Cv (-T f) 0 := hl.congr_ev (by
    evt [hg]
    rw [map_sub, hg.1, zero_sub])
  exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl')

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF
