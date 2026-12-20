module
import OAI.NumberTheory.BSD.C02.Compare.RowLaw
import OAI.NumberTheory.BSD.C02.Backup.Web
import OAI.NumberTheory.BSD.C02.Assign.Core
public import OAI.NumberTheory.BSD.C02.Extremal.API
import OAI.NumberTheory.HeckeWeil.AR.Displ
public import OAI.NumberTheory.BSD.C02.LA.Geometry
public import OAI.NumberTheory.BSD.C02.LA.Bisection
import OAI.NumberTheory.BSD.C02.LA.BellEnergy

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.LA

open MeasureTheory ProbabilityTheory HeckeWeil.AR
open scoped RankCircuits

variable {B : Bench} {R : Run B}

variable {A : Row ℕ+} {v : B.V} {l : Gear} {I : Type 1} {D : Catalog Arena2}
variable (T : Trial R v l I) (c : Coda T.cv D)
variable {z : ℝ}

section analytics

open Filter Topology

private def ExpBound (μ : Measure ℝ) (s : ℝ) :=
  ∀ J : ℝ, 0 < J →
    Integrable (fun x => Real.exp (x/J)) μ ∧
    (∫ x, Real.exp (x/J) ∂μ) ≤ Real.exp (s / (2*J) / J)

private lemma mgf_estimate (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ)
    (hp : ExpBound μ s) (hn : ExpBound (μ.map (fun x => -x)) s)
    (t : ℝ) :
    Integrable (fun x => Real.exp (t*x)) μ ∧
      mgf id μ t ≤ Real.exp (s * t^2 / 2) := by
  rcases lt_trichotomy 0 t with h | h | h
  · have H := hp _ (inv_pos.mpr h)
    rw [show s / (2*t⁻¹) / t⁻¹ = s * t^2 / 2 by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring] at H
    simpa only [div_eq_inv_mul, inv_inv, mgf, id_eq] using H
  · subst t
    simp [mgf]
  · have H := hn _ (inv_pos.mpr (neg_pos.mpr h))
    rw [show s / (2*(-t)⁻¹) / (-t)⁻¹ = s * t^2 / 2 by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring,
      integrable_map_measure (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)] at H
    simpa only [Function.comp_def, div_eq_inv_mul, inv_inv, mgf, id_eq, neg_mul_neg] using H

private lemma tendsto_jet (s : ℝ) :
    Tendsto (fun J : ℝ => J^2 * (Real.exp (s / (2*J) / J) - 1))
      atTop (𝓝 (s/2)) := by
  have f : HasDerivAt (fun t => Real.exp (s/2 * t)) (s/2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (s/2)).exp
  have g : Tendsto (fun J : ℝ => (J^2)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop (by decide)).inv_tendsto_atTop,
      (eventually_gt_atTop 0).mono fun _ h => show _ ≠ 0 by positivity⟩
  refine (f.tendsto_slope.comp g).congr' (.of_forall fun J => ?_)
  rw [Function.comp_apply, slope_def_field, mul_zero, Real.exp_zero, sub_zero,
      div_eq_inv_mul _ ((J^2)⁻¹), inv_inv,
      show s/2 * (J^2)⁻¹ = s / (2*J) / J by ring]

end analytics

section halves

attribute [local instance] displAPI

open RowWeb

private theorem displ_tensor [MomentAPI] {A A' : Row I} (x : c.W 1 A) (y : c.W 1 A') :
    displ (tensor c x y) 0 = displ x 0 ∗ displ y 0 := by
  let : c.W.toRowWeb.Orthogonal := ⟨(c.B.moment c.recov).sq⟩
  rw [tensor, ← c.W.toRowWeb_ltensor]
  change displ (c.W.toRowWeb.ltensor x y) 0 = _
  rw [← ltensor_zero, ltensor, ltensor, displ_move, displ_ten]

private theorem displ_perm {A A' : Row I} (e : Row.Iso A A') (x : c.W 1 A) :
    displ (c.W.perm e x) 0 = displ x 0 := by
  rw [← c.W.toRowWeb_reindex]
  change displ (c.W.toRowWeb.reindex e x) 0 = _
  rw [reindex, ← c.W.toRowWeb.move_zero (.refl _) e, displ_move]

variable (k : ℕ)

private lemma prob {A' : Row I} (x : c.W 1 A') : IsProbabilityMeasure (displ x 0) where
  measure_univ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (displ x 0) Set.univ)]
    change ENNReal.ofReal ((displ x 0).real Set.univ) = 1
    rw [displ_mass, WAlgebra.rate_one, ENNReal.ofReal_one]

private lemma displ_zero (A' : Row I) :
    displ (0 : c.W 1 A') 0 = Measure.dirac 0 := by
  rw [displ_self, WAlgebra.rate_one, ENNReal.ofReal_one, one_smul]

private lemma displ_square [PairAPI] [MomentAPI] (hr : R.Honest)
    {x : Note v.val.1 A} (hx : x.Funded B.size z) :
    let m := displ (point T c (k+1) x) 0
    displ (point T c k x) 0 = m ∗ m := by
  obtain ⟨e,h⟩ := point_bisect T c k hr hx
  have eq := congrArg (fun p => displ p 0) h
  rw [displ_perm T, displ_tensor T, displ_zero, Measure.conv_dirac_zero,
      displ_tensor T, displ_zero, Measure.dirac_zero_conv, displ_tensor T] at eq
  exact eq

end halves

section moments
attribute [local instance] displAPI
open Filter Topology

variable (k : ℕ) (hr : R.Honest)
variable {x y : Note v.val.1 A} {s t : ℝ}
include hr

private lemma Qr (hx : x.Fits) (hy : y.Fits)
    (h : Note.Energy B.size x y z) {J : ℝ} (hJ : 0 < J) :
    c.B.Qr J (left T c k hx) (right T c k hy) =
      Real.exp (((l:ℝ)^2*z / 2^k) / (2*J) / J) := by
  rw [Bilateral.Qr, Bilateral.Q, q_price T c k hr hx hy h hJ, ← EReal.coe_div,
    EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le]

variable [PairAPI]

private lemma val_right (hx : x.Funded B.size s) :
    c.B.v (right T c k hx.fits) = 0 := by
  have hv := len_point T c k hr hx
  rw [point_rep _ _ _ hx.fits, Coda.rep,
      c.recov.len_rep (aligned T c k hr hx).right] at hv
  exact hv

variable [MomentAPI]

theorem dist_sq (hx : x.Funded B.size s) (hy : y.Funded B.size t)
    (h : Note.Energy B.size x y z) :
    dist (point T c k x) (point T c k y) ^ 2 = (l:ℝ)^2 * z / 2^k := by
  have al := aligned T c k hr hx
  rw [point_rep _ _ _ hx.fits, point_rep _ _ _ hy.fits]
  refine (div_left_inj' (show (2:ℝ) ≠ 0 by norm_num)).mp ?_
  refine tendsto_nhds_unique ((c.B.moment c.recov).jet_lim al (aligned T c k hr hy)) ?_
  apply (tendsto_jet _).congr'
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [Bilateral.jet, (val_right T c k hr hy).trans (val_right T c k hr hx).symm,
      c.B.effects.aligned_v al, sub_zero,
      Bilateral.exposure, Qr T c k hr _ _ h hJ, ← mul_assoc J J, sq J]

private lemma exp_bound (hx : x.Funded B.size s) (hy : y.Funded B.size t)
    (h : Note.Energy B.size x y z) :
    ExpBound (displ (point T c k x) (point T c k y)) ((l:ℝ)^2 * z / 2^k) := by
  intro J hJ
  rw [point_rep _ _ _ hx.fits, point_rep _ _ _ hy.fits,
    ← Qr T c k hr hx.fits hy.fits h hJ]
  exact (c.B.moment c.recov).mgf (aligned T c k hr hx) (aligned T c k hr hy).right hJ

theorem gaussian (hx : x.Funded B.size z) :
    displ (point T c 0 x) 0 = gaussianReal 0 ((l:ℝ)^2 * z).toNNReal := by
  let μ (k : ℕ) := displ (point T c k x) 0
  have hprob (k) : IsProbabilityMeasure (μ k) := prob T c _
  have o := Note.funded_origin v.val.1 A B.size
  have hp (k) : ExpBound (μ k) ((l:ℝ)^2 * z / 2^k) := by
    simpa only [μ, point_origin] using exp_bound T c k hr hx o hx.left
  have hn (k) : ExpBound ((μ k).map (fun x => -x)) ((l:ℝ)^2 * z / 2^k) := by
    simpa only [μ, displ_rev, point_origin] using exp_bound T c k hr o hx hx.right
  have h (k) := mgf_estimate (μ k) _ (hp k) (hn k)
  refine bisection μ _ (fun _ => displ_sq _ _) ?_ (fun k t => (h k t).1)
    (fun k => displ_square T c k hr hx) (fun t => by simpa using (h 0 t).2)
  intro k
  unfold μ
  rw [displ_second (bt_tight _) (bt_tight _), ← point_origin]
  exact dist_sq T c k hr hx o hx.left
end moments

section rays
variable (x : ∀ v : B.V, Note v.val.1 A)
variable (hx : ∀ v, (x v).Ray B.size z)

theorem path_ofNotes {L : ℝ} (hL : 0 < L) :
    T.path c (Duo.ofNotes B x) L = point T c 0 ((x v).dilate (L/l)) := by
  rw [T.path_pos c _ hL, ofNotes_right]; rfl

include hx

private lemma z_nonneg : 0 ≤ z := by
  obtain ⟨v⟩ := (inferInstance : Nonempty B.V)
  simpa using ((hx v).funded 1 one_pos).left.nonneg

private lemma near_ofNotes {L : ℝ} (hL : 0 < L) :
    (T.left (Duo.ofNotes B x) L).Near T.uf := by
  rw [ofNotes_left]
  exact near T 0 ((hx v).funded _ (div_pos hL l.2)).fits

private lemma begin_left {L : ℝ} (hL : 0 < L) :
    (⟨_,near_ofNotes T x hx hL⟩ :
        Mist T.uf (B.K v) 1 (B.grid.reprint A ∘ T.time)) =
      reprise T 0 ((hx v).funded _ (div_pos hL l.2)).fits :=
  Mist.mk.injEq .. |>.mpr (ofNotes_left ..)

theorem len_path_ofNotes [PairAPI] (hr : R.Honest) (L : ℝ) :
    len (T.path c (Duo.ofNotes B x) L) = 0 := by
  rcases lt_or_ge 0 L with h|h
  · rw [path_ofNotes T c x h]
    exact len_point T c 0 hr ((hx v).funded _ (div_pos h l.2))
  · rw [T.path_nonpos c _ h, len_zero]

variable [PairAPI] [MomentAPI] (hr : R.Honest)
include hr

theorem radius_sq {L : ℝ} (hL : 0 ≤ L) :
    dist (T.path c (Duo.ofNotes B x) L) 0 ^ 2 = L^2 * z := by
  rcases hL.eq_or_lt with rfl|h
  · simp [T.path_zero]
  have f := (hx v).funded _ (div_pos h l.2)
  rw [path_ofNotes T c x h]
  change dist (point T c 0 ((x v).dilate (L/l))) 0 ^ 2 = _
  rw [← point_origin, dist_sq T c 0 hr f (Note.funded_origin ..) f.left]
  have : (0:ℝ) < l := l.2
  field_simp

private lemma ray_ofNotes : IsRay (T.path c (Duo.ofNotes B x)) := by
  intro L L' h h'
  rw [T.path_zero, dist_comm 0, ← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs,
      radius_sq T c x hx hr zero_le_one, one_pow, one_mul]
  rcases h.eq_or_lt with rfl|h
  · rw [T.path_zero, dist_comm, radius_sq T c x hx hr h', zero_sub, neg_sq]
  rcases h'.eq_or_lt with rfl|h'
  · rw [T.path_zero, radius_sq T c x hx hr h.le, sub_zero]
  have f := hx v
  have : (0:ℝ) < l := l.2
  rw [path_ofNotes T c x h, path_ofNotes T c x h']
  change dist (point T c 0 ((x v).dilate (L/l))) _ ^ 2 = _
  rw [dist_sq T c 0 hr (f.funded _ (by positivity)) (f.funded _ (by positivity))
        (f.cross _ _ (by positivity) (by positivity))]
  field_simp

theorem path_dist_sq {L L' : ℝ} (h : 0 ≤ L) (h' : 0 ≤ L') :
    dist (T.path c (Duo.ofNotes B x) L) (T.path c (Duo.ofNotes B x) L') ^ 2 =
      (L-L')^2 * z := by
  rw [ray_ofNotes T c x hx hr h h', T.path_zero, dist_comm 0, mul_pow, sq_abs,
      radius_sq T c x hx hr zero_le_one, one_pow, one_mul]

end rays

private lemma gaussian_exp (z J : ℝ) (hz : 0 ≤ z) :
    (∫ x, Real.exp (x / J) ∂(gaussianReal 0 z.toNNReal)) = Real.exp (z * J⁻¹ ^ 2 / 2) := by
  simp_rw [div_eq_inv_mul]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := z.toNNReal)) J⁻¹
  simp only [mgf, id_eq, zero_mul, zero_add, Real.coe_toNNReal _ hz, div_eq_inv_mul] at h
  exact h

theorem realized_ofNotes [PairAPI] (hr : R.Honest) [MomentAPI]
    (x : ∀ v : B.V, Note v.val.1 A)
    (hx : ∀ v, (x v).Ray B.size z) :
    (Duo.ofNotes B x).Realized R :=
  ⟨gaussianReal 0 z.toNNReal, {
    left T _ := near_ofNotes T x hx
    right T _ := near_ofNotes T x hx
    align {v l I} T {_} c {L} hL := by
      let m : Mist T.uf (B.K v) 1 (B.grid.reprint A ∘ T.time) :=
        ⟨_,near_ofNotes T x hx hL⟩
      change c.B.Aligned (c.kit.L.emit 1 m) (c.kit.R.emit 1 m)
      dsimp only [m]
      rw [begin_left T x hx hL]
      exact aligned T c 0 hr ((hx v).funded _ (div_pos hL l.2))
    ray T _ c := ray_ofNotes T c x hx hr
    one {v l I} T {_} c := by
      have : (0:ℝ) < l := l.2
      rw [path_ofNotes T c x one_pos]
      refine (gaussian T c hr ((hx v).funded _ (by positivity))).trans ?_
      rw [show (l:ℝ)^2 * ((1/(l:ℝ))^2 * z) = z by field_simp]
    q {v l I} T {_} c {L} hL {J} hJ := by
      rw [begin_left T x hx hL, voice, gaussian_exp z _ (z_nonneg x hx), Real.log_exp]
      have : (0:ℝ) < l := l.2
      refine (q_left T c 0 hr ((hx v).funded _ (div_pos hL l.2)) (mul_pos hJ hL)).trans ?_
      congr 1
      field_simp
    exp_pos _ _ _ _ _ := by rw [gaussian_exp z _ (z_nonneg x hx)]; exact Real.exp_pos _
  }⟩

end OAI.NumberTheory.BSD.C02.LA
