module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof.GentleLabels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Vertical transversality

See [V] B3.4; we use Hamiltonian variations instead of screen Jacobi
fields. Also transfer of the cone tests.

* Rank punctured: the fast contact kernel is isotropic (pairing two
  fast variations recovers their initial pairing times a slower weight).
  Apply isolation of vertical events.
* Rank along past cones: verticality of a fast vector below the vertex
  contradicts plane no-return. The plane from the vertex has slow
  lower bound in position by the initial rank, so plane coordinates
  matching the fast variation would tend to zero.
* For transfer in weak comparisons we use finite-segment lens
  transfer from `LensAPI`.
* Rank on a whole sky gives a sphere diffeomorphism via covering:
  fiber uniqueness by lifting a contraction off one target point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Bichar _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open ContinuousLinearMap

/-! ## Rank in a labeling -/

section
variable [RayAPI] [WedgeAPI] [BasinAPI]
variable {h : Sheet} {g : Met} {P ξ s t : ℝ} {e : Phase}
    (L : h.Labeling g P ξ) (ha : h.Approaches g s e)
include L ha

/-- Decay threshold for the pairing. -/
def half (ξ t : ℝ) := Real.exp (0.55 * ξ * (-t))

lemma fast_half {v : Phase} (hv : fderiv ℝ (h.label g s) e v = 0) :
    Tendsto (fun t => half ξ t • phaseD (pRay g) s e t v) atBot (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (fast L ha hv)
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [norm_smul, half, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith only [L.gentle.pos]) (neg_nonneg.mpr ht)

lemma fast_iff (v : Phase) :
    fderiv ℝ (h.label g s) e v = 0 ↔
      Tendsto (fun t => half ξ t • footD g s e t v) atBot (𝓝 0) := by
  constructor
  · intro hv
    refine (fast_half L ha hv).fst_nhds.congr' ?_
    filter_upwards [eventually_le_atBot s] with t ht
    rw [Prod.smul_fst, footD_apply, (ha.lives _ ht).p_phaseD_fst]
  · intro hf
    by_contra hv
    have hb := (tendsto_zero_iff_norm_tendsto_zero.mp hf).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨t, ht, hlo, hhi⟩ := ((eventually_le_atBot 0).and
      (((slow L ha hv).eventually (eventually_ge_atTop 1)).and hb)).exists
    change ‖_‖ < 1 at hhi
    rw [norm_smul, footD_apply, half, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hhi
    refine hhi.not_ge (hlo.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith only [L.gentle.pos]) (neg_nonneg.mpr ht)

lemma fast_radial : fderiv ℝ (h.label g s) e (radial e) = 0 := by
  rw [fast_iff L ha]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot s] with u hu
  rw [(ha.lives _ hu).footD_radial, smul_zero]

lemma fast_back (ht : Lives g s e t) {v : Phase}
    (hv : fderiv ℝ (h.label g t) (ray g s e t) (phaseD (ray g) s e t v) = 0) :
    fderiv ℝ (h.label g s) e v = 0 := by
  rw [fast_iff L (raw_approaches ha ht)] at hv
  rw [fast_iff L ha]
  refine hv.congr' ?_
  filter_upwards [eventually_le_atBot s] with u hu
  rw [ht.footD_comp (ha.lives _ hu)]

lemma rank_of_scale {r : ℝ} (hr : 0 < r) (hf : h.SkyRank g s (rescale r e)) :
    h.SkyRank g s e := by
  intro v hp hv
  refine (smul_eq_zero.mp (hf (r • v) ?_ ?_)).resolve_left hr.ne'
  · simp only [rescale, smul_dotProduct, dotProduct_smul, hp, smul_zero]
  · rw [fast_iff L (approaches_scale ha hr)]
    rw [fast_iff L ha] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_le_atBot s] with u hu
    rw [show ((0,r • v) : Phase) = rescale r (0,v) from rfl, footD_apply, footD_apply,
      (ha.lives _ hu).phaseD_rescale hr]
    rfl

lemma rank_scale {r : ℝ} (hr : 0 < r) :
    h.SkyRank g s (rescale r e) ↔ h.SkyRank g s e := by
  refine ⟨rank_of_scale L ha hr, fun hf =>
    rank_of_scale L (approaches_scale ha hr) (inv_pos.mpr hr) ?_⟩
  simpa [rescale, smul_smul, hr.ne'] using hf

lemma rank_normed : h.SkyRank g s (normed e) ↔ h.SkyRank g s e := by
  obtain ⟨r,hr,he⟩ := exists_rescale e
  rw [he, rank_scale L ha hr]

/-- Failure along the ray produces a fast nonradial vector, vertical there. -/
lemma rank_test (ht : Lives g s e t)
    (hf : ∀ Y, fderiv ℝ (h.label g s) e Y = 0 → footD g s e t Y = 0 →
      ∃ c : ℝ, Y = c • radial e) :
    h.SkyRank g t (pRay g s e t) := by
  apply (rank_normed L (raw_approaches ha ht)).mpr
  intro v hp hv
  obtain ⟨Y,hY⟩ := ht.bijective_phaseD.surjective ((0,v) : Phase)
  rw [← hY] at hv
  obtain ⟨c,hc⟩ := hf Y (fast_back L ha ht hv) (by rw [footD_apply, hY])
  rw [hc, map_smul, ht.phaseD_radial] at hY
  exact congrArg Prod.snd (eq_zero_of_tangent_radial hp hY.symm)

lemma fast_pair {v w : Phase} (hv : fderiv ℝ (h.label g s) e v = 0) (cv : taut e v = 0)
    (hw : fderiv ℝ (h.label g s) e w = 0) (cw : taut e w = 0) :
    dtaut v w = 0 := by
  have hh := (dtautB.continuous₂.tendsto (0,0)).comp
    ((fast_half L ha hv).prodMk_nhds (fast_half L ha hw))
  have hd := (hh.const_mul (rad e.2)).div_atTop (freq L ha).2
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hd
  filter_upwards [eventually_le_atBot s] with t ht
  simp only [Function.comp_apply, Function.uncurry_apply_pair,
    map_smul, smul_apply, smul_eq_mul]
  have hd : half ξ t * half ξ t = Real.exp (1.1 * ξ * -t) := by
    rw [half, ← Real.exp_add]; congr 1; ring
  have hl := ha.lives _ ht
  rw [← dtaut_eq, hl.dtaut_pRay cv cw, ← mul_assoc (half ξ t), hd, mult]
  have hr := hl.rad_pos
  have he := rad_pos_iff.mpr hl.start.2
  field_simp

lemma rank_punctured : ∀ᶠ t in 𝓝[≠] s, h.SkyRank g t (pRay g s e t) := by
  let S := (fderiv ℝ (h.label g s) e).ker ⊓ (tautB e).ker ⊓
    ((dotProductB e.2).comp (snd ℝ _ _)).ker
  have hp : Pencil e S.subtypeL :=
    ⟨fun v w => fast_pair L ha v.2.1.1 v.2.1.2 w.2.1.1 w.2.1.2,
      fun v _ he => Subtype.ext (eq_zero_of_tangent_radial v.2.2 he)⟩
  filter_upwards [hp.isolated (ha.lives _ le_rfl)] with t ht
  refine rank_test L ha ht.lives fun Y hf hv => ?_
  obtain ⟨u,c,he⟩ := split_side ht.lives.start.2 Y.2
  have hd : footD g s e t (Y - c • radial e) = 0 := by
    rw [map_sub, map_smul, ht.lives.footD_radial, hv, smul_zero, sub_self]
  have hm : (Y - c • radial e) ∈ S := by
    refine ⟨⟨?_, ht.lives.vertical_contact hd⟩, ?_⟩
    · change fderiv ℝ (h.label g s) e (Y - c • radial e) = 0
      rw [map_sub, map_smul, fast_radial L ha, hf, smul_zero, sub_self]
    · change e.2 ⬝ᵥ (Y.2 - c • e.2) = 0
      rw [he, add_sub_cancel_right]
      exact u.property
  have hh : (⟨_,hm⟩ : S) = 0 := ht.inj (by rw [map_zero]; exact hd)
  exact ⟨c, sub_eq_zero.mp (congrArg Subtype.val hh)⟩

lemma rank_lower (hr : h.SkyRank g s e) :
    ∀ᶠ u in atBot, ∀ v : waveSide e.2,
      ‖v‖ ≤ ‖half ξ u • footJac g s e (verticalPlane e.2) u v‖ := by
  refine eventually_iff_near.mpr fun u hu => ev_forall.mpr fun v => ?_
  by_cases hp : Ev (0 < ‖v‖)
  · obtain ⟨v₀,hne,hv⟩ := extract_unit hp
    let X := verticalPlane e.2
    have hg : fderiv ℝ (h.label g s) e (X v₀) ≠ 0 :=
      fun h0 => hne (Subtype.ext (hr _ v₀.property h0))
    have hx := high_slow (high_self L) (here ha) (.const s) (.const e) hu
      (hv.map_nhds X.continuous.continuousAt) hg
    filter_upwards [hx.ev (eventually_ge_atTop 1), hu.ev (eventually_le_atBot 0), hp]
      with i hx hu hp
    change 1 ≤ _ * ‖footJac g s e X u (‖v‖⁻¹ • v)‖ at hx
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      mul_left_comm, le_inv_mul_iff₀ hp, mul_one] at hx
    rw [norm_smul, half, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine hx.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (by linarith only [L.gentle.pos]) (neg_nonneg.mpr hu)
  · exact (ev_not.mpr hp).mono fun h => (not_lt.mp h).trans (norm_nonneg _)

lemma rank_past (hr : h.SkyRank g s e) (hl : ∀ t < s, Lens g s e t) :
    ∀ t ≤ s, h.SkyRank g t (pRay g s e t) := by
  intro t ht
  rcases ht.eq_or_lt with rfl|ht
  · simpa using (rank_normed L ha).mpr hr
  let X := verticalPlane e.2
  have hp : Plane e X := plane_vertical (ha.lives _ le_rfl).start.2
  have hu : ∀ u ∈ Iio s, Unfocused g s e X u :=
    fun u hu => (ha.lives _ (le_of_lt hu)).lens_unfocused_iff.mp (hl u hu)
  refine rank_test L ha (ha.lives _ ht.le) fun Y hf hv => ?_
  have hd := (ha.lives _ ht.le).vertical_contact hv
  have hc : Tendsto (fun u => footCoord g s e X u Y) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp
      ((fast_iff L ha Y).mp hf))
    filter_upwards [eventually_lt_atBot s, rank_lower L ha hr] with u hi hlo
    rw [← hp.resolve (hu u hi) hd]
    exact hlo _
  by_contra! hn
  have hh : Tendsto (fun u => u) atBot (𝓝 t) :=
    hp.no_return (convex_Iio _) hu ht hv hn (eventually_lt_atBot s) hc
  obtain ⟨_,h1,h2⟩ := ((hh.eventually (eventually_gt_nhds (sub_one_lt t))).and
    (eventually_le_atBot (t-1))).exists
  exact h1.not_ge h2

end

/-! ## Vertex transfer -/

section

def Checks (h : Sheet) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  (Lens g s e t ∨ s = t) ∧ secVel g s e t ≠ 0 ∧
  (h.gap (tx t (ray g s e t).1) = 0 → h.SkyRank g t (pRay g s e t))

section
variable {h : Sheet} {g : Met} {R s t : ℝ} {e : Phase}

lemma sec_ne (hne : s ≠ t) :
    secVel g s e t ≠ 0 ↔ (ray g s e t).1 ≠ e.1 := by
  simp [secVel, hne, smul_eq_zero, sub_eq_zero, hne.symm]

lemma vertex_tests {x : V 3} :
    h.Vertex g R (tx s x) ↔ h.gap (tx s x) < 0 ∧
      (Cone.ofSlice (g (tx s x))).time (tx 1 0) ∧
      ∀ p, rad p = 1 → h.SkyRank g s (x,p) ∧
        ∀ t, Through g (shell 0 R) s (x,p) t → Checks h g s (x,p) t := by
  constructor
  · rintro ⟨hg,hv,hr,hl,hs,hc⟩
    rw [tx_zero, sp_tx] at hr hl hs hc
    refine ⟨hg, hv, fun p hp => ⟨hr p hp, fun t ht => ⟨?_, ?_, hc _ hp _ ht⟩⟩⟩
    · exact or_iff_not_imp_right.mpr fun hne => hl _ hp _ (Ne.symm hne) ht
    · by_cases he : s = t
      · rw [secVel, ite_eq_left he]
        intro he
        have hh := tang_null ht.lives.start.1.sliced ht.lives.start.2
        rw [tang, he] at hh
        exact hv.1.ne hh
      · exact (sec_ne he).mpr (hs _ hp _ (Ne.symm he) ht)
  · rintro ⟨hg,hv,hh⟩
    refine ⟨hg, hv, ?_, ?_, ?_, ?_⟩ <;> rw [tx_zero, sp_tx]
    · exact fun p hp => (hh p hp).1
    · exact fun p hp t hn ht => ((hh p hp).2 t ht).1.resolve_right hn.symm
    · exact fun p hp t hn ht => (sec_ne hn.symm).mp ((hh p hp).2 t ht).2.1
    · exact fun p hp t ht => ((hh p hp).2 t ht).2.2

lemma sec_shift (a : ℝ) :
    secVel (Bichar.shift a g) (s-a) e (t-a) = secVel g s e t := by
  simp only [secVel, ray_shift, Bichar.shift, tx_shift, sub_add_cancel,
    sub_sub_sub_cancel_right, sub_left_inj]

end

variable {h : Hy Sheet} {g : Hy Met} {c : Hy Corr} {τ s t : Hy ℝ} {e : Hy Phase}
    {s₀ t₀ R : ℝ} {e₀ : Phase} {A : View h g c τ}

lemma View.sec [LensAPI] (A : View h g c τ) (hs : NearTime τ s₀ s)
    (he : Near (𝓝 e₀) e) (ht : NearTime τ t₀ t)
    (hh : Through A.G A.U s₀ e₀ t₀) :
    Near (𝓝 (secVel A.G s₀ e₀ t₀)) (secVel g s e t) := by
  simpa only [sec_shift, Prod.mk.eta] using
    (A.win.weak.secant hh hs.near.tendsto ht.near.tendsto he.fst.tendsto).uf_near he.snd

lemma View.time (A : View h g c τ) (hs : NearTime τ s₀ s)
    {x₀ : V 3} {x : Hy (V 3)} (hx : Near (𝓝 x₀) x) (hm : tx s₀ x₀ ∈ A.U)
    (ht : (Cone.ofSlice (A.G (tx s₀ x₀))).time (tx 1 0)) :
    Ev ((Cone.ofSlice (g (tx s x))).time (tx 1 0)) := by
  have hg := (A.win.weak.metric _ hm).uf_near (near_tx hs.near hx)
  simp only [Bichar.shift, tx_shift, sub_add_cancel] at hg
  have hc : Continuous (fun m => bil m (tx 1 0 : V 4) (tx 1 0)) := by unfold bil; fun_prop
  exact ((hg.map_nhds hc.continuousAt).ev_lt (.const 0) ht.1).mono fun h => ⟨h,ht.2⟩

lemma in_shell {x : V 3} : tx s₀ x ∈ shell 0 R ↔ rad x ≤ R := by
  simp [shell, rad_nonneg]

lemma pass_zero {x₀ : V 3} {x : Hy (V 3)} (A : View h g c τ) (hs : NearTime τ s₀ s)
    (hx : Near (𝓝 x₀) x) (hz : Ev (h.gap (tx s x) = 0)) :
    A.H.gap (tx s₀ x₀) = 0 := by
  obtain ⟨hn,hp⟩ := pass_gap A.win.ordinary hs A.valid hx
  rcases lt_trichotomy (A.H.gap (tx s₀ x₀)) 0 with h|h|h
  · obtain ⟨_,he,h⟩ := (hz.and (hn h)).exists; exact (h.ne he).elim
  · exact h
  · obtain ⟨_,he,h⟩ := (hz.and (hp h)).exists; exact (h.ne' he).elim

variable [RayAPI] [WedgeAPI] [BasinAPI]

lemma Start.late_lens (S : Start A s s₀ e e₀) (hr : A.H.SkyRank A.G s₀ e₀)
    (ht : Late s t) :
    Ev (Lens g s e t) := by
  have hh := S.through le_rfl
  refine vert_test (F := footD g s e t) S.phase fun v v₀ hv hn hp => ?_
  apply (S.variation (v₀ := (0,v₀)) (fun hf => hn (hr _ hp hf)) (0,v) _).2 t
    (S.time.late.mp ht)
  exact A.vert S.time S.phase hh.start hh.lives.start.2 hv

lemma Hall.checks [LensAPI] (H : Hall A R)
    (hs : NearTime τ s₀ s) (he : Near (𝓝 e₀) e) (ht : NearTime τ t₀ t)
    (hh : Through A.G (shell 0 R) s₀ e₀ t₀) (hc : Checks A.H A.G s₀ e₀ t₀) :
    Ev (Checks h g s e t) := by
  have hm := hh.mono H.subset
  refine ev_and.mpr ⟨?_, ev_and.mpr
    ⟨(A.sec hs he ht hm).ev_ne (.const 0) hc.2.1, ev_imp.mpr fun hz => ?_⟩⟩
  · have hl := A.win.weak.lens hm hs.near.tendsto ht.near.tendsto he.tendsto hc.1
    filter_upwards [hl] with i hl
    rw [Ne, sub_left_inj, BasinAPI.lens_shift, sub_add_cancel, sub_add_cancel] at hl
    exact or_iff_not_imp_right.mpr hl
  · have hy := near_ray A.win.toWindow hs he ht hm
    exact (H.start ht (near_pRay A.win.toWindow hs he ht hm)
      (in_shell.mp hh.finish) hh.lives.p_finish.2).rank
      (hc.2.2 (pass_zero A ht hy.fst hz))

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma Late.lt (ht : Late s t) : Ev (t < s) :=
  (ht.big 1).mono fun h => sub_pos.mp (zero_lt_one.trans_le h)

lemma Hall.late_checks (H : Hall A R) (S : Start A s s₀ e e₀)
    (hr : A.H.SkyRank A.G s₀ e₀) (ht : Late s t)
    (hg : Ev (h.gap (tx s e.1) < 0))
    (B : View h g c t) (hb : B.H.gap (tx 0 e₀.1) < 0)
    (hh : Ev (Through g (shell 0 R) s e t)) :
    Ev (Checks h g s e t) := by
  obtain ⟨y,hy,hn⟩ := S.focus ht B
  have hz : B.H.gap (tx 0 y.1) = 0 :=
    show (B.H.defect 0 y).1 = 0 from congrArg Prod.fst hy.defect
  have hne := hn.fst.ev_ne S.phase.fst (fun h => hb.ne (h ▸ hz))
  filter_upwards [S.late_lens hr ht, hne, hg, hh, ht.lt, H.rolls.target]
    with i hl hn hg hh ht ha
  refine ⟨.inl hl, (sec_ne ht.ne').mpr hn, fun hz => False.elim ?_⟩
  obtain ⟨_, _, ha, _⟩ := ha
  obtain ⟨hu, _, _, _, hb⟩ := ha.hit_spec hg hh.lives.start.2
  exact ((hb _ hh).1 (ht.trans hu)).ne hz

section
open Ultra.Extensions
omit [RayAPI] [WedgeAPI] [BasinAPI]

lemma unit_ne {p : V 3} (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (zero_lt_one.trans_eq hp.symm)

lemma near_atBot : Near atBot t ↔ ∀ a : ℝ, Ev (t ≤ a) := near_atTop (α := ℝᵒᵈ)

lemma time_tri (t : Hy ℝ) :
    Near atBot t ∨ Near atTop t ∨ ∃ t₀ : ℝ, Near (𝓝 t₀) t :=
  or_iff_not_imp_left.mpr fun hb => or_iff_not_imp_left.mpr fun ht => by
    obtain ⟨a, ha⟩ := not_forall.mp (mt near_atBot.mpr hb)
    obtain ⟨b, hb⟩ := not_forall.mp (mt near_atTop.mpr ht)
    have he : Ev (t ∈ Icc a b) := ((ev_not.mpr ha).and (ev_not.mpr hb)).mono fun h =>
      ⟨le_of_not_ge h.1, le_of_not_ge h.2⟩
    obtain ⟨t₀, _, ht⟩ := isCompact_Icc.exists_near he
    exact ⟨t₀, ht⟩

end

variable [LensAPI]

lemma persist {x₀ : V 3} {x : Hy (V 3)} (hx : Near (𝓝 x₀) x)
    (hf : ∀ τ : Hy ℝ, ∃ A : View h g c τ, Hall A R ∧ A.H.Rail A.G R x₀) :
    Ev (h.Rail g R x) := by
  refine ev_forall.mpr fun s => ?_
  obtain ⟨A,H,hx₀⟩ := hf s
  obtain ⟨hg,hv,hq⟩ := vertex_tests.mp (hx₀ 0)
  have hs := NearTime.center s
  have hg' := (pass_gap A.win.ordinary hs A.valid hx).1 hg
  have hr : rad x₀ ≤ R := by simpa using (H.arena.inside_radius hg.le).le
  simp only [vertex_tests, ev_and]
  refine ⟨hg', A.time hs hx (H.subset (in_shell.mpr hr)) hv, ev_forall.mpr fun p =>
    ev_imp.mpr fun hu => ?_⟩
  obtain ⟨p₀,hp₀,hp⟩ := near_angle hu
  have hn := unit_ne hp₀
  obtain ⟨hqr,hqc⟩ := hq p₀ hp₀
  have he := hx.prodMk hp
  have S := H.start hs he hr hn
  refine ev_and.mpr ⟨S.rank hqr, ev_forall.mpr fun t => ev_imp.mpr fun hh => ?_⟩
  rcases time_tri (t-s) with ht|ht|⟨t₀,ht⟩
  · obtain ⟨B,_,hb⟩ := hf t
    exact H.late_checks S hqr (hs.late.mpr ht) hg' B (hb 0).gap hh
  · exact ((H.tail hs he hr hn).short (of_gap_ne hg.ne) t ht hh).elim
  · have ht : NearTime s t₀ t := ht
    have hh := pass_through H.window.toShellWindow hn hs he ht hh
    exact H.checks hs he ht hh (hqc t₀ hh)

theorem transferAPI : GentleTransferAPI where
  transfer_only := fun c _ h => transfer_only c h
  transfer_only_exterior := fun c _ h => transfer_exterior c h
  tail := fun hr _ _ _ hw _ _ _ _ hs => arena_tail hr hw hs
  transfer_rail := by
    intro R h g c x₀ x hx ht hf
    have hr : Rolls R h g c := ⟨ht, fun τ => by
      obtain ⟨_, _, hw, _⟩ := hf τ
      exact ⟨_, _, hw⟩⟩
    refine persist (c := c) hx fun τ => ?_
    obtain ⟨_, _, hw, hx₀⟩ := hf τ
    obtain ⟨A,H,rfl,rfl⟩ := open_hall hr hw
    exact ⟨A,H,hx₀⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.GentleProof.transferAPI

omit [RayAPI] [WedgeAPI] [LensAPI] in
lemma rail_open [ArenaWindowAPI] [GentleTransferAPI] {h : Sheet} {g : Met} {P ξ : ℝ} (H : h.Arena g P R ξ) :
    IsOpen {x | h.Rail g R x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => eventually_iff_near.mpr fun y hy =>
    transfer_rail Corr.unit hy (.of_forall ⟨_, _, H, rfl⟩) fun τ => ?_
  obtain ⟨a, hw⟩ := H.fixed.recenter
    ⟨P, .of_forall ⟨_, le_rfl, H.setting.valid, H.setting.periodic, rfl⟩⟩ τ
  exact ⟨_, _, hw, (rail_shift ..).mpr hx⟩

end

/-! ## Sphere topology -/

lemma invertible_of_test {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hi : ∀ v, A v = 0 → v = 0) : A.IsInvertible := by
  have hi : Function.Injective A := (injective_iff_map_eq_zero A).mpr hi
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr ((inj_iff_surj A hd).mp hi)), rfl⟩

namespace Sky

open scoped unitInterval

def stars := {x : V 3 | rad x = 1}

lemma star (x : stars) : rad x.val = 1 := x.2

def project (x : V 3) : stars := ⟨angle x, rad_angle x⟩

lemma self (x : stars) : project x.val = x := Subtype.ext (angle_eq (star x))

lemma cont {x : V 3} (hx : x ≠ 0) : ContinuousAt project x :=
  tendsto_subtype_rng.mpr (contDiffAt_angle (k := 0) hx).continuousAt

def toward (x : stars) (w : V 3) (t : I) := (1 - t.val) • x.val + t.val • w

lemma toward_zero (x : stars) (w : V 3) : toward x w 0 = x.val := by simp [toward]

lemma toward_one (x : stars) (w : V 3) : toward x w 1 = w := by simp [toward]

def wall (x y : stars) := Submodule.span ℝ ({x.val, y.val} : Set (V 3))

lemma proper (x y : stars) : wall x y ≠ ⊤ := by
  classical
  have hd : Module.finrank ℝ (wall x y) ≤ 2 := by
    refine (finrank_span_le_card _).trans ?_
    simp only [toFinset_insert, toFinset_singleton]
    exact (Finset.card_insert_le ..).trans (by simp)
  intro he
  rw [he] at hd
  simp [V] at hd

lemma avoids (x y : stars) (w : V 3) (hw : w ∉ wall x y) {t : I} (ht : t ≠ 0) :
    toward x w t ∉ wall x y := by
  intro h
  have hx : x.val ∈ wall x y := Submodule.subset_span (by simp)
  have hh := (wall x y).sub_mem h ((wall x y).smul_mem (1 - t.val) hx)
  rw [toward, add_sub_cancel_left, Submodule.smul_mem_iff _ (fun e => ht (Subtype.ext e))] at hh
  exact hw hh

lemma path {F : Set stars} {x z : stars} (hx : x ∈ Fᶜ)
    {w : V 3} (hw : ∀ y ∈ insert z F, w ∉ wall x y) :
    JoinedIn Fᶜ x (project w) := by
  have hn (t : I) : toward x w t ≠ 0 := by
    by_cases h : t = 0
    · rw [h, toward_zero]; exact unit_ne (star x)
    · exact fun e => avoids x z w (hw z (by simp)) h (e ▸ (wall x z).zero_mem)
  let p : Path x (project w) :=
    { toFun := fun t => project (toward x w t)
      continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
        (cont (hn t)).comp (show ContinuousAt (toward x w) t by unfold toward; fun_prop)
      source' := by rw [toward_zero, self]
      target' := by rw [toward_one] }
  refine ⟨p, fun t => ?_⟩
  by_cases h : t = 0
  · rwa [h, p.source]
  intro hm
  have hy : (p t).val ∈ wall x (p t) := Submodule.subset_span (by simp)
  exact avoids x _ w (hw _ (.inr hm)) h ((rad_smul_angle (toward x w t)).symm ▸
    (wall x (p t)).smul_mem (rad (toward x w t)) hy)

lemma connected {F : Set stars} (hf : F.Finite) (hne : Fᶜ.Nonempty) :
    IsConnected Fᶜ := by
  refine IsPathConnected.isConnected (isPathConnected_iff.mpr ⟨hne, fun x hx y hy => ?_⟩)
  have hk := (finite_singleton y).insert x |>.prod (hf.insert x)
  obtain ⟨w, _, hw⟩ := exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt hk.toFinset
      (fun i => wall i.1 i.2) (fun _ => proper _ _) (by simp))
  have hz (z : stars) (hm : z ∈ Fᶜ) (hz : z ∈ ({x,y} : Set stars)) : JoinedIn Fᶜ z (project w) :=
    path (z := x) hm fun a ha h => hw (mem_iUnion₂.mpr
      ⟨(z,a), hk.mem_toFinset.mpr ⟨hz,ha⟩, h⟩)
  exact (hz x hx (by simp)).trans (hz y hy (by simp)).symm

def opposite (y : stars) : stars := ⟨-y.val, (rad_neg _).trans (star y)⟩

lemma toward_ne {x y : stars} (h : x ≠ opposite y) (t : I) : toward x y.val t ≠ 0 := by
  intro hz
  unfold toward at hz
  have he := eq_neg_of_add_eq_zero_left hz
  have hr := congrArg rad he
  rw [rad_neg, rad_smul, rad_smul, star, star, mul_one, mul_one,
    abs_of_nonneg t.2.1, abs_of_nonneg (sub_nonneg.mpr t.2.2)] at hr
  rw [hr, ← smul_neg] at he
  exact h (Subtype.ext (smul_right_injective _ (show t.val ≠ 0 by linarith) he))

lemma bij {f : stars → stars} (hf : IsLocalHomeomorph f) : Function.Bijective f := by
  have : CompactSpace stars := isCompact_iff_compactSpace.mp (isCompact_rad_eq 1)
  have hc := hf.continuous
  constructor
  · have cov := isLocalHomeomorph_iff_isCoveringMap.mp hf
    intro x y he
    let q := f x
    let D := (f ⁻¹' {opposite q})ᶜ
    have hm : ∀ z, f z = q → z ∈ D :=
      fun z hz (he : f z = _) =>
        unit_ne (star q) (neg_eq_self.mp (congrArg Subtype.val (he.symm.trans hz)))
    have : ConnectedSpace D := by
      refine isConnected_iff_connectedSpace.mp (connected ?_ ⟨_, hm x rfl⟩)
      refine (isClosed_singleton.preimage hc).isCompact.finite ?_
      exact isDiscrete_iff_discreteTopology.mpr (cov (opposite q)).discreteTopology_fiber
    let F : C(I × D, stars) :=
      ⟨fun a => project (toward (f a.2) q.val a.1), continuous_iff_continuousAt.mpr fun a =>
        (cont (toward_ne (x := f a.2) (y := q) a.2.property a.1)).comp
          (f := fun b : I × D => toward (f b.2) q.val b.1)
          (by unfold toward; fun_prop)⟩
    let i : C(D, stars) := ⟨_,continuous_subtype_val⟩
    have h0 : ∀ z, F (0,z) = f (i z) := fun z => by
      change project (toward _ _ 0) = _
      rw [toward_zero, self]; rfl
    let p := cov.liftHomotopy F i h0
    have hp (t) (z) : f (p (t,z)) = project (toward (f z) q.val t) :=
      congrFun (cov.liftHomotopy_lifts F i h0) _
    have hz (z : D) (he : f z = q) : p (1,z) = z := by
      refine (cov.const_of_comp (g := fun t => p (t,z)) (by fun_prop) ?_ 1 0).trans
        (cov.liftHomotopy_zero F i h0 z)
      simp only [hp, he, toward, ← add_smul, sub_add_cancel]
      exact fun _ _ => trivial
    rw [← show p (1,⟨x,hm _ rfl⟩) = x from hz _ rfl,
      ← show p (1,⟨y,hm _ he.symm⟩) = y from hz _ he.symm]
    exact cov.const_of_comp (g := fun z => p (1,z)) (by fun_prop)
      (fun _ _ => by rw [hp, hp, toward_one, toward_one]) _ _
  · have : ConnectedSpace stars :=
      connectedSpace_iff_univ.mpr (by simpa using connected finite_empty ⟨project 0, notMem_empty _⟩)
    have h : IsClopen (range f) := ⟨(isCompact_range hc).isClosed, hf.isOpenMap.isOpen_range⟩
    exact range_eq_univ.mp (h.eq_univ (range_nonempty _))

/-! ## Locally diffeomorphic sphere map -/

structure Screen (f : V 3 → V 3) : Prop where
  unit : ∀ x, rad x = 1 → rad (f x) = 1
  cd : ∀ x, rad x = 1 → ContDiffAt ℝ 1 f x
  rank : ∀ x, rad x = 1 → ∀ v, x ⬝ᵥ v = 0 → fderiv ℝ f x v = 0 → v = 0

def full (f : V 3 → V 3) (x : V 3) := rad x • f (angle x)

lemma full_eq {f : V 3 → V 3} {x : V 3} (hx : rad x = 1) : full f x = f x := by
  rw [full, hx, one_smul, angle_eq hx]

namespace Screen

variable {f : V 3 → V 3} {x : V 3} (h : Screen f)
include h

lemma radius (x) : rad (full f x) = rad x := by
  rw [full, rad_smul, h.unit _ (rad_angle x), mul_one, abs_of_nonneg (rad_nonneg _)]

lemma smooth (hx : rad x = 1) : ContDiffAt ℝ 1 (full f) x :=
  (contDiffAt_rad (unit_ne hx)).smul
    ((h.cd _ (rad_angle x)).comp x (contDiffAt_angle (unit_ne hx)))

lemma invertible (hx : rad x = 1) : (fderiv ℝ (full f) x).IsInvertible := by
  refine invertible_of_test rfl fun v hv => ?_
  have hn := unit_ne hx
  have hy := unit_ne ((h.radius x).trans hx)
  have dr := (contDiffAt_rad hn).differentiableAt one_ne_zero
  have da := (contDiffAt_angle hn).differentiableAt one_ne_zero
  have df := (h.cd _ (rad_angle x)).differentiableAt one_ne_zero
  have he := chain ((h.smooth hx).differentiableAt one_ne_zero)
    ((contDiffAt_rad hy).differentiableAt one_ne_zero) v
  rw [show (fun y => rad (full f y)) = rad from funext h.radius, hv, map_zero] at he
  have hp : x ⬝ᵥ v = 0 := by
    rwa [fderiv_rad hn, ← angle_eq_dir hn, angle_eq hx] at he
  change (fderiv ℝ (fun y => rad y • (f ∘ angle) y) x) v = 0 at hv
  rw [fderiv_fun_smul dr (df.comp _ da), hx, one_smul, add_apply, smulRight_apply, he,
    zero_smul, add_zero, fderiv_comp _ df da, comp_apply, fderiv_angle hn, angle_eq hx,
    hx, hp, zero_smul, sub_zero, inv_one, one_smul] at hv
  exact h.rank x hx v hp hv

def cast : stars → stars :=
  fun x => ⟨full f x, (h.radius x.val).trans (star x)⟩

lemma patch (x : stars) : ∃ e : OpenPartialHomeomorph (V 3) (V 3),
    (e : V 3 → V 3) = full f ∧ x.val ∈ e.source := by
  have hd := (h.smooth (star x)).hasStrictFDerivAt one_ne_zero
  obtain ⟨_,he⟩ := h.invertible (star x)
  rw [← he] at hd
  exact ⟨hd.toOpenPartialHomeomorph _, rfl, hd.mem_toOpenPartialHomeomorph_source⟩

lemma nhds (x : stars) : map h.cast (𝓝 x) = 𝓝 (h.cast x) := by
  obtain ⟨e, he, hx⟩ := h.patch x
  have hmap := e.map_nhds_eq hx
  rw [he] at hmap
  apply map_injective Subtype.val_injective
  rw [map_map, show _ ∘ h.cast = full f ∘ Subtype.val from rfl, ← map_map,
    map_nhds_subtype_val, map_nhds_subtype_val, nhdsWithin, nhdsWithin]
  have hp : full f ⁻¹' stars = stars := Set.ext fun z => by
    change rad (full f z) = 1 ↔ rad z = 1
    rw [h.radius]
  simpa only [hp, hmap] using!
    (map_inf_principal_preimage (l := 𝓝 x.val) (f := full f) (s := stars))

lemma cast_local : IsLocalHomeomorph h.cast := by
  have ho := IsOpenMap.of_nhds_le (fun x => (h.nhds x).ge)
  have hc := continuous_iff_continuousAt.mpr (fun x => (h.nhds x).le)
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  obtain ⟨e, he, hx⟩ := h.patch x
  let U : Set stars := Subtype.val ⁻¹' e.source
  have hu : IsOpen U := e.open_source.preimage continuous_subtype_val
  refine ⟨U, hu.mem_nhds hx, .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val)
    ?_ (ho.domRestrict hu)⟩
  exact fun y z hv => Subtype.ext (Subtype.ext (e.injOn y.2 z.2 (by
    rw [he]
    exact congrArg Subtype.val hv)))

lemma cast_val (x : stars) : (h.cast x).val = f x := full_eq (star x)

lemma bijective : BijOn f stars stars := by
  obtain ⟨hi,hs⟩ := bij h.cast_local
  refine ⟨fun x => h.unit x, fun x hx y hy he => ?_, fun x hx => ?_⟩
  · have hh : (⟨x,hx⟩ : stars) = ⟨y,hy⟩ := hi (Subtype.ext (by
      rw [cast_val, cast_val]; exact he))
    exact congrArg Subtype.val hh
  · obtain ⟨y,hy⟩ := hs ⟨x,hx⟩
    exact ⟨y, y.2, by rw [← h.cast_val, hy]⟩

end Screen
end Sky

/-! ## Label sky maps -/

lemma implicit_solution {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace E] [CompleteSpace F] {k : ℕ∞ω} {r : E × F → G} {x y}
    (hk : 1 ≤ k) (hc : ContDiffAt ℝ k r (x,y)) (hz : r (x,y) = 0)
    (hd : (fderiv ℝ (fun z => r (x,z)) y).IsInvertible) :
    ∃ f : E → F, ContDiffAt ℝ k f x ∧ f x = y ∧
      (∀ᶠ x' in 𝓝 x, r (x', f x') = 0) ∧
      (∀ᶠ p in 𝓝 (x,y), r p = 0 → p.2 = f p.1) := by
  obtain ⟨_, f, hf, he, _, hv, _, hu⟩ := (hc.tendsCAt (l := uf)).exists_implicit hk hz hd
  exact ⟨f, hf.contDiffAt, he, hv, hu⟩

def SkyGood (h : Sheet) (g : Met) (s : ℝ) (x : V 3) :=
  ∀ p, rad p = 1 → h.Approaches g s (x,p) ∧ h.SkyRank g s (x,p)

variable [RayAPI] [WedgeAPI] [BasinAPI]

section

variable {h : Sheet} {g : Met} {P ξ s : ℝ} {x : V 3}
    (L : h.Labeling g P ξ) (hr : SkyGood h g s x)
include L hr

lemma sky_screen : Sky.Screen (fun p => h.label g s (x,p)) where
  unit p hp := label_rad L (hr p hp).1
  cd p hp := (label_cd_slice L (hr p hp).1).comp p (contDiffAt_const.prodMk contDiffAt_id)
  rank p hp v he hv := by
    obtain ⟨ha,hp⟩ := hr p hp
    apply hp v he
    have hd := (label_diff L ha).hasFDerivAt.comp p (f := fun p => (x,p))
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))
    exact (DFunLike.congr_fun hd.fderiv.symm v).trans hv

lemma sky (q) :
    rad (h.skyInv g s x q) = 1 ∧
      h.label g s (x, h.skyInv g s x q) = angle q ∧
      ∀ p, rad p = 1 → h.label g s (x,p) = angle q → p = h.skyInv g s x q := by
  obtain ⟨_,hi,hs⟩ := (sky_screen L hr).bijective
  have hv : rad (h.skyInv g s x q) = 1 ∧ h.label g s (x, h.skyInv g s x q) = angle q :=
    Classical.epsilon_spec (hs (rad_angle q))
  exact ⟨hv.1, hv.2, fun _ hp he => hi hp hv.1 (he.trans hv.2.symm)⟩

lemma sky_good_near :
    ∀ᶠ p in 𝓝 (s,x), SkyGood h g p.1 p.2 := by
  refine eventually_iff_near.mpr fun y hy => ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  obtain ⟨_,hp₀,hp⟩ := near_angle hp
  exact (hy.fst.prodMk (hy.snd.prodMk hp)).ev ((rank_open L).mem_nhds (hr _ hp₀))

lemma sky_cd {q : V 3} (hq : q ≠ 0) :
    ContDiffAt ℝ 1 (fun a : ℝ × V 3 × V 3 => h.skyInv g a.1 a.2.1 a.2.2) (s,x,q) := by
  let r (b : (ℝ × V 3 × V 3) × V 3) :=
    Sky.full (fun p => h.label g b.1.1 (b.1.2.1,p)) b.2 - angle b.1.2.2
  let y := h.skyInv g s x q
  obtain ⟨hy,he,_⟩ := sky L hr q
  have hn : y ≠ 0 := unit_ne hy
  have hc : ContDiffAt ℝ 1 r ((s,x,q),y) := by
    let z := ((s,x,q),y)
    have hd := label_cd L (hr _ (rad_angle y)).1
    exact (((contDiffAt_rad hn).comp z contDiffAt_snd).smul
      (hd.comp z (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk
        ((contDiffAt_angle hn).comp z contDiffAt_snd))))).sub
      ((contDiffAt_angle hq).comp z contDiffAt_fst.snd.snd)
  have hz : r ((s,x,q),y) = 0 := sub_eq_zero.mpr ((Sky.full_eq hy).trans he)
  obtain ⟨f, cf, _, hf, _⟩ := implicit_solution le_rfl hc hz (by
    simpa only [r, fderiv_sub_const] using (sky_screen L hr).invertible hy)
  have hs : Tendsto (fun a => (a.1,a.2.1)) (𝓝 (s,x,q)) (𝓝 (s,x)) :=
    (continuousAt_fst.prodMk continuousAt_snd.fst)
  refine cf.congr_of_eventuallyEq ?_
  filter_upwards [hf, hs.eventually (sky_good_near L hr)] with a hf ha
  have hv := sub_eq_zero.mp hf
  have hu := ((sky_screen L ha).radius (f a)).symm.trans
    ((congrArg rad hv).trans (rad_angle _))
  exact ((sky L ha _).2.2 _ hu ((Sky.full_eq hu).symm.trans hv)).symm

end

theorem labelAPI : LabelAPI where
  approaches_open := fun H => isOpen_iff_mem_nhds.mpr fun _ => open_basin H
  approaches_phase := fun H s x => (on_phase H s x).approaches
  label_phase := label_on
  project_tends := fun H _ _ ha => label_limit H ha
  label_unit := fun H _ _ ha => label_rad H ha
  approaches_rescale := approaches_scale
  label_rescale := fun _ _ _ _ _ => label_scale
  rank_rescale := fun H _ _ ha => rank_scale H ha
  approaches_ray := fun ha _ => raw_approaches ha
  approaches_pRay := fun ha _ ht => approaches_normed.mpr (raw_approaches ha ht)
  label_ray := fun H _ _ ha _ => label_raw H ha
  label_pRay := fun H _ _ ha _ => label_p H ha
  label_cd := fun H _ _ ha => label_cd H ha
  project_tendsC := fun H _ _ ha => project_limit H ha
  track := fun H _ _ ha => track_limit H ha
  slow := fun H _ _ ha => slow H ha
  fast := fun H _ _ ha => fast H ha
  freq := fun H _ _ ha => freq H ha
  rank_punctured := fun H _ _ ha => rank_punctured H ha
  rank_past := fun H _ _ ha => rank_past H ha
  rank_open := rank_open
  sky := fun H _ _ hr => sky H hr
  sky_cd := fun H _ _ hr => sky_cd H hr
  agree := fun H H' hs _ _ ha => agree H H' hs ha
  sphere_bij := fun hs hc hn => Sky.Screen.bijective ⟨hs,hc,hn⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.GentleProof.labelAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof
