module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.API
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Short support regions and cone advance

Work on a compact shape in the short torus cube. Its open core
will carry the density argument. For the high-frequency correction
we want straight-line advance into the core. We check this also at
corners, as needed when inverting divergence on a seam restricted
to an annular cell.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Cyl Render Micro
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open Filter Topology

structure Chute (S U A D : Set (V 4)) : Prop where
  directions : IsOpen D
  exists_dir : D.Nonempty
  short ⦃v⦄ : v ∈ D → ‖v‖ < 1/4
  advance ⦃x v t⦄ : x ∈ A → x ∈ S → v ∈ D → t ∈ Ioc (0:ℝ) 1 → x + t • v ∈ U

structure Canal (S U : Set (V 4)) : Prop where
  compact : IsCompact S
  small ⦃x⦄ : x ∈ S → ‖x‖ < 1/4
  punctured : S ⊆ X
  inner : U ⊆ S
  core : IsOpen U
  connected : IsConnected U
  cone : ∀ z ∈ S, ∃ A ∈ 𝓝 z, ∃ D, Chute S U A D

private abbrev Tests := V 4 × V 4 × ℝ

private def Advances (S U : Set (V 4)) (z w : V 4) : Prop :=
  ∀ᶠ a : Tests in 𝓝 (z,w,(0:ℝ)), a.1 ∈ S → 0 < a.2.2 → a.1 + a.2.2 • a.2.1 ∈ U

variable {S U : Set (V 4)} {z w : V 4} {a b : ℝ}

private lemma Advances.chute (h : Advances S U z w) :
    ∃ A ∈ 𝓝 z, ∃ D, Chute S U A D := by
  obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨V, T, hV, hw, hT, h0, hB⟩ := mem_nhds_prod_iff'.mp hB
  have c : Tendsto (fun t : ℝ => ‖t • w‖) (𝓝 0) (𝓝 0) :=
    by simpa using (continuous_id.smul (continuous_const (y := w))).norm.tendsto (0:ℝ)
  obtain ⟨d, hd, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hT.eventually_mem h0).and (c.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))))
  refine ⟨_, hA, (fun v => d⁻¹ • v) ⁻¹' V ∩ {v | ‖v‖ < 1/4}, ?_⟩
  refine ⟨(hV.preimage ((continuous_const (y := d⁻¹)).smul continuous_id)).inter
    (isOpen_lt continuous_norm continuous_const),
    ⟨d • w, by simpa [inv_smul_smul₀ hd.ne'] using hw,
      (hs (a:=d) (by simp [Metric.mem_closedBall, abs_of_pos hd])).2⟩, fun _ h => h.2, ?_⟩
  rintro x v t hx hx' ⟨hv, -⟩ ht
  have ht' : d*t ∈ T := (hs (by
    simp [Metric.mem_closedBall, abs_of_pos hd, abs_of_pos ht.1, mul_le_of_le_one_right hd.le ht.2])).1

  have i : x + (d*t) • (d⁻¹ • v) ∈ U :=
    @h (x,d⁻¹ • v,d*t) ⟨hx, hB ⟨hv,ht'⟩⟩ hx' (mul_pos hd ht.1)
  rwa [mul_comm, mul_smul, smul_inv_smul₀ hd.ne'] at i

private lemma enters {f : V 4 → ℝ} (hf : ContDiffAt ℝ 1 f z)
    (hin : f z + fderiv ℝ f z w ∈ Ioo a b) :
    Advances (f ⁻¹' Icc a b) (f ⁻¹' Ioo a b) z w := by
  obtain ⟨d, hd, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.eventually (by simp))
  obtain ⟨P, hc, he, hdiag⟩ := PDE.exists_secant 0 (isCompact_closedBall z d)
    (f := f) (fun _ hx => by simpa using hs hx)
  let F := 𝓝 (z,w,(0:ℝ))
  let last (a : Tests) := a.1 + a.2.2 • a.2.1
  have x : Tendsto Prod.fst F (𝓝 z) := continuous_fst.tendsto _
  have t : Tendsto (fun i : Tests => i.2.2) F (𝓝 0) := continuous_snd.snd.tendsto _
  have v : Tendsto (fun i : Tests => i.2.1) F (𝓝 w) := continuous_snd.fst.tendsto _
  have lt : Tendsto last F (𝓝 z) := by
    simpa using x.add (t.smul v)
  have : Tendsto (fun a : Tests => f a.1 + P (last a,a.1) a.2.1) F (𝓝 (f z + fderiv ℝ f z w)) :=
    by
      rw [← hdiag _ (Metric.mem_closedBall_self hd.le)]
      exact (hf.continuousAt.tendsto.comp x).add
        ((((hc.continuous.comp continuous_fst).clm_apply continuous_snd).tendsto ((z,z),w)).comp
          ((lt.prodMk_nhds x).prodMk_nhds v))
  have hd := Metric.closedBall_mem_nhds z hd
  filter_upwards [lt.eventually hd, x.eventually hd, this.eventually (isOpen_Ioo.eventually_mem hin),
    t.eventually (gt_mem_nhds zero_lt_one)] with i hl hx hi ho hz ht
  change f (last i) ∈ Ioo a b
  have h := he _ hl _ hx
  rw [show last i - i.1 = i.2.2 • i.2.1 by simp [last], map_smul, smul_eq_mul] at h
  constructor
  · linarith only [h, mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr ho.le),
      mul_lt_mul_of_pos_left hi.1 ht]
  · linarith only [h, mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr ho.le),
      mul_lt_mul_of_pos_left hi.2 ht]

variable {n : ℕ}

private lemma band_compact {n : ℕ} :
    IsCompact ((rad (n:=n)) ⁻¹' Icc a b) :=
  (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) fun _ hx => hx.2

private def stretch (x : V n) (r : ℝ) : V n := (r / rad x) • x

variable {x : V n} {r : ℝ}

private lemma stretch_self (h : x ≠ 0) : stretch x (rad x) = x := by
  simp [stretch, (rad_pos_iff.mpr h).ne']

private lemma stretch_rad (h : x ≠ 0) (hr : 0 < r) : rad (stretch x r) = r := by
  have hx := rad_pos_iff.mpr h
  rw [stretch, rad_smul, abs_of_pos (div_pos hr hx), div_mul_cancel₀ _ hx.ne']

private lemma band_connected (hn : 1 < n) (ha : 0 < a) (hb : a < b) :
    IsConnected ((rad (n:=n)) ⁻¹' Ioo a b) := by
  have h : 1 < Module.rank ℝ (V n) := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ (V n) from by simpa [V])

  have e : (rad (n:=n)) ⁻¹' Ioo a b =
      (fun p => stretch p.1 p.2) '' ({0}ᶜ ×ˢ Ioo a b) := by
    ext x
    constructor
    · intro hx
      have h := rad_pos_iff.mp (ha.trans hx.1)
      exact ⟨(x,rad x), ⟨h,hx⟩, stretch_self h⟩
    · rintro ⟨⟨x,r⟩, ⟨hx,hr⟩, rfl⟩
      exact show rad (stretch x r) ∈ Ioo a b from stretch_rad hx (ha.trans hr.1) ▸ hr
  rw [e]
  refine ((isConnected_compl_singleton_of_one_lt_rank h 0).prod (isConnected_Ioo hb)).image _ ?_
  exact (continuous_snd.continuousOn.div ((continuous_rad.comp continuous_fst).continuousOn)
    (fun _ hx => (rad_pos_iff.mpr hx.1).ne')).smul continuous_fst.continuousOn

private lemma enters_along {f : V 4 → ℝ} (hf : ContDiffAt ℝ 1 f z)
    {P : ℝ → V 4} (hd : DifferentiableAt ℝ P 0)
    (hz : P 0 = z) {r : ℝ} (hr : r ∈ Ioo a b)
    (he : f ∘ P =ᶠ[𝓝 0] fun t => f z + t*(r - f z)) :
    Advances (f ⁻¹' Icc a b) (f ⁻¹' Ioo a b) z (deriv P 0) := by
  subst z
  have h := ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt)

  have e := (h.congr_of_eventuallyEq he.symm).unique
    (((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _)
  apply enters hf
  simpa [e]

private lemma pos_line (ha : 0 < a) (d : ℝ) : ∀ᶠ t in 𝓝 0, 0 < a + t*d :=
  (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
    (lt_mem_nhds (by simpa))

lemma band_canal (ha : 0 < a) (hb : a < b) (hs : b < 1/4) : Canal (band a b) (bandU a b) where
  compact := band_compact
  small _ hx := (norm_le_rad _).trans_lt (hx.2.trans_lt hs)
  punctured _ hx := rad_pos_iff.mp (ha.trans_le hx.1)
  inner _ hx := Ioo_subset_Icc_self hx
  core := isOpen_Ioo.preimage continuous_rad
  connected := band_connected (by decide) ha hb
  cone z hz := by
    obtain ⟨r, hr⟩ := nonempty_Ioo.mpr hb
    have hx := ha.trans_le hz.1
    have hn := rad_pos_iff.mp hx
    let P := fun t : ℝ => stretch z (rad z + t*(r - rad z))
    have hd : DifferentiableAt ℝ P 0 :=
      (((differentiableAt_const _).add (differentiableAt_id.mul_const _)).div_const _).smul_const _
    have hp : P 0 = z := by simp [P, stretch_self hn]
    exact (enters_along (contDiffAt_rad hn) hd hp hr
      ((pos_line hx _).mono fun _ ht => stretch_rad hn ht)).chute

/-! ## Seam strip -/

private def place (p : ℝ × V 3) : V 4 := stretch (ofI (tx 0 p.2)) p.1
private def latitude (z : V 4) : ℝ := rad (sp (toI z))

private lemma place_cd : ContDiff ℝ ∞ place := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × V 3 => ofI (tx 0 p.2)) :=
    contDiff_ofI.comp ((txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_snd))
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  refine (contDiffAt_fst.div ?_ ?_).smul h.contDiffAt
  · change ContDiffAt ℝ ∞ (rad ∘ fun x : ℝ × V 3 => ofI (tx 0 x.2)) p
    exact (contDiffAt_rad (ofI_ne _)).comp p h.contDiffAt
  · exact (rad_pos_iff.mpr (ofI_ne _)).ne'

private lemma place_facts (hr : 0 < r) (x : V 3) :
    place (r,x) ∈ domI ∧ latitude (place (r,x)) = rad x ∧ rad (place (r,x)) = r := by
  have hn := ofI_ne (tx 0 x)
  let L := Real.log (r / rad (ofI (tx 0 x)))
  have e : ofI (tx (0-L) x) = place (r,x) := by
    rw [ofI_shift, Real.exp_log (div_pos hr (rad_pos_iff.mpr hn))]
    rfl
  refine ⟨e ▸ ofI_mem _, ?_, stretch_rad hn hr⟩
  simp [latitude, ← e]

private lemma place_back (hz : z ∈ domI) : place (rad z, sp (toI z)) = z := by
  let t := toI z 0
  let x := sp (toI z)
  have e : ofI (tx 0 x) = Real.exp t • z := by simpa [t, x, ofI_toI hz] using ofI_shift t t x

  have hr := rad_pos_iff.mpr (domI_subset_X hz)
  change stretch (ofI (tx 0 x)) (rad z) = z
  rw [e, stretch, rad_smul, abs_of_pos (Real.exp_pos _), smul_smul]
  rw [show rad z / (Real.exp t * rad z) * Real.exp t = 1 by field_simp, one_smul]

private def strip (J : Set ℝ) := ofI '' {z | rad (sp z) ∈ J}

private lemma mem_strip {J} : z ∈ strip J ↔ z ∈ domI ∧ latitude z ∈ J := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨ofI_mem p, by simpa [latitude]⟩
  · rintro ⟨hz,h⟩
    exact ⟨_, h, ofI_toI hz⟩

private lemma strip_cut (J I : Set ℝ) (h : ∀ r ∈ I, 0 < r) :
    strip J ∩ (rad ⁻¹' I) = place '' (I ×ˢ (rad ⁻¹' J)) := by
  ext z
  rw [mem_inter_iff, mem_strip]
  constructor
  · rintro ⟨⟨hz,hj⟩,hi⟩
    exact ⟨(rad z, sp (toI z)), ⟨hi,hj⟩, place_back hz⟩
  · rintro ⟨⟨r,x⟩, ⟨hr,hx⟩, rfl⟩
    obtain ⟨hm,e,f⟩ := place_facts (h _ hr) x
    rw [e, mem_preimage, f]
    exact ⟨⟨hm,hx⟩,hr⟩

private lemma strip_open : IsOpen (strip (Ioo a b)) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨hz,h⟩ := mem_strip.mp hz
  have c : ContinuousAt latitude z :=
    continuous_rad.continuousAt.comp (continuous_sp.continuousAt.comp (contDiffAt_toI hz).continuousAt)
  exact ((isOpen_domI.eventually_mem hz).and (c.eventually (isOpen_Ioo.eventually_mem h))).mono
    fun _ => mem_strip.mpr

private lemma strip_advance {l u : ℝ} (hl : 0 < l) (h : l < u) (hb : a < b)
    (hz : z ∈ strip (Icc l u)) :
    ∃ w, Advances (strip (Icc l u) ∩ band a b) (strip (Ioo l u) ∩ bandU a b) z w := by
  obtain ⟨hz,hL⟩ := mem_strip.mp hz
  obtain ⟨r,hr⟩ := nonempty_Ioo.mpr h
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr hb
  have h0 := hl.trans_le hL.1
  have hx := rad_pos_iff.mp h0
  let x := sp (toI z)
  let P := fun t : ℝ =>
    place (rad z + t*(s-rad z), stretch x (latitude z + t*(r-latitude z)))
  have hp : P 0 = z := by simpa [P, latitude, x, stretch_self hx] using place_back hz

  have line (u v : ℝ) : DifferentiableAt ℝ (fun t => u+t*v) 0 :=
    (differentiableAt_const _).add (differentiableAt_id.mul_const _)
  have hd : DifferentiableAt ℝ P 0 :=
    ((place_cd.differentiable (by simp)) _).comp _ ((line ..).prodMk (((line ..).div_const _).smul_const _))
  have hn := domI_subset_X hz
  have hf := pos_line (rad_pos_iff.mpr hn) (s-rad z)
  have cd : ContDiffAt ℝ 1 latitude z :=
    ((contDiffAt_rad hx).comp z
      (contDiff_sp.contDiffAt.comp z (contDiffAt_toI hz))).of_le (by simp)
  refine ⟨deriv P 0, ?_⟩
  have h₁ := enters_along (contDiffAt_rad hn) hd hp hs
    (hf.mono fun _ ht => (place_facts ht _).2.2)
  have h₂ := enters_along cd hd hp hr ((hf.and (pos_line h0 _)).mono fun _ ht =>
    (place_facts ht.1 _).2.1.trans (stretch_rad hx ht.2))
  have c : Continuous (fun a : Tests => a.1 + a.2.2 • a.2.1) :=
    continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst)
  filter_upwards [h₁, h₂, (c.tendsto (z, deriv P 0, 0)).eventually
    (isOpen_domI.eventually_mem (by simpa))] with i h₁ h₂ h₃ hi ht
  exact ⟨mem_strip.mpr ⟨h₃, h₂ (mem_strip.mp hi.1).2 ht⟩, h₁ hi.2 ht⟩

private lemma strip_canal {l u : ℝ} (hl : 0 < l) (h : l < u)
    (ha : 0 < a) (hb : a < b) (hs : b < 1/4) :
    Canal (strip (Icc l u) ∩ band a b) (strip (Ioo l u) ∩ bandU a b) where
  compact := by
    change IsCompact (_ ∩ rad ⁻¹' Icc a b)
    rw [strip_cut _ _ (fun _ hx => ha.trans_le hx.1)]
    exact (isCompact_Icc.prod band_compact).image place_cd.continuous
  small _ hx := (band_canal ha hb hs).small hx.2
  punctured := inter_subset_right.trans (band_canal ha hb hs).punctured
  inner := inter_subset_inter (image_mono (fun _ hx => Ioo_subset_Icc_self hx))
    (band_canal ha hb hs).inner
  core := strip_open.inter (band_canal ha hb hs).core
  connected := by
    change IsConnected (_ ∩ rad ⁻¹' Ioo a b)
    rw [strip_cut _ _ (fun _ hx => ha.trans hx.1)]
    exact ((isConnected_Ioo hb).prod (band_connected (by decide) hl h)).image _ place_cd.continuous.continuousOn
  cone z hz := (strip_advance hl h hb hz.1).choose_spec.chute

abbrev lock := seam ∩ band (1 / 128) (3 / 16)
abbrev lockU := seamU ∩ bandU (1 / 128) (3 / 16)

lemma lock_canal : Canal lock lockU :=
  strip_canal (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma seam_smul (hz : z ∈ seam) (hr : 0 < r) : r • z ∈ seam := by
  obtain ⟨x,hx,rfl⟩ := hz
  have e := ofI_shift (x 0) (Real.log r) (sp x)
  rw [tx_sp, Real.exp_log hr] at e
  exact ⟨_, by simpa using hx, e⟩

/-! ## Localization on short regions -/

def bank := {x : V 4 | x ≠ 0 ∧ ‖x‖ < 1/4}

lemma open_bank : IsOpen bank := isOpen_ne_fun continuous_id continuous_const |>.inter
  (isOpen_lt continuous_norm continuous_const)

lemma Canal.bank (h : Canal S U) : S ⊆ Bog.bank := fun _ hx => ⟨h.punctured hx,h.small hx⟩

lemma bank_partition (h : IsCompact S) (hb : S ⊆ bank) (A : S → Set (V 4))
    (ha : ∀ z : S, A z ∈ 𝓝 (z : V 4)) :
    ∃ (t : Finset S) (χ : t → V 4 → ℝ),
      (∀ x ∈ S, ∑ i, χ i x = 1) ∧
      (∀ x, ∑ i, χ i x ≤ 1) ∧
      (∀ i x, 0 ≤ χ i x) ∧
      (∀ i, Mask (χ i)) ∧ ∀ i, tsupport (χ i) ⊆ A i := by
  let W (x : S) := interior (A x) ∩ bank
  obtain ⟨t, ht⟩ := h.elim_nhds_subcover' (fun x hx => W ⟨x,hx⟩)
    (fun x hx => inter_mem (interior_mem_nhds.mpr (ha ⟨x,hx⟩)) (open_bank.mem_nhds (hb hx)))

  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (V 4)) h.isClosed (fun z : t => W z)
    (fun _ => isOpen_interior.inter open_bank) (by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)
  refine ⟨t, fun i => χ i, fun x hx => by simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx,
    fun x => by simpa only [finsum_eq_sum_of_fintype] using χ.sum_le_one x, χ.nonneg, fun i => ?_,
    fun i _ hx => interior_subset (hχ i hx).1⟩
  have hs := hχ i |>.trans inter_subset_right
  refine ⟨contMDiff_iff_contDiff.mp (χ i).contMDiff, _, ?_, hs, subset_closure⟩
  exact (isCompact_closedBall (0 : V 4) (1/4)).of_isClosed_subset (isClosed_tsupport _)
    fun x hx => by simpa using (hs hx).2.le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog
