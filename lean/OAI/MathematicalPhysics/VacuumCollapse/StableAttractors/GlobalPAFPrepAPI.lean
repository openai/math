module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFPrepDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFCodec -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKCut

-- internal

/-!
# Smooth AF approximation and basins

This completes asymptotically flat preparation. The codec has provided smooth
approximation in state coordinates. Renormalization by dilation gives it at
fixed mass (`Valid.approx`). We use it:

* On the datum produced by the construction (AF plus high regularity locally),
  to get a smooth datum. All dilates, plus data still close after scaling back,
  will form a basin.
* At any datum in the basin, for density.

The output proofs also verify metric comparison and ADM.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

noncomputable section

open Filter Set Gauge AFWeight AF Global.HK
open AFData (g1 mass_profile_contDiff)
open scoped Accelerate FastAdditive AF.FastFD Topology

variable {j k : ℕ} {x : X 3}
variable {r : ℋ ℝ} {c : ℝ}

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {S : ℋ (RawSpace E)} {f g : ℋ E}

theorem RTiny.smul_diff (h : RTiny S (f-g)) (hg : RDom S g 1) (hr : Cv r c) :
    RTiny S (r • f - c • g) := by
  obtain ⟨a, ha, hd⟩ := h.rate
  have he := (hd.smul hr.dom).tiny (by simpa)
  have hh := (hg.smul (show ordinary.Dom (r-c) (r-c) from Dom.refl)).tiny
    (by simpa using hr.sub (cv_const (a := c)))
  exact (he.add hh).congr (Ev.all (by intro; rw [smul_sub, sub_smul]; abel))

end

theorem LTiny.smul_diff {f g : ℋ (X 3 → M)} (h : LTiny j (f-g) x)
    (hg : LDom j g x 1) (hr : Cv r c) : LTiny j (r • f - c • g) x := by
  obtain ⟨a, ha, s, hs, hd⟩ := h
  obtain ⟨t, ht, hb⟩ := hg
  obtain ⟨b, hc, he⟩ := (((hd.hMono (Ev.const_iff.mpr inter_subset_left)).tiny ha).smul_diff
    (hb.hMono (Ev.const_iff.mpr inter_subset_right)) hr).rate
  exact ⟨b, hc, _, inter_mem hs ht, he⟩

namespace AFData

abbrev profile : X 3 → M := (isotropic g1).1

/-- Discrepancy of the mass profile under dilation. It lives on a compact annulus. -/
def tail (r : ℝ) : X 3 → M := (fun x => profile (r⁻¹ • x)) - r • profile

theorem profile_loc (j x) : LDom j profile x 1 :=
  (((RDom.isotropic_dom (j := j) (RDom.g1_dom _)).fst.wloc x).lower (by omega))

theorem tail_zero (hc : 0 < c) (hx : 2 ≤ len x) (hy : 2*c ≤ len x) :
    tail c x = 0 := by
  have hk : 2 ≤ len (c⁻¹ • x) := by
    rw [len_smul, abs_of_pos (by positivity), ← div_eq_inv_mul]
    exact (le_div_iff₀ hc).mpr hy
  change g1 _ • Idm - c • g1 x • Idm = 0
  rw [g1_far hk, g1_far hx]
  simp [K, len_smul, abs_of_pos hc, smul_smul, mul_comm]

theorem ball_compact (b) : IsCompact (ball b) :=
  (isCompact_closedBall 0 b).of_isClosed_subset
    (isClosed_le continuous_len continuous_const)
    (fun y hy => by simpa using (norm_le_len y).trans hy)

theorem tail_dom (hr : Cv r c) (hc : 0 < c) (j) (δ) :
    WDom .l2 j δ (tail r) 1 := by
  apply WDom.of_support
  · intro y hy
    evt [escapes_avoid hy (ball_compact (2*(c+1))),
      hr.ev (lt_mem_nhds hc), hr.ev (gt_mem_nhds (show c < c+1 by linarith))] with h g k
    replace h := lt_of_not_ge (show ¬ len y ≤ 2*(c+1) from h)
    apply tail_zero g (by linarith) (by linarith)
  · intro x
    exact ((profile_loc ..).dilate (hr.inv₀ hc.ne') (inv_ne_zero hc.ne')).sub
      (by simpa using (profile_loc j x).smul hr.dom)

theorem tail_tiny (hj : 12 ≤ j) (hr : Cv r c) (hc : 0 < c) (δ) :
    WTiny j δ (tail r - tail c) := by
  refine ((tail_dom hr hc (j+1) (δ-1)).wrellich (by omega) (by omega) (by linarith) ?_).2
  have hp : Continuous profile := mass_profile_contDiff.continuous.smul continuous_const
  exact fun _ => (Cv.post ((hr.inv₀ hc.ne').smul cv_const) hp.continuousAt).sub (hr.smul cv_const)

variable {d : AFData} {z : ℋ AFData}

theorem rem_scale (c d) :
    (scale c d).rem = (fun x => d.rem (c⁻¹ • x)) + (2*d.mass) • tail c := by
  funext x
  simp only [rem, scale, tail, profile, isotropic, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply]
  module

theorem encode_scale (r d) : encode (scale r d).data = dilate r⁻¹ (encode d.data) :=
  Prod.ext rfl (funext fun _ => encK_smul ..)

theorem Valid.scale_high (h : d.Valid (j+2)) (hj : 12 ≤ j) (hc : 0 < c) :
    (scale c d).Valid (j+2) := by
  have hi := inv_ne_zero hc.ne'
  have hd := RDom.const h.has
  have hs : (states j).Has (scale c d).state := by
    refine ⟨⟨?_, ?_⟩, trivial⟩
    · change (space .l2 _ _ _).Has (scale c d).rem
      rw [rem_scale]
      refine ((hd.fst.fst.wdilate cv_const hi).add ?_).has_std
      simpa using (tail_dom cv_const hc (j+2) (-3/2)).smul (cv_const (a := 2*d.mass)).dom
    · exact ((hd.fst.snd.wdilate cv_const hi).smul cv_const.dom).has_std
  have hp : PosData (scale c d).data := fun _ => ⟨h.pos _, (h.symm _).smul _⟩
  obtain ⟨hh, hk⟩ := state_has.mp hs
  refine ⟨hh, hk, fun x => (hp x).1, fun x => (hp x).2, fun x => ?_⟩
  obtain ⟨hh', hk'⟩ := reg_of_state hs hj x
  apply (phi_encode_eq_zero 0 (Eventually.of_forall hp) hh' hk').mp
  rw [encode_scale]
  simpa [h.phi_zero hj] using phi_dilate 0 c⁻¹ (encode d.data) x

theorem Smooth.scale_high (h : d.Smooth) (hc : 0 < c) : (scale c d).Smooth :=
  fun j => ((h (max j 12 + 2)).scale_high (by omega) hc).mono (by omega)

theorem scale_scale (b c d) : scale b (scale c d) = scale (b*c) d := by
  simp [scale, smul_smul, mul_assoc, mul_comm b⁻¹]

theorem scale_one (d) : scale 1 d = d := by simp [scale]

/-- Convergence in AF state coordinates. -/
def Close (j : ℕ) (z : ℋ AFData) (d : AFData) :=
  RTiny (states j) (z.state - d.state)

theorem Close.lower (h : Close j z d) (hk : k ≤ j) : Close k z d :=
  RTiny.lift h (fun _ _ hh => hh.sMono hk)

theorem Close.mass (h : Close j z d) : Cv z.mass d.mass := by
  obtain ⟨a, ha, hh⟩ := RTiny.rate h
  exact cv_of_diff (hh.sMass.cv_zero ha)

theorem Close.scale_cont (h : Close j z d) (hj : 12 ≤ j) (hd : d.Valid (j+2))
    (hr : Cv r c) (hc : 0 < c) :
    Close j (scale r z) (scale c d) := by
  have hm := h.mass
  unfold Close at h ⊢
  have hi : Cv r⁻¹ c⁻¹ := hr.inv₀ hc.ne'
  have hn := inv_ne_zero hc.ne'
  refine RTiny.prod (RTiny.prod ?_ ?_) ⟨Ev.all trivial, ?_⟩
  · change WTiny (j+2) (-3/2) ((scale r z).rem - (scale c d).rem)
    have t := (tail_tiny (j := j+2) (by omega) hr hc (-3/2)).smul_diff
      (tail_dom cv_const hc ..) ((cv_const (a := 2)).mul hm)
    apply ((h.fst.fst.dilate_cont (by omega) hd.has.1.1 hi hn).add t).congr
    apply Ev.all
    intro
    rw [rem_scale, rem_scale, add_sub_add_comm]
    rfl
  · exact (h.fst.snd.dilate_cont (by omega) hd.has.1.2 hi hn).smul_diff
      ((RDom.const hd.has).fst.snd.wdilate cv_const hn) hi
  · change Cv ‖r*z.mass - c*d.mass‖ 0
    simpa using ((hr.mul hm).sub (cv_const (a := c*d.mass))).norm

def LocalClose (j : ℕ) (z : ℋ AFData) (d : AFData) (x : X 3) :=
  LTiny (j+2) (z.data.1 - d.data.1) x ∧ LTiny (j+1) (z.data.2 - d.data.2) x

theorem Close.loc (h : Close j z d) (x) : LocalClose j z d x := by
  obtain ⟨a, ha, hh⟩ := RTiny.rate h
  have hd : DataLoc j (z.data - d.data) x a := by
    simp only [← full_state, fullAt_sub]
    exact (hh.sIncAt 2).dataLoc x
  exact ⟨hd.1.tiny ha, hd.2.tiny ha⟩

theorem LocalClose.scale_one_cont (h : LocalClose j z d x) (hj : 12 ≤ j)
    (hd : DataLoc j d.data x 1) (hr : Cv r 1) :
    LocalClose j (scale r z) d x := by
  have hi : Cv r⁻¹ 1 := by simpa using hr.inv₀ one_ne_zero
  have h' : LocalClose j z d ((1:ℝ) • x) := by simpa
  have hd' : DataLoc j d.data ((1:ℝ) • x) 1 := by simpa
  constructor
  · simpa only [one_smul] using! h'.1.dilate_cont (by omega)
      (Ev.const_iff.mp hd'.1.hasAt) hi one_ne_zero
  · simpa only [one_smul] using! (h'.2.dilate_cont (by omega)
      (Ev.const_iff.mp hd'.2.hasAt) hi one_ne_zero).smul_diff
        (hd'.2.dilate cv_const one_ne_zero) hi

/-- Approximation with local refinement at fixed positive mass. -/
theorem Valid.approx (h : d.Valid (j+2)) (hj : 12 ≤ j) (hm : 0 < d.mass)
    (hk : j ≤ k) {U K : Set (X 3)} (hu : IsOpen U) (hK : IsCompact K) (hsub : K ⊆ U)
    (hl : ∀ x ∈ U, DataLoc k d.data x 1) :
    ∃ z : ℋ AFData, Ev (z.Smooth ∧ z.mass = d.mass) ∧ Close j z d ∧
      ∀ x ∈ K, LocalClose k z d x := by
  obtain ⟨a, ha, ha'⟩ := exists_pos_cv_zero
  obtain ⟨z, hz, hc, hg⟩ := h.approx_raw hj hm.ne' hk hu hK hsub hl ha ha'
  have hz' : Close j z d := hc.tiny ha
  have hr : Cv (d.mass / z.mass) 1 := by
    simpa [hm.ne'] using! (cv_const (a := d.mass)).div hz'.mass hm.ne'
  refine ⟨scale (d.mass / z.mass) z, ?_, ?_, ?_⟩
  · evt [hz, hz'.mass.ev (lt_mem_nhds hm)] with hz hm'
    exact ⟨hz.scale_high (div_pos hm hm'), div_mul_cancel₀ _ hm'.ne'⟩
  · simpa only [scale_one] using hz'.scale_cont (by omega) h hr one_pos
  intro x hx
  exact LocalClose.scale_one_cont ⟨(hg x hx).1.tiny ha, (hg x hx).2.tiny ha⟩
    (by omega) (hl x (hsub hx)) hr

/-! ### Saturation -/

abbrev unitSpace (j : ℕ) : RawSpace Data :=
  (hOnSpace (j+2) (ball 1) M).prod (hOnSpace (j+1) (ball 1) M)

theorem gap_eq (v w) :
    gap (j+2) v w = (states j).size (v.state - w.state) := by
  rw [gap, show (-5/2:ℝ) = -3/2-1 by norm_num, add_assoc, add_comm]
  rfl

theorem Valid.unit (h : d.Valid (j+2)) : (unitSpace j).Has d.data :=
  h.hOn (ball_compact 1)

theorem LocalClose.unit (h : ∀ x ∈ ball 1, LocalClose j z d x) :
    RTiny (unitSpace j) (z.data - d.data) :=
  (LTiny.compact (ball_compact 1) (fun x hx => (h x hx).1)).prod
    (LTiny.compact (ball_compact 1) (fun x hx => (h x hx).2))

variable {ε : ℝ}

theorem upper {E : Type} [AddCommGroup E] [Module ℝ E] {S : RawSpace E}
    {u : ℋ E} {v w : E} (h : RTiny S (u-v)) (hv : S.Has v) (hw : S.Has w)
    (he : S.size (v-w) < ε) :
    Ev (S.size (u-w) < ε) := by
  evt [h.has, h.cv.ev (gt_mem_nhds (sub_pos.mpr he))] with hh hu
  exact (by simpa using S.add_le hh (S.sub hv hw) :
      S.size (u-w) ≤ S.size (u-v)+S.size (v-w)).trans_lt (lt_sub_iff_add_lt.mp hu)

theorem smooth_pair {d₀ : AFData} (h : IsRef (j+2) d₀) (hj : 1200 ≤ j+2) (hε : 0 < ε) :
    ∃ z : AFData, z.Smooth ∧ z.mass = d₀.mass ∧
      gap 1000 z d₀ < ε ∧ ballGap (j+2) z d₀ < ε := by
  obtain ⟨r, hr, hb, hk⟩ := h.collar
  let U := {x : X 3 | len x < r}
  have hu : IsOpen U := isOpen_lt continuous_len continuous_const
  obtain ⟨z, hz, hg, hl⟩ := (h.valid.mono (i := 998+2) (by decide)).approx
    (by decide) h.mass_pos (k := j) (by omega) hu (ball_compact 1) (fun _ hx =>
      lt_of_le_of_lt hx hr) (by
        intro x hx
        have hn : ball r ∈ 𝓝 x :=
          mem_of_superset (hu.mem_nhds hx) (fun y hx' => (show len y < r from hx').le)
        exact ⟨⟨_, hn, RDom.const hb⟩, ⟨_, hn, RDom.const hk⟩⟩)
  apply Ev.const_iff.mp
  evt [hz, (RTiny.cv hg).ev (gt_mem_nhds hε),
    (LocalClose.unit hl).cv.ev (gt_mem_nhds hε)] with hz hg hl
  exact ⟨z, hz.1, hz.2, by rw [gap_eq (j := 998)]; exact hg, hl⟩

def normalize (m : ℝ) (d : AFData) := scale (m / d.mass) d

/-- Our basin: a saturation by scaling. -/
def region (j : ℕ) (o : AFData) (ε : ℝ) :=
  {d : AFData | d.Valid (j+2) ∧ 0 < d.mass ∧
    gap 1000 (normalize o.mass d) o < ε ∧ ballGap (j+2) (normalize o.mass d) o < ε}

variable {o : AFData}

theorem stable (ho : IsRef (j+2) o) (hj : 1200 ≤ j+2)
    (h : d ∈ region j o ε) (hv : Ev (z.Valid (j+2))) (hz : Close j z d) :
    Ev (z ∈ region j o ε) := by
  obtain ⟨hd, hm, hg, hl⟩ := h
  have hc := div_pos ho.mass_pos hm
  have hw : (normalize o.mass d).Valid (j+2) := hd.scale_high (by omega) hc
  have hh : Close j (normalize o.mass z) (normalize o.mass d) :=
    hz.scale_cont (by omega) hd (cv_const.div hz.mass hm.ne') hc
  have ug : Ev (gap (998+2) (normalize o.mass z) o < ε) := by
    simp only [gap_eq]
    exact upper (hh.lower (by omega)) (hw.mono (by omega)).has
      (ho.valid.mono (by decide)).has (by rwa [← gap_eq])
  have ul : Ev (ballGap (j+2) (normalize o.mass z) o < ε) :=
    upper (LocalClose.unit (fun x _ => hh.loc x)) hw.unit ho.hOn hl
  exact hv.and ((hz.mass.ev (lt_mem_nhds hm)).and (ug.and ul))

theorem region_open (ho : IsRef (j+2) o) (hj : 1200 ≤ j+2)
    (h : d ∈ region j o ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : AFData, w.Valid (j+2) → gap (j+2) d w < r → w ∈ region j o ε := by
  by_contra! hn
  obtain ⟨a, ha, ha'⟩ := exists_pos_cv_zero
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp (ha'.mono (fun [_] => hn a))
  have hg : RTiny (states j) (d.state - w.state) := by
    apply RDom.tiny (RDom.of_bd _) ha
    evt [hw]
    exact ⟨(states j).sub h.1.has hw.1.has, (by rw [← gap_eq]; exact hw.2.1.le)⟩
  apply Ev.const_iff.mp
  evt [hw, stable ho hj h (hw.mono (fun [_] => And.left)) hg.symm] with hw he
  exact hw.2.2 he

theorem region_dense (ho : IsRef (j+2) o) (hj : 1200 ≤ j+2)
    (h : d ∈ region j o ε) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ region j o ε, w.mass = d.mass ∧ w.Smooth ∧ gap (j+2) d w < r := by
  obtain ⟨w, hw, hc, -⟩ := h.1.approx (by omega) h.2.1 le_rfl isOpen_empty
    isCompact_empty (empty_subset _) (by simp)
  apply Ev.const_iff.mp
  evt [hw, stable ho hj h (hw.mono (fun [_] hh => hh.1 _)) hc,
    (RTiny.symm hc).cv.ev (gt_mem_nhds hr)] with hw he hg
  exact ⟨w, he, hw.2, hw.1, by rwa [gap_eq]⟩

theorem region_hits (ho : IsRef (j+2) o) (hj : 1200 ≤ j+2)
    (he : 0 < ε) {m : ℝ} (hm : 0 < m) :
    ∃ w ∈ region j o ε, w.mass = m ∧ w.Smooth := by
  obtain ⟨z, hz, hzm, hg, hl⟩ := smooth_pair ho hj he
  have hc := div_pos hm ho.mass_pos
  let w := scale (m/o.mass) z
  have hw : w.Smooth := hz.scale_high hc
  have hwm : w.mass = m := by
    change _ * z.mass = _
    rw [hzm, div_mul_cancel₀ _ ho.mass_pos.ne']
  have hn : normalize o.mass w = z := by
    rw [normalize, hwm, show w = _ from rfl, scale_scale,
      ← inv_div, inv_mul_cancel₀ hc.ne', scale_one]
  exact ⟨w, ⟨hw _, by rwa [hwm], by rwa [hn], by rwa [hn]⟩, hwm, hw⟩

/-! ### Uniform comparison and ADM asymptotics -/

theorem unit_cv {n : ℋ (X 3)} (h : Ev (len n = 1)) :
    ∃ v, len v = 1 ∧ Cv n v :=
  exists_cv_mem ((ball_compact 1).of_isClosed_subset
    (isClosed_eq continuous_len continuous_const) (fun _ hx => le_of_eq hx)) h

theorem Valid.comparable (h : d.Valid (j+2)) (hj : 12 ≤ j) : d.Comparable := by
  obtain ⟨a, ha, hp⟩ := exists_pos_cv_zero
  have he : Ev (∀ x n, len n = 1 →
      a ≤ (d.data.1 x).bil n n ∧ a * (d.data.1 x).bil n n ≤ 1) := by
    rw [Ev.forall_iff]
    intro x
    rw [Ev.forall_iff]
    intro n
    rw [Ev.imp_iff]
    intro hn
    obtain ⟨A, hA, hx⟩ := h.safe hj x
    obtain ⟨v, hv, hc⟩ := unit_cv hn
    have hc' : Cv ((d.data.1 x).bil n n) (A.bil v v) := by
      have cb : Continuous (fun p : M × X 3 => p.1.bil p.2 p.2) := by unfold Mat.bil; fun_prop
      exact Cv.post (hx.prodMk_nhds hc) cb.continuousAt
    have hv' := Mat.PosDef.pos hA v (by intro e; simp [e] at hv)
    have hm : Cv (a * (d.data.1 x).bil n n) (0 * A.bil v v) := ha.mul hc'
    exact Ev.and ((ha.eventually_lt hc' hv').mono fun _ h => h.le)
      (hm.ev (Iic_mem_nhds (by simp)))
  apply Ev.const_iff.mp
  evt [he, hp]
  refine ⟨a, hp, fun x v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, Mat.bil]
  have hl := len_pos.mpr hv
  obtain ⟨h₁, h₂⟩ := he x ((len v)⁻¹ • v)
    (by rw [len_smul, abs_of_pos (by positivity), inv_mul_cancel₀ hl.ne'])
  simp only [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul] at h₁ h₂
  field_simp at h₁ h₂
  exact ⟨h₁, h₂⟩

def flux (n : X 3) (g : Polar) : ℝ × M :=
  ((1/4 : ℝ) * ∑ i, ∑ j, n i * (g.1 j i j - g.1 i j j), g.2)

theorem flux_jet (d : AFData) (r : ℝ) (n) :
    flux n (r^2 • jet d.data (r • n)) = (d.massFlux r n, r^2 • d.data.2 (r • n)) := by
  refine Prod.ext ?_ rfl
  simp only [flux, jet, massFlux, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem flux_tail {n : X 3} (hn : len n = 1) (m : ℝ) :
    flux n ((m/2) • dipole n) = (m, 0) := by
  apply Prod.ext _ (smul_zero _)
  simp only [flux, dipole, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Idm, Mat.one_apply,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  have he : m = ∑ i, m * n i ^ 2 := by rw [← Finset.mul_sum, ← len_sq, hn, one_pow, mul_one]
  rw [Finset.mul_sum]
  refine Eq.trans ?_ he.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_ite]
  ring

theorem Valid.adm (h : d.Valid (j+2)) (hj : 12 ≤ j) : d.ADM := by
  intro ε hε
  apply eventually_atTop.1
  apply eventually_of_follows
  intro r hr
  rw [Ev.forall_iff]
  intro n
  rw [Ev.imp_iff]
  intro hn
  obtain ⟨v, hv, hc⟩ := unit_cv hn
  have hnz : v ≠ 0 := len_ne_zero.mp (by rw [hv]; exact one_ne_zero)
  have hr' : Large r := by
    refine ⟨hr.ev (eventually_ge_atTop 1), fun hb => ?_⟩
    obtain ⟨_, hx⟩ := hb.exists_cv
    exact (not_tendsto_atTop_of_tendsto_nhds hx) hr
  let s : State := (d.state.1, d.mass/2)
  have hs : S0.Has s := ⟨(h.mono (by omega)).has.1, trivial⟩
  have he : full s = d.data := by
    conv => rhs; rw [← full_state d]
    rw [full, fullAt, fullAt, incAt_apply, incAt_apply,
      show 4 * s.2 = 2 * d.state.2 from show 4 * (d.mass/2) = 2 * d.mass by ring]
  have hf : Continuous (Function.uncurry flux) := by unfold flux Function.uncurry; fun_prop
  have hjt := (jet_dipole (RDom.const hs) hr' hc hnz hn).post continuousAt_snd
  have hz := Cv.post (hc.prodMk_nhds hjt) hf.continuousAt
  simp only [Function.uncurry, he, flux_jet, show s.2 = d.mass/2 by rfl, flux_tail hv] at hz
  evt [hz.ev (Metric.ball_mem_nhds _ hε)] with hz
  simpa [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, norm_smul] using hz

end AFData

end

-- end internal

public section

namespace AFData

/-- The smooth approximation lemma, with the open-set, scaling and
fixed mass density conclusions used for Theorems A and B. -/
theorem basin_of_ref {J : ℕ} (hJ : 1200 ≤ J)
    {d₀ : AFData} (h : IsRef J d₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, Basin J U ∧
      ∀ d ∈ U, ∃ d' : AFData, d'.Valid J ∧ d'.mass = d₀.mass ∧
        gap 1000 d' d₀ < ε ∧ ballGap J d' d₀ < ε ∧
        ∃ c, 0 < c ∧ d = scale c d' := /-impl-/ by
  obtain ⟨j, rfl⟩ : ∃ j, J = j+2 := ⟨J-2, by omega⟩
  have hj : 12 ≤ j := by omega
  refine ⟨region j d₀ ε, {
    valid := fun _ hd => hd.1
    positive := fun _ hd => hd.2.1
    comparable := fun _ hd => hd.1.comparable hj
    adm := fun _ hd => hd.1.adm hj
    openRel := fun _ => region_open h hJ
    hits := fun _ => region_hits h hJ hε
    dense := fun _ hd _ => region_dense h hJ hd
  }, ?_⟩
  intro d hd
  have hc := div_pos h.mass_pos hd.2.1
  refine ⟨normalize d₀.mass d, hd.1.scale_high hj hc,
    div_mul_cancel₀ _ hd.2.1.ne', hd.2.2.1, hd.2.2.2, _, inv_pos.mpr hc, ?_⟩
  rw [normalize, scale_scale, inv_mul_cancel₀ hc.ne', scale_one]

/-- The single datum used to prepare each insertion for Theorem C. -/
theorem smooth_of_ref {J : ℕ} (hJ : 1200 ≤ J)
    {d₀ : AFData} (h : IsRef J d₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ d' : AFData, d'.Smooth ∧ d'.mass = d₀.mass ∧ ballGap J d' d₀ < ε := /-impl-/ by
  obtain ⟨j, rfl⟩ : ∃ j, J = j+2 := ⟨J-2, by omega⟩
  obtain ⟨d, hd, hm, -, hk⟩ := smooth_pair h hJ hε
  exact ⟨d, hd, hm, hk⟩

end AFData

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
