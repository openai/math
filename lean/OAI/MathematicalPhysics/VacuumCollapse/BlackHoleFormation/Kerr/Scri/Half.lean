module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.StampAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Bondi
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JBound.JBoundSegment

/-!
# Criteria for marking the two ends
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Gluing criterion for a marked scri

To graft the two halves it suffices to certify local ambient germs and
per-cut estimates. `Across` packages the latter so it works both at the
actual scale and after zooming the wedge; importantly its cut bound
only involves pullback to the cut.
-/

section
open SmoothBranching.Extensions

open _root_.Filter MeasureTheory SmoothBranching.Coord
open scoped Topology _root_.ContDiff

variable {g f : V 4 → Mat 4 4} {z : V 4} {n : V 3} {t : ℝ}

lemma face_cd (hn : n ≠ 0) (t : ℝ) {j : ℕ∞ω} :
    ContDiffAt ℝ j (fun m => face (t, m)) n :=
  (contDiffAt_face hn).comp (f := fun m => (t, m)) n
    (contDiffAt_const.prodMk contDiffAt_id)

lemma face_ang (hz : x z = 0) :
    face (z 0, ang z) = z :=
  (congrArg (polar (z 0) 0) (dir_eq (rad_ang (hz.trans_lt zero_lt_two)))).trans
    (by rw [← hz, polar_repr])

lemma face_dir (t : ℝ) (n : V 3) : face (t, dir n) = face (t, n) :=
  congrArg (polar t 0) (dir_dir n)

def tangentMap (n : V 3) := fderiv ℝ (fun m => face (0, m)) n

lemma tangent_cont (hn : n ≠ 0) : ContinuousAt tangentMap n :=
  ((face_cd hn 0).fderiv_right (m := 0) le_rfl).continuousAt

lemma face_add (t : ℝ) (n : V 3) : face (t, n) = face (0, n) + tx t 0 := by
  unfold face polar
  rw [← tx_add, add_zero, zero_add]

lemma face_der (t : ℝ) (n : V 3) : fderiv ℝ (fun m => face (t, m)) n = tangentMap n := by
  rw [funext (face_add t), fderiv_add_const, tangentMap]

lemma cut_eq (g : V 4 → Mat 4 4) (t : ℝ) (n v w : V 3) :
    cut g t n v w = bil (surface g t n) (tangentMap n v) (tangentMap n w) := by
  rw [cut, induced, face_der, surface]

lemma cut_congr (he : f (face (t, n)) = g (face (t, n))) (v w : V 3) :
    cut f t n v w = cut g t n v w := by
  rw [cut, cut, induced, induced, he]

/-- Estimates on a cut. C for the metric restriction (represent it by
a bounded matrix on ambient spacetime), b for the wind; the latter
rescales, the former does not. -/
structure Across (g : V 4 → Mat 4 4) (t C b : ℝ) : Prop where
  lor {n : V 3} : n ≠ 0 → Lorentz (g (face (t, n)))
  rate {n : V 3} : n ≠ 0 → normal g (face (t, n)) 0 ∈ Ioo 0 2
  repr {n : V 3} : n ≠ 0 → ∃ A : Mat 4 4, ‖A‖ ≤ C ∧
    ∀ v w, cut g t n v w = bil A (tangentMap n v) (tangentMap n w)
  bound (n : V 3) : rad n = 1 → JBound 4 (fun m => wind g (t, m)) n b

structure RegularGerm (g : V 4 → Mat 4 4) (z : V 4) : Prop where
  co : Co 6 100 g z
  symm : ∀ᶠ w in 𝓝 z, (g w).IsSymm
  vac : RicciNear g z

structure Half (g : V 4 → Mat 4 4) (J : Set ℝ) : Prop where
  germ {z : V 4} : x z = 0 → z 0 ∈ J → RegularGerm g z
  estimates : ∃ C, ∃ β : ℝ → ℝ, ContinuousOn β J ∧
    (∀ t ∈ J, Across g t C (β t)) ∧
    ∀ a ∈ J, ∀ b ∈ J, (∫ t in uIcc a b, β t) ≤ allowance

lemma Across.congr {C b} (h : Across g t C b)
    (he : ∀ {n : V 3}, n ≠ 0 → f (face (t, n)) = g (face (t, n))) :
    Across f t C b where
  lor hn := by rw [he hn]; exact h.lor hn
  rate hn := by rw [normal_congr (he hn)]; exact h.rate hn
  repr hn := by
    obtain ⟨A, ha, hc⟩ := h.repr hn
    exact ⟨A, ha, fun v w => (cut_congr (he hn) v w).trans (hc v w)⟩
  bound n hn := (h.bound n hn).congr
    ((eventually_ne_nhds (ne_of_unit hn)).mono fun _ hm => wind_congr (he hm))

variable {J : Set ℝ}

lemma Half.congr (h : Half g J) (he : ∀ z, x z = 0 → z 0 ∈ J → f =ᶠ[𝓝 z] g) :
    Half f J where
  germ hz ht :=
    let e := he _ hz ht
    let hg := h.germ hz ht
    ⟨hg.co.congr e, (e.and hg.symm).mono (fun _ h => h.1.symm ▸ h.2),
      hg.vac.congr (e.mono fun _ h _ => h)⟩
  estimates := by
    obtain ⟨C, β, hβ, ha, hi⟩ := h.estimates
    exact ⟨C, β, hβ, fun t ht => (ha t ht).congr fun hn =>
      (he (face (t, _)) (x_face hn) ht).eq_of_nhds, hi⟩

lemma CutLimit.congr (h : CutLimit g)
    (he : ∀ z, x z = 0 → 0 ≤ z 0 → f =ᶠ[𝓝 z] g) :
    CutLimit f := by
  intro ι l t a n hn ht ha
  have e : ∀ᶠ i in l, g (face (t i, a i)) = f (face (t i, a i)) := by
    filter_upwards [ha.eventually (eventually_ne_nhds hn), ht.eventually (eventually_ge_atTop 0)]
      with i ha ht
    exact (he (face (t i, a i)) (x_face ha) ht).eq_of_nhds.symm
  obtain ⟨hr, hc⟩ := h hn ht ha
  exact ⟨hr.congr' (e.mono fun _ h => congrFun (normal_congr h) 0),
    fun hv hw => (hc hv hw).congr' (e.mono fun _ h => cut_congr h _ _)⟩

lemma Half.breeze (h : Half g J) : Breeze g J :=
  let ⟨_, β, hβ, ha, hi⟩ := h.estimates
  ⟨β, hβ, fun t ht => (ha t ht).bound, hi⟩

lemma Half.cut_bound (h : Half g J) : CutBound g J := by
  obtain ⟨C, _, _, ha, _⟩ := h.estimates
  intro r hr B
  let K := {n : V 3 | rad n = r} ×ˢ Metric.closedBall (0 : V 3) B ×ˢ
    Metric.closedBall (0 : Mat 4 4) C
  have hc : IsCompact K :=
    (isCompact_rad_eq _).prod ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  have hf : ContinuousOn (fun p => bil p.2.2 (tangentMap p.1 p.2.1) (tangentMap p.1 p.2.1)) K := by
    intro p hp
    have ht := ((tangent_cont (rad_pos_iff.mp (hr.trans_eq hp.1.symm))).comp
      (continuousAt_fst (p := p))).clm_apply continuousAt_snd.fst
    exact (continuousAt_snd.snd.bil ht ht).continuousWithinAt
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨D, fun t ht n v hn hv => ?_⟩
  obtain ⟨A, ha, he⟩ := (ha t ht).repr (rad_pos_iff.mp (hr.trans_eq hn.symm))
  exact (he v v).trans_le ((le_abs_self _).trans (hD (n, v, A) ⟨hn,
    Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hv),
    Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le ha)⟩))

lemma Half.at_face (h : Half g J) (hz : x z = 0) (ht : z 0 ∈ J) :
    RegularGerm g z ∧ Lorentz (g z) ∧ normal g z 0 ∈ Ioo 0 2 := by
  refine ⟨h.germ hz ht, ?_⟩
  obtain ⟨_, _, _, ha, _⟩ := h.estimates
  rw [← face_ang hz]
  have hn := ne_of_unit (rad_ang (hz.trans_lt zero_lt_two))
  exact ⟨(ha _ ht).lor hn, (ha _ ht).rate hn⟩

lemma stampable_two (he : Half g (Iic 0)) (hl : Half g (Ici 0)) (hc : CutLimit g) :
    Stampable g := by
  have hz {z : V 4} (hx : x z = 0) :=
    (le_total (z 0) 0).elim (he.at_face hx) (hl.at_face hx)
  have hd {z : V 4} (hx : x z = 0) := (hz hx).2.1.det_ne
  have hp {z : V 4} (hx : x z = 0) : Pure g z :=
    pure_of_vacuum (hz hx).1.co (by decide) (by decide) hx
      (hz hx).1.symm (hd hx) (hz hx).1.vac
  have ha : Air 6 100 g univ :=
    ⟨by decide, by decide, ⟨50, rfl⟩, ordConnected_univ,
      fun _ hx => (hz hx).1.co, fun _ => hd, fun _ hx => (hz hx).2.2.1,
      fun _ hx => (hp hx).null⟩
  refine stampable_of_markable ⟨⟨ha, he.breeze, hl.breeze⟩,
    fun hx => ⟨(hz hx).1.co.base, (hz hx).1.symm, hd hx⟩,
    @hp, fun hx => (hz hx).2.2.2.le, ?_, hc⟩ (fun _ hx =>
      (hz hx).1.symm.mp ((hz hx).1.co.base.continuousAt.eventually
        (hz hx).2.1.eventually_symm))
  intro r hr B
  obtain ⟨C, hC⟩ := he.cut_bound r hr B
  obtain ⟨D, hD⟩ := hl.cut_bound r hr B
  exact ⟨max C D, fun t _ n v hn hv => (le_total t 0).elim
    (fun ht => le_max_of_le_left (hC t ht n v hn hv))
    (fun ht => le_max_of_le_right (hD t ht n v hn hv))⟩

end

/-!
## Angular winds of perturbations

Both ends have models (a compact parameter family) with exactly zero
angular velocity. A small tangential jet error on the cut thus gives
proportionately small angular winds, while preserving signature and the
rate bounds. This elementary perturbation lemma is used at unit scale
on the late end and rescaled on the early end.
-/

section

open Filter
open scoped Topology

local notation "Metrics" => V 4 → Mat 4 4

variable {g : Metrics} {n : V 3} {t : ℝ}

private lemma xzero (hn : n ≠ 0) (t : ℝ) : x (face (t, n)) = 0 := x_face hn

private lemma small (hn : n ≠ 0) (t : ℝ) : x (face (t, n)) < 2 :=
  (xzero hn t).trans_lt zero_lt_two

private lemma angle (hn : n ≠ 0) (t : ℝ) : ang (face (t, n)) = dir n := ang_face hn

private lemma vertical (hn : n ≠ 0) (h : normal g (face (t, n)) = tx 1 0) :
    wind g (t, n) = 0 := by
  change rad n • fderiv ℝ ang (face (t, n)) (gen g (face (t, n))) = 0
  rw [gen, h, tx_zero, inv_one, one_smul, fderiv_ang (small hn t), sp_tx]
  simp

lemma normal_surface_eq (hn : n ≠ 0) (g : Metrics) (t : ℝ) :
    normalMap (face (0, n), surface g t n) = normal g (face (t, n)) := by
  have he : (fun i => pd i x (face (0, n))) = (fun i => pd i x (face (t, n))) := by
    funext i
    rw [pd, pd, fderiv_x (small hn _), fderiv_x (small hn _), angle hn, angle hn]
  exact congrArg ((surface g t n)⁻¹ *ᵥ ·) he

private lemma wind_eq (hn : n ≠ 0) (g : Metrics) (t : ℝ) :
    windMap ((0, n), surface g t n) = wind g (t, n) := by
  let v := normalMap (face (0, n), surface g t n)
  change rad n • fderiv ℝ ang (face (0, n)) ((v 0)⁻¹ • v) =
    rad n • fderiv ℝ ang (face (t, n)) (gen g (face (t, n)))
  unfold v
  rw [gen, normal_surface_eq hn, fderiv_ang (small hn _), fderiv_ang (small hn _),
    xzero hn, xzero hn, angle hn, angle hn]

structure Still (K : Set (V 4)) (m : V 4 → Metrics) : Prop where
  compact : IsCompact K
  smooth {p : V 4} {n : V 3} : p ∈ K → n ≠ 0 →
    ContDiffAt ℝ 5 (fun q => surface (m q.1) 0 q.2) (p, n)
  lor {p : V 4} {n : V 3} : p ∈ K → n ≠ 0 → Lorentz (surface (m p) 0 n)
  vertical {p : V 4} {n : V 3} : p ∈ K → n ≠ 0 → normal (m p) (face (0, n)) = tx 1 0

variable {K : Set (V 4)} {m : V 4 → Metrics} {p : V 4}

/-- Parameters: perturbation, model label, angle. -/
private abbrev Params := Mat 4 4 × V 4 × V 3
private def mixed (m : V 4 → Metrics) (q : Params) := q.1 + surface (m q.2.1) 0 q.2.2
private def gust (m : V 4 → Metrics) (q : Params) := windMap ((0, q.2.2), mixed m q)

private structure Favorable (n : V 3) (A : Mat 4 4) : Prop where
  lor : A.IsSymm → Lorentz A
  rate : normalMap (face (0, n), A) 0 ∈ Ioo 0 2

private structure Zone (m : V 4 → Metrics) (q : Params) : Prop where
  smooth : ContDiffAt ℝ 5 (mixed m) q
  sig : Favorable q.2.2 (mixed m q)
  wind : ContDiffAt ℝ 5 (gust m) q

private lemma zone (h : Still K m) (hp : p ∈ K) (hn : n ≠ 0) :
    ∀ᶠ q in 𝓝 ((0, p, n) : Params), Zone m q := by
  let z : Params := (0, p, n)
  have ha : ContDiffAt ℝ 5 (mixed m) z :=
    contDiffAt_fst.add ((h.smooth hp hn).comp z contDiffAt_snd)
  have e : mixed m z = surface (m p) 0 n := zero_add _
  have hl : Lorentz (mixed m z) := e.symm ▸ h.lor hp hn
  have hr : normalMap (face (0, n), mixed m z) 0 = 1 := by
    rw [e, normal_surface_eq hn, h.vertical hp hn, tx_zero]
  have hw : ContDiffAt ℝ 5 (gust m) z :=
    (contDiffAt_windMap (p := (0, n)) hn hl.det_ne (hr.symm ▸ one_ne_zero)).comp z
      ((contDiffAt_const.prodMk contDiffAt_snd.snd).prodMk ha)
  have hd := (contDiffAt_normalMap (small hn 0) hl.det_ne).comp z
      (f := fun q : Params => (face (0, q.2.2), mixed m q))
      (((face_cd hn 0).comp (f := fun q : Params => q.2.2) z contDiffAt_snd.snd).prodMk ha)
  have hz := (contDiffAt_pi.mp hd 0).continuousAt.eventually
    (show ∀ᶠ r in 𝓝 (normalMap (face (0, n), mixed m z) 0), r ∈ Ioo 0 2 by
      rw [hr]; exact Ioo_mem_nhds zero_lt_one one_lt_two)
  filter_upwards [ha.eventually (by decide), ha.continuousAt.eventually hl.eventually_symm,
    hz, hw.eventually (by decide)] with q ha hl hz hw
  exact ⟨ha, ⟨hl, hz⟩, hw⟩

private structure Tube (K : Set (V 4)) (m : V 4 → Metrics) (δ C B : ℝ) : Prop where
  le : δ ≤ 1
  all {p : V 4} {n : V 3} {Δ : Mat 4 4} : p ∈ K → rad n = 1 → ‖Δ‖ ≤ δ →
    ‖mixed m (Δ, p, n)‖ ≤ C ∧ Favorable n (mixed m (Δ, p, n)) ∧ JBound 5 (gust m) (Δ, p, n) B

private lemma tube (h : Still K m) :
    ∃ δ > 0, ∃ C, ∃ B > 0, Tube K m δ C B := by
  let S := K ×ˢ {n : V 3 | rad n = 1}
  have hc : IsCompact S := h.compact.prod (isCompact_rad_eq _)
  have : ∀ᶠ Δ in 𝓝 0, ∀ y ∈ S, Zone m (Δ, y) :=
    hc.eventually_forall_of_forall_eventually (fun y hy => zone h hy.1 (ne_of_unit hy.2))
  obtain ⟨r, hr, hz⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp this
  let R := Metric.closedBall (0 : Mat 4 4) r ×ˢ S
  have hc' : IsCompact R := (isCompact_closedBall ..).prod hc
  have hz' : ∀ q ∈ R, Zone m q := fun _ hq => hz hq.1 _ hq.2
  obtain ⟨C, hC⟩ := hc'.exists_bound_of_continuousOn
    (fun q hq => (hz' q hq).smooth.continuousAt.continuousWithinAt)
  obtain ⟨B, hB, hj⟩ := JBound.exists_bound (k := 5) hc' (fun q hq => (hz' q hq).wind)
  refine ⟨min r 1, lt_min hr zero_lt_one, C, B, hB, min_le_right .., ?_⟩
  intro p n Δ hp hn hΔ
  have hm : (Δ, p, n) ∈ R :=
    ⟨Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (le_min_iff.mp hΔ).1), hp, hn⟩
  exact ⟨hC _ hm, (hz' _ hm).sig, hj _ hm⟩

variable {δ C B b : ℝ}

private lemma jbzero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hb : 0 ≤ b) : JBound 4 (fun _ => (0 : F)) n b :=
  (JBound.const 0).mono ((norm_zero).trans_le hb)

private lemma centered {d : V 3 → Mat 4 4} (h : JBound 4 d n 1) (p : V 4) :
    JBound 4 (fun w => (d w, p, w) - (0, p, n)) n 1 :=
  (h.prodMk ((jbzero zero_le_one (F := V 4)).prodMk JBound.subtract)).congr
    (.of_forall fun _ => Prod.ext (sub_zero _) (Prod.ext (sub_self _) rfl))

private lemma gust_bound (h : Tube K m δ C B) (hp : p ∈ K) (hn : rad n = 1)
    {d : V 3 → Mat 4 4} (hd : JBound 4 d n b) (hb : b ≤ δ) :
    JBound 4 (fun w => gust m (d w, p, w) - gust m (0, p, w)) n
      (2^4 * (jetFactor 4 1 * B) * b) := by
  refine JBound.seg_difference (H := gust m) (f := fun w => (0, p, w)) (g := fun w => (d w, p, w))
    (centered (jbzero zero_le_one) p) (centered (hd.mono (hb.trans h.le)) p) ?_ ?_
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨s, hs, rfl⟩
    rw [AffineMap.lineMap_apply_module']
    have he : s • ((d n, p, n) - (0, p, n)) + (0, p, n) = (s • d n, p, n) := by
      simp [Prod.mk_sub_mk]
    rw [he]
    exact (h.all hp hn (by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hd.val.trans hb))).2.2
  · exact (hd.prodMk (jbzero hd.nonneg (F := V 4 × V 3))).congr
      (.of_forall fun _ => Prod.ext (sub_zero _) (sub_self _))

lemma Still.perturb (h : Still K m) :
    ∃ δ > 0, ∃ C, ∃ L > 0, ∀ {p} {g : Metrics} {t b}, p ∈ K → b ≤ δ →
      (∀ n, rad n = 1 → (g (face (t, n))).IsSymm) →
      (∀ n, rad n = 1 → JBound 4 (surface g t - surface (m p) 0) n b) →
      Across g t C (L*b) := by
  obtain ⟨δ, hδ, C, B, hB, hT⟩ := tube h
  refine ⟨δ, hδ, C, _, mul_pos (show 0 < (2:ℝ)^4 by norm_num)
    (mul_pos (jetFactor_pos 4 1) hB), ?_⟩
  intro p g t b hp hb symm hd
  let d := surface g t - surface (m p) 0
  have hm (n : V 3) : mixed m (d n, p, n) = surface g t n := sub_add_cancel ..
  have hpoint {n : V 3} (hn : rad n = 1) :
      ‖g (face (t, n))‖ ≤ C ∧ Lorentz (g (face (t, n))) ∧
        normal g (face (t, n)) 0 ∈ Ioo 0 2 := by
    have := hT.all hp hn (Δ := d n) ((hd n hn).val.trans hb)
    rw [hm] at this
    rw [← normal_surface_eq (ne_of_unit hn)]
    exact ⟨this.1, this.2.1.lor (symm n hn), this.2.1.rate⟩
  have hu {n : V 3} (hn : n ≠ 0) := (face_dir t n) ▸ hpoint (rad_dir hn)
  refine ⟨fun hn => (hu hn).2.1, fun hn => (hu hn).2.2,
    fun hn => ⟨_, (hu hn).1, cut_eq g t _⟩, fun n hn => ?_⟩
  refine (gust_bound hT hp hn (d := d) (hd n hn) hb).congr ?_
  filter_upwards [eventually_ne_nhds (ne_of_unit hn)] with w hw
  have e : mixed m (0, p, w) = surface (m p) 0 w := zero_add _
  rw [gust, gust, hm, e, wind_eq hw, wind_eq hw, Scri.vertical hw (h.vertical hp hw), sub_zero]

lemma surface_estimate_unit (hn : rad n = 1)
    {f : Metrics} {A : ℝ} (hf0 : surface f t = surface f 0)
    (hg : Co 6 100 g (face (t, n))) (hf : Co 6 100 f (face (t, n)))
    (h : ∀ᶠ w in 𝓝 (face (t, n)), w 0 = t → 0 < x w →
      ContDiffAt ℝ 6 (g - f) w ∧ bnorm 6 (g - f) w ≤ A) :
    JBound 4 (surface g t - surface f 0) n A := by
  rw [← hf0]
  refine ((surface_estimate (p := (t, n)) (by decide) ⟨50, rfl⟩
    (ne_of_unit hn) hg hf h).of_le (by decide)).mono ?_
  simp [angleCost, hn]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
