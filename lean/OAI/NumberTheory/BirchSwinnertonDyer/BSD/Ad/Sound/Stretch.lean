module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip

/-!
# Collar geometry and Lipschitz regularity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Set Metric
variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {X : Type} [MetricSpace X] [Surface X]

variable {ι : Type} {H : Config X ι}

/-- A compact set has margin within any neighborhood. -/
lemma margin {Y : Type} [PseudoMetricSpace Y] {K U : Set Y}
    (hc : IsCompact K) (ho : IsOpen U) (h : K ⊆ U) :
    ∃ r > 0, ∀ z ∈ K, ∀ w, dist z w ≤ r → w ∈ U := by
  obtain ⟨δ,hδ,hs⟩ := hc.exists_thickening_subset_open ho h
  exact ⟨δ/2,half_pos hδ,fun z hz w hw =>
    hs (mem_thickening_iff.mpr ⟨z,hz,by rw [dist_comm]; exact hw.trans_lt (half_lt_self hδ)⟩)⟩

variable {t : ℝ}

lemma Depth.leg [Finite ι] [GoodMetric X] (ht : Depth H t) :
    ∃ C > 0, ∀ i, ∀ z ∈ ann t, ∀ w ∈ ann t,
      dist ((H.hole i).map z) ((H.hole i).map w) ≤ C * dist z w := by
  choose L hL using fun i => (ht.ann_hol i).lipschitz (ann.venue t).compact
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i => (L i : ℝ))
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun i _ hz _ hw =>
    ((hL i).dist_le_mul _ hz _ hw).trans
      (mul_le_mul_of_nonneg_right ((hC i).trans (le_max_left ..)) dist_nonneg)⟩

/-- Nearby any disk, write in its coordinates with control. -/
structure Buffer (H : Config X ι) (t C r : ℝ) : Prop where
  depth : Depth H t
  c : 0 < C
  pos : 0 < r

  chart (i : ι) (z : ℂ) (hz : ‖z‖ ≤ 1) (y : X)
      (h : dist ((H.hole i).map z) y ≤ r) :
    ∃ w, ‖w‖ ≤ Real.exp t ∧ (H.hole i).map w = y ∧
      dist z w ≤ C * dist ((H.hole i).map z) y

lemma Depth.buffer [Finite ι] [GoodMetric X] (ht : Depth H t) :
    ∃ C r, Buffer H t C r := by
  let p i := (H.hole i).map
  let D := closedBall (0:ℂ) (Real.exp t)
  let := Fintype.ofFinite ι
  have sub : closedBall (0:ℂ) 1 ⊆ ball 0 (Real.exp t) :=
    closedBall_subset_ball (Real.one_lt_exp_iff.mpr ht.pos)
  have r1 (i) := margin (H.hole i).compact_disk
    ((p i).isOpen_image isOpen_ball (ball_subset_closedBall.trans (ht.room.domain i)))
    (image_mono sub)
  choose δ hδ hh using r1
  obtain ⟨r,hr,hr'⟩ : ∃ r > 0, ∀ i, r ≤ δ i :=
    (eventually_mem_nhdsWithin.and (eventually_all.mpr
      (fun i => (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ≤ δ i from
        eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (hδ i)))))).exists
  have co (i) : IsCompact (p i '' D) :=
    (isCompact_closedBall ..).image_of_continuousOn
      (fun _ hz => ((p i).continuousAt (ht.room.domain i hz)).continuousWithinAt)
  have inv (i) : HolOn (p i).symm (p i '' D) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (p i).symm.holAt ((p i).map_source (ht.room.domain i hz))

  choose L hL using fun i => (inv i).lipschitz (co i)
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i => (L i : ℝ))
  refine ⟨max C 1,r,ht,lt_max_of_lt_right one_pos,hr,?_⟩
  intro i z hz y hy
  have hz' := mem_closedBall_zero_iff.mpr hz
  obtain ⟨w,hw,rfl⟩ := hh i _ ⟨z,hz',rfl⟩ y (hy.trans (hr' i))
  have zh : z ∈ D := ball_subset_closedBall (sub hz')
  have wh : w ∈ D := ball_subset_closedBall hw
  refine ⟨w,mem_closedBall_zero_iff.mp wh,rfl,?_⟩
  have h := (hL i).dist_le_mul _ (mem_image_of_mem _ zh) _ (mem_image_of_mem _ wh)
  rw [(p i).left_inv (ht.room.domain i zh),(p i).left_inv (ht.room.domain i wh)] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((hC i).trans (le_max_left ..)) dist_nonneg)

variable {C r : ℝ}

/-- A point near a circle has controlled annular coordinates. -/
lemma Buffer.edge (hb : Buffer H t C r) (i : ι) {x y : X} (hx : x ∈ (H.hole i).edge)
    {d : ℝ} (hd : dist x y ≤ d) (hr : d ≤ r) (hc : 2*C*d ≤ 1) :
    ∃ w, (H.hole i).map w = y ∧
      ‖w‖ ∈ Icc (Real.exp (-(2*C*d))) (Real.exp (2*C*d)) := by
  obtain ⟨z,hz,rfl⟩ := hx
  have z1 : ‖z‖ = 1 := by simpa using hz
  obtain ⟨w,-,he,h⟩ := hb.chart i z z1.le y (hd.trans hr)
  have hlo := (abs_norm_sub_norm_le z w).trans
    ((by rw [dist_eq_norm] : ‖z - w‖ ≤ dist z w).trans (h.trans
      (mul_le_mul_of_nonneg_left hd hb.c.le)))
  rw [abs_le,z1] at hlo
  have hd0 := mul_nonneg hb.c.le (dist_nonneg.trans hd)
  have h := Real.add_one_le_exp (2*C*d)
  refine ⟨w,he,?_,by linarith⟩
  rw [Real.exp_neg, inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hc)]

variable [Finite ι] [Nonempty ι] [CompactSpace X] [ConnectedSpace X]
variable {x : ι → Cloud e A} {u : X → Cloud e A} {D : ℝ}

omit [Finite ι] in
lemma data_nonneg (hx : ∀ i j, dist (x i) (x j) ≤ D) : 0 ≤ D :=
  dist_nonneg.trans (hx (Classical.arbitrary ι) (Classical.arbitrary ι))

lemma Track.disk_lip (hu : Track H x u) (hx : ∀ i j, dist (x i) (x j) ≤ D)
    (hb : Buffer H t C r) {z y : X} (hz : z ∉ H.free) (hd : dist z y ≤ r) :
    dist (u z) (u y) ≤ D/t * (C * dist z y) := by
  have hD := data_nonneg hx
  have ht := hb.depth.pos
  have hC := hb.c
  rw [H.mem_free] at hz
  push Not at hz
  obtain ⟨i,z,hz,rfl⟩ := hz
  rw [hu.disk i _ ⟨z,hz,rfl⟩,dist_comm]
  have hz' := mem_closedBall_zero_iff.mp hz
  obtain ⟨w,hw,rfl,h⟩ := hb.chart i z hz' y hd
  rcases le_total ‖w‖ 1 with hw' | hw'
  · rw [hu.disk i _ ⟨w,mem_closedBall_zero_iff.mpr hw',rfl⟩,dist_self]
    positivity
  refine (hu.radial hb.depth hx i w ⟨hw',hw⟩).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ h) (by positivity))
  rw [dist_comm,dist_eq_norm]
  exact (Real.log_le_sub_one_of_pos (by linarith)).trans
    ((sub_le_sub_left hz' _).trans (norm_sub_norm_le ..))

lemma Track.slide (hu : Track H x u) (hx : ∀ i j, dist (x i) (x j) ≤ D)
    (hb : Buffer H t C r) {φ : X → X} (hp : HolOn φ H.outside)
    {d : ℝ} (hd : ∀ z ∈ H.outside, dist z (φ z) ≤ d) (hr : d ≤ r) :
    ∀ z ∈ H.outside, dist (u z) (u (φ z)) ≤ D/t * (C*d) := by
  have hD := data_nonneg hx
  have ht := hb.depth.pos
  have hC := hb.c
  refine compact_max H.compact_outside H.outside_ne_univ
    (f:=fun z => dist (u z) (u (φ z)))
    (fun z hz => Tendsto.dist (hu.cont.continuousOn z hz)
      ((hu.cont.comp_continuousOn hp.continuousOn) z hz)) (fun z hz hl => ?_)
  have hlo : D/t * (C * dist z (φ z)) < dist (u z) (u (φ z)) := by
    refine lt_of_le_of_lt ?_ hl
    gcongr
    exact hd z hz
  have hi : z ∈ H.free := by
    by_contra h
    exact hlo.not_ge (hu.disk_lip hx hb h ((hd z hz).trans hr))
  have hj : φ z ∈ H.free := by
    by_contra h
    rw [dist_comm z,dist_comm (u z)] at hlo
    exact hlo.not_ge (hu.disk_lip hx hb h (by rw [dist_comm]; exact (hd z hz).trans hr))
  rw [← H.interior_outside] at hi hj
  exact ⟨mem_interior_iff_mem_nhds.mp hi,
    (hu.silk.comp_dist hu.silk (p:=id) holAt_id (hp z hz) hi hj).eq_of_max⟩

lemma Track.diam (hu : Track H x u) (hx : ∀ i j, dist (x i) (x j) ≤ D)
    (z w : X) : dist (u z) (u w) ≤ D :=
  hu.center_bound (fun i => by rw [dist_comm]; exact hu.center_bound (hx · i) w) z

/-- Global scalable Lipschitz estimate. -/
structure Stretch (H : Config X ι) (L : ℝ) : Prop where
  pos : 0 < L
  lip {e : Env} {A : Slot} [Live A] {x : ι → Cloud e A} {u}
    (hu : Track H x u) {D : ℝ} (hx : ∀ i j, dist (x i) (x j) ≤ D) (z w : X) :
    dist (u z) (u w) ≤ L * D * dist z w

lemma stretch [GoodMetric X] (slides : Note.Slides H) : ∃ L, Stretch H L := by
  obtain ⟨t,ht⟩ := exists_depth H
  obtain ⟨C,r,hb⟩ := ht.buffer
  obtain ⟨B,s,hs,h⟩ := slides
  let b := max 1 B
  have b1 : 1 ≤ b := le_max_left ..
  have bp : 0 < b := one_pos.trans_le b1
  let δ := min s (r/b)
  have dp : 0 < δ := lt_min hs (div_pos hb.pos bp)
  refine ⟨max (C*b/t) (1/δ),lt_max_of_lt_right (by positivity),?_⟩
  intro e A _ x u hu D hx z w
  have hD := data_nonneg hx
  have tp := ht.pos
  have Cpos := hb.c

  rcases le_or_gt δ (dist z w) with hd | hd
  · refine (hu.diam hx z w).trans ?_
    calc
      D = 1/δ * D * δ := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right ..
  have hr : b * dist z w ≤ r :=
    (le_div_iff₀' bp).mp (hd.le.trans (min_le_right ..))
  suffices h : dist (u z) (u w) ≤ D/t * (C * (b * dist z w)) by
    refine h.trans ?_
    rw [show D/t * (C * (b * dist z w)) = C*b/t * D * dist z w by ring]
    gcongr
    exact le_max_left ..
  by_cases hz : z ∈ H.free
  · obtain ⟨φ,hp,he,hφ⟩ := h z (H.free_subset hz) w
      (hd.trans_le (min_le_left ..))
    nth_rw 1 [← he]
    exact hu.slide hx hb hp (fun _ hi => (hφ _ hi).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg))
      hr z (H.free_subset hz)
  · have db : dist z w ≤ b * dist z w := le_mul_of_one_le_left dist_nonneg b1
    refine (hu.disk_lip hx hb hz (db.trans hr)).trans ?_
    gcongr

/-- Angular Lipschitz with linear depth factor. -/
structure Swing (H : Config X ι) (t J : ℝ) : Prop where
  depth : Depth H t
  pos : 0 < J
  angular {e : Env} {A : Slot} [Live A] {x : ι → Cloud e A} {u}
    (hu : Track H x u) {D : ℝ} (hx : ∀ i j, dist (x i) (x j) ≤ D)
    (i : ι) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (θ y : ℝ) :
    dist (u ((H.hole i).ring s (θ+y))) (u ((H.hole i).ring s θ))
      ≤ J * D * s * |y|

omit [CompactSpace X] [ConnectedSpace X] in
lemma Stretch.swing [GoodMetric X] {L : ℝ} (hl : Stretch H L)
    (ht : Depth H t) : ∃ J, Swing H t J := by
  obtain ⟨C,hC,leg⟩ := ht.leg
  have hL := hl.pos
  have tp := ht.pos
  let J := L*C*Real.exp t * 2/t
  refine ⟨J, ht, by unfold J; positivity, ?_⟩
  intro e A _ x u hu D hx i s hs hst θ y
  let r := Complex.exp (y * Complex.I)
  have nr : ‖r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have nr' : ‖r - 1‖ ≤ 2 * |y| := by
    by_cases h : |y| ≤ 1
    · simpa using Complex.norm_exp_sub_one_le (x:=y * Complex.I) (by simpa)
    · linarith [norm_sub_le r 1,norm_one (α:=ℂ)]
  let f (z : ℂ) := z*r
  have nf z : ‖f z‖ = ‖z‖ := by simp [f,nr]

  have mf : MapsTo f (ann t) (ann t) := fun _ hz => by simpa [ann,nf] using hz
  have hol : HolOn f (ann t) := fun _ _ => holAt_complex.mpr (by unfold f; fun_prop)
  have silk := hu.collar ht i
  have silkr := silk.pull (ann.venue t) hol.continuousOn (hol.mono interior_subset) mf
    (fun _ hz => by simpa [ann.inner,nf] using hz)
  unfold Hole.ring
  rw [show circleMap 0 (Real.exp s) (θ+y) = f (circleMap 0 (Real.exp s) θ) by
      simp [f,r,circleMap,add_mul,Complex.exp_add,mul_assoc]]
  refine (ann.linear_dist (s:=J*D*|y|) silkr silk
    (fun z hz => by simp [hu.at_one i z hz, hu.at_one i (f z) ((nf z).trans hz)])
    ?_ _ (ann_circle hs hst θ)).trans ?_
  · intro z hz
    have hd : z ∈ ann t := ⟨by rw [hz]; exact Real.one_le_exp tp.le,hz.le⟩
    have d : dist (f z) z ≤ Real.exp t * (2 * |y|) := by
      rw [dist_eq_norm,show f z - z = z*(r-1) by unfold f; ring,norm_mul,hz]
      gcongr
    have hD := data_nonneg hx
    refine (hl.lip hu hx _ _).trans ?_
    rw [show J * D * |y| * t = L * D * (C * (Real.exp t * (2*|y|))) by
      unfold J; field_simp]
    gcongr
    exact (leg i _ (mf hd) _ hd).trans (by gcongr)
  · rw [norm_circleMap_zero,abs_of_pos (Real.exp_pos _),Real.log_exp]
    exact le_of_eq (by ring)

end BSD.Ad.Sound


/-! ## Vertical collar control -/
namespace BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Set Metric
variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {X : Type} [MetricSpace X] [Surface X]

variable {ι : Type} {H : Config X ι}

open CAT

def strip (t : ℝ) := {z : ℂ | z.re ∈ Icc 0 t ∧ |z.im| ≤ 1}

namespace strip
open scoped Complex
variable {t : ℝ} {z : ℂ}

lemma prod (t : ℝ) : strip t = Icc 0 t ×ℂ Icc (-1) 1 := by
  ext; simp [strip,abs_le]
  rfl

lemma venue (t : ℝ) : Venue (strip t) := by
  constructor
  · rw [prod]
    exact isCompact_Icc.reProdIm isCompact_Icc
  intro h
  have : (-1:ℂ) ∈ strip t := h.symm ▸ mem_univ _
  have := this.1.1
  norm_num at this

lemma inner : z ∈ interior (strip t) ↔ z.re ∈ Ioo 0 t ∧ |z.im| < 1 := by
  rw [prod,Complex.interior_reProdIm]
  simp [abs_lt]
  rfl

lemma edge (hz : z ∈ frontier (strip t)) :
    z ∈ strip t ∧ (z.re = 0 ∨ z.re = t ∨ |z.im| = 1) := by
  obtain ⟨hm,hi⟩ := hz
  rw [(venue t).compact.isClosed.closure_eq] at hm
  refine ⟨hm, ?_⟩
  by_contra! h
  exact hi (inner.mpr ⟨⟨hm.1.1.lt_of_ne h.1.symm,hm.1.2.lt_of_ne h.2.1⟩,
    hm.2.lt_of_ne h.2.2⟩)

def roof (t : ℝ) (z : ℂ) : ℝ := 2*t*z.re - (z^2).re

lemma roof_glint (t : ℝ) : Glint (strip t) (roof t) :=
  ((Glint.real (f:=id) (fun _ _ => holAt_id)).mul (2*t)).sub
    (Glint.real (f:=fun z => z^2) (fun _ _ => holAt_id.fun_pow 2))

lemma roof_lower (hz : z ∈ strip t) :
    t * z.re + z.im^2 ≤ roof t z := by
  simp [roof,pow_two]
  nlinarith [hz.1.1,hz.1.2]

/-- A strip subharmonic estimate. -/
lemma estimate {f : ℂ → ℝ} (hc : ContinuousOn f (strip t))
    (hs : SubOn f (interior (strip t)))
    {D : ℝ} (hD : 0 ≤ D)
    (zero : ∀ z ∈ strip t, z.re = 0 → f z ≤ 0)
    (side : ∀ z ∈ strip t, z.re = t → f z ≤ D*t*|z.im|)
    (coarse : ∀ z ∈ strip t, f z ≤ D)
    {r : ℝ} (hr : r ∈ Icc 0 t) :
    f r ≤ D*(2*t*r) := by
  have g := (roof_glint t).mul D
  have hp := (hs.sub g.harm).le_of_frontier (hc.sub g.cont)
    (venue t).compact (venue t).proper (M:=0)
  have hw : (r:ℂ) ∈ strip t := ⟨hr,by simp⟩
  refine (sub_nonpos.mp (hp ?_ r hw)).trans
    (mul_le_mul_of_nonneg_left ?_ hD)
  · intro z hz
    refine sub_nonpos.mpr ?_
    obtain ⟨hm,h⟩ := edge hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (roof_lower hm) hD)
    rcases h with h|h|h
    · rw [h,mul_zero,zero_add]
      exact (zero z hm h).trans (by positivity)

    · refine (side z hm h).trans ?_
      rw [mul_assoc,h, ← sq_abs z.im]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t - |z.im|)]) hD
    · rw [← sq_abs z.im,h,one_pow]
      exact (coarse z hm).trans (le_mul_of_one_le_right hD (le_add_of_nonneg_left
        (mul_nonneg (hr.1.trans hr.2) hm.1.1)))
  · simp [roof,pow_two,mul_self_nonneg]

def wind (θ : ℝ) (z : ℂ) : ℂ := Complex.exp (z + θ * Complex.I)

lemma hol_wind (θ : ℝ) : HolOn (wind θ) (strip t) :=
  fun _ _ => holAt_complex.mpr (by unfold wind; fun_prop)

lemma norm_wind (θ : ℝ) (z : ℂ) : ‖wind θ z‖ = Real.exp z.re := by
  simp [wind, Complex.norm_exp]

lemma wind_eq (θ : ℝ) (z : ℂ) :
    wind θ z = circleMap 0 (Real.exp z.re) (θ + z.im) := by
  simp only [wind,circleMap,zero_add,Complex.ofReal_exp,Complex.ofReal_add,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [add_comm]

end strip

/-- Second order vertical estimate. -/
structure Vertical (H : Config X ι) (δ C : ℝ) : Prop where
  depth : Depth H δ
  pos : 0 < C
  bend {e : Env} {A : Slot} [Live A] {x : ι → Cloud e A} {u}
    (hu : Track H x u) {D : ℝ} (hx : ∀ i j, dist (x i) (x j) ≤ D)
    (i : ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) (htδ : t ≤ δ) (θ : ℝ) :
    dist (u ((H.hole i).ring s θ)) (mix (s/t) (x i) (u ((H.hole i).ring t θ)))
      ≤ C * D * s * t

open strip in
lemma Swing.vertical [Finite ι] [Nonempty ι] [CompactSpace X] [ConnectedSpace X]
    {δ J : ℝ} (h : Swing H δ J) : Vertical H δ (2 * (J + 1)) := by
  have jp := h.pos
  refine ⟨h.depth,by positivity, ?_⟩
  intro e A _ x u hu D hx i s t hs hst ht htδ θ
  have hD := data_nonneg hx
  have silk := hu.collar (h.depth.mono ht htδ) i
  let U z := u ((H.hole i).map (wind θ z))
  have hU : Silk (strip t) U := by
    apply silk.pull (strip.venue _) (hol_wind θ).continuousOn
      ((hol_wind θ).mono interior_subset)
    · intro z hz
      simpa [ann,norm_wind] using hz.1
    · intro z hz
      simpa [ann.inner,norm_wind] using (inner.mp hz).1
  let T (z : ℂ) := t⁻¹ * z.re

  have hT : Glint (strip t) T :=
    (Glint.real (f:=id) (fun _ _ => holAt_id)).mul _
  have m : MapsTo T (strip t) (Icc 0 1) := by
    intro z hz
    refine ⟨mul_nonneg (by positivity) hz.1.1, ?_⟩
    dsimp [T]
    rw [← div_eq_inv_mul,div_le_one ht]
    exact hz.1.2
  let b := u ((H.hole i).ring t θ)
  let f z := dist (U z) (mix (T z) (x i) b)
  have hs : f s ≤ ((J+1)*D) * (2*t*s) := by
    refine estimate (fun z hz => Tendsto.dist (hU.cont z hz)
      (Filter.Tendsto.catMix (hT.cont z hz) tendsto_const_nhds tendsto_const_nhds))
      (hU.subOn_mix hT m (x i) b) (by positivity) ?_ ?_ ?_ ⟨hs,hst⟩
    · intro z _ hz
      have : U z = x i := hu.at_one i _ (by simp [norm_wind,hz])
      simp [T,hz,this]
    · intro z _ hz
      have uz : U z = u ((H.hole i).ring t (θ+z.im)) := by simp [U,wind_eq,hz,Hole.ring]
      dsimp [T]
      rw [uz,hz,inv_mul_cancel₀ ht.ne', mix_one]
      refine (h.angular hu hx i ht.le htδ θ z.im).trans ?_
      gcongr
      simp

    · intro z hz
      have h1 : dist (U z) (x i) ≤ D := hu.center_bound (hx · i) _
      have h2 : dist (U z) b ≤ D := hu.diam hx _ _
      have tz := (m hz).1
      have tz' := (m hz).2
      refine (dist_mix_le (m hz) ..).trans ?_
      nlinarith
  have us : U s = u ((H.hole i).ring s θ) := by simp [U,wind_eq,Hole.ring]
  dsimp only [f,T,Complex.ofReal_re] at hs
  rw [us,← div_eq_inv_mul] at hs
  exact hs.trans (le_of_eq (by ring))

lemma vertical [Finite ι] [Nonempty ι] [CompactSpace X] [ConnectedSpace X] [GoodMetric X]
    (slides : Note.Slides H) {δ : ℝ} (hδ : Depth H δ) : ∃ C, Vertical H δ C := by
  obtain ⟨L,hL⟩ := stretch slides
  obtain ⟨J,hJ⟩ := hL.swing hδ
  exact ⟨_,hJ.vertical⟩

end BSD.Ad.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
