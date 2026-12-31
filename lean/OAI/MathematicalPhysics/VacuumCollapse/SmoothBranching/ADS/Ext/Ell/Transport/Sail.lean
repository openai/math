module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Span
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Porous
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Rig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom

/-!
# Transport in zoom

Contents:
* The vertical operator (both background and nominal metrics)
* Path operator except for sliding motions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false
public section
noncomputable section
open scoped Extensions.Matrix

/-!
## Vertical stress at zoom

Use one operator on the band, retaining support in the hull of **any**
terminal subregion. Estimate pointwise from upstream forces. This is
the vertical operator for the Schwarzschild background metric.
-/

section
open EE.Spot Ultra ZoomCalc Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff unitInterval Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Zoom]

section
open AxK
variable [AxK.Theory]

theorem hull_fill {D : Hy (Set (V 4))} (hd : Ev (Terminal D))
    {x y} (hy : y ∈ hull D) (hr : srad x = srad y) (hh : |x 3| ≤ |y 3|) :
    x ∈ hull D := by
  obtain ⟨xr, rx⟩ := exists_reads x
  obtain ⟨yr, ry, hy⟩ := hy
  have rr := model_srad (Set.mem_univ _) ry
  rw [← hr] at rr
  have rc := model_cylrad (Set.mem_univ _) rx
  have h1 : Ev (2 ≤ Ax.srad yr ∧ |yr 3| ≤ 1) :=
    (hd.and hy).mono fun h =>
      ⟨le_trans (by norm_num) (h.1.radial _ h.2).1, (h.1.low _ h.2).trans (by norm_num)⟩
  have e : srad x ^ 2 - x 3 ^ 2 = cylrad x ^ 2 := by rw [srad_sq', add_sub_cancel_right]
  have hp : 0 < cylrad x := by
    have h1' : (2:K) ≤ srad x := (Reads.ofNat 2).le rr (h1.mono fun h => h.1)
    have h2 : |x 3| ≤ 1 := hh.trans ((ry 3).abs.le .one (h1.mono fun h => h.2))
    exact (cylrad_nonneg _).lt_of_ne fun hz => by
      have : x 3 ^ 2 < srad x ^ 2 := sq_lt_sq.mpr (by
        exact h2.trans_lt (lt_of_lt_of_le (by norm_num) (h1'.trans (le_abs_self _))))
      rw [← hz] at e
      exact (sub_pos.mpr this).ne' (by simpa using e)
  let z : Hy ℝ := max (-|yr 3|) (min (xr 3) |yr 3|)
  have rz : Reads (x 3) z := by
    obtain ⟨hl, hu⟩ := abs_le.mp hh
    simpa only [min_eq_left hu, max_eq_right hl] using
      (ry 3).abs.neg.max ((rx 3).min (ry 3).abs)
  let s : Hy ℝ := √(Ax.srad yr ^ 2 - z^2) / Ax.cylrad xr
  have rs : Reads (1:K) s := by
    simpa only [e, K.sqrt_sq hp.le, div_self hp.ne'] using
      ((rr.pow 2).sub (rz.pow 2)).sqrt.div rc hp.ne'
  refine ⟨vec4 (xr 0) (s * xr 1) (s * xr 2) z, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact rx 0
    · simpa only [one_mul] using! rs.mul (rx 1)
    · simpa only [one_mul] using! rs.mul (rx 2)
    · exact rz
  · filter_upwards [hd, hy, h1, rc.ev_pos hp] with i hd hy h1 hc
    have hz : |z| ≤ |yr 3| := abs_le.mpr ⟨le_max_left ..,
      max_le (neg_le_self (abs_nonneg _)) (min_le_right ..)⟩
    have hm : 0 ≤ Ax.srad yr ^ 2 - z^2 :=
      sub_nonneg.mpr (sq_le_sq.mpr ((hz.trans h1.2).trans
        (le_trans (by norm_num) (h1.1.trans (le_abs_self _)))))
    refine hd.filled _ hy _ ?_ hz
    rw [← sq_eq_sq₀ (Ax.srad_nonneg _) (Ax.srad_nonneg _), Ax.srad_sq]
    change (s * xr 1)^2 + (s * xr 2)^2 + z^2 = _
    rw [mul_pow, mul_pow, ← mul_add, ← Ax.cylrad_sq]
    unfold s
    rw [div_pow, Real.sq_sqrt hm, div_mul_cancel₀ _ (pow_ne_zero _ hc.ne'), sub_add_cancel]

end

lemma radius_price {h : K} (hh : 0 < h) (x : KV 4) :
    ∃ q, ExactPrice (10*q) (radius10 h x) := by
  obtain ⟨p, hp⟩ := exists_exact (a := radius10 h x) (by unfold radius10; positivity)
  exact ⟨p / 10, by rwa [mul_div_cancel₀ _ (by norm_num)]⟩

section
open scoped Topology
variable [AxK.Theory]

private lemma near_collar {x} (hx : x ∈ kSourceAnn) : NearZ x collar := by
  have h := near_srad (x := x) (by norm_num : (0 : K) < 0.1)
  rw [Cal.hood_zoom] at h
  apply mem_nhdsZ.mp
  filter_upwards [h] with y hy
  obtain ⟨hl, hr⟩ := abs_lt.mp hy
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma ev_belt {x} {xr : Hy (V 4)} (hx : x ∈ collar) (hr : Reads x xr) :
    Ev (xr ∈ belt) := by
  have e := AxK.model_srad (Set.mem_univ _) hr
  have l : (2.35 : K) < AxK.srad x := lt_of_lt_of_le (by norm_num) hx.1
  have u : AxK.srad x < 5.05 := hx.2.trans_lt (by norm_num)
  exact (((reads_scientific ..).ev_lt e l).and (e.ev_lt (reads_scientific ..) u)).mono
    fun h => ⟨h.1.le, h.2.le⟩

lemma lands [Cal.ZoomTheory] [TransferTheory]
    {g S : KFieldM} {gr Sr : Hy FieldM} {F : KFieldV} {f : Hy FieldV}
    (fleet : Fleet gr) (hg : ModelsOn g gr collar) (ht : TameZ gr collar)
    (hf : MatchesV F f) (hs : MatchesM S Sr)
    (sf : Function.support F ⊆ kSourceAnn) (ss : Function.support S ⊆ kSourceAnn)
    (he : Ev (divDen gr Sr = f)) :
    divDen g S = F := by
  ext x : 1
  by_cases hx : x ∈ kSourceAnn
  · obtain ⟨xr, hr⟩ := exists_reads x
    obtain ⟨p, hp, hn⟩ := fleet.near_stamp (ev_belt ((near_collar hx).choose_spec mem_disc_self) hr)
    have hgd := hg.drawsAt ht (near_collar hx)
    have hd : (g x).det ≠ 0 := by
      obtain ⟨a, hpos, ha⟩ := exists_between (abs_pos.mpr hp)
      have h : Ev (a ≤ |(gr xr).det|) := hn.ev
        ((continuous_fst.matrix_det.abs).continuousAt.eventually (le_mem_nhds ha))
      apply abs_pos.mp
      exact (show 0 < K.real a by simpa using K.real_strictMono hpos).trans_le
        ((Reads.real _).le (hgd.det.reads hr).abs h)
    have hsd := hs.models.drawsAt hs.tame
      (show NearZ x Set.univ from mem_nhdsZ.mp univ_mem)
    have d : DrawsAt (divDen g S) (divDen gr Sr) x := hgd.spot_divDen hd hsd
    exact (d.reads hr).eq (hf.models (Set.mem_univ _) hr)
      (he.mono fun h => congrFun h xr)
  · rw [divDen_of_vanish g ((near_off_kAnn hx).mono fun _ hy =>
      not_ne_iff.mp fun h => hy (ss h))]
    exact (not_ne_iff.mp fun h => hx (sf h)).symm
end

/-- Geometry realized in a viable compact tube, with prescribed width.
Only need width estimates of stamps on the annulus for vertical transport. -/
structure Realized (G : KFieldM) (g : Hy FieldM) (floor : ℝ) : Prop where
  nonneg : 0 ≤ floor
  calm : ∃ h : Hy ℝ, Calm h g
  model : ModelsOn G g collar
  tame : TameZ g collar
  key {w : ℝ} (hle : floor ≤ w) (k : ℕ) (x : Hy (V 4)) :
    Ev (x ∈ sourceAnn) →
    Key thin k (note (nonneg.trans hle)) 1 (stamp g) x

namespace Realized
open Meridian
variable {G : KFieldM} {g : Hy FieldM} {floor : ℝ} (hg : Realized G g floor)
include hg

lemma fleet : Fleet g :=
  hg.calm.choose_spec.toFleet

private lemma eq {f : Hy FieldV} (hf : Input bandAll f) :
    Ev (vertical g f = stress g f) :=
  (hg.fleet.ready.and hf.cd).mono fun h => vertical_eq h.1 h.2

variable [EE.Theory]

lemma span : Span bandAll g (vertical g) floor 0 where
  nonneg := hg.nonneg
  region := .of_forall band_terminal.toRegion
  solves hf := by
    filter_upwards [hf, hg.eq hf, hg.fleet.ready] with i hf e ready
    rw [e]
    have h := hf.2.trans (terminal_box band_terminal)
    exact ⟨ready.source hf.1 h, ready.support hf.1 band_terminal hf.2,
      ready.solves hf.1 h⟩
  tune {f w k p hw} hf hle ht := by
    rw [sub_zero]
    intro x
    refine (hg.fleet.key_global (hg.key hle k) (fun x _ => ht x)
      (hf.mono fun h => ⟨h.1, h.2.trans (terminal_box band_terminal)⟩) x).congr
      ((hg.eq hf).mono fun h => .of_forall (congrFun h))

variable [AxK.Theory]
open AxK

private lemma upstream {F S} (hp : Paired bandAll (vertical g) F S)
    {x} (hne : S x ≠ 0) :
    ∃ y, F y ≠ 0 ∧ srad x = srad y ∧ |x 3| ≤ |y 3| ∧
      ∀ p, Price p (F y) → Price p (S x) := by
  obtain ⟨f, hf, hm, hs⟩ := hp
  obtain ⟨xr, rx⟩ := exists_reads x
  have rs := hs (Set.mem_univ _) rx
  have hx : Ev (xr ∈ belt) := by
    have ne : Ev (vertical g f xr ≠ 0) := ev_not.mpr fun h => hne (rs.eq .zero h)
    exact ((hg.span.solves hf).and ne).mono fun h => ann_belt (h.1.1.support h.2)
  obtain ⟨t, ht, h⟩ := (hg.calm.choose_spec).bound
    hx (hf.mono fun h => h.1)
  let z : Hy (V 4) := stop xr t
  have h' : ‖vertical g f xr‖ ≲[.base] ‖f z‖ :=
    .trans (.of_ev_eq ((hg.eq hf).mono fun e => by rw [e])) h
  obtain ⟨y, ry⟩ := Moderate.exists_norm_value (A := KV 4)
    ((now_bound (x := z) (.of_forall (ann_belt (stop_ann ..)))).mono (Budget.base_le _))
  have rf : Reads (F y) (f z) :=
    (hm (Set.mem_univ _) ry).congr (hf.at_now.mono fun h => h z)
  have fn : F y ≠ 0 := fun e => hne (rs.flat_norm_iff.mp
    ((rf.flat_norm_iff.mpr e).of_bound (h'.mono (Budget.base_le _))))
  have hz : Ev (Ax.srad z = Ax.srad xr ∧ |xr 3| ≤ |z 3|) := by
    have ne : Ev (f z ≠ 0) := ev_not.mpr fun h => fn (rf.eq .zero h)
    filter_upwards [hf, ne, ht] with i hf ne ht
    exact ride_core ht (terminal_box band_terminal (hf.2 ne))
  refine ⟨y, fn, ?_, (rx 3).abs.le (ry 3).abs (hz.mono fun h => h.2), ?_⟩
  · apply (model_srad (Set.mem_univ _) rx).eq (model_srad (Set.mem_univ _) ry)
    exact hz.mono fun h => by beta_reduce; rw [now_shift, Ax.srad_shiftT]; exact h.1.symm
  · intro p hp
    exact rs.price_norm_iff.mpr ((h'.mono (Budget.base_le _)).trans (rf.price_norm_iff.mp hp))

private lemma cost {F S} (hp : Paired bandAll (vertical g) F S)
    {h : K} (hh : 0 < h) {p} (hf : KY h p F) :
    KY h p S := by
  intro x hx q hq
  by_cases hn : S x = 0
  · exact hn.symm ▸ Price.zero
  obtain ⟨y, -, hr, he, hi⟩ := hg.upstream hp hn
  have hy : y ∈ kBelt := by
    simpa only [kBelt, Set.mem_ofPred_eq, hr] using hx
  obtain ⟨r, rr⟩ := radius_price hh y
  have hle : radius10 h x ≤ radius10 h y := by
    unfold radius10
    rw [hr]
    have heven : Even (10 : ℕ) := by decide
    exact add_le_add_right
      (by rw [← heven.pow_abs (x 3), ← heven.pow_abs (y 3)]; gcongr)
      _
  have hx' := (rr.price.of_le (by unfold radius10; positivity) hle).le hq.low
  exact hi _ ((hf y hy r rr).mono (by linarith))

variable [BoxTheory] [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [CRToolsTheory]
lemma exists_upright :
    ∃ J : KOp, ∀ {h : K} {w : ℝ} {D : Hy (Set (V 4))},
      0 < h → High 0 h → floor ≤ w → Ev (Terminal D) →
      KTerminal h w D G J := by
  obtain ⟨J, hj⟩ := hg.span.exists_compatible
  refine ⟨J, fun {h w D} hh _ hw hd => ?_⟩
  have hd' : hull D ⊆ hull (fun [UIdx] => bandAll) :=
    fun _ ⟨xr, hr, hx⟩ => ⟨xr, hr, (hd.and hx).mono fun h => band_max h.1 h.2⟩
  have main {F} (hf : KSourceV w F) (hs : Function.support F ⊆ hull D) :
      Paired bandAll (vertical g) F (J F) ∧
      KSourceM w (J F) ∧ Function.support (J F) ⊆ hull D ∧
      divDen G (J F) = F := by
    have hp : Ev (1 / 10 ∈ Set.Ioc (0:ℝ) 1 ∧ Porous (1/10) bandAll) :=
      .of_forall ⟨by norm_num, band_porous⟩
    have ht : ¬Flat (1/10) := by
      intro hn
      have := (Reads.real _).flat_iff.mp hn
      simp at this
    obtain ⟨f, hm, hs'⟩ := BoxTheory.makeV_clear hf hg.span.region
      (clear hp ht (hg.nonneg.trans hw) hf (hs.trans hd'))
    have hi : Input bandAll f := hm.source.and hs'
    obtain ⟨m, s, -⟩ := hg.span.realize hj hi hm hf hw
    have p : Paired bandAll (vertical g) F (J F) := ⟨_, hi, hm.models, m.models⟩
    refine ⟨p, s, ?_, lands hg.fleet hg.model hg.tame hm m hf.support s.support
      ((hg.span.solves hi).mono fun h => h.2.2)⟩
    intro x hx
    obtain ⟨_, hy, hr, hh, -⟩ := hg.upstream p hx
    exact hull_fill hd (hs hy) hr hh
  refine ⟨⟨fun hf hs => (main hf hs).2, fun hf hs hY => ?_⟩, ?_, ?_⟩
  · rw [sub_zero]
    exact hg.cost (main hf hs).1 hh hY
  · exact fun he => hg.span.lifts fun _ ht => (main (he _ ht).1 (he _ ht).2).1
  · exact fun he => hg.span.arc fun _ ht => (main (he _ ht).1 (he _ ht).2).1

end Realized

section
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] [AxK.Theory] [KerrK.Theory]

lemma upright : Realized (KerrK.bl 0) (Kerr.bl 0) 0 := by
  refine ⟨le_rfl, ⟨1, anchor.calm (.of_forall ⟨one_pos, le_rfl⟩)⟩, ?_, ?_, ?_⟩
  · intro x hx _ hr
    have he : (0, x) ∈ KerrK.outer := ⟨by simp, (KerrK.rplus_le 0).trans_lt
      (lt_of_lt_of_le (by norm_num) hx.1)⟩
    have rz : Reads (0 : K) (fun [UIdx] => (0 : ℝ)) := .zero
    have hz := KerrK.model_bl he (rz.pair hr)
    exact hz
  · intro _ hx _ hr k
    have j := anchor.jet (k := k) (ev_belt hx hr)
    exact ⟨j.cd, (j.iter (.of_forall le_rfl)).mono (Budget.base_le _)⟩
  · intro w _ k x hx
    have j := (anchor.jet (k := k+1) (hx.mono fun h => ann_belt h)).mono_budget
      (Budget.base_le thin)
    exact .of_jet ((j.of_le (.of_forall (Nat.le_succ k))).prodMk j.fderiv)

end

section
variable [AxK.Theory] {g : Hy FieldM} {e : ℝ}

lemma Fleet.key_stamp_rate (hg : Fleet g)
    (hr : RateZ g kBelt 0 e) (he : 0 ≤ e)
    (k : ℕ) (x : Hy (V 4)) (hx : Ev (x ∈ sourceAnn))
    {w : ℝ} (hw : 0 ≤ w) (hle : 2*e ≤ w) :
    Key thin k (note hw) 1 (stamp g) x := by
  apply hg.key_stamp (hx.mono fun h => ann_belt h)
  intro j hj
  apply ((hg.key_metric hr he (k+1) x hx).iter (Nat.add_le_add_right hj.2 1)).trans
  simp only [one_mul, note_pow, stepR_thin_iff, Nat.cast_add, Nat.cast_one]
  have : (1:ℝ) ≤ j := by exact_mod_cast hj.1
  nlinarith

lemma Calm.realized {G : KFieldM} {h : Hy ℝ} (hg : Calm h g)
    (hm : ModelsOn G g kBelt) (hr : RateZ g kBelt 0 e) (he : 0 ≤ e) :
    Realized G g (2*e) where
  nonneg := by positivity
  calm := ⟨_, hg⟩
  model _ hx := hm (collar_sub hx)
  tame _ hx := hr.tame (collar_sub hx)
  key hle k x hx := hg.toFleet.key_stamp_rate hr he k x hx _ hle

end
end

/-!
## The path operator in zoom

Representatives and compatibility; solves, support, low norm.
-/

open scoped Ultra.Grow
open EE.Spot Cal Ultra Filter ZoomCalc Kernels Loom
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Zoom]

structure Sail (l : Hy Loom) (e : ℝ) (h : K) (G : KFieldM) : Prop extends Steady l e where
  positive : 0 < e
  physical : Reads h l.h
  hpos : 0 < h
  hhigh : High 0 h
  model : ModelsOn G l.g kBelt

variable {e : ℝ} {h : K} {G : KFieldM}

lemma sails [Respond] [RawTheory] [SchwCloseTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory]
    {W D : Hy (Set (V 4))} {a} (z : PathZone h a e W D G) :
    ∃ hr θ : Hy ℝ, ∃ g : Hy FieldM, Sail ⟨hr, θ, W, D, g⟩ e h G := by
  obtain ⟨he, hp, hh, hr, ar, θ, g, rh, -, ⟨t, rt, ht⟩, b, m, r⟩ := z
  obtain ⟨ok, s⟩ := shelter
  obtain ⟨c, hc, hc'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp s.near
  have hc : 0 < c := hc
  have tiny := rh.high_iff.mp hh
  simp only [stepR_zero] at tiny
  have lt : hr ≺[thin] c := by ugrow [tiny, hc]
  have ho : Ev (ok hr) := ((rh.ev_pos hp).and lt.strict.lt).mono fun ⟨p, h⟩ =>
    hc' ⟨p, by rwa [abs_of_pos p, abs_of_pos hc] at h⟩
  refine ⟨hr, θ, g, s.steady (l := ⟨hr, θ, W, D, g⟩) ho ?_ he.le
    (rt.exactPrice_iff.mp ht) r, he, rh, hp, hh, m⟩
  exact b.mono fun h => ⟨h.1, _, h.2⟩

variable {l : Hy Loom}
omit [Zoom] in
private lemma losses (he : 0 ≤ e) : 10*e ≤ (tieLoss : ℝ)*e/2 := by
  norm_num [tieLoss]; linarith

namespace Steady
variable (s : Steady l e)
include s

lemma high_scale : s.high.rate ≐[thin] stepR (-(4*e)) := by
  rw [show -(4*e) = (-(e)+ -(e))+ (-(e)+ -(e)) by ring]
  change (s.pitch.rate^2)^2 ≐[thin] _
  simp only [stepR_add]
  ugrow [s.pitch_rate]

variable [EE.Theory] [AxK.Theory]

lemma span : Span l.W l.g l.right (4*e) (9*e) where
  nonneg := by have := s.ge; positivity
  region := s.setup.mono fun h => h.basin.toRegion
  solves hf := right_solves hf s.toWind
  tune {f w k p hw} hf hle ht y := by
    have high : s.high.rate ≲[thin] (note hw).rate :=
      s.high_scale.1.trans (stepR_thin_iff.mpr (neg_le_neg hle))
    apply (right_key hf (s.blows k) (.same high) high ht y).mono
    change stepR p * s.pitch.rate ^ 9 ≲[thin] _
    have eq [UIdx] : stepR (p - 9*e) = stepR p * stepR (-e)^9 := by
      simpa only [note, Nat.cast_ofNat] using (note_mul_pow s.ge p 9).symm
    simp only [eq]
    ugrow [s.pitch_rate]

end Steady

namespace Sail
variable [AxK.Theory]
variable (s : Sail l e h G)
include s

private lemma rad {x q} (hx : x ∈ kSourceAnn)
    (hq : ExactPrice (10*q) (radius10 h x)) : 0 ≤ q ∧ q ≤ e := by
  have hr := (Price.ofNat 4).of_le (AxK.srad_nonneg _) hx.2
  have hx3 : Price 0 (x 3) :=
    hr.of_abs_le (sq_le_sq.mp (by rw [AxK.srad_sq']; exact le_add_of_nonneg_left (sq_nonneg _)))
  constructor
  · have hr : Price 0 (radius10 h x) := by
      have h₁ := s.hhigh.price.pow 9
      have h₂ := (hr.sub (Price.ofNat 3)).pow 10
      have h₃ := hx3.pow 10
      simp only [mul_zero] at *
      exact (h₁.add h₂).add h₃
    linarith [hr.le hq.low]
  · have hh := s.hpos
    have bound : Price (10*q) (h^9) :=
      hq.price.of_le (by positivity) ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    have := (s.physical.pow 9).price_iff.mp bound
    have ten : 10*q ≤ e := stepR_thin_iff.mp (by
      ugrow [this, s.scale, s.pos, s.calm.pos, s.setup.mono fun h => h.basin.small,
        s.ground.mono fun h => h.h.2])
    linarith [s.ge]

variable [EE.Theory]

private lemma priceKY {F S w p} (hp : Paired l.W l.right F S)
    (hf : KSourceV w F) (hs : KSourceM w S)
    (hy : KY h p F) : KY h (p - (tieLoss : ℝ)*e/2) S := by
  have hpf (x) : Price (p - e/2) (F x) := by
    by_cases hn : F x = 0
    · exact hn.symm ▸ Price.zero
    have hx := hf.support hn
    have hb : x ∈ kBelt := Or.inl
      ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩
    obtain ⟨q, hq⟩ := radius_price s.hpos x
    exact (hy x hb q hq).mono (by linarith [(s.rad hx hq).2])
  obtain ⟨f, hf, m, n⟩ := hp
  intro x _ q hq
  by_cases hn : S x = 0
  · exact hn.symm ▸ Price.zero
  apply (s.span.shadow_price hf m hpf n x).mono
  linarith [losses s.ge, s.ge, (s.rad (hs.support hn) hq).1]

omit [EE.Theory] in
lemma realized : Realized G l.g (2*e) :=
  s.calm.realized s.model s.jets s.ge

variable [BoxTheory] [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [CRToolsTheory]

lemma endcap : ∃ J : KOp, ∀ {w : ℝ}, (tieLoss : ℝ) * e ≤ w →
    KWorks h 0 w l.D G J := by
  obtain ⟨J, hj⟩ := s.realized.exists_upright
  exact ⟨J, fun hw => (hj s.hpos s.hhigh (by linarith [s.ge, losses s.ge])
    (s.setup.mono fun h => h.basin.terminal)).toKWorks⟩

lemma works : ∃ I : KOp, ∀ {w : ℝ}, (tieLoss : ℝ) * e ≤ w →
    KWorks h ((tieLoss : ℝ) * e / 2) w l.W G I ∧
    ∀ {F}, KSourceV w F → Function.support F ⊆ hull l.W →
      Paired l.W l.right F (I F) := by
  obtain ⟨I, hi⟩ := s.span.exists_compatible
  refine ⟨I, fun {w} hw => ?_⟩
  have hw : 4*e ≤ w := by linarith [s.ge, losses s.ge]
  have main {F} (hf : KSourceV w F) (hs : Function.support F ⊆ hull l.W) :
      Paired l.W l.right F (I F) ∧ KSourceM w (I F) ∧
      Function.support (I F) ⊆ hull l.W ∧ divDen G (I F) = F := by
    have hp : Ev (l.θ ∈ Set.Ioc 0 1 ∧ Porous l.θ l.W) := by
      have ht : l.θ ≺[thin] 1 := by
        intro hn
        have hn : stepR 0 ≲[thin] l.θ := by simpa using hn
        exact s.positive.not_ge (stepR_thin_iff.mp (hn.trans s.scale.1))
      have hlog : |Real.log l.h| ^ (0.1 : ℝ) ≺[thin] l.θ⁻¹ := by
        ugrow [ht, s.pos, s.log]
      filter_upwards [s.ground, hlog.strict.lt] with i g lt
      have p := g.basin.clearance
      rw [abs_of_pos (inv_pos.mpr p)] at lt
      exact ⟨⟨p, g.small⟩, basin_porous g.basin g.small ((le_abs_self _).trans lt.le)⟩
    have ht : ¬Flat l.θ := fun hn => by
      have := stepR_thin_iff.mp (s.scale.2.trans (hn.thin (e+1)))
      linarith
    obtain ⟨f, m, u⟩ := BoxTheory.makeV_clear hf s.span.region
      (clear hp ht (s.span.nonneg.trans hw) hf hs)
    have h : Input l.W f := m.source.and u
    obtain ⟨n, hm, hu⟩ := s.span.realize hi h m hf hw
    exact ⟨⟨_, h, m.models, n.models⟩, hm, hu, lands s.realized.fleet s.realized.model
      s.realized.tame m n hf.support hm.support ((s.span.solves h).mono fun h => h.2.2)⟩
  exact ⟨⟨fun hf hs => (main hf hs).2, fun hf hs =>
    s.priceKY (main hf hs).1 hf (main hf hs).2.1⟩, fun hf hs => (main hf hs).1⟩

end Sail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
