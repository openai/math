module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro.Stereo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Lyapunov weight

For the marked-ray analysis of ADS H. We abstract the estimated
regime of chart Hamiltonians into `Setup.Good`. Visible off an
inner tracker box means we can compare all phases to a reference
field there. We handle the zero-delay meridian set using a classical
merit test. We achieve one common weight, uniformly bounded relative
to energy, by tuning three standard constants and using two approximate
first integrals (delay and axial momentum) as competing weights.

* `Setup.Good.tune` chooses **standard** thresholds.
* `Setup.Tuned.unit`: one-sided directional estimate on active pieces.
* `Setup.Tuned.lip`: Lipschitz O(1/u) in physical coordinates.
* `Setup.Tuned.step`: single discrete step against the delay motion,
  with approximation error, via straight segments.
* `Motor.taylor`: moderate Hessian bound needed for optical identification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow

open Set Filter
open scoped ContDiff Matrix Topology

open Ultra
open scoped FastInstances FastInstances.Normed

abbrev Flo {X : Type*} [TopologicalSpace X] (x : Hy X) (a : X) : Prop :=
  Tendsto @x uf (𝓝 a)

variable {E : Type*} [NormedAddCommGroup E] {x : Hy E}

lemma flo_of_bd [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ a, Flo x a := by
  obtain ⟨C, _, hc⟩ := h
  have t := near_of_isCompact (x := x) (isCompact_closedBall (0:E) C)
    (filter_all _ => by simpa using ¡hc)
  exact ⟨_, t.choose_spec.2⟩

lemma flo_iff {a : E} : Flo x a ↔ ‖x-a‖ ≺ 1 := by
  simp_rw [← dist_eq_norm]
  exact near_nhds_iff

lemma flo_zero : Flo x 0 ↔ ‖x‖ ≺ 1 := by simp only [flo_iff, sub_zero]

lemma Flo.bd {a : E} (h : Flo x a) : ‖x‖ ≲ 1 := by vgrow! [flo_iff.mp h]

lemma Flo.mag {x : Hy ℝ} {a} (h : Flo x a) : x ≲ 1 := by ugrow [h.bd]

lemma Flo.eq_zero {x : Hy ℝ} {a} (h : Flo x a) (hx : x ≺ 1) : a = 0 :=
  tendsto_nhds_unique h (near_zero_iff.mpr hx).tendsto

lemma Flo.nearby {y : Hy E} {a : E} (h : Flo x a) (hy : ‖y-x‖ ≺ 1) : Flo y a := by
  simpa using (flo_zero.mpr hy).add h

lemma flo_const {X : Type*} [TopologicalSpace X] (a : X) : Flo a a := tendsto_const_nhds

lemma Flo.rad {n : ℕ} {x : Hy (V n)} {a} (h : Flo x a) : Flo (rad x) (rad a) :=
  (continuous_rad.tendsto _).comp h

lemma mag_of_rad {n : ℕ} {x : Hy (V n)} (h : rad x ≲ 1) : ‖x‖ ≲ 1 := by
  ugrow [h, show Ev (‖x‖ ≤ rad x) from .of_forall (norm_le_rad x)]

lemma rad_of_mag {n : ℕ} {x : Hy (V n)} (h : ‖x‖ ≲ 1) : rad x ≲ 1 :=
  (flo_of_bd h).elim fun _ hx => hx.rad.mag

/-- unit fibre -/
abbrev Test (z : Hy Strip) : Prop := Ev (rad z.2 = 1)

lemma Test.bd {z : Hy Strip} (hz : Test z) : ‖z.2‖ ≲ 1 :=
  mag_of_rad (.of_ev_eq hz)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma Flo.fst {x : Hy (X × Y)} {a} (h : Flo x a) : Flo x.1 a.1 :=
  (continuous_fst.tendsto _).comp h

lemma Flo.snd {x : Hy (X × Y)} {a} (h : Flo x a) : Flo x.2 a.2 :=
  (continuous_snd.tendsto _).comp h

lemma Test.lim {z : Hy Strip} {Z} (hz : Test z) (h : Flo z Z) : rad Z.2 = 1 :=
  tendsto_nhds_unique (Flo.rad h.snd) (tendsto_const_nhds.congr' (EventuallyEq.symm hz))

lemma test_ne {z : Strip} (hz : rad z.2 = 1) : z.2 ≠ 0 :=
  rad_eq_zero.not.mp (hz.symm ▸ one_ne_zero)

lemma Test.exists_flo {z : Hy Strip} (hz : Test z) (hy : rad z.1 ≲ 1) : ∃ Z, Flo z Z :=
  (flo_of_bd (mag_of_rad hy)).elim fun _ h₁ =>
  (flo_of_bd hz.bd).elim fun _ h₂ => ⟨_, h₁.prodMk_nhds h₂⟩

lemma take_big (p : Hy (ℝ → Prop)) (a : ℝ)
    (h : ∀ b : Hy ℝ, 1 ≺ b → Ev (0 < b) → Ev (p b)) :
    ∃ b : ℝ, a < b ∧ Ev (p b) := by
  obtain ⟨s, hs, hp⟩ := exists_set_of_near (l := atTop) p fun b hb =>
    h b (by
      rintro ⟨C, _, hc⟩
      have d := hc.and (near_atTop.mp hb (C+1))
      obtain ⟨_, he, he'⟩ := d.exists_point
      simp only [abs_one, mul_one] at he
      linarith [(le_abs_self _).trans he]) (hb.ev (eventually_gt_atTop 0))
  obtain ⟨b, hb, hs⟩ := ((eventually_gt_atTop a).and hs).exists
  exact ⟨b, hb, hp.mono fun hw => hw b hs⟩

lemma ev_lt_of_tiny {x : Hy ℝ} {a : ℝ} (h : x ≺ 1) (ha : 0 < a) : Ev (x < a) :=
  (near_zero_iff.mpr h).ev (eventually_lt_nhds ha)

lemma ev_lt_of_dom {x y : Hy ℝ} (h : x ≺ y) (p : Ev (0 ≤ y)) : Ev (x < y) :=
  filter_all _ => (le_abs_self _).trans_lt ((¡h.lt).trans_eq (abs_of_nonneg ¡p))

lemma cont_flux : Continuous flux :=
  continuous_iff_continuousAt.mpr fun z => (diff_flux z).continuousAt

lemma Flo.flux {z : Hy Strip} {Z} (h : Flo z Z) : Flo (flux z) (flux Z) :=
  (cont_flux.tendsto _).comp h

lemma Flo.merit {z : Hy Strip} {Z} {g : Strip → ℝ} (h : Flo z Z) (hz : Test z)
    (hg : ContDiff ℝ 1 g) :
    Flo (merit g z) (merit g Z) :=
  (cd_merit hg (test_ne (hz.lim h))).continuousAt.tendsto.comp h

lemma Flo.cell_zero {z : Hy Strip} {Z} {u : Hy ℝ} (h : Flo z Z) (hu : u ≺ 1) :
    Flo (cell u z) 0 := by
  simpa only [Flo, cell, neg_zero, zero_div, zero_smul] using
    (((near_zero_iff.mpr hu).tendsto.neg.div_const 2).smul h.fst)

lemma den_mag {x : Hy (V 3)} (h : ‖x‖ ≲ 1) : den x ≲ 1 := by
  obtain ⟨x', hx⟩ := flo_of_bd h
  have hc : ContinuousAt den x' :=
    (cd_den (k := 0) contDiffAt_id).continuousAt
  exact Flo.mag (hc.tendsto.comp hx)

/-! Stability of energy and momentum tests -/

lemma Flo.cross {x y : Hy (V 3)} {a b} (hx : Flo x a) (hy : Flo y b) :
    Flo (cross3 x y) (cross3 a b) :=
  (Ray.cross_bilin.continuous.tendsto _).comp (hx.prodMk_nhds hy)

lemma Flo.dot {x y : Hy (V 3)} {a b} (hx : Flo x a) (hy : Flo y b) :
    Flo (x ⬝ᵥ y) (a ⬝ᵥ b) :=
  (isBoundedBilinearMap_dotProduct.continuous.tendsto _).comp (hx.prodMk_nhds hy)

lemma flux_tiny {z v : Hy Strip} {Z} (h : Flo z Z) (hv : ‖v‖ ≺ 1) :
    fderiv ℝ flux z v ≺ 1 := by
  have hv := flo_zero.mpr hv
  have a := hv.fst.cross h.snd
  have b := h.fst.cross hv.snd
  have c := a.add b
  simp_rw [(tan_flux _ _).eq]
  have d := (continuous_apply 2).continuousAt.tendsto.comp c
  have e : (cross3 0 Z.2 + cross3 Z.1 0) 2 = 0 := by
    simpa using (tan_flux Z 0).eq.symm
  simp only [Prod.fst_zero, Prod.snd_zero, e] at d
  exact near_zero_iff.mp d

lemma dot_tiny {x y : Hy (V 3)} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≺ 1) : x ⬝ᵥ y ≺ 1 := by
  obtain ⟨a, ha⟩ := flo_of_bd hx
  have hd := ha.dot (flo_zero.mpr hy)
  rw [dotProduct_zero] at hd
  exact near_zero_iff.mp hd

lemma energy_tiny {u : Hy ℝ} {z v : Hy Strip} (hu : u ≺ 1) (hz : Test z)
    (hc : ‖cell u z‖ ≲ 1) (hv : ‖v‖ ≺ 1) :
    fderiv ℝ (energy u) z v ≺ 1 := by
  have eq : Ev (fderiv ℝ (energy u) z v =
      -u * (cell u z ⬝ᵥ v.1) + den (cell u z) * (z.2 ⬝ᵥ v.2)) :=
    filter_all _ => by rw [(tan_energy u v (test_ne ¡hz)).eq, dir_eq ¡hz, ¡hz, mul_one]
  have h1 := dot_tiny (y := v.1) hc (by vgrow [hv])
  have h2 := dot_tiny (y := v.2) hz.bd (by vgrow [hv])
  ugrow [h1, h2, eq, hu, den_mag hc]

def Prec (v w : Hy Strip) : Prop := ‖v‖ ≺ 1 ∨ ‖v-w‖ ≺ 1

lemma Prec.trans {v w w' : Hy Strip} (h : Prec v w) (hw : ‖w-w'‖ ≺ 1) : Prec v w' :=
  h.imp_right fun h => by
    have e : Ev (v-w' = (v-w)+(w-w')) := .of_forall (by intro; abel)
    vgrow [e, h, hw]

lemma Prec.test {v w : Hy Strip} {L : Hy (Strip →L[ℝ] ℝ)} (h : Prec v w)
    (hw : L w ≺ 1) (hl : ∀ v : Hy Strip, ‖v‖ ≺ 1 → L v ≺ 1) : L v ≺ 1 := by
  rcases h with h|h
  · exact hl v h
  have e : Ev (L v = L (v-w) + L w) :=
    .of_forall (by intro; rw [← map_add, sub_add_cancel])
  ugrow [hl _ h, e, hw]

lemma Prec.hamilton {v z : Hy Strip} {D : Hy (Strip → ℝ)} {V}
    (h : Prec v (run D z)) (hf : Flo (run D z) V) :
    fderiv ℝ D z v ≺ 1 := by
  apply h.test
  · have e : Ev (fderiv ℝ D z (run D z) = 0) :=
      .of_forall (by intro; rw [D_of_run, dotProduct_comm, sub_self])
    ugrow [e]
  · intro t ht
    simp_rw [D_of_run]
    ugrow [dot_tiny hf.snd.bd (flo_zero.mp (flo_zero.mpr ht).fst),
      dot_tiny hf.fst.bd (flo_zero.mp (flo_zero.mpr ht).snd)]

def Loose (r : ℝ) (v w : Strip) : Prop := ‖v‖ ≤ r⁻¹ ∨ ‖v-w‖ ≤ r⁻¹

lemma Prec.loose {v w : Hy Strip} (h : Prec v w) {r : ℝ} (hr : 0 < r) :
    Ev (Loose r v w) := by
  rcases h with h|h
  · exact (ev_lt_of_tiny h (inv_pos.mpr hr)).mono fun hv => Or.inl hv.le
  · exact (ev_lt_of_tiny h (inv_pos.mpr hr)).mono fun hv => Or.inr hv.le

lemma prec_of_loose {r : Hy ℝ} {v w : Hy Strip} (hr : 1 ≺ r) (h : Ev (Loose r v w)) :
    Prec v w := by
  rcases ev_or.mp h with h|h
  · left; vgrow [hr, h]
  · right; vgrow [hr, h]

/-! ## Hypotheses

Reference delay D in a chosen phase. Test hypotheses at chart
momenta of Euclidean length one. -/

structure Setup where
  R : ℝ
  g : Strip → ℝ
  D : Hy (Strip → ℝ)
  u : Hy ℝ
  B : Hy ℝ
  r : ℝ

namespace Setup

variable (s : Setup)

def lens [UIdx] : Lens where
  D := s.D
  g := s.g
  R := s.R
  u := s.u
  B := s.B

def Seen (Z : Strip) : Prop :=
  s.R ≤ rad Z.1 ∨ |flux Z| ≤ s.R⁻¹

/-- Phase-dependent Hamiltonian. Saw the same reference field outside the core
at finite arguments, preserves axial momentum to leading order for all finite
arguments, and energy at infinity. -/
structure Match (f : Hy (Strip → ℝ)) : Prop where
  laws : Ev (Hamilton f)
  axial {z : Hy Strip} : Test z → rad z.1 ≲ 1 → fderiv ℝ flux z (run f z) ≺ 1
  far {z : Hy Strip} : Test z → 1 ≺ rad z.1 → ‖cell s.u z‖ ≲ 1 →
    fderiv ℝ (energy s.u) z (run f z) ≺ 1
  near {z : Hy Strip} {Z} : Test z → Flo z Z → s.Seen Z → ‖run f z - run s.D z‖ ≺ 1

structure Good : Prop where
  base : s.Match s.D
  R_pos : 0 < s.R
  rate : 0 < s.r
  smooth : ContDiff ℝ 1 s.g
  bounded : ∃ C, ∀ z, |s.g z| ≤ C
  u_pos : Ev (0 < s.u)
  small : s.u ≺ 1
  big : 1 ≺ s.B
  B_pos : Ev (0 < s.B)
  cut : Ev (s.u * s.B ≤ 1)
  escape {z : Hy Strip} : Test z → 1 ≺ rad z.1 → Ev (rad z.1 ≤ s.B) → 1 ≺ s.D z
  anchor {z : Hy Strip} {Z} : Test z → Flo z Z → s.Seen Z →
    ∃ a V, Flo (s.D z) a ∧ Flo (run s.D z) V ∧
      (flux Z = 0 → a = 0 → fderiv ℝ (merit s.g) Z V < s.r * merit s.g Z)

/-! ## Standard thresholds

Chosen by underspill. Require merit and energy derivative criteria
for all velocities close enough to zero or the reference run.
Since we compare to reference only in the visible finite region,
require also that saturation by energy doesn't happen in the hidden core. -/

def meritTest [UIdx] (a : ℝ) : Prop :=
  ∀ z : Strip, rad z.2 = 1 → rad z.1 ≤ s.B → blind s.R z ≤ 0 →
    a * |s.D z| ≤ merit s.g z → a * |flux z| ≤ merit s.g z →
    ∀ v, Loose a v (run s.D z) →
      fderiv ℝ (merit s.g) z v < s.r * merit s.g z

def gapTest [UIdx] (a k : ℝ) : Prop :=
  ∀ z : Strip, rad z.2 = 1 → blind s.R z = 0 →
    max (merit s.g z) (a * |s.D z|) < k * |flux z|

def capTest [UIdx] (a k c : ℝ) : Prop :=
  ∀ z : Strip, rad z.2 = 1 → rad z.1 ≤ s.B → c ≤ s.lens.middle ⟨a, k, c⟩ z →
    blind s.R z ≤ 0 ∧
    ∀ v, Loose c v (run s.D z) → fderiv ℝ (energy s.u) z v < s.r

structure Tuned (d : Dial) (m : ℝ) : Prop where
  ready : Ev (s.lens.Ready d m)
  a_le : d.a ≤ d.k
  merit_test : Ev (s.meritTest d.a)
  gap : Ev (s.gapTest d.a d.k)
  cap : Ev (s.capTest d.a d.k d.c)

namespace Good

variable {s} (h : s.Good)
include h

lemma seen {z : Hy Strip} {Z} (hz : Test z) (hf : Flo z Z) (hb : Ev (blind s.R z ≤ 0)) :
    s.Seen Z := by
  have hn := hz.lim hf
  have lim : Flo (blind s.R z) (blind s.R Z) :=
    ((continuous_blind s.R).tendsto _).comp hf
  have e := le_of_tendsto lim hb
  rw [blind, min_le_iff, sub_nonpos, sub_nonpos, hn, mul_one] at e
  have hR : s.R ≤ 2 * s.R := by linarith [h.R_pos]
  exact e.imp (fun le => hR.trans le) (fun le => le.trans (by
    simpa using one_div_le_one_div_of_le h.R_pos hR))

lemma merit_lim {z : Hy Strip} (hz : Test z) : merit s.g z ≲ 1 := by
  obtain ⟨C, hc⟩ := h.bounded
  refine ⟨Real.exp C, Real.exp_pos _, hz.mono ?_⟩
  intro i he
  dsimp only at he ⊢
  rw [merit, he, one_mul, abs_of_pos (Real.exp_pos _), abs_one, mul_one]
  exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hc _))

lemma merit_threshold : ∃ a, 0 < a ∧ Ev (s.meritTest a) := by
  refine take_big s.meritTest 0 fun a ha hp =>
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hb =>
    ev_imp.mpr fun hn => ev_imp.mpr fun hd => ev_imp.mpr fun hj =>
    ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  have smallD : s.D z ≺ 1 := by ugrow [ha, hp, hd, h.merit_lim hz]
  have smallJ : flux z ≺ 1 := by ugrow [ha, hp, hj, h.merit_lim hz]
  have hy : rad z.1 ≲ 1 := by
    by_contra hl
    exact h.escape hz hl hb smallD.bound
  obtain ⟨Z, hf⟩ := Test.exists_flo hz hy
  obtain ⟨a₀, V, hfD, hfV, hc⟩ := h.anchor hz hf (h.seen hz hf hn)
  have ht := Test.lim hz hf
  have hpos : 0 < merit s.g Z := by rw [merit, ht, one_mul]; exact Real.exp_pos _
  have dv := (cd_merit h.smooth (test_ne ht)).continuousAt_fderiv one_ne_zero
  have dr := (hf.merit hz h.smooth).const_mul s.r
  have dl {w : Hy Strip} {W} (hw : Flo w W) :
      Flo (fderiv ℝ (merit s.g) z w) (fderiv ℝ (merit s.g) Z W) :=
    ((dv.comp (continuous_fst.continuousAt (x := (Z, W)))).clm_apply
      continuous_snd.continuousAt).tendsto.comp (hf.prodMk_nhds hw)
  rcases prec_of_loose ha hv with tiny | diff
  · apply (dl (flo_zero.mpr tiny)).eventually_lt dr
    rw [map_zero]
    exact mul_pos h.rate hpos
  · exact (dl (hfV.nearby diff)).eventually_lt dr
      (hc (hf.flux.eq_zero smallJ) (hfD.eq_zero smallD))

lemma gap_threshold (a k₀ : ℝ) : ∃ k, k₀ < k ∧ Ev (s.gapTest a k) := by
  refine take_big (s.gapTest a) k₀ fun k hk hp =>
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hb => ?_
  have hlim : Ev (rad z.1 ≤ 2*s.R ∧ (2*s.R)⁻¹ ≤ |flux z|) := by
    filter_upwards [hz, hb] with i hz hb
    have e := le_min_iff.mp hb.ge
    simpa only [hz, mul_one, sub_nonneg] using e
  have hy : rad z.1 ≲ 1 := by
    ugrow [hlim.left, show Ev (0 ≤ rad z.1) from .of_forall (rad_nonneg _)]
  obtain ⟨Z, hf⟩ := Test.exists_flo hz hy
  obtain ⟨a₀, _, hd, _⟩ := h.anchor hz hf (h.seen hz hf (hb.mono fun he => he.le))
  have d : 1 ≺ k * |flux z| := by ugrow [hlim.right, hk, h.R_pos]
  have fm := (hf.merit hz h.smooth).max ((flo_const a).mul hd.abs)
  exact ev_lt_of_dom ((Flo.mag fm).trans_strict d)
    (hp.mono fun hk => mul_nonneg hk.le (abs_nonneg _))

lemma middle_lim (a k : ℝ) (c : Hy ℝ) {z : Hy Strip} {Z}
    (hz : Test z) (hf : Flo z Z) : s.lens.middle ⟨a, k, c⟩ z ≲ 1 := by
  let j := (flo_const k).mul hf.flux.abs
  by_cases hb : Ev (0 < blind s.R z)
  · exact (Bound.of_ev_eq (hb.mono fun he => ite_eq_left he)).trans (Flo.mag j)
  have hb := ev_not.mpr hb
  obtain ⟨_, _, hd, _⟩ := h.anchor hz hf (h.seen hz hf
    (hb.mono fun he => not_lt.mp he))
  exact (Bound.of_ev_eq (hb.mono fun he => ite_eq_right he)).trans
    (Flo.mag ((hf.merit hz h.smooth).max (((flo_const a).mul hd.abs).max j)))

lemma cell_lim {z : Hy Strip} (hb : Ev (rad z.1 ≤ s.B)) : ‖cell s.u z‖ ≲ 1 := by
  apply mag_of_rad
  simp_rw [cell, rad_smul]
  ugrow [hb, show Ev (0 ≤ rad z.1) from .of_forall (rad_nonneg _),
    h.cut, h.u_pos, h.B_pos]

omit h in
lemma far_out (s : Setup) {z : Hy Strip} (hy : 1 ≺ rad z.1) :
    Ev (2 * s.R < rad z.1) :=
  ev_lt_of_dom (by ugrow [hy]) (.of_forall (rad_nonneg _))

lemma far_energy {f : Hy (Strip → ℝ)} (hf : s.Match f) {z v : Hy Strip} (hz : Test z)
    (hy : 1 ≺ rad z.1) (hu : ‖cell s.u z‖ ≲ 1) (hv : Prec v (run f z)) :
    Ev (fderiv ℝ (energy s.u) z v < s.r) :=
  ev_lt_of_tiny (hv.test (hf.far hz hy hu) (fun _ => energy_tiny h.small hz hu)) h.rate

lemma cap_threshold (a k c₀ : ℝ) : ∃ c, c₀ < c ∧ Ev (s.capTest a k c) := by
  refine take_big (s.capTest a k) c₀ fun c hc hp =>
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hb => ev_imp.mpr fun hm => ?_
  have hy : 1 ≺ rad z.1 := by
    intro h'
    obtain ⟨Z, hf⟩ := Test.exists_flo hz h'
    exact hc ((Bound.of_le (hp.mono fun he => he.le) hm).trans (h.middle_lim a k c hz hf))
  refine Ev.and ?_ ?_
  · exact (far_out s hy).mono fun ht => min_le_of_left_le (sub_nonpos.mpr ht.le)
  · refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
    exact h.far_energy h.base hz hy (h.cell_lim hb) (prec_of_loose hc hv)

lemma tune : ∃ d m, s.Tuned d m := by
  obtain ⟨C, hc⟩ := h.bounded
  let m := Real.exp (-C)
  have hm : ∀ z, m ≤ Real.exp (s.g z) :=
    fun z => Real.exp_le_exp.mpr (abs_le.mp (hc z)).1
  obtain ⟨a, ha, hm'⟩ := h.merit_threshold
  obtain ⟨k, hk, hg⟩ := h.gap_threshold a (max a (2*s.R*m))
  obtain ⟨c, hc, hp⟩ := h.cap_threshold a k m
  obtain ⟨hak, hk⟩ := max_lt_iff.mp hk
  refine ⟨⟨a, k, c⟩, m, ?_, hak.le, hm', hg, hp⟩
  exact filter_all _ =>
    ⟨¡h.base.laws, h.smooth, hm, Real.exp_pos _, hc.le, ha, h.R_pos, hk.le,
      ¡h.u_pos, ¡h.cut⟩

end Good

namespace Tuned

variable {s} {d : Dial} {m : ℝ} (t : s.Tuned d m)
include t

lemma a_pos : 0 < d.a :=
  ev_const.mp (t.ready.mono fun h => h.a_pos)

lemma c_pos : 0 < d.c :=
  ev_const.mp (t.ready.mono fun h => h.c_pos)

lemma m_pos : 0 < m :=
  ev_const.mp (t.ready.mono fun h => h.m_pos)

/-! ## Test on active pieces.
At infinity saturation, only bare energy is relevant.
At finite distance the merit test can be invoked when active
because threshold separation. -/

variable {f : Hy (Strip → ℝ)} (h : s.Good) (hf : s.Match f)
  {z v : Hy Strip} (hz : Test z) (hv : Prec v (run f z))

include h hf hz hv

lemma far (hy : 1 ≺ rad z.1) (hu : ‖cell s.u z‖ ≲ 1) :
    Ev (Falls s.r (s.lens.wt d) z v) := by
  have high : Ev (rad z.1 ≤ s.B → d.c * energy s.u z < d.a * |s.D z|) := by
    refine ev_imp.mpr fun hb => ?_
    have bd : energy s.u z ≲ 1 := by
      unfold energy
      ugrow [den_mag hu, show Ev (rad z.2 = 1) from hz]
    exact ev_lt_of_dom (by ugrow [bd, h.escape hz hy hb, t.a_pos])
      (.of_forall (mul_nonneg t.a_pos.le (abs_nonneg _)))
  exact filter_all _ => (¡t.ready).far h.rate ¡hz ¡(Good.far_out s hy) ¡high
    ¡(h.far_energy hf hz hy hu hv)

lemma near {Z} (hzf : Flo z Z) : Ev (Falls s.r (s.lens.wt d) z v) := by
  have hy := hzf.fst.rad.mag
  have hb : Ev (rad z.1 < s.B) :=
    ev_lt_of_dom (hy.trans_strict h.big) (h.B_pos.mono fun he => he.le)
  have hj : Ev (d.k * |fderiv ℝ flux z v| < s.r * m) := by
    have sm := hv.test (hf.axial hz hy) (fun _ => flux_tiny hzf)
    exact ev_lt_of_tiny (by ugrow [sm]) (mul_pos h.rate t.m_pos)
  have aux (b : Ev (blind s.R z ≤ 0)) : Prec v (run s.D z) :=
    hv.trans (hf.near hz hzf (h.seen hz hzf b))
  have he : Ev (d.c ≤ s.lens.middle d z → fderiv ℝ (energy s.u) z v < s.r) := by
    refine ev_imp.mpr fun high => ?_
    have b : Ev (blind s.R z ≤ 0) :=
      filter_all _ => ((¡t.cap) z ¡hz (¡hb).le ¡high).1
    exact filter_all _ => ((¡t.cap) z ¡hz (¡hb).le ¡high).2 v ¡((aux b).loose t.c_pos)
  have hd : Ev (blind s.R z ≤ 0 → d.a * |fderiv ℝ s.D z v| < s.r * m) := by
    refine ev_imp.mpr fun b => ?_
    obtain ⟨_, _, _, hV, _⟩ := h.anchor hz hzf (h.seen hz hzf b)
    exact ev_lt_of_tiny (by ugrow [(aux b).hamilton hV]) (mul_pos h.rate t.m_pos)
  have hm : Ev (blind s.R z ≤ 0 →
      d.a * |s.D z| ≤ merit s.g z → d.k * |flux z| ≤ merit s.g z →
      fderiv ℝ (merit s.g) z v < s.r * merit s.g z) :=
    ev_imp.mpr fun b =>
      filter_all _ => fun h₁ h₂ => (¡t.merit_test) z ¡hz (¡hb).le ¡b h₁
        ((mul_le_mul_of_nonneg_right t.a_le (abs_nonneg _)).trans h₂)
        v ¡((aux b).loose t.a_pos)
  exact filter_all _ => (¡t.ready).near h.rate ¡hz ¡hb ((¡t.gap) z ¡hz) ¡he ¡hj ¡hd ¡hm

lemma unit (hu : ‖cell s.u z‖ ≲ 1) : Ev (Falls s.r (s.lens.wt d) z v) := by
  by_cases hy : rad z.1 ≲ 1
  · obtain ⟨_, hfz⟩ := hz.exists_flo hy
    exact t.near h hf hz hv hfz
  · exact t.far h hf hz hv hy hu

end Tuned
end Setup

/-! ## Segments -/

structure Wide (u : Hy ℝ) (z : Hy Strip) : Prop where
  cell_bd : ‖cell u z‖ ≲ 1
  scale : rad z.2 ≐ 1

lemma Wide.mom {u : Hy ℝ} {z : Hy Strip} (hz : Wide u z) : ‖z.2‖ ≲ 1 :=
  mag_of_rad hz.scale.1

lemma Prec.scale {v w : Hy Strip} (h : Prec v w) {a : Hy ℝ} (ha : a ≲ 1) :
    Prec (loft a v) (loft a w) := by
  have tiny {p : Hy Strip} (hp : ‖p‖ ≺ 1) : ‖loft a p‖ ≺ 1 := by
    unfold loft
    vgrow [ha, hp]
  rcases h with h|h
  · exact Or.inl (tiny h)
  have e : Ev (loft a v - loft a w = loft a (v-w)) :=
    .of_forall (Prod.ext rfl (smul_sub _ _ _).symm)
  right
  vgrow [tiny h, e]

variable {s : Setup} {d : Dial} {m : ℝ} {f : Hy (Strip → ℝ)}
  {z z' v : Hy Strip} {u : Hy ℝ}

lemma Wide.pos (hz : Wide u z) : Ev (0 < rad z.2) := by
  vgrow [hz.scale, show Ev (0 ≤ rad z.2) from .of_forall (rad_nonneg _)]

lemma Setup.Tuned.point (t : s.Tuned d m) (h : s.Good) (hf : s.Match f)
    (hz : Wide s.u z) (hv : Prec v (run f z)) : Ev (Falls s.r (s.lens.wt d) z v) := by
  let a : Hy ℝ := (rad z.2)⁻¹
  have ha : Ev (0 < a) := hz.pos.mono fun he => inv_pos.mpr he
  have ba : a ≲ 1 := by unfold a; ugrow [hz.scale]
  have hn : Ev (z.2 ≠ 0) := hz.pos.mono fun he => rad_eq_zero.not.mp he.ne'
  have ht : Test (loft a z) := by
    change Ev (rad (a • z.2) = 1)
    filter_upwards [ha, hz.pos] with i ha hp
    rw [rad_smul, abs_of_pos ha, show a = _ from rfl, inv_mul_cancel₀ hp.ne']
  have hr : Prec (loft a v) (run f (loft a z)) := by
    refine (hv.scale ba).trans ?_
    have he : Ev (loft a (run f z) - run f (loft a z) = 0) :=
      filter_all _ => sub_eq_zero.mpr ((¡hf.laws).run_loft ¡hn ¡ha).symm
    vgrow [he]
  exact filter_all _ => Falls.of_loft (¡t.ready).degree ¡hn ¡ha
    ¡(t.unit h hf ht hr hz.cell_bd)

lemma rad_mag {n : ℕ} (x : Hy (V n)) : rad x ≐ ‖x‖ := by
  ugrow [show Ev (‖x‖ ≤ rad x) from .of_forall (norm_le_rad _),
    show Ev (rad x ≤ Real.sqrt n * ‖x‖) from .of_forall (rad_le _)]

lemma Wide.nearby (hz : Wide u z) (hu : u ≲ 1) (hn : ‖z'-z‖ ≺ 1) : Wide u z' := by
  have h₁ : ‖z'.1-z.1‖ ≺ 1 := by change ‖(z'-z).1‖ ≺ 1; vgrow [hn]
  have h₂ : ‖z'.2-z.2‖ ≺ 1 := by change ‖(z'-z).2‖ ≺ 1; vgrow [hn]
  constructor
  · have e : Ev (cell u z'-cell u z = (-u/2) • (z'.1-z.1)) :=
      .of_forall (smul_sub _ _ _).symm
    vgrow! [hz.cell_bd, hu, h₁, e]
  · vgrow! [rad_mag z.2, rad_mag z'.2, hz.scale, h₂]

lemma secant_bd {τ t : Hy ℝ} (ht : Ev (t ∈ Icc 0 τ)) :
    ‖(z + t • (τ⁻¹ • (z'-z))) - z‖ ≲ ‖z'-z‖ := by
  simp_rw [add_sub_cancel_left]
  vgrow [ht.left, ht.right]

lemma Setup.Tuned.segment (t : s.Tuned d m) (h : s.Good) (hf : s.Match f)
    {τ : Hy ℝ} (hz : Wide s.u z) (hτ : Ev (0 < τ)) (hn : ‖z'-z‖ ≺ 1)
    (hp : ∀ y : Hy Strip, ‖y-z‖ ≲ ‖z'-z‖ → Prec (τ⁻¹ • (z'-z)) (run f y)) :
    Ev (s.lens.wt d z' ≤ Real.exp (s.r * τ) * s.lens.wt d z) := by
  let v : Hy Strip := τ⁻¹ • (z'-z)
  have hf' : Ev (∀ r ∈ Icc 0 τ, Falls s.r (s.lens.wt d) (z + r • v) v) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
    have bd : ‖(z + r • v) - z‖ ≲ ‖z'-z‖ := secant_bd hr
    exact t.point h hf (hz.nearby h.small.bound (bd.trans_strict hn)) (hp _ bd)
  filter_upwards [hτ, hf'] with i hτ hf'
  have e := Falls.extend hτ.le hf'
  dsimp only [v] at e
  rwa [smul_inv_smul₀ hτ.ne', add_sub_cancel] at e

/-! ## Ordinary chart estimates -/

section
variable [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {y : Hy E}

lemma Flo.lip {g : E → F} {a : E} (hx : Flo x a) (hy : Flo y a)
    (hg : ContDiffAt ℝ 1 g a) : ‖g y - g x‖ ≲ ‖y-x‖ := by
  obtain ⟨C, t, ht, hl⟩ := hg.exists_lipschitzOnWith
  have e : Ev (‖g y - g x‖ ≤ C * ‖y-x‖) := by
    filter_upwards [hy.eventually ht, hx.eventually ht] with _ h₁ h₂
    exact hl.norm_sub_le h₁ h₂
  vgrow [e]

lemma secant {g : Hy (E → F)} {L : Hy (E →L[ℝ] F)} {R : Hy ℝ}
    (h : ∀ w : Hy E, ‖w-x‖ ≲ ‖y-x‖ →
      Ev (DifferentiableAt ℝ g w) ∧ ‖fderiv ℝ g w - L‖ ≲ R) :
    ‖g y - g x - L (y-x)‖ ≲ R * ‖y-x‖ := by
  let p : Hy (E → Prop) := fun w => w ∈ Metric.closedBall x (dist y x)
  have small (w : Hy E) (hw : Ev (p w)) : ‖w-x‖ ≲ ‖y-x‖ := by
    simp only [p, Metric.mem_closedBall, dist_eq_norm] at hw
    vgrow [hw]
  obtain ⟨C, _, hb⟩ := uniformizeBound p (fun w => ‖fderiv ℝ g w - L‖)
    (fun _ => R) fun w hw => (h w (small w hw)).2
  have hd : Ev (∀ w, p w → DifferentiableAt ℝ g w) :=
    ev_forall.mpr fun w => ev_imp.mpr fun hw => (h w (small w hw)).1
  have e : Ev (‖g y - g x - L (y-x)‖ ≤ (C*|R|)*‖y-x‖) := by
    filter_upwards [hd, hb] with _ hd hb
    exact (convex_closedBall x (dist y x)).norm_image_sub_le_of_norm_fderiv_le' hd
      (fun w hw => (le_abs_self _).trans (hb w hw))
      (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl)
  vgrow [e]

end

open Ray
variable {b : Bool} {a a' : Hy Space}

lemma recoup_der {u : ℝ} {A : Space} (ha : front b A ≠ 0) :
    ContDiffAt ℝ 1 (fun v => fderiv ℝ (recoup b v.1) v.2) (u, A) := by
  apply ContDiffAt.fderiv _ contDiffAt_snd le_rfl
  exact (cd_recoup b u ha).comp (f := fun z => (z.1.1, z.2)) ((u, A), A)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

def Face (b : Bool) (a : Hy Space) : Prop := ∃ A, Flo a A ∧ front b A ≠ 0

lemma Face.nearby (ha : Face b a) (hn : ‖a'-a‖ ≺ 1) : Face b a' :=
  ha.imp fun _ h => ⟨h.1.nearby hn, h.2⟩

lemma Flo.pair {x : Hy X} {y : Hy Y} {a b} (hx : Flo x a) (hy : Flo y b) :
    Flo (x, y) (a, b) :=
  hx.prodMk_nhds hy

lemma Face.nz (ha : Face b a) : Ev (front b a ≠ 0) := by
  obtain ⟨A, hx, hn⟩ := ha
  exact hx.eventually ((continuous_front b).continuousAt.eventually_ne hn)

lemma Face.der (ha : Face b a) (hu : u ≲ 1) :
    ‖fderiv ℝ (recoup b u) a‖ ≲ 1 := by
  obtain ⟨A, hx, hn⟩ := ha
  obtain ⟨U, hy⟩ := flo_of_bd (x := u) (by ugrow [hu])
  exact Flo.bd ((recoup_der hn).continuousAt.tendsto.comp (hy.pair hx))

lemma Face.der_lip (ha : Face b a) (hu : u ≲ 1) (hc : ‖a'-a‖ ≺ 1) :
    ‖fderiv ℝ (recoup b u) a' - fderiv ℝ (recoup b u) a‖ ≲ ‖a'-a‖ := by
  obtain ⟨A, hx, hn⟩ := ha
  obtain ⟨U, hy⟩ := flo_of_bd (x := u) (by ugrow [hu])
  refine ((hy.pair hx).lip (hy.pair (hx.nearby hc)) (recoup_der hn)).trans ?_
  simp_rw [Prod.mk_sub_mk, sub_self]
  vgrow []

lemma Face.diff (ha : Face b a) (u : Hy ℝ) :
    Ev (DifferentiableAt ℝ (recoup b u) a) :=
  filter_all _ => ((cd_recoup b u ¡ha.nz).differentiableAt one_ne_zero).comp
    (f := fun x => (u, x)) a ((differentiableAt_const _).prodMk differentiableAt_id)

lemma Face.error (ha : Face b a) (hu : u ≲ 1) (hp : Ev (0 < u)) (hc : ‖a'-a‖ ≺ 1) :
    ‖u • (land b u a' - land b u a) - fderiv ℝ (recoup b u) a (a'-a)‖ ≲ ‖a'-a‖^2 := by
  simp_rw [sq]
  have e : Ev (u • (land b u a' - land b u a) = recoup b u a' - recoup b u a) := by
    filter_upwards [hp] with _ hp
    rw [recoup_eq _ _ hp.ne', recoup_eq _ _ hp.ne', smul_sub]
  have ht : ‖recoup b u a' - recoup b u a - fderiv ℝ (recoup b u) a (a'-a)‖ ≲
      ‖a'-a‖ * ‖a'-a‖ :=
    secant fun w hw =>
      ⟨(ha.nearby (hw.trans_strict hc)).diff u,
        (ha.der_lip hu (hw.trans_strict hc)).trans hw⟩
  refine Bound.trans (Bound.of_ev_eq ?_) ht
  exact e.mono fun he => by rw [he]

lemma Face.land_lip (ha : Face b a) (hu : u ≲ 1) (hp : Ev (0 < u)) (hc : ‖a'-a‖ ≺ 1) :
    u * ‖land b u a' - land b u a‖ ≲ ‖a'-a‖ := by
  vgrow! [ha.der hu, ha.error hu hp hc, hc]

lemma Wide.face (hz : Wide u z) (b : Bool) : Face b (launch b u z) := by
  obtain ⟨C, hc⟩ := flo_of_bd hz.cell_bd
  obtain ⟨p, hp⟩ := flo_of_bd hz.mom
  refine ⟨launch b (-2) (C, p), ?_, (front_pos ..).ne'⟩
  exact (((cd_launch b (-2) (k := 0)).continuous.tendsto _).comp
    (hc.pair hp)).congr' (.of_forall fun _ => (launch_at_cell ..).symm)
lemma den_ge (x : V 3) : 1 ≤ den x := by
  rw [den, ← rad_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma Wide.energy (hz : Wide u z) (b : Bool) : rad (launch b u z).2 ≐ 1 := by
  simp_rw [rad_launch]
  have h : Ev (1 ≤ den (cell u z)) :=
    .of_forall (den_ge _)
  ugrow [h, den_mag hz.cell_bd, hz.scale]

lemma Wide.lip (hz : Wide u z) (b : Bool) (hu : u ≲ 1) (hc : ‖z'-z‖ ≺ 1) :
    ‖launch b u z' - launch b u z‖ ≲ ‖z'-z‖ := by
  obtain ⟨C, hC⟩ := flo_of_bd hz.cell_bd
  obtain ⟨p, hp⟩ := flo_of_bd hz.mom
  have bd : ‖(cell u z', z'.2) - (cell u z, z.2)‖ ≲ ‖z'-z‖ := by
    simp_rw [Prod.mk_sub_mk, cell, ← smul_sub]
    change ‖((-u/2) • (z'-z).1, (z'-z).2)‖ ≲ _
    vgrow [hu]
  have q := hC.pair hp
  have hl := q.lip (q.nearby (bd.trans_strict hc)) (cd_launch b (-2)).contDiffAt
  simp_rw [← launch_at_cell] at hl
  exact hl.trans bd

lemma Face.return (ha : Face b a) (hp : Ev (0 < u)) (hx : Ev (a.1 ⬝ᵥ a.1 = 1)) :
    Ev (launch b u (land b u a) = a) :=
  filter_all _ => launch_land b (¡hp).ne' ¡hx ¡ha.nz

lemma Face.wide (ha : Face b a) (hp : Ev (0 < u)) (hx : Ev (a.1 ⬝ᵥ a.1 = 1))
    (he : rad a.2 ≐ 1) :
    Wide u (land b u a) := by
  let z : Hy Strip := land b u a
  have e : Ev (launch b u z = a) := ha.return hp hx
  have c : Ev (cell u z = site b a) :=
    filter_all _ => (site_launch b u z).symm.trans (congrArg _ ¡e)
  obtain ⟨A, hA, hn⟩ := ha
  have bd : ‖site b a‖ ≲ 1 :=
     Flo.bd ((cd_site (k := 0) b hn).continuousAt.tendsto.comp hA)
  have bc : ‖cell u z‖ ≲ 1 := by vgrow [bd, c]
  have d : Ev (den (cell u z) * rad z.2 = rad a.2) :=
    filter_all _ => (rad_launch b u z).symm.trans
      (congrArg (rad ∘ Prod.snd) ¡e)
  change Wide u z
  refine ⟨bc, ?_⟩
  ugrow [d, he, den_mag bc, show Ev (1 ≤ den (cell u z)) from .of_forall (den_ge _)]

variable {p q : Hy Point}

structure Pole (b : Bool) (p : Hy Point) : Prop where
  face : Face b (pack p)
  front : Ev (1/2 ≤ front b (pack p))
  size : rad p.2 ≐ 1

lemma unit_pack (p : Hy Point) : Ev ((pack p).1 ⬝ᵥ (pack p).1 = 1) :=
  .of_forall p.1.2

lemma Pole.wide (hp : Pole b p) (hu : Ev (0 < u)) :
    Wide u (land b u (pack p)) :=
  hp.face.wide hu (unit_pack p) hp.size

lemma poles (hp : rad p.2 ≐ 1) (hn : ‖pack q-pack p‖ ≺ 1) :
    ∃ b, Pole b p ∧ Pole b q := by
  have h₁ : Ev (rad p.1.1 = 1) := .of_forall (rad_eq_one.mpr p.1.2)
  have h₂ : ‖q.2-p.2‖ ≺ 1 := by change ‖(pack q-pack p).2‖ ≺ 1; vgrow [hn]
  have hq : rad q.2 ≐ 1 := by vgrow! [hp, h₂, rad_mag p.2, rad_mag q.2]
  have bd : ‖pack p‖ ≲ 1 := by
    change ‖(p.1.1, p.2)‖ ≲ 1
    vgrow [hp, h₁, rad_mag p.1.1, rad_mag p.2]
  obtain ⟨A, hA⟩ := flo_of_bd bd
  let b := Lens.side A
  have hi : 1 ≤ front b A := Lens.Ready.side_front A
  have make (p : Hy Point) (h : rad p.2 ≐ 1) (f : Flo (pack p) A) : Pole b p :=
    ⟨⟨_, f, (one_pos.trans_le hi).ne'⟩,
      ((continuous_front b).tendsto _ |>.comp f).eventually
        (eventually_ge_nhds (by linarith)), h⟩
  exact ⟨b, make p hp hA, make q hq (hA.nearby hn)⟩

namespace Setup.Tuned

variable (t : s.Tuned d m) (h : s.Good)
include t

lemma shield_bd (hp : rad p.2 ≲ 1) : s.lens.shield d p ≲ 1 := by
  have hi : Ev (s.lens.shield d p ≤ d.c * rad p.2) :=
    filter_all _ => ((¡t.ready).shield_bounds p).2
  have lo : Ev (0 ≤ s.lens.shield d p) :=
    filter_all _ => le_trans (mul_nonneg (half_pos t.m_pos).le (rad_nonneg _))
      ((¡t.ready).shield_bounds p).1
  ugrow [hi, lo, hp]

include h

lemma global_segment (hf : s.Match f) (hp : Pole b p) (hq : Pole b q)
    {τ : Hy ℝ} (hτ : Ev (0 < τ)) (hn : ‖pack q-pack p‖ ≺ s.u)
    (hc : let z : Hy Strip := land b s.u (pack p)
          let z' : Hy Strip := land b s.u (pack q)
          ∀ y : Hy Strip, ‖y-z‖ ≲ ‖z'-z‖ → Prec (τ⁻¹ • (z'-z)) (run f y)) :
    Ev (s.lens.shield d q ≤ Real.exp (s.r * τ) * s.lens.shield d p) := by
  have lip := hp.face.land_lip h.small.bound h.u_pos (hn.trans h.small)
  have e := t.segment h hf (hp.wide h.u_pos) hτ (by ugrow [hn, lip]) hc
  filter_upwards [e, t.ready, hp.front, hq.front] with _ e r hp hq
  rw [r.shield_eq p b hp, r.shield_eq q b hq]
  exact e

lemma global_tiny (hp : Pole b p) (hq : Pole b q)
    {τ : Hy ℝ} (hτ : Ev (0 < τ)) (ht : τ ≺ 1) (hn : ‖pack q-pack p‖ ≺ s.u * τ) :
    Ev (s.lens.shield d q ≤ Real.exp (s.r * τ) * s.lens.shield d p) := by
  have n : ‖pack q-pack p‖ ≺ s.u := by ugrow [hn, ht]
  have lip := hp.face.land_lip h.small.bound h.u_pos (n.trans h.small)
  exact t.global_segment h h.base hp hq hτ n (fun _ _ => Or.inl (by vgrow [lip, hn]))

lemma tiny_delta (hp : Pole b p) (hq : Pole b q)
    {τ : Hy ℝ} (hτ : Ev (0 < τ)) (ht : τ ≺ 1) (hn : ‖pack q-pack p‖ ≺ s.u * τ) :
    s.lens.shield d q - s.lens.shield d p ≲ τ := by
  have h0 : Flo (s.r * τ) 0 := near_zero_iff.mpr (by ugrow [ht])
  have e := (flo_const (0:ℝ)).lip h0 Real.contDiff_exp.contDiffAt
  simp only [sub_zero, Real.exp_zero] at e
  have e₁ := t.global_tiny h hp hq hτ ht hn
  have e₂ := t.global_tiny h hq hp hτ ht (by simpa only [norm_sub_rev] using hn)
  have diff (x y a : ℝ) (he : y ≤ a * x) : y - x ≤ (a-1)*x := by
    simpa only [sub_mul, one_mul] using (sub_le_sub_right he x)
  have hi : Ev (s.lens.shield d q - s.lens.shield d p ≤
      (Real.exp (s.r * τ)-1) * s.lens.shield d p) :=
    filter_all _ => diff _ _ _ ¡e₁
  have lo : Ev (-(s.lens.shield d q - s.lens.shield d p) ≤
      (Real.exp (s.r * τ)-1) * s.lens.shield d q) :=
    filter_all _ => by rw [neg_sub]; exact diff _ _ _ ¡e₂
  ugrow [hi, lo, e, t.shield_bd hp.size.1, t.shield_bd hq.size.1]

lemma lip (hp : rad p.2 ≐ 1) (hq : rad q.2 ≐ 1) :
    s.lens.shield d q - s.lens.shield d p ≲ ‖pack q-pack p‖ / s.u := by
  by_contra he
  let δ : Hy ℝ := s.lens.shield d q - s.lens.shield d p
  let r : Hy ℝ := ‖pack q-pack p‖ / s.u
  have hi : r ≺ δ := he
  have bd : δ ≲ 1 := by unfold δ; ugrow [t.shield_bd hp.1, t.shield_bd hq.1]
  have hr : Ev (0 < r) := by
    filter_upwards [h.u_pos, hi.nz] with _ hu hd
    refine div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ?_)) hu
    exact hd (sub_eq_zero.mpr (congrArg _ (by
      simpa only [unpack_pack] using congrArg unpack e)))
  let τ : Hy ℝ := Real.sqrt (r * |δ|)
  have hτ : Ev (0 < τ) := by unfold τ; ugrow [hi, hr]
  have tl : r ≺ τ := by unfold τ; ugrow [hi, hr]
  have tu : τ ≺ δ := by unfold τ; ugrow [hi, hr]
  have tt : τ ≺ 1 := by ugrow [tu, bd]
  have hn : ‖pack q-pack p‖ ≺ s.u * τ := by
    unfold r at tl
    ugrow [tl, h.u_pos]
  obtain ⟨b, ha, ha'⟩ := poles (q := q) hp (by ugrow [hn, h.small, tt])
  exact tu (t.tiny_delta h ha ha' hτ tt hn)

end Setup.Tuned

/-! ## Passage to a single discrete step

Work with a field and moderately large velocity and Lipschitz
bounds on a fixed physical annulus. This also provides a Taylor
remainder estimate in scaled coordinates for identifying
derivatives from value calculations. -/

abbrev Drum (x : Hy Point) : Prop := Ev (rad x.2 ∈ Icc (1/2) 2)

/-- Chart field f for pole b.
V is the vector of the physical Hamiltonian in ambient coordinates,
already normalized like f. -/
structure Motor (b : Bool) (u : Hy ℝ) (f : Hy (Strip → ℝ))
    (V : Hy (Point → Space)) (L : Hy ℝ) : Prop where
  laws : Ev (Hamilton f)
  u_bd : u ≲ 1
  reach : 1 ≲ L
  speed {p : Hy Point} : Drum p → ‖V p‖ ≲ L
  lip {p q : Hy Point} : Drum p → Drum q →
    ‖V q - V p‖ ≲ L * ‖pack q - pack p‖
  field : Ev (∀ z : Strip, z.2 ≠ 0 →
    run f z = fderiv ℝ (recoup b u) (launch b u z) (V (send b u z)))

variable {V : Hy (Point → Space)} {L : Hy ℝ}

lemma Wide.nz (hz : Wide u z) : Ev (z.2 ≠ 0) :=
  filter_all _ => rad_eq_zero.not.mp (¡hz.pos).ne'

namespace Motor
variable (M : Motor b u f V L)
include M

lemma field_eq (hz : Wide u z) :
    Ev (run f z = fderiv ℝ (recoup b u) (launch b u z) (V (send b u z))) :=
  filter_all _ => (¡M.field) z ¡hz.nz

lemma local_lip (hz : Wide u z) (hn : ‖z'-z‖ ≺ 1)
    (hd : Drum (send b u z)) (hd' : Drum (send b u z')) :
    (‖run f z‖ ≲ L) ∧ ‖run f z' - run f z‖ ≲ L * ‖z'-z‖ := by
  let D : Hy (Space →L[ℝ] Strip) := fderiv ℝ (recoup b u) (launch b u z)
  let D' : Hy (Space →L[ℝ] Strip) := fderiv ℝ (recoup b u) (launch b u z')
  let v : Hy Space := V (send b u z)
  let v' : Hy Space := V (send b u z')
  have e : Ev (run f z = D v) := M.field_eq hz
  have e' : Ev (run f z' = D' v') := M.field_eq (hz.nearby M.u_bd hn)
  have fa := hz.face b
  have bd : ‖D‖ ≲ 1 := fa.der M.u_bd
  constructor
  · vgrow [bd, show ‖v‖ ≲ L from M.speed hd, e]
  have hi := hz.lip b M.u_bd hn
  have df : ‖D'-D‖ ≲ ‖z'-z‖ := (fa.der_lip M.u_bd (hi.trans_strict hn)).trans hi
  have dv : ‖v'-v‖ ≲ L * ‖launch b u z' - launch b u z‖ := M.lip hd hd'
  have sub : Ev (run f z' - run f z = (D'-D) v' + D (v'-v)) := by
    filter_upwards [e, e'] with _ e e'
    rw [e, e', map_sub, sub_apply]
    abel
  vgrow [df, dv, bd, hi, show ‖v'‖ ≲ L from M.speed hd', sub]

end Motor

lemma loft_mag {r : ℝ} (hr : 0 < r) (z : Hy Strip) :
    ‖loft r z‖ ≐ ‖z‖ := by
  unfold loft
  change ‖(z.1, r • z.2)‖ ≐ ‖(z.1, z.2)‖
  vgrow [hr]

lemma loft_diff {r : ℝ} (hr : 0 < r) (z z' : Hy Strip) :
    ‖loft r z' - loft r z‖ ≐ ‖z'-z‖ := by
  have e : Ev (loft r z' - loft r z = loft r (z'-z)) :=
    .of_forall (Prod.ext rfl (smul_sub _ _ _).symm)
  vgrow [e, loft_mag hr (z'-z)]

lemma Wide.scale_by (hz : Wide u z) {r : ℝ} (hr : 0 < r) :
    Wide u (loft r z) := by
  refine ⟨hz.cell_bd, ?_⟩
  change rad (r • z.2) ≐ 1
  simp_rw [rad_smul]
  ugrow [hr, hz.scale]

lemma Flo.pos {x : Hy ℝ} {r : ℝ} (h : Flo x r)
    (hb : 1 ≲ x) (hp : Ev (0 ≤ x)) : 0 < r := by
  refine lt_of_le_of_ne (ge_of_tendsto h hp) ?_
  rintro rfl
  exact near_zero_iff.mp h hb

lemma drum_of {r : ℝ} (hr : 0 < r) (h : Flo (rad (launch b u z).2) r) :
    Drum (send b u (loft r⁻¹ z)) := by
  have m := h.const_mul r⁻¹
  rw [inv_mul_cancel₀ hr.ne'] at m
  have e : Ev (r⁻¹ * rad (send b u z).2 ∈ Icc (1/2) 2) :=
    m.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [e] with _ he
  rw [loft, send_smul]
  simpa only [rad_smul, abs_of_pos (inv_pos.mpr hr)]

namespace Motor
variable (M : Motor b u f V L)
include M

lemma loft_eq (hz : Wide u z) {r : ℝ} (hr : 0 < r) :
    Ev (run f (loft r z) = loft r (run f z)) :=
  filter_all _ => (¡M.laws).run_loft ¡hz.nz hr

lemma run_control (hz : Wide u z) (hn : ‖z'-z‖ ≺ 1) :
    (‖run f z‖ ≲ L) ∧ ‖run f z' - run f z‖ ≲ L * ‖z'-z‖ := by
  obtain ⟨A, h, _⟩ := hz.face b
  have h' := h.nearby ((hz.lip b M.u_bd hn).trans_strict hn)
  have hp := h.snd.rad.pos (hz.energy b).2 (.of_forall (rad_nonneg _))
  let r := (rad A.2)⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  have diff := loft_diff hr z z'
  obtain ⟨hs, hd⟩ := M.local_lip (hz.scale_by hr)
    (diff.1.trans_strict hn) (drum_of hp h.snd.rad) (drum_of hp h'.snd.rad)
  constructor
  · vgrow [loft_mag hr (run f z), M.loft_eq hz hr, hs]
  · have e : Ev (run f (loft r z') - run f (loft r z) =
        loft r (run f z') - loft r (run f z)) :=
      filter_all _ => congrArg₂ _ ¡(M.loft_eq (hz.nearby M.u_bd hn) hr) ¡(M.loft_eq hz hr)
    vgrow [hd, e, diff, loft_diff hr (run f z) (run f z')]

lemma run_bd (hz : Wide u z) : ‖run f z‖ ≲ L :=
  (M.run_control (z' := z) hz (by simp_rw [sub_self]; vgrow [])).1

end Motor

def tap : Strip →L[ℝ] Strip →L[ℝ] ℝ :=
  let dot := (isBoundedBilinearMap_dotProduct (n := Fin 3)).toContinuousLinearMap
  let p := ContinuousLinearMap.fst ℝ (SmoothBranching.V 3) (SmoothBranching.V 3)
  let q := ContinuousLinearMap.snd ℝ (SmoothBranching.V 3) (SmoothBranching.V 3)
  dot.bilinearComp q p - dot.bilinearComp p q

lemma D_eq_tap (g : Strip → ℝ) (x : Strip) : fderiv ℝ g x = tap (run g x) :=
  ContinuousLinearMap.ext (D_of_run g x)

namespace Motor
variable (M : Motor b u f V L)
include M

lemma der_bd (hz : Wide u z) : ‖fderiv ℝ f z‖ ≲ L := by
  simp_rw [D_eq_tap]
  vgrow [M.run_bd hz]

lemma taylor (hz : Wide u z) (hn : ‖z'-z‖ ≺ 1) :
    ‖f z' - f z - fderiv ℝ f z (z'-z)‖ ≲ L * ‖z'-z‖^2 := by
  simp_rw [sq, ← mul_assoc]
  refine secant fun y hy => ?_
  have ht := hy.trans_strict hn
  refine ⟨filter_all _ => (¡M.laws).diff ¡(hz.nearby M.u_bd ht).nz, ?_⟩
  simp_rw [D_eq_tap, ← map_sub]
  vgrow [hy, (M.run_control hz ht).2]

lemma field_land (hp : Pole b p) (hu : Ev (0 < u)) :
    Ev (run f (land b u (pack p)) =
      fderiv ℝ (recoup b u) (pack p) (V p)) := by
  filter_upwards [M.field_eq (hp.wide hu), hp.face.return hu (unit_pack p)] with _ h e
  have ee : send b u (land b u (pack p)) = p := by
    simpa only [launch, unpack_pack] using congrArg unpack e
  rw [h, e, ee]

lemma setup_step (hp : Drum p) {τ : Hy ℝ}
    (err : ‖pack q - pack p - (u * τ) • V p‖ ≺ u * τ)
    (fast : τ * L^2 ≺ 1) :
    (‖pack q-pack p‖ ≲ L * (u * τ)) ∧ ‖pack q-pack p‖ ≺ u := by
  have e : ‖pack q-pack p‖ ≲ L * (u * τ) := by
    vgrow! [err, M.speed hp, M.reach]
  exact ⟨e, by ugrow [err.nz, fast, M.reach, e]⟩

lemma chord (hu : Ev (0 < u)) (hp : Pole b p) (hd : Drum p) {τ : Hy ℝ}
    (err : ‖pack q - pack p - (u * τ) • V p‖ ≺ u * τ)
    (fast : τ * L^2 ≺ 1) :
    let x : Hy Strip := land b u (pack p)
    let x' : Hy Strip := land b u (pack q)
    ∀ y : Hy Strip, ‖y-x‖ ≲ ‖x'-x‖ → Prec (τ⁻¹ • (x'-x)) (run f y) := by
  intro x x' y hy
  obtain ⟨small, near⟩ := M.setup_step hd err fast
  have near' : ‖pack q-pack p‖ ≺ 1 := by ugrow [near, M.u_bd]
  have lip : u * ‖x'-x‖ ≲ ‖pack q-pack p‖ := hp.face.land_lip M.u_bd hu near'
  have sm : ‖y-x‖ ≺ 1 := by ugrow [lip, near, hy]
  have move : ‖run f x - run f y‖ ≺ 1 := by
    have bd : ‖run f y - run f x‖ ≲ L * ‖y-x‖ :=
      (M.run_control (hp.wide hu) sm).2
    have : ‖run f y - run f x‖ ≺ 1 := by ugrow [bd, lip, small, hy, fast, hu]
    simpa only [norm_sub_rev] using this
  refine Prec.trans (Or.inr ?_) move
  let D : Hy (Space →L[ℝ] Strip) := fderiv ℝ (recoup b u) (pack p)
  have bd : ‖D‖ ≲ 1 := hp.face.der M.u_bd
  have e : Ev ((u*τ) • (τ⁻¹ • (x'-x) - run f x) =
      (u • (x'-x) - D (pack q-pack p)) + D (pack q - pack p - (u * τ) • V p)) := by
    filter_upwards [M.field_land hp hu, err.nz] with _ h hn
    change run f x = D (V p) at h
    rw [h, smul_sub, smul_smul, mul_inv_cancel_right₀ (right_ne_zero_of_mul hn),
      map_sub D _ (_ • _), map_smul]
    abel
  have rem : ‖u • (x'-x) - D (pack q-pack p)‖ ≺ u*τ := by
    have rem : ‖u • (x'-x) - D (pack q-pack p)‖ ≲ ‖pack q-pack p‖^2 :=
      hp.face.error M.u_bd hu near'
    ugrow [rem, small, fast, err.nz, M.u_bd]
  vgrow [rem, e, bd, err]

end Motor

theorem Setup.Tuned.step (t : s.Tuned d m) (h : s.Good)
    (models : ∀ b : Bool, ∃ f : Hy (Strip → ℝ), Motor b s.u f V L ∧ s.Match f)
    (hp : Drum p) {τ : Hy ℝ} (hτ : Ev (0 < τ))
    (err : ‖pack q - pack p - (s.u * τ) • V p‖ ≺ s.u * τ)
    (fast : τ * L^2 ≺ 1) :
    Ev (s.lens.shield d q ≤ Real.exp (s.r * τ) * s.lens.shield d p) := by
  have hi : rad p.2 ≐ 1 := by ugrow [hp.left, hp.right]
  have hn : ‖pack q-pack p‖ ≺ s.u := by
    obtain ⟨_, mt, _⟩ := models true
    exact (mt.setup_step hp err fast).2
  obtain ⟨b, hp', hq⟩ := poles hi (hn.trans h.small)
  obtain ⟨_, mt, hf⟩ := models b
  exact t.global_segment h hf hp' hq hτ hn (mt.chord h.u_pos hp' hp err fast)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro
