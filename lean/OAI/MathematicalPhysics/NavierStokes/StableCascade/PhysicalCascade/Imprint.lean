module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ResponseSwitch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Hull
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.House
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Preparing the seals for slot simulation

Choose representatives of the room masks through **closed** windows,
before all slot simulations. We also insist on some exact identities:

* Pocket read in the nominal child coordinates;
* Main-chamber mask exactly radial through the parking buffer;
* Minus-chamber mask radial.

Irrelevant far-zone values of representatives are clipped: mask
vanishes outside polynomial growth. Thus at mask-positive or nearby
tests we can transfer the sharp seal laws; we need these consequences
at ordinary indices even when simulating near slot-end accumulation.

See the `Almanac`, `Echo`, `Classic` interfaces.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField StableCascade Set
open Guard (Stamp Shoal Rooms)
open scoped FastVector FastCol

/-! ### Baking sharp mask representatives -/

namespace Imprint

abbrev Ink := ℕ → ℝ → R3 → ℝ

variable [Scale]

/-- Representative, bounded and set to zero outside moderate growth. -/
structure Mirror (I : ℕ → Set ℝ) (q : Ink) (z : Guard.Stamp) : Prop where
  echo : Reflects I q z
  range (i t x) : q i t x ∈ Icc 0 1
  finite {t : RepresentativeSequence ℝ} {x : RepresentativeSequence R3} : (Ev i, t i ∈ I i) →
    (Ev i, q i (t i) (x i) ≠ 0) → PolyGrowth x

def Span (I : ℕ → Set ℝ) (J : Set 𝓡) : Prop :=
  ∀ ⦃t : RepresentativeSequence ℝ⦄, (Ev i, t i ∈ I i) → ∃ s ∈ J, Represents t s

lemma Span.mem {I J} (h : Span I J) {t : RepresentativeSequence ℝ} {s} (rt : Represents t s)
    (ht : Ev i, t i ∈ I i) : s ∈ J := by
  obtain ⟨_, hm, hr⟩ := h ht
  exact (hr.eq rt) ▸ hm

/-- Clip to bounded range and to moderate growth. -/
lemma clip {I J z M a} (h : Span I J) (box : CMask J z M)
    (tail : ∀ s ∈ J, ∀ y, 0 < z s y → ‖y‖ < Real.exp a) : ∃ q, Mirror I q z := by
  obtain ⟨g, rg⟩ := box.ni
  let q : Ink := fun i t x =>
    if ‖x‖ ≤ scalePower a i then max 0 (min 1 (g i (t, x.ofLp))) else 0
  refine ⟨q, ?_, ?_, ?_⟩
  · intro t s x y rt rx ht
    have hs := h.mem rt ht
    obtain ⟨lo, hi⟩ := box.range hs y
    rcases holds_em (fun i => ‖x i‖ ≤ scalePower a i) with hx | hx
    · have he := Represents.zero.max (Represents.one.min (rg ⟨hs, trivial⟩ (rt.prod rx)))
      simp only [Function.uncurry, min_eq_right hi, max_eq_right lo] at he
      exact he.congr (hx.mono fun i b => (ite_eq_left b).symm)
    · have he : z s y = 0 := by
        by_contra ne
        have hb := rx.eventually_lt (tail _ hs _ (lo.lt_of_ne (Ne.symm ne)))
        obtain ⟨i, u, v⟩ := (hx.and hb).exists
        exact u v.le
      rw [he]
      exact Represents.zero.congr (hx.mono fun i b => (ite_eq_right b).symm)
  · intro i t x
    unfold q
    split
    · exact ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro t x _ hx
    exact polyGrowth_iff_le_scalePower.mpr ⟨a, hx.mono fun _ b => of_not_not fun c =>
      b (ite_eq_right c)⟩

lemma dust {a : RepresentativeSequence ℝ} {b : 𝓡} (r : Represents a b) (h : ‖b‖ < 1)
    {ε : ℝ} (he : 0 < ε) : Ev i, |a i| < ε :=
  r.abs.lt (represents_fixed _)
    (col_abs_lt (fixed_pos_iff.mpr he).le (by rwa [norm_fixed he.ne']))

variable {I : ℕ → Set ℝ} {J : Set 𝓡} {q : Ink} {z : Guard.Stamp}

lemma Mirror.active (h : Mirror I q z) {t : RepresentativeSequence ℝ}
    {s} {x : RepresentativeSequence R3}
    (r : Represents t s) (ht : Ev i, t i ∈ I i) (hx : Ev i, 0.001 ≤ q i (t i) (x i)) :
    ∃ y, VRep x y ∧ 0 < z s y := by
  obtain ⟨y, ry⟩ := VRep.of_poly (h.finite ht (hx.mono fun _ a =>
    ((by norm_num : (0 : ℝ) < 0.001).trans_le a).ne'))
  have tiny : Represents (fun _ => (0.001 : ℝ)) (0.001 : 𝓡) := .ofScientific ..
  exact ⟨_, ry, (by norm_num : (0 : 𝓡) < 0.001).trans_le
    (tiny.le (h.echo r ry ht) hx)⟩

lemma Mirror.far (h : Mirror I q z) {t : RepresentativeSequence ℝ}
    {x : RepresentativeSequence R3} (ht : Ev i, t i ∈ I i)
    (hx : ¬ PolyGrowth x) : Ev i, q i (t i) (x i) = 0 := by
  exact of_not_not fun hn => hx (h.finite ht (holds_not.mpr hn))

/-- Transfer coarse support and continuity to ordinary indices,
including tests which might themselves be super-polynomial. -/
lemma Mirror.bounds [p : Params] [FarApart]
    (h : Mirror I q z) (span : Span I J) (box : CMask J z Guard.tame) {a : ℝ}
    (tail : ∀ s ∈ J, ∀ y, 0 < z s y → ‖y‖ < Real.exp a) :
    Ev i, InBounds i (I i) (q i) (scalePower a i) := by
  have sm : Ev i, ∀ t x, t ∈ I i → 0.001 ≤ q i t x → ‖x‖ ≤ scalePower a i := by
    nonstandard
    intro t x ht hx
    obtain ⟨s, hs, rt⟩ := span ht
    obtain ⟨y, ry, hy⟩ := h.active rt ht hx
    exact (ry.eventually_lt (tail _ hs _ hy)).mono fun _ b => b.le
  suffices near : Ev i, ∀ t u x y, t ∈ I i → u ∈ I i →
      |t - u| ≤ (big 286 i)⁻¹ → ‖x - y‖ ≤ (big 286 i)⁻¹ → |q i t x - q i u y| ≤ pad by
    filter_upwards [sm, near] with i hi hn
    exact ⟨fun _ => h.range .., hi _ _, hn _ _ _ _⟩
  have hp : 0 < pad := by separate
  nonstandard
  intro t u x y ht hu htu hxy
  have r := (represents_cpowN (p.B 286)).inv (cpowN_pos _).ne'
  have pxy : PolyGrowth (x - y) := r.poly.mono (hxy.mono fun _ b => b.trans (le_abs_self _))
  by_cases px : PolyGrowth x
  · have py : PolyGrowth y := sub_sub_cancel x y ▸ px.sub pxy
    obtain ⟨s, hs, rt⟩ := span ht
    obtain ⟨v, hv, ru⟩ := span hu
    obtain ⟨w, rx⟩ := VRep.of_poly px
    obtain ⟨w', ry⟩ := VRep.of_poly py
    refine (dust ((h.echo rt rx ht).sub (h.echo ru ry hu))
      ((box.lip hs hv w w').trans_lt ?_) hp).mono fun _ b => b.le
    have d := norm_mono (abs_nonneg _) ((rt.sub ru).abs.le r htu)
    have e := norm_mono (clen_nonneg _) ((rx.sub ry).clen.le r hxy)
    rw [norm_clen] at e
    trop [d, e]
  · have py : ¬ PolyGrowth y :=
      fun a => px (sub_add_cancel x y ▸ pxy.add a)
    filter_upwards [h.far ht px, h.far hu py] with i a b
    rw [a, b, sub_self, abs_zero]
    exact hp.le

/-! ### Windows, radii, minus seal -/

lemma echo_halo {r : RepresentativeSequence ℝ} {R : 𝓡} (rr : Represents r R) (ne : R ≠ 0)
    {x : RepresentativeSequence R3} {y} (rx : VRep x y) :
    Represents (fun i => halo (r i) (x i)) (Guard.roundMask R y) :=
  Represents.zero.max (Represents.one.min ((Represents.natCast 2).sub (rx.clen.div rr ne)))

lemma span {a : ℝ} {b c : 𝓡} (r : Represents (fun _ => a) b) (hc : c ≤ b) :
    Span (fun i => Icc a (lastTime i)) (Icc c Slot.last) := by
  intro t ht
  obtain ⟨s, hs, r⟩ := r.capture_Icc Slot.represents_physLast ht
  exact ⟨_, ⟨hc.trans hs.1, hs.2⟩, r⟩

lemma season_span : Span season Guard.life := span Represents.zero (by norm_num)

lemma wakes_span : Span wakes Guard.dSpan := span Guard.dStart_represents le_rfl

lemma seam_span : Span pockets (Icc Guard.switchTime Slot.last) :=
  span Represents.one Guard.switchTime_lt_one.le

variable [p : Params]

lemma pockets_span : Span pockets Guard.eSpan :=
    span Represents.one TwoRegionControl.watch.back_one.le

lemma echo_minus : Reflects (fun _ => univ) PhysicalCascade.S Guard.minus := by
  intro t s x y _ rx _
  have hr : Guard.sRad = cpowN (Ex.N * (p.S 220 - 0.9999 * p.S 1040)) := by
    rw [Guard.sRad, ← cpowN_add]
    congr 1
    unfold Ex.ap Ex.side
    ring
  unfold Guard.minus
  rw [hr]
  exact echo_halo (represents_cpowN _) (cpowN_pos _).ne' rx

variable [FarApart]

lemma bounds_minus : Ev i, InBounds i univ (PhysicalCascade.S i) (acr 1045 i) := by
  have hp : 0 < pad := by separate
  filter_upwards [eventually_funded, holds_le_scalePower one_pos pad⁻¹] with i _ he
  have hr : 0 < sRad i := by bank []
  refine ⟨fun _ => halo_range .., fun _ h =>
    (halo_small hr (ne_of_gt ((by norm_num : (0 : ℝ) < 0.001).trans_le h))).trans (by bank []), ?_⟩
  intro t t' x y _ _ _ hxy
  have z (x : ℝ) : |x - x| ≤ pad := by rw [sub_self, abs_zero]; exact hp.le
  refine (abs_max_sub_max_le_max ..).trans (max_le (z _) ?_)
  refine (abs_min_sub_min_le_max ..).trans (max_le (z _) ?_)
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr]
  refine (div_le_div_of_nonneg_right ((abs_norm_sub_norm_le x y).trans hxy) hr.le).trans ?_
  bank [he, hp]

/-! ### Main-seal override through the parking buffer -/

open BufferedCylinder BufferedCylinder.Day

abbrev brake (i : ℕ) := 0.30 + (cash 210 i)⁻¹

lemma still [Day] [DayOK] [Dates] {t : RepresentativeSequence ℝ} {s} (rt : Represents t s)
    (ht : Ev i, t i ≤ brake i) : s ≤ park := by
  have r : Represents (fun _ => (0.30 : ℝ)) TwoRegionControl.tReset := .ofScientific ..
  exact (rt.le (r.add ((represents_cpowN _).inv (cpowN_pos _).ne')) ht).trans gap_lt_park.le

variable [r : Guard.Rooms]
wvariable Guard.Shoal

lemma q_tail (s : 𝓡) (hs : s ∈ Guard.life) (y : AsymptoticVector3) (h : 0 < r.q s y) :
    ‖y‖ < Real.exp (p.B 282) :=
  (Guard.arena_plenty (Shoal.contained hs h)).trans (by trop [])

lemma d_tail (s : 𝓡) (hs : s ∈ Guard.dSpan) (y : AsymptoticVector3) (h : 0 < r.d s y) :
    ‖y‖ < Real.exp (Ex.Rc - p.S 1062) :=
  (Shoal.main_small hs h).trans_lt (by trop [])

lemma round_d [DayOK] [Dates] :
    ∃ d, Mirror wakes d r.d ∧ ∀ i t, t ≤ brake i → d i t = halo (dRad i) := by
  obtain ⟨q, h⟩ := clip wakes_span Shoal.main.toCMask d_tail
  let d : Ink := fun i t => if t ≤ brake i then halo (dRad i) else q i t
  refine ⟨d, ⟨?_, ?_, ?_⟩, fun i t a => ite_eq_left a⟩
  · intro t s x y rt rx ht
    rcases holds_em (fun i => t i ≤ brake i) with hf | hf
    · rw [Shoal.parked ⟨(wakes_span.mem rt ht).1, still rt hf⟩]
      refine (echo_halo (represents_cpowN _) (cpowN_pos _).ne' rx).congr ?_
      filter_upwards [hf] with i hi
      simp only [d, ite_eq_left hi]
    · refine (h.echo rt rx ht).congr ?_
      filter_upwards [hf] with i hi
      simp only [d, ite_eq_right hi]
  · intro i t x
    unfold d
    split
    · exact halo_range ..
    · exact h.range ..
  · intro t x ht hx
    rcases holds_em (fun i => t i ≤ brake i) with hf | hf
    · refine polyGrowth_iff_le_scalePower.mpr ⟨1, ?_⟩
      filter_upwards [hf, hx, eventually_funded] with i hi hne _
      simp only [d, ite_eq_left hi] at hne
      exact (halo_small (by bank []) hne).trans (by bank [])
    · apply h.finite ht
      filter_upwards [hf, hx] with i hi hne
      simpa only [d, ite_eq_right hi] using hne

/-! ### The nested seam -/

lemma e_tail (s : 𝓡) (hs : s ∈ Guard.eSpan) (y : AsymptoticVector3) (h : 0 < r.e s y) :
    ‖y‖ < Real.exp (Ex.Rc - p.S 1062) :=
  (Shoal.pocket_small hs h).trans_lt (by trop [])

section almanac
variable [Almanac]

section

omit [FarApart]

lemma pocket (h : Mirror season Q r.q) : Mirror pockets E r.e := by
  have ratio_rep : Represents ratio Nscl := represents_cpowN _
  refine ⟨?_, fun _ _ _ => h.range .., ?_⟩
  · intro t s x y rt rx ht
    have ru : Represents (fun i => IV.Age.Clock.up (ratio i) (t i)) (Slot.psi s) :=
      Hyper.projectsTo_mk.mp (Age.projectsTo_up (Hyper.projectsTo_mk.mpr rt))
    rw [Shoal.seam (seam_span.mem rt ht)]
    exact h.echo ru ((rx.sub (Home.pole rt)).smul ratio_rep)
      (ht.mono fun _ a => Eyelet.up_season a)
  · intro t x ht hx
    obtain ⟨s, _, rt⟩ := seam_span ht
    have hy : PolyGrowth (fun i => ratio i • (x i - pole i (t i))) :=
      h.finite (ht.mono fun _ a => Eyelet.up_season a) hx
    have hi := (ratio_rep.inv Slot.Nscl_pos.ne').poly
    refine ((hi.smul hy).add (Home.pole rt).poly).congr (holds_of_all fun i => ?_)
    rw [Pi.add_apply, inv_smul_smul₀ (scalePower_pos ..).ne', sub_add_cancel]

lemma seat (h : Mirror season Q r.q) :
    Ev i, ∀ t x, t ∈ season i → ‖x‖ ≤ acr 1180 i → 0.999 ≤ Q i t x := by
  nonstandard
  intro t x ht hx
  obtain ⟨s, hs, rt⟩ := season_span ht
  obtain ⟨y, ry⟩ := VRep.of_poly (polyGrowth_iff_le_scalePower.mpr ⟨_, hx⟩)
  have hy := norm_mono (clen_nonneg _) (ry.clen.le (represents_cpowN _) hx)
  rw [norm_clen, sub_eq_add_neg, cpowN_add, mul_comm] at hy
  have e := h.echo rt ry ht
  rw [Shoal.inscribed hs hy] at e
  have r : Represents (fun _ => (0.999 : ℝ)) (0.999 : 𝓡) := .ofScientific ..
  exact (r.lt e (by norm_num)).mono fun _ a => a.le

lemma apart (d : Mirror wakes D r.d) (e : Mirror pockets E r.e) :
    Ev i, ∀ t x, t ∈ pockets i → 0.001 ≤ D i t x → E i t x < 0.001 := by
  nonstandard
  intro t x ht hx
  obtain ⟨s, hs, rt⟩ := pockets_span ht
  have hw : Ev i, t i ∈ wakes i :=
    ht.mono fun _ a => ⟨(by norm_num : (0.13 : ℝ) ≤ 1).trans a.1, a.2⟩
  obtain ⟨y, ry, hy⟩ := d.active rt hw hx
  have h := dust (e.echo rt ry ht) (Shoal.separation hs hy)
    (by norm_num : (0 : ℝ) < 0.001)
  exact h.mono fun _ hi => (le_abs_self _).trans_lt hi

end

lemma clean (q : Mirror season Q r.q) (d : Mirror wakes D r.d)
    (fix : ∀ i t, t ≤ brake i → D i t = halo (dRad i)) : Echo ∧ Classic := by
  have e := pocket q
  refine ⟨⟨q.echo, d.echo, e.echo, echo_minus⟩, ⟨?_⟩⟩
  filter_upwards [
      q.bounds season_span Shoal.room.toCMask q_tail,
      d.bounds wakes_span Shoal.main.toCMask d_tail,
      e.bounds pockets_span Shoal.pocket.toCMask e_tail,
      bounds_minus, seat q, apart d e] with i bq bd be bs ins sep
  exact ⟨bq, be, bd, bs, ins _ _, fun _ => fix i _, sep _ _⟩

end almanac
end Imprint

/-! ### Marker anchors (ordinary indices) -/

section anchors

variable [Scale] [p : Params] [FarApart] {i : ℕ} [Funded i]

lemma reserves [Almanac] [Stamped i] : Reserves i := by
  have hlate : 1 ≤ lastTime i := (Age.R.good i).one_lt_last.le
  have hd := Stamped.rounds (i := i) (t := 0.18)
    ⟨by norm_num, (by norm_num : (0.18 : ℝ) ≤ 1).trans hlate⟩
    (le_add_of_le_of_nonneg (by norm_num) (by bank []))
  have rad : 0 < dRad i := by bank []
  have around {r} {x : R3} (hx : dist x (recipient i) ≤ r) :
      ‖x‖ ≤ r + (MemoryGeometry.Root.system i).spanW 0.80 :=
    (MemoryGeometry.norm_triangle ..).trans
      (add_le_add hx (MemoryGeometry.Root.system i).recipient_norm.le)
  constructor
  · apply Metric.closedBall_subset_closedBall'
    rw [subreserve, recipient, MemoryGeometry.Root.reserve_dist, ← gift]
    linarith only [show 0 ≤ gift i by bank []]
  · intro x t hx
    refine le_trans (by norm_num : (0.99 : ℝ) ≤ 1) (halo_one (by bank []) ?_)
    exact (around hx).trans (by bank [])
  · intro x hx
    have h := around hx
    exact ⟨h.trans (by bank []), le_trans (by norm_num : (0.99 : ℝ) ≤ 0.999)
      (Stamped.inscribed ⟨le_rfl, zero_le_one.trans hlate⟩ (h.trans (by bank [])))⟩
  · unfold assist
    constructor <;> dsimp only
    · bank []
    · linarith only [rad]
    · bank []
  · intro x hx
    change dist x 0 ≤ _
    rw [dist_zero_right, assist]
    rw [hd] at hx
    have h := (le_min_iff.mp ((le_max_iff.mp hx).resolve_left (by norm_num))).2
    apply (div_le_iff₀ rad).mp
    linarith only [h]
  · intro x hx
    change dist x 0 ≤ 1.01 * (1.41 * dRad i) at hx
    rw [dist_zero_right] at hx
    rw [hd]
    refine le_max_of_le_right (le_min (by norm_num) ?_)
    rw [le_sub_comm]
    exact (div_le_iff₀ rad).mpr (by linarith only [hx, rad])

end anchors

open Imprint in
public theorem imprint :
    WStep (FarApart Guard.Shoal BufferedCylinder.DayOK BufferedCylinder.Dates)
      (Almanac Echo Classic : Moored) := by
  filter_upwards with p
  intros
  obtain ⟨q, hq⟩ := clip season_span Shoal.room.toCMask q_tail
  obtain ⟨d, hd, fix⟩ := round_d
  let a : Almanac := ⟨q, d⟩
  obtain ⟨e, c⟩ := Imprint.clean hq hd fix
  refine ⟨a, e, c, ⟨?_⟩⟩
  filter_upwards [eventually_funded, Classic.good] with i _ _
  exact reserves

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
