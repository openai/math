module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketReadout.Screen
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Verify.Geometry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Unrolled
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Wrapping a screen

The screen gives flow on the unwrapped coordinates and position on these
coordinates. To use the physical verification theorem we need a motion of
material labels in a standard annulus. Let an initial unwrapped coordinate
be an unwrapped label: it corresponds to a label in the annulus by a
wrapping map. Now for a wrapped label we can flow since launch:

    unwrapped label ---flow---> current coordinates
           |                           |
         wrap                        position
           |                           |
           v                           v
    label in annulus -------> physical space

Wrap and position are graph charts with positive height and the same deck
translations; the flow respects these translations too (by uniqueness).
This gives regularity and injectivity of the bottom map, and a way to
bound it. We also track label ranges (width, faces and axial truncation),
for later verifying motion equations.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.PacketReadout
open Analysis.AsymptoticField InteriorSeam Set Endpoint
open Polar hiding rad
open PhysicalExtension (breeze)

set_option autoImplicit false
variable [Scale]

/-! ## Label geometry -/

/-- Both buffer and extension in the label. -/
def fringe : 𝓡 := cpowN (-budget)

def markings := Ioo (-fringe) (1 + fringe)
def annulus : Set AsymptoticVector3 := rad ⁻¹' markings

/-- Radial marking of an unwrapped label: wide level scaled to [0, 1]. -/
def mark (u : AsymptoticVector3) := u 2 / wide.hi

/-- Unwrapped labels, with some extension. -/
def labels : Set AsymptoticVector3 := mark ⁻¹' markings

/-- Height (area) in the label annulus. -/
def gauge (u : AsymptoticVector3) := (mark u + 1) / 2

def wrap (u : AsymptoticVector3) := polar (u 0) (u 1) (gauge u)

/-- An arbitrary lift of a label. -/
def unwrap (a : AsymptoticVector3) : AsymptoticVector3 := ![a 2, lower a 1, rad a * wide.hi]

lemma fringe_pos : 0 < fringe := cpowN_pos _

lemma fringe_lt : fringe < 1/4 := by
  apply col_lt (by norm_num)
  rw [norm_quarter, fringe, norm_cpowN, Real.exp_lt_one_iff]
  norm_num [budget]

lemma fringe_small : ‖fringe‖ ≤ wide.margin := by
  change ‖cpowN (-budget)‖ ≤ ‖eta‖ * Real.exp (-1e26)
  rw [norm_cpowN, norm_cpowN, ← Real.exp_add, Real.exp_le_exp]
  norm_num [budget, Ex.eta]

lemma hi_one : 1 ≤ wide.hi := by
  change 1 ≤ (eta + 2) * 18 * (4 - 1/2)
  linarith [show 0 < eta from cpowN_pos _]

lemma norm_hi : ‖wide.hi‖ = 1 := by
  refine wide.norm_hi.antisymm ?_
  rw [← norm_one (α := 𝓡)]
  exact norm_mono zero_le_one hi_one

lemma markings_mem : Icc (0 : 𝓡) 1 ⊆ markings :=
  Icc_subset_Ioo (neg_lt_zero.mpr fringe_pos) (lt_add_of_pos_right _ fringe_pos)

lemma rad_eq (a : AsymptoticVector3) : rad a = 2 * area a - 1 := by
  rw [two_mul_area]; rfl

lemma gauge_eq (u : AsymptoticVector3) : 2 * gauge u - 1 = mark u := by
  rw [gauge, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

lemma mark_reg : RegularOn mark univ :=
  (RegularOn.id.apply 2).div (.const _) (fun _ _ => wide_hi_pos.ne')

lemma labels_open : OpenRep labels :=
  (OpenRep.Ioo _ _).preimage mark_reg.ni

lemma annulus_open : OpenRep annulus :=
  (OpenRep.Ioo _ _).preimage Verify.ni_rad

variable {u v : AsymptoticVector3}

lemma gauge_mem (hu : u ∈ labels) : gauge u ∈ Icc (1/4) 2 := by
  obtain ⟨lo, hi⟩ : mark u ∈ markings := hu
  have hf : fringe ≤ 1/2 := fringe_lt.le.trans (by norm_num)
  apply height_mem <;> rw [gauge_eq]
  · exact (neg_le_neg hf).trans lo.le
  exact hi.le.trans ((add_le_add le_rfl hf).trans (by norm_num))

lemma gauge_pos (hu : u ∈ labels) : 0 < gauge u :=
  lt_of_lt_of_le (by norm_num) (gauge_mem hu).1

lemma gauge_reg : RegularOn gauge univ :=
  (mark_reg.add (.const _)).div (.const _) (fun _ _ => two_ne_zero)

lemma mark_unwrap (a : AsymptoticVector3) : mark (unwrap a) = rad a :=
  mul_div_cancel_right₀ _ wide_hi_pos.ne'

lemma wrap_unwrap (a : AsymptoticVector3) : wrap (unwrap a) = a := by
  have eq : gauge (unwrap a) = area a := by
    rw [gauge, mark_unwrap, rad_eq, sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero]
  -- Generalize the polar vector before reducing coordinates.
  have e (x : AsymptoticVector3) (z b : 𝓡) (hz : x 0 = z)
      (h : gauge ![z, x 1, b] = x 2) : wrap ![z, x 1, b] = polarize x := by
    subst z
    rw [wrap, polarize, h]
    rfl
  exact (e (lower a) _ (rad a * wide.hi) (lower_zero a)
    (eq.trans (lower_two a).symm)).trans (polarize_lower a)

lemma unwrap_mem {a : AsymptoticVector3} (ha : a ∈ annulus) : unwrap a ∈ labels := by
  change mark _ ∈ markings
  rwa [mark_unwrap]

lemma lift_exists {a : AsymptoticVector3} (ha : a ∈ annulus) : ∃ u ∈ labels, wrap u = a :=
  ⟨_, unwrap_mem ha, wrap_unwrap _⟩

lemma rad_wrap (hu : u ∈ labels) : rad (wrap u) = mark u := by
  rw [rad_eq, wrap, area_polar _ _ (gauge_pos hu).le, gauge_eq]

lemma wrap_mem (hu : u ∈ labels) : wrap u ∈ annulus := by
  change rad _ ∈ markings
  rwa [rad_wrap hu]

lemma wind {n} (hu : u ∈ labels) (hn : n ∈ cInt) : wrap (u + turn n) = wrap u := by
  have h : gauge (u + turn n) = gauge u := by simp [gauge, mark]
  rw [wrap, h]
  exact (polar_eq (gauge_pos hu) (gauge_pos hu)).mpr ⟨by simp, turn_wave _ hn, rfl⟩

lemma wound (hu : u ∈ labels) (hv : v ∈ labels) (e : wrap u = wrap v) :
    ∃ n ∈ cInt, v = u + turn n := by
  obtain ⟨h, f, _⟩ := (polar_eq (gauge_pos hu) (gauge_pos hv)).mp e
  obtain ⟨n, hn, eq⟩ := turn_eq f
  have g : mark u = mark v := by rw [← rad_wrap hu, ← rad_wrap hv, e]
  have k : u 2 = v 2 := div_left_inj' wide_hi_pos.ne' |>.mp g
  refine ⟨_, hn, ?_⟩
  apply ext3 <;> simp [h, k, eq]

lemma level_eq (u : AsymptoticVector3) : u 2 = mark u * wide.hi :=
  (div_mul_cancel₀ _ wide_hi_pos.ne').symm

lemma mark_interior (hu : u 2 ∈ Ioo 0 wide.hi) : mark u ∈ Ioo 0 1 :=
  ⟨div_pos hu.1 wide_hi_pos, (div_lt_one wide_hi_pos).mpr hu.2⟩

lemma label_rim (hu : u ∈ labels) (h : mark u ∉ Icc fringe (1 - fringe)) :
    u 2 ∈ wide.rims := by
  rw [level_eq u]
  obtain ⟨lo, hi⟩ : mark u ∈ markings := hu
  rcases not_and_or.mp h with h | h
  · left
    change ‖mark u * wide.hi - 0‖ ≤ _
    rw [sub_zero, norm_mul, norm_hi, mul_one, ← norm_abs_eq_norm]
    exact (norm_mono (abs_nonneg _) (abs_le.mpr ⟨lo.le, (not_le.mp h).le⟩)).trans fringe_small
  · right
    rw [← sub_one_mul, norm_mul, norm_hi, mul_one, ← norm_abs_eq_norm]
    have le : |mark u - 1| ≤ fringe :=
      abs_le.mpr ⟨by linarith only [not_le.mp h], by linarith only [hi]⟩
    exact (norm_mono (abs_nonneg _) le).trans fringe_small

lemma label_mem (hu : u ∈ labels) : u ∈ wide.space := by
  by_cases h : mark u ∈ Icc fringe (1 - fringe)
  · refine wide.Icc_dom ?_
    rw [level_eq u]
    refine ⟨mul_nonneg (fringe_pos.le.trans h.1) wide_hi_pos.le, ?_⟩
    exact mul_le_of_le_one_left wide_hi_pos.le (h.2.trans (sub_le_self _ fringe_pos.le))
  exact wide.rims_subset (label_rim hu h)

lemma face_level (hm : mark u ∈ ({0, 1} : Set 𝓡)) : ∃ i, u 2 = level i := by
  rw [level_eq u]
  rcases hm with h | h
  · exact ⟨.inner, by rw [h, zero_mul]; rfl⟩
  · exact ⟨.outer, by rw [show mark u = 1 from h, one_mul]; rfl⟩

/-- Outside the buffered core we're either in the collar, or so far along
axis that even moving with the layer we stay far. -/
lemma escapes (hu : u ∈ labels) (ha : wrap u ∉ core (cpowN budget) fringe) :
    u 2 ∈ wide.rims ∨ Real.exp (1000 * meter) < ‖u 0‖ := by
  by_cases h : mark u ∈ Icc fringe (1 - fringe)
  · right
    have big : cpowN budget / 100 ≤ |u 0| :=
      le_of_not_gt fun e => ha ⟨e.le, by rwa [rad_wrap hu]⟩
    have := norm_mono (div_nonneg (cpowN_pos _).le (by norm_num)) big
    rw [norm_div, norm_cpowN, norm_ofNat_col, div_one, norm_abs_eq_norm] at this
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num [meter, budget])) this
  exact .inl (label_rim hu h)

/-! ## Following labels -/

def here (t : 𝓡) (x : AsymptoticVector3) : Spot := ((t, 0), x)

namespace Screen
open Function Filter Topology

variable {t : 𝓡} {s : Spot} {u v a x : AsymptoticVector3}

lemma domain_open : IsOpen stage :=
  watch.open_strip wide.isOpen_dom

lemma time_open : OpenRep watch.I :=
  OpenRep.Ioo _ _

lemma base_mem (ht : t ∈ watch.I) : (t, 0) ∈ watch.base :=
  ⟨ht, show ‖(0 : 𝓡)‖ < watch.rad by simpa using watch.pos⟩

lemma here_mem (ht : t ∈ watch.I) (hu : u ∈ labels) :
    here t u ∈ stage :=
  ⟨base_mem ht, label_mem hu⟩

lemma nhds_labels (ht : t ∈ watch.I) (hu : u ∈ labels) :
    watch.I ×ˢ labels ∈ 𝓝 (t, u) :=
  (watch.open_I.prod labels_open.isOpen).mem_nhds ⟨ht, hu⟩

lemma nhds_annulus (ht : t ∈ watch.I) (ha : a ∈ annulus) :
    watch.I ×ˢ annulus ∈ 𝓝 (t, a) :=
  (watch.open_I.prod annulus_open.isOpen).mem_nhds ⟨ht, ha⟩

variable [ExRad] (d : Screen)

/-- Current coordinates of an unwrapped label. -/
def frame (t : 𝓡) (u : AsymptoticVector3) := d.F (here t u)

def ride (t : 𝓡) (u : AsymptoticVector3) := here t (d.frame t u)

/-- A graph between the faces, used for switching vacua. Area on it,
taking polar coordinates from a given physical point. -/
def ridge (t : 𝓡) (x : AsymptoticVector3) :=
  d.f.height (setQ (here t (lower x)) (wide.hi/2))

open Classical in
/-- The physical verification data: particles, layer pressure and gauge read
through the unwrapped chart; vacuum potential switched at the ridge. -/
def trial : Verify.Trial where
  U := breeze
  Y t a := d.P (d.ride t (unwrap a))
  p t a := d.f.pressure (d.ride t (unwrap a)) - U^2 / 2
  ψ a := d.f.init (d.ride watch.start (unwrap a))
  φ t x := if area x < d.ridge t x then d.φ .inner t x else d.φ .outer t x
  start := Time.start - 1
  finish := Time.stop
  t₀ := watch.start
  δ := fringe
  X := cpowN budget
  ε := fringe

lemma ride_mem (ht : t ∈ watch.I) (hu : u ∈ labels) : d.ride t u ∈ stage :=
  d.flow.mem _ (here_mem ht hu)

lemma freeze (ht : t ∈ watch.I) (hu : u ∈ labels) (h : u 2 ∈ wide.rims) :
    d.frame t u 2 = u 2 :=
  d.flow.freeze _ (here_mem ht hu) (.inl h)

lemma face (ht : t ∈ watch.I) (hu : u ∈ labels) {i} (h : u 2 = level i) :
    (d.ride t u).2 2 = level i :=
  (d.freeze ht hu (h.symm ▸ level_rim i)).trans h

lemma in_halo (ht : t ∈ watch.I) (hu : u ∈ labels)
    (h : wrap u ∉ core (cpowN budget) fringe) : halo (d.ride t u) := by
  rcases escapes hu h with h | h
  · left
    change d.frame t u 2 ∈ _
    rwa [d.freeze ht hu h]
  · right
    have g : ‖d.frame t u 0 - u 0‖ ≤ Real.exp (1000 * meter) :=
      (d.flow.jet _ (here_mem ht hu)).apply 0 |>.norm
    by_contra! small
    apply h.not_ge
    exact um_pass (um_symm g) (small.trans (Real.exp_le_exp.mpr (by norm_num [meter])))

lemma frame_inj (ht : t ∈ watch.I) : InjOn (d.frame t) labels :=
  fun _ hu _ hv e => (d.flow.bij _ (base_mem ht)).injOn (label_mem hu) (label_mem hv) e

/-- The interior of the layer is covered by interior labels. -/
lemma reach (ht : t ∈ watch.I) (hx : x 2 ∈ Ioo 0 wide.hi) :
    ∃ u ∈ labels, mark u ∈ Ioo 0 1 ∧ d.frame t u = x := by
  obtain ⟨y, hy, rfl⟩ := (d.flow.bij _ (base_mem ht)).surjOn
    (show x ∈ wide.space from wide.Icc_dom (Ioo_subset_Icc_self hx))
  have my : y 2 ∈ Ioo 0 wide.hi := by
    rcases d.flow.same_level_or_mid (s := here t y) ⟨base_mem ht, hy⟩ with e | h
    · change _ = y 2 at e
      rw [← e]; exact hx
    exact h.1
  have m := mark_interior my
  exact ⟨y, markings_mem (Ioo_subset_Icc_self m), m, rfl⟩

lemma height_pos (hs : s ∈ stage) : 0 < d.f.height s :=
  (d.surface s hs).mem

lemma height_unit (hs : s ∈ stage) : ‖d.f.height s‖ = 1 :=
  unit_of_height (d.narrow _ hs)

lemma area_place (hs : s ∈ stage) : area (d.P s) = d.f.height s :=
  area_polar _ _ (d.height_pos hs).le

/-! ## Deck transformations and injectivity -/

lemma winding_height (hs : s ∈ stage) {n} (hn : n ∈ cInt) :
    d.f.height (s.1, s.2 + turn n) = d.f.height s :=
  congrArg (fun z => z.2.1.2) (d.periodic s hs _ hn)

lemma winding_place (hs : s ∈ stage) {n} (hn : n ∈ cInt) :
    d.P (s.1, s.2 + turn n) = d.P s := by
  change polar (s.2 0 + _) (s.2 1 + _) (d.f.height _) = _
  rw [turn_zero, add_zero, d.winding_height hs hn]
  exact (polar_eq (d.height_pos hs) (d.height_pos hs)).mpr ⟨rfl, turn_wave _ hn, rfl⟩

lemma frame_wind (ht : t ∈ watch.I) (hu : u ∈ labels) {n} (hn : n ∈ cInt) :
    d.frame t (u + turn n) = d.frame t u + turn n := by
  rw [frame]
  exact d.flow.shift _ (turn_two _) (fun _ hs => congrArg Prod.fst (d.periodic _ hs _ hn))
    (here_mem ht hu)

private lemma ride_lift (ht : t ∈ watch.I) (hu : u ∈ labels) :
    ∃ n ∈ cInt, d.ride t (unwrap (wrap u)) = ((d.ride t u).1, (d.ride t u).2 + turn n) := by
  obtain ⟨n, hn, e⟩ := wound hu (unwrap_mem (wrap_mem hu)) (wrap_unwrap _).symm
  exact ⟨_, hn, by rw [e, ride, d.frame_wind ht hu hn]; rfl⟩

lemma Y_pol (ht : t ∈ watch.I) (hu : u ∈ labels) :
    d.trial.Y t (wrap u) = d.P (d.ride t u) := by
  obtain ⟨_, hn, e⟩ := d.ride_lift ht hu
  exact (congrArg d.P e).trans (d.winding_place (d.ride_mem ht hu) hn)

private lemma film_pol (ht : t ∈ watch.I) (hu : u ∈ labels) :
    d.f (d.ride t (unwrap (wrap u))) = d.f (d.ride t u) := by
  obtain ⟨_, hn, e⟩ := d.ride_lift ht hu
  exact (congrArg d.f e).trans (d.periodic _ (d.ride_mem ht hu) _ hn)

lemma p_pol (ht : t ∈ watch.I) (hu : u ∈ labels) :
    d.trial.p t (wrap u) = d.f.pressure (d.ride t u) - U^2 / 2 :=
  congrArg (fun z => z.2.2.1 - U^2 / 2) (d.film_pol ht hu)

lemma ψ_pol (hu : u ∈ labels) :
    d.trial.ψ (wrap u) = d.f.init (d.ride watch.start u) :=
  congrArg (fun z => z.2.2.2) (d.film_pol watch.start_mem hu)

lemma vertical {s' : Spot} (hs : s ∈ stage) (hs' : s' ∈ stage)
    (h : s.1 = s'.1) (hz : s.2 0 = s'.2 0) (ha : s.2 1 = s'.2 1)
    (eq : d.f.height s = d.f.height s') :
    s.2 2 = s'.2 2 := by
  have e : setQ s (s'.2 2) = s' := by
    rw [setQ, h, hz, ha]
    exact setQ_self _
  refine (d.increasing s hs.1).injOn hs.2 hs'.2 ?_
  simpa only [setQ_self, e]

lemma same_place {s' : Spot} (hs : s ∈ stage) (hs' : s' ∈ stage)
    (h : s.1 = s'.1) (eq : d.P s = d.P s') : ∃ n ∈ cInt, s'.2 = s.2 + turn n := by
  obtain ⟨hz, ha, he⟩ := (polar_eq (d.height_pos hs) (d.height_pos hs')).mp eq
  obtain ⟨n, hn, en⟩ := turn_eq ha
  let r : Spot := (s.1, s.2 + turn n)
  have ez : r.2 0 = s'.2 0 := by simpa [r]
  have hr : r ∈ stage :=
    ⟨hs.1, show s.2 2 + turn n 2 ∈ wide.dom by simpa using hs.2⟩
  have : r.2 = s'.2 := ext3 ez en.symm
    (d.vertical hr hs' h ez en.symm ((d.winding_height hs hn).trans he))
  exact ⟨_, hn, this.symm⟩

/-- Two equal positions mean the coordinates differ at most by winding,
over which we have equivariance of the flow; so we can pull back to labels
with the same winding difference and hence wrapping to the same label. -/
lemma inj (ht : t ∈ watch.I) : InjOn (d.trial.Y t) annulus := by
  intro a ha b hb eq
  obtain ⟨u, hu, rfl⟩ := lift_exists ha
  obtain ⟨v, hv, rfl⟩ := lift_exists hb
  rw [d.Y_pol ht hu, d.Y_pol ht hv] at eq
  obtain ⟨n, hn, e⟩ := d.same_place (d.ride_mem ht hu) (d.ride_mem ht hv) rfl eq
  have m : u + turn n ∈ labels := by simpa [labels, mark] using hu
  have : v = u + turn n := d.frame_inj ht hv m (by rw [d.frame_wind ht hu hn]; exact e)
  rw [this, wind hu hn]

lemma outside (ht : t ∈ watch.I) (ha : a ∈ annulus) :
    1/2 ≤ dotProduct (d.trial.Y t a) (d.trial.Y t a) := by
  obtain ⟨u, hu, rfl⟩ := lift_exists ha
  rw [d.Y_pol ht hu]
  let s := d.ride t u
  have hs : s ∈ stage := d.ride_mem ht hu
  have e : dotProduct (d.P s) (d.P s) =
      2 * d.f.height s + (d.P s 2)^2 := by
    rw [← d.area_place hs, two_mul_area, dotProduct, Fin.sum_univ_three]
    simp [sq]
  change _ ≤ dotProduct (d.P s) _
  rw [e]
  linarith only [(d.narrow _ hs).1, sq_nonneg (d.P s 2)]

/-! ## Regularity of the maps above -/

lemma reg_frame : RegularOn (uncurry d.frame) (watch.I ×ˢ labels) :=
  d.flow.reg.comp ((RegularOn.id.fst.prod (.const _)).prod RegularOn.id.snd)
    (fun _ h => here_mem h.1 h.2)

lemma reg_ride : RegularOn (uncurry d.ride) (watch.I ×ˢ labels) :=
  (RegularOn.id.fst.prod (.const _)).prod d.reg_frame

lemma frame_at (ht : t ∈ watch.I) (hu : u ∈ labels) : RegularAt (d.frame t) u :=
  (d.reg_frame.regAt (nhds_labels ht hu)).holdLeft

lemma F_at (hs : s ∈ stage) : RegularAt d.F s :=
  d.flow.reg.regAt (domain_open.mem_nhds hs)

lemma P_at (hs : s ∈ stage) : RegularAt d.P s :=
  d.place.regAt (domain_open.mem_nhds hs)

lemma f_at (hs : s ∈ stage) : RegularAt d.f s :=
  d.flow.traf.reg.regAt (domain_open.mem_nhds hs)

end Screen

/-! ## Wrapping as a verification chart -/

open Function Filter Topology
open Verify (cell)

/-- Intermediate exponent for descent. -/
def cost : ℝ := 1e121

omit [Scale] in
lemma cost_pos : 0 ≤ cost := by norm_num [cost]

lemma wrap_reg : RegularOn wrap labels :=
  Asymptotic.RegOn.polar (RegularOn.id.apply 0) (RegularOn.id.apply 1)
    (gauge_reg.mono (subset_univ _)) (fun _ => gauge_pos)

lemma det_wrap (hu : u ∈ labels) :
    (jacobianWithin univ wrap u).det = -(1 / wide.hi / 2) := by
  unfold wrap
  rw [det_graph (gauge_reg.regAt univ_mem) (gauge_pos hu)]
  unfold gauge mark
  congr 1
  chain_cd
  simp [asymptoticUnitVec]

private abbrev test : Set (𝓡 × AsymptoticVector3) := cell (-cost)

omit [Scale] in
lemma tiny_le : Real.exp (-cost) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr cost_pos)

private lemma upper_id (q : 𝓡 × AsymptoticVector3) :
    CJetOffset test (fun y => y) q (Real.exp (-cost)) :=
  .id_box _ (Real.exp_nonneg _)

/-- Transverse components controlled (only axial coordinate can be large). -/
private def XY (q : 𝓡 × AsymptoticVector3) (g : 𝓡 × AsymptoticVector3 → AsymptoticVector3) : Prop :=
  JetBound test (fun y => g y 0) q 1 ∧ JetBound test (fun y => g y 1) q 1

private lemma xy {q : 𝓡 × AsymptoticVector3}
    {x : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {h : 𝓡 × AsymptoticVector3 → 𝓡}
    (hx : CJetOffset test x q 1) (hh : CJetOffset test h q 1)
    (hp : 0 < h q) (hu : ‖h q‖ = 1) :
    XY q (fun y => polar (x y 0) (x y 1) (h y)) := by
  have a : CJetOffset test (fun y => x y 1) q 1 := hx.offset.apply 1
  have hj := Polar.cjet_xy (z := fun y => x y 0) (Y := h) (by rw [hu]; exact hh.cjet hu.le)
    hp a.toMap
  rw [hu, Real.sqrt_one] at hj
  exact hj

private lemma wrap_xy (t) (hu : u ∈ labels) : XY (t, u) (fun y => wrap y.2) := by
  have v := (upper_id (t, u)).snd.mono tiny_le
  apply xy v _ (gauge_pos hu) (unit_of_height (gauge_mem hu))
  have h : CJetOffset test (fun y => y.2 2) (t, u) 1 := v.offset.apply 2
  have h := ((h.div_const wide.hi).add_const 1).div_const 2
  rw [norm_hi, norm_ofNat_col, div_one, div_one] at h
  exact h

namespace Screen

private lemma chart_wrap (t : 𝓡) (hu : u ∈ labels) :
    FiberJet (Real.exp cost) (fun y => wrap y.2) (t, u) where
  large := Real.one_le_exp cost_pos
  jetNorm := by
    rw [← Real.exp_neg]
    have hj : CJetOffset test (fun y => wrap y.2) (t, u) 1 := by
      obtain ⟨x, y⟩ := wrap_xy t hu
      apply JetBound.pi zero_le_one
      apply cases_fin_three
      · exact x.toOffset
      · exact y.toOffset
      · exact ((upper_id (t, u)).snd.mono tiny_le).offset.apply _
    exact (hj.mono (Real.one_le_exp cost_pos)).toMap
  thick := by
    rw [← Real.exp_neg, det_wrap hu, norm_neg, norm_div, norm_div, norm_ofNat_col,
      norm_one, norm_hi, div_one, div_one]
    exact tiny_le

lemma wrap_surj (hu : u ∈ labels) (v : AsymptoticVector3) :
    ∃ w, dirDerivWithin univ w wrap u = v :=
  surjective_dirDerivWithin (chart_wrap 0 hu).det_ne v

/-! ## Caps on displacement, pressure and initial potential -/

omit [Scale] in
lemma funds : meter ≤ budget := by norm_num [meter, budget]

omit [Scale] in
lemma rich : 0 ≤ budget := by norm_num [budget]

lemma breeze_le : ‖breeze‖ ≤ Real.exp budget := by
  rw [breeze, norm_smul, norm_asymptoticUnitVec, mul_one]
  unfold budget
  tfast

variable [ExRad] (d : Screen)

private abbrev space := AsymptoticVector3 × 𝓡 × 𝓡

/-- Trial displacement (rather than absolute position, since there's no axial
bound), pressure and potential component, to descend together. The last gives
the trial gauge when evaluated at launch time. -/
private def records (x : 𝓡 × AsymptoticVector3) : space :=
  (d.trial.Y x.1 x.2 - x.2, d.trial.p x.1 x.2, d.f.init (d.ride x.1 (unwrap x.2)))

private abbrev upper (q : 𝓡 × AsymptoticVector3) : space :=
  let s := d.ride q.1 q.2
  (d.P s - wrap q.2, d.f.pressure s - U^2 / 2, d.f.init s)

private lemma pull : EqOn (fun y => d.records (y.1, wrap y.2)) d.upper (watch.I ×ˢ labels) := by
  rintro ⟨t, u⟩ ⟨ht, hu⟩
  refine Prod.ext (congrArg (· - _) (d.Y_pol ht hu)) (Prod.ext (d.p_pol ht hu) ?_)
  exact congrArg (fun z => z.2.2.2) (d.film_pol ht hu)

private lemma reg_upper : RegularOn d.upper (watch.I ×ˢ labels) := by
  have m : MapsTo (uncurry d.ride) (watch.I ×ˢ labels) stage := fun _ h => d.ride_mem h.1 h.2
  have f := (d.flow.traf.reg.comp d.reg_ride m).snd.snd
  exact ((d.place.comp d.reg_ride m).sub (wrap_reg.comp RegularOn.id.snd (fun _ h => h.2))).prod
    ((f.fst.sub (.const _)).prod f.snd)

variable {t : 𝓡}

private lemma jet_upper (ht : t ∈ watch.I) (hu : u ∈ labels) :
    JetBound test d.upper (t, u) (Real.exp budget) := by
  let z := uncurry here (t, u)
  let s := uncurry d.ride (t, u)
  have hs := d.ride_mem ht hu
  have j := upper_id (t, u)
  have jt : CJetOffset test (fun y => (y.1, (0 : 𝓡))) (t, u) (Real.exp (-cost)) :=
    j.fst.prod_same ((CJetOffset.const _).mono (Real.exp_nonneg _))
  have zt : CJetOffset test (uncurry here) (t, u) (Real.exp (-cost)) := jt.prod_same j.snd

  -- Flow displacement has a full bound; frame itself has an offset bound.
  have travel := d.flow.jet z (here_mem ht hu)
  have δ : Real.exp (-cost) ≤ Real.exp (-1000 * meter) :=
    Real.exp_le_exp.mpr (by norm_num [meter, cost])
  have δ' : Real.exp (-cost) ≤ Real.exp (-2 * meter) :=
    Real.exp_le_exp.mpr (by norm_num [meter, cost])
  have f : CJetOffset test (uncurry d.frame) (t, u) (Real.exp (-2 * meter)) := by
    have g := zt.feedOffset ((travel.toOffset.toMap.narrow (Real.exp_pos _) δ
      (b := Real.exp (-2 * meter)) (by
        rw [← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
        norm_num [meter, cost])).toOffset (Real.exp_nonneg _))
    simpa only [sub_add_cancel] using! g.add_same (zt.snd.mono δ')
  have r : CJetOffset test (uncurry d.ride) (t, u) (Real.exp (-2 * meter)) :=
    (jt.mono δ').prod_same f

  have film := d.flow.traf.jet s hs
  have a : Real.exp (-2 * meter) ≤ Real.exp (-meter) :=
    Real.exp_le_exp.mpr (by norm_num [meter])
  have above := (((r.mono a).feed film).mono (Real.exp_le_exp.mpr funds)).snd.snd
  have scalar : ‖U^2 / 2‖ ≤ Real.exp budget := by
    unfold budget
    tfast
  suffices JetBound test (fun y => d.P (uncurry d.ride y) - wrap y.2) (t, u) (Real.exp budget) from
    this.prod_same ((above.fst.sub_same (.const_of scalar)).prod_same above.snd)

  -- Transverse positions are bounded absolutely. In the axial direction
  -- displacement from label reads directly off the flow.
  have g : CJetOffset (cell (-2 * meter)) d.f s 1 :=
    (film.toOffset.toMap.narrow (Real.exp_pos _) a (by
      rw [← Real.exp_sub, ← Real.exp_add, Real.exp_le_one_iff]
      norm_num [meter])).toOffset zero_le_one
  obtain ⟨x, y⟩ : XY (t, u) (d.P ∘ uncurry d.ride) :=
    xy (f.mono (Real.exp_le_one_iff.mpr (by norm_num [meter])))
      (r.feedOffset g).snd.fst.snd (d.height_pos hs) (d.height_unit hs)
  obtain ⟨x₀, y₀⟩ := wrap_xy t hu
  apply JetBound.pi (Real.exp_nonneg _)
  apply cases_fin_three
  · exact (x.sub_same x₀).mono (Real.one_le_exp rich)
  · exact (y.sub_same y₀).mono (Real.one_le_exp rich)
  · exact (((zt.mono δ).feed travel).apply 0).mono
      (Real.exp_le_exp.mpr (by norm_num [budget, meter]))

private lemma descended : Verify.Cap budget (watch.I ×ˢ annulus) d.records where
  reg := by
    have h : RegularOn (fun y => (y.1, wrap y.2)) (watch.I ×ˢ labels) :=
      RegularOn.id.fst.prod (wrap_reg.comp RegularOn.id.snd (fun _ hy => hy.2))
    refine (h.descend (g := d.records) (d.reg_upper.congr d.pull)
      (time_open.prod labels_open) (fun y hy => (chart_wrap y.1 hy.2).bij)).mono ?_
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    exact ⟨(t, unwrap a), ⟨ht, unwrap_mem ha⟩, Prod.ext rfl (wrap_unwrap _)⟩
  jet := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    obtain ⟨u, hu, rfl⟩ := lift_exists ha
    refine ((chart_wrap t hu).descend (g := d.records) ?_).mono_set ?_
    · rw [← Real.exp_neg]
      exact (d.jet_upper ht hu).congr (d.pull.eventuallyEq_of_mem (nhds_labels ht hu))
    · rw [← Real.exp_nat_mul, ← Real.exp_neg]
      exact Verify.cell_mono (by norm_num [budget, cost])

lemma chart : Verify.Cap budget (watch.I ×ˢ annulus) (fun z => d.trial.Y z.1 z.2 - z.2) :=
  ⟨d.descended.reg.fst, fun _ h => (d.descended.jet _ h).fst⟩

lemma pressure : Verify.Cap budget (watch.I ×ˢ annulus) (uncurry d.trial.p) :=
  ⟨d.descended.reg.snd.fst, fun _ h => (d.descended.jet _ h).snd.fst⟩

lemma potential : Verify.Cap budget annulus d.trial.ψ where
  reg := d.descended.reg.snd.snd.comp ((RegularOn.const _).prod RegularOn.id)
    (fun _ h => ⟨watch.start_mem, h⟩)
  jet a ha := by
    have j : CJetOffset (cell (-budget)) (fun x => (watch.start, x)) a (Real.exp (-budget)) :=
      ((CJetOffset.const _).mono (Real.exp_nonneg _)).prod_same (.id_box _ (Real.exp_nonneg _))
    exact j.feed (d.descended.jet (watch.start, a) ⟨watch.start_mem, ha⟩).snd.snd

lemma reg_Y : RegularOn (uncurry d.trial.Y) (watch.I ×ˢ annulus) :=
  (d.chart.reg.add RegularOn.id.snd).congr (fun _ _ => (sub_add_cancel ..).symm)

variable {a : AsymptoticVector3}

lemma Y_at (ht : t ∈ watch.I) (ha : a ∈ annulus) : RegularAt (d.trial.Y t) a :=
  (d.reg_Y.regAt (nhds_annulus ht ha)).holdLeft

lemma p_at (ht : t ∈ watch.I) (ha : a ∈ annulus) : RegularAt (d.trial.p t) a :=
  (d.pressure.reg.regAt (nhds_annulus ht ha)).holdLeft

end Screen
end HarmonicTransfer.PacketReadout

end

end OAI.MathematicalPhysics.NavierStokes
