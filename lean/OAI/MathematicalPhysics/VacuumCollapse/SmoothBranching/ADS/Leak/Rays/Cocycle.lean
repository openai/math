module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Lipschitz estimates in ray geometry

For the interpolation argument of ADS ysetup. We have matching of symbols
across a seam of spacetime, estimates on the separate pieces; here we get
joint Lipschitz estimates, also putting them together with the short flow
estimates on rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section

open Ultra RM Action Years Matrix WGeo.Ray
open Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E]
  [NormedAddCommGroup F]
  [NormedAddCommGroup G]

variable {b : Budget} {A B : Hy ℝ} {m n : ℤ}

/-! ## Lipschitz estimates by chords -/

/-- Cost 1; change on a chord bounded by A. -/
structure Couple (b : Budget) (A : Hy ℝ) (x y : Hy E) : Prop where
  left : ‖x‖ ≲[b] 1
  right : ‖y‖ ≲[b] 1
  delta : ‖x - y‖ ≲[b] A

namespace Couple

variable {x y z x' y' : Hy E}

lemma congr (h : Couple b A x y) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    Couple b A x' y' :=
  ⟨by vgrow [hx,h.left], by vgrow [hy,h.right], by
    have e : Ev (x-y = x'-y') := (hx.and hy).mono fun e => congrArg₂ _ e.1 e.2
    vgrow [e,h.delta]⟩

lemma refl (hx : ‖x‖ ≲[b] 1) : Couple b A x x :=
  ⟨hx,hx,by simp only [sub_self]; vgrow []⟩

lemma const (x : E) : Couple b A x x := refl (.const _)

lemma trans (h : Couple b A x y) (g : Couple b A y z) : Couple b A x z :=
  ⟨h.left,g.right,by
    have e : Ev (x-y+(y-z) = x-z) := .of_forall (by intro; abel)
    vgrow [e,h.delta,g.delta]⟩

lemma symm (h : Couple b A x y) : Couple b A y x :=
  ⟨h.right,h.left,by simpa only [norm_sub_rev] using h.delta⟩

lemma mono (h : Couple b A x y) (g : A ≲[b] B) : Couple b B x y :=
  ⟨h.left,h.right,h.delta.trans g⟩

lemma lift {c : Budget} (h : Couple b A x y) (hb : b ≤ c := by exact Budget.base_le _) :
    Couple c A x y :=
  ⟨by ugrow [h.left,hb],by ugrow [h.right,hb],by ugrow [h.delta,hb]⟩

lemma add (h : Couple b A x y) (k : Couple b A x' y') : Couple b A (x+x') (y+y') :=
  ⟨by vgrow [h.left,k.left], by vgrow [h.right,k.right], by
    have e : Ev (x+x'-(y+y') = (x-y)+(x'-y')) := .of_forall (by intro; abel)
    vgrow [e,h.delta,k.delta]⟩

lemma far (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) (ha : 1 ≲[b] A) : Couple b A x y :=
  ⟨hx,hy,by vgrow [hx,hy,ha]⟩

lemma prod {x' y' : Hy F} (h : Couple b A x y) (k : Couple b A x' y') :
    Couple b A (x,x') (y,y') :=
  ⟨by vgrow [h.left,k.left], by vgrow [h.right,k.right], by
    change ‖(x-y,x'-y')‖ ≲[b] A
    vgrow [h.delta,k.delta]⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma map (h : Couple b A x y) (L : E →L[ℝ] F) : Couple b A (L x) (L y) :=
  ⟨by vgrow [h.left],by vgrow [h.right],by
   simp only [← map_sub]
   vgrow [h.delta]⟩

lemma bil {x' y' : Hy F} (h : Couple b A x y) (k : Couple b A x' y') (L : E →L[ℝ] F →L[ℝ] G) :
    Couple b A (L x x') (L y y') :=
  ⟨by vgrow [h.left,k.left],by vgrow [h.right,k.right],by
   have e : Ev (L x x'-L y y' = L (x-y) x'+L y (x'-y')) :=
     .of_forall (by intro; rw [map_sub,_root_.sub_apply,map_sub]; abel)
   vgrow [e,h.right,k.left,h.delta,k.delta]⟩

lemma smul {a c : Hy ℝ} (h : Couple b A a c) (k : Couple b A x y) :
    Couple b A (a • x) (c • y) :=
  h.bil k (.lsmul ℝ ℝ)

lemma mul {a c u v : Hy ℝ} (h : Couple b A a c) (k : Couple b A u v) :
    Couple b A (a*u) (c*v) :=
  h.smul k

lemma neg (h : Couple b A x y) : Couple b A (-x) (-y) :=
  h.map (-(ContinuousLinearMap.id ℝ _))

lemma sub (h : Couple b A x y) (k : Couple b A x' y') : Couple b A (x-x') (y-y') := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma fst {x y : Hy (E × F)} (h : Couple b A x y) : Couple b A x.1 y.1 :=
  h.map (.fst ℝ _ _)

lemma snd {x y : Hy (E × F)} (h : Couple b A x y) : Couple b A x.2 y.2 :=
  h.map (.snd ℝ _ _)

lemma inv {a c : Hy ℝ} (h : Couple b A a c) (ha : 1 ≲[b] a) (hc : 1 ≲[b] c) :
    Couple b A a⁻¹ c⁻¹ := by
  refine ⟨by ugrow [ha], by ugrow [hc], ?_⟩
  have h₁ : Ev (a ≠ 0 ∧ c ≠ 0) := by ugrow [ha,hc]
  have e : Ev (a⁻¹ - c⁻¹ = a⁻¹ * (c-a) * c⁻¹) :=
    h₁.mono fun h => inv_sub_inv' h.1 h.2
  ugrow [e,ha,hc,h.symm.delta]

lemma ofPair {k : ℕ} {f g : Hy (E → F)} (h : PairAt b k A f g x y) :
    Couple b A (f x) (g y) :=
  ⟨h.left.val,h.right.val,h.val⟩

end Couple

lemma rad_size {k : ℕ} (x : Hy (V k)) : rad x ≐ ‖x‖ := by
  have h : Ev (‖x‖ ≤ rad x ∧ rad x ≤ Real.sqrt k * ‖x‖) :=
    .of_forall ⟨norm_le_rad _,rad_le _⟩
  ugrow [h]

lemma Couple.rad {k : ℕ} {x y : Hy (V k)} (h : Couple b A x y) :
    Couple b A (rad x) (rad y) := by
  refine ⟨by ugrow [h.left,rad_size x], by ugrow [h.right,rad_size y], ?_⟩
  have he : Ev (|SmoothBranching.rad x - SmoothBranching.rad y| ≤ SmoothBranching.rad (x-y)) := .of_forall (abs_rad_sub_rad_le ..)
  ugrow [he,rad_size (x-y),h.delta]

/-- A vector in the standard-size annulus. -/
abbrev Fat {k : ℕ} (x : Hy (V k)) : Prop := ‖x‖ ≐ 1

namespace Fat
variable {k : ℕ} {x y : Hy (V k)}

lemma size (h : Fat x) : ‖x‖ ≐ 1 := h

lemma rad (h : Fat x) : rad x ≐ 1 := by ugrow [h.size,rad_size x]

lemma pos (h : Fat x) : Ev (0 < SmoothBranching.rad x) := by
  have hn : Ev (0 ≤ SmoothBranching.rad x) := .of_forall (rad_nonneg _)
  ugrow [hn,h.rad]

lemma nz (h : Fat x) : Ev (x ≠ 0) :=
  h.pos.mono fun t => rad_pos_iff.mp t

lemma near (h : Fat x) (he : ‖x-y‖ ≺ 1) : Fat y := by
  unfold Fat
  vgrow! [h.size,he]

end Fat

lemma Couple.dir {k : ℕ} {x y : Hy (V k)} (h : Couple b A x y) (hx : Fat x) (hy : Fat y) :
    Couple b A (dir x) (dir y) :=
  (h.rad.inv (by ugrow [hx.rad]) (by ugrow [hy.rad])).smul h

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma segment_size {x y z : Hy E} (h : Ev (z ∈ segment ℝ x y)) :
    ‖x-z‖ ≲ ‖x-y‖ ∧ ‖z-y‖ ≲ ‖x-y‖ := by
  have he : Ev (‖x-z‖ ≤ ‖x-y‖ ∧ ‖z-y‖ ≤ ‖x-y‖) := by
    filter_upwards [h] with i h
    rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm x z]
    constructor
    · exact (convex_closedBall x _).segment_subset
        (by simp) (by simp [dist_comm]) h
    · exact (convex_closedBall y _).segment_subset (by simp) (by simp) h
  ugrow [he]

section

/-- The standard annulus of ambient space. -/
structure Lot (z : Hy Deck) : Prop where
  base : Fat z.1.2
  freq : Fat z.2

lemma Lot.near {z w : Hy Deck} (h : Lot z) (d : ‖z-w‖ ≺ 1) : Lot w :=

  ⟨h.base.near (by change ‖(z-w).1.2‖ ≺ 1; vgrow [d]),
   h.freq.near (by change ‖(z-w).2‖ ≺ 1; vgrow [d])⟩

lemma Lot.segment {z w y : Hy Deck} (h : Lot z) (d : ‖z-w‖ ≺ 1)
    (hy : Ev (y ∈ segment ℝ z w)) : Lot y :=
  h.near (by ugrow [d,(segment_size hy).1])

lemma zpow_size (m : ℤ) (h : A ≐ 1) : A ^ m ≐ 1 := by
  induction m using Int.induction_on with
  | zero => simp only [zpow_zero]; ugrow []
  | succ n ih =>
    simp only [zpow_natCast, ← Int.natCast_add_one, pow_succ] at *
    ugrow [ih,h]
  | pred n ih =>
    simp only [← neg_add', ← Int.natCast_add_one, _root_.zpow_neg,
      zpow_natCast, pow_succ] at *
    ugrow [ih,h]

variable [HPeriod] {f : Hy (Panel E)}

lemma Ink.lot_jet (hf : Ink b A m f) (s : Hy Bool) {z : Hy Deck} (hz : Lot z) :
    AllJetAt b A (look s f) z := by
  let l : Hy ℝ := rad z.1.2
  let r : Hy ℝ := rad z.2
  let g : Hy (Deck → Deck) := fun w => ((w.1.1,l⁻¹ • w.1.2), r⁻¹ • w.2)
  have read : AllJetAt b A (look s f) (g z) := by
    refine (hf.jet (readSpot s z).view (hz.freq.nz.mono fun h => Spot.view_unit h)).congr_point ?_
    filter_upwards [hz.base.nz] with _ h
    change ((_,(unit z.1.2).1),_) = _
    rw [unit_val h]; rfl
  have center : AllJetAt b 1 (fun w => g w - g z) z := by
    have c := Division.jet_center (b := b) z
    refine (c.fst.fst.prodMk ?_).prodMk ?_
    · change AllJetAt b 1 (fun w => l⁻¹ • w.1.2 - l⁻¹ • z.1.2) z
      simp only [← smul_sub]
      exact ((AllJetAt.const (A := 1) (by ugrow [hz.base.rad])).smul c.fst.snd).mono (by ugrow [])
    · change AllJetAt b 1 (fun w => r⁻¹ • w.2 - r⁻¹ • z.2) z
      simp only [← smul_sub]
      exact ((AllJetAt.const (A := 1) (by ugrow [hz.freq.rad])).smul c.snd).mono (by ugrow [])
  have fact : AllJetAt b 1 (fun _ => r ^ m) z :=
    .const (by ugrow [zpow_size m hz.freq.rad])
  refine ((fact.smul (read.comp_centered center)).mono (by ugrow [])).congr ?_
  filter_upwards [hf.law,hz.base.pos,hz.freq.pos,hz.freq.nz] with _ h hl hr hn
  filter_upwards [continuousAt_snd.eventually_ne hn] with w hw
  have e : look s f (g w) = f ((readSpot s w).dil r⁻¹) := by
    unfold g look readSpot
    rw [unit_smul (inv_pos.mpr hl)]; rfl
  change 0 < r at hr
  rw [e, h.dil (x := readSpot s w) hw (inv_pos.mpr hr),smul_smul,_root_.inv_zpow,mul_inv_cancel₀ (zpow_ne_zero _ hr.ne'),
    one_smul]
  rfl

lemma Ink.lot (hf : Ink b 1 m f) (s : Hy Bool) {z w : Hy Deck} (hz : Lot z) (hw : Lot w)
    (d : ‖z-w‖ ≲[b] A) :
    Couple b A (look s f z) (look s f w) := by
  by_cases h : ‖z-w‖ ≺ 1
  · exact .ofPair (PairAt.of_segment (k := 0) (fun _ hy => hf.lot_jet s (hz.segment h hy) _) d)
  · exact .far (hf.lot_jet s hz).val (hf.lot_jet s hw).val (by ugrow [d,h])

end

open Seam

lemma Seam.cross {x y : Spot} (hx : x.admits) (hy : y.admits) :
    ∃ z ∈ segment ℝ (place x) (place y), x.side = y.side ∨ last z = 0 := by
  by_cases e : x.side = y.side
  · exact ⟨_, left_mem_segment .., .inl e⟩
  have h : 0 ∈ uIcc (last (place x)) (last (place y)) := by
    have hx' := (read_admits x.place_ne x.side).mp (by rwa [readSpot_place])
    have hy' := (read_admits y.place_ne y.side).mp (by rwa [readSpot_place])
    generalize x.side = i, y.side = j at *
    cases i <;> cases j
    · contradiction
    · exact mem_uIcc.mpr (.inl ⟨hx',hy'⟩)
    · exact mem_uIcc.mpr (.inr ⟨hy',hx'⟩)
    · contradiction
  have hc : Continuous last := by unfold last; fun_prop
  have p := (convex_segment (place x) (place y)).isPreconnected
  have hz : 0 ∈ last '' segment ℝ (place x) (place y) := by
    rcases mem_uIcc.mp h with h|h
    · exact p.intermediate_value (left_mem_segment ..) (right_mem_segment ..) hc.continuousOn h
    · exact p.intermediate_value (right_mem_segment ..) (left_mem_segment ..) hc.continuousOn h
  obtain ⟨z,hz,he⟩ := hz
  exact ⟨z,hz,.inr he⟩

lemma fat_unit {k : ℕ} {x : Hy (V k)} (hx : Ev (rad x = 1)) : Fat x := by
  unfold Fat
  ugrow [hx,rad_size x]

lemma sphere_fat {k : ℕ} (x : Hy (sph k)) : Fat x.val :=
  fat_unit (.of_forall (rad_eq_one.mpr x.2))

lemma place_lot {x : Hy Spot} (hx : Fat x.ζ) : Lot (place x) :=
  ⟨sphere_fat x.p.2,hx⟩

namespace Ink
variable [HPeriod] {f : Hy (Panel E)} {x y : Hy Spot}

lemma fat_val (hf : Ink b A m f) (hx : Fat x.ζ) : ‖f x‖ ≲[b] A := by
  simpa only [look_place] using (hf.lot_jet x.side (place_lot hx)).val

lemma glued (hf : Ink b 1 m f) (hx : Fat x.ζ) (hy : Fat y.ζ)
    (ax : Ev x.admits) (ay : Ev y.admits)
    (d : ‖place x - place y‖ ≲[b] A) :
    Couple b A (f x) (f y) := by
  by_cases h : ‖place x-place y‖ ≺ 1
  swap
  · exact .far (hf.fat_val hx) (hf.fat_val hy) (by ugrow [d,h])
  obtain ⟨z,hz⟩ := ev_exists.mp ((ax.and ay).mono fun h => Seam.cross h.1 h.2)
  obtain ⟨seg,wall⟩ := ev_and.mp hz
  have wide := (place_lot hx).segment h seg
  have match_val : Ev (look x.side f z = look y.side f z) := by
    filter_upwards [wall,wide.base.nz,wide.freq.nz,hf.law] with _ hw hn hv hl
    rcases hw with e|e
    · rw [e]
    refine (hl.seam (x := readSpot x.side z) hv (.inl ?_) y.side).symm
    change reQ (unit z.1.2).1 = 0
    rw [unit_val hn]
    change _ * last z = 0
    rw [e,mul_zero]
  obtain ⟨d1,d2⟩ := segment_size seg
  exact ((hf.lot x.side (place_lot hx) wide (by ugrow [d,d1])).congr
    (.of_forall (look_place ..)) match_val).trans
    ((hf.lot y.side wide (place_lot hy) (by ugrow [d,d2])).congr
      (.of_forall rfl) (.of_forall (look_place ..)))

end Ink

/-! ## Roof -/

open WGeo

/-- The short-leg estimates in our geometry. -/
class Cabin [Stage] : Prop where
  good : Ev (Good bothMetric)
  short (T r R : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → Ev (Estimates bothMetric 1 T r R C ε)

theorem makeCabin [Request] [Design] [Scene] [Stage] [Pace] [Yard]
    [Soft.Geo.Match] [YardOptics] [ShortTheory] : Cabin where
  good := by
    filter_upwards [YardOptics.circ.close.good,both_eq_dome] with _ g e
    rwa [e]
  short T r R hr := by
    obtain ⟨C,hC,h⟩ := YardOptics.circ.close.short T r R hr
    refine ⟨C,hC,fun ε hε => ?_⟩
    filter_upwards [h ε hε,both_eq_dome] with _ h e
    rwa [e]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeCabin

/-! ## States on the line -/

abbrev Stop := ℝ × Point

abbrev Valid (x : Stop) := x.2.2 ≠ 0

def go [StagePt] (s : Sense) (t : ℝ) (x : Stop) : Stop :=
  (t, flight s x.1 t x.2)

def cover [StagePt] (s : Sense) (x : Stop) : Spot :=
  roof s x.1 x.2

def wide [StagePt] (s : Sense) (x : Stop) : Space :=
  field bothMetric s x.1 (pack x.2)

def chart (x : Stop) : Loft := (x.1,pack x.2)

def read (z : Loft) : Stop := (z.1,unpack z.2)

@[simp] lemma read_chart (x : Stop) : read (chart x) = x := by
  simp [read,chart]

variable {x y : Hy Stop}

abbrev Loaded (x : Hy Stop) : Prop := Fat x.2.2

structure Cord (b : Budget) (A : Hy ℝ) (x y : Hy Stop) : Prop where
  left : Loaded x
  right : Loaded y
  delta : ‖chart x-chart y‖ ≲[b] A

lemma Cord.refl (hx : Loaded x) : Cord b A x x :=
  ⟨hx,hx,by simp only [sub_self]; vgrow []⟩

lemma Cord.temporal (h : Cord b A x y) : x.1-y.1 ≲[b] A := by
  have : ‖(chart x-chart y).1‖ ≲[b] A := by vgrow [h.delta]
  change ‖x.1-y.1‖ ≲[b] A at this
  ugrow [this]

lemma Loaded.bound (hx : Loaded x) : ‖pack x.2‖ ≲ 1 := by
  change ‖(x.2.1.1,x.2.2)‖ ≲ 1
  vgrow [hx.size,(sphere_fat x.2.1).size]

lemma Cord.spatial (h : Cord b A x y) : Couple b A (pack x.2) (pack y.2) :=
  ⟨by ugrow [h.left.bound], by ugrow [h.right.bound], by
    change ‖(chart x-chart y).2‖ ≲[b] A
    vgrow [h.delta]⟩

lemma Cord.mk' (hx : Loaded x) (hy : Loaded y)
    (ht : x.1-y.1 ≲[b] A) (hs : ‖pack x.2-pack y.2‖ ≲[b] A) : Cord b A x y :=
  ⟨hx,hy,by
    change ‖(x.1-y.1,pack x.2-pack y.2)‖ ≲[b] A
    vgrow [ht,hs]⟩

lemma Fat.bounds {k : ℕ} {x : Hy (V k)} (h : Fat x) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ R ∧ Ev (SmoothBranching.rad x ∈ Icc r R) := by
  obtain ⟨⟨R,_,hR⟩,⟨d,hd,hx⟩⟩ := h.rad
  refine ⟨min d⁻¹ 1,max 1 R, lt_min (inv_pos.mpr hd) zero_lt_one,
    min_le_right .., le_max_left .., ?_⟩
  filter_upwards [hR,hx] with _ hR hx
  rw [abs_of_nonneg (rad_nonneg _),abs_one] at hR hx
  exact ⟨(min_le_left ..).trans ((inv_le_iff_one_le_mul₀' hd).mpr hx),
    (hR.trans_eq (mul_one _)).trans (le_max_right ..)⟩

lemma Loaded.pair_band (hx : Loaded x) (hy : Loaded y) :
    ∃ r R : ℝ, 0 < r ∧ Ev (band r R (pack x.2)) ∧ Ev (band r R (pack y.2)) := by
  obtain ⟨r,R,hr,hx₁,hx₂,hx⟩ := hx.bounds
  obtain ⟨l,L,hl,_,_,hy⟩ := hy.bounds
  have sph (q : S3) : rad q.1 ∈ Icc (min r l) (max R L) := by
    rw [rad_eq_one.mpr q.2]
    exact ⟨(min_le_left ..).trans hx₁,hx₂.trans (le_max_left ..)⟩
  exact ⟨_, _, lt_min hr hl,
    hx.mono (fun h => ⟨sph _, Icc_subset_Icc (min_le_left ..) (le_max_left ..) h⟩),
    hy.mono (fun h => ⟨sph _, Icc_subset_Icc (min_le_right ..) (le_max_right ..) h⟩)⟩

def stride (x : Stop) (t : ℝ) : Args := (x.1,t,pack x.2)

lemma Loaded.pair_legs {u v : Hy ℝ} (hx : Loaded x) (hy : Loaded y)
    (hu : u-x.1 ≲ 1) (hv : v-y.1 ≲ 1) :
    ∃ T r R : ℝ, 0 < r ∧ Ev (stride x u ∈ legs T r R) ∧ Ev (stride y v ∈ legs T r R) := by
  obtain ⟨r,R,hr,hx,hy⟩ := hx.pair_band hy
  obtain ⟨S,_,hu⟩ := hu
  obtain ⟨T,_,hv⟩ := hv
  simp only [abs_one,mul_one] at hu hv
  exact ⟨max S T,r,R,hr,
    (hu.and hx).mono (fun h => ⟨h.1.trans (le_max_left ..), h.2⟩),
    (hv.and hy).mono (fun h => ⟨h.1.trans (le_max_right ..), h.2⟩)⟩

variable {u v : Hy ℝ}

lemma couple_legs {T r R C : ℝ}
    {w z : Hy Args} (hw : Ev (w ∈ legs T r R)) (hz : Ev (z ∈ legs T r R))
    {f : Hy (Args → Space)} (hf : Ev (Bounds f 1 T r R C)) (d : ‖w-z‖ ≲[b] A) :
    Couple b A (f w) (f z) := by
  have hw' := (hf.and hw).mono fun h => h.1.norm h.2
  have hz' := (hf.and hz).mono fun h => h.1.norm h.2
  have hd := (hf.and (hw.and hz)).mono fun h => h.1.lip h.2.1 h.2.2
  exact ⟨by ugrow [hw'], by ugrow [hz'], by ugrow [hd,d]⟩

lemma Cord.stride_delta (h : Cord b A x y) (dt : u-v ≲[b] A) :
    ‖stride x u-stride y v‖ ≲[b] A := by
  change ‖(x.1-y.1,u-v,pack x.2-pack y.2)‖ ≲[b] A
  vgrow [h.temporal,h.spatial.delta,dt]

lemma stride_eq [StagePt] (s : Sense) (x : Stop) (t : ℝ) :
    joint bothMetric s (stride x t) = pack (go s t x).2 :=
  liftFlow_pack ..

section

variable [Stage] [Cabin]

lemma Cord.glide (s : Sense) (h : Cord b A x y)
    (hu : u-x.1 ≲ 1) (hv : v-y.1 ≲ 1) (dt : u-v ≲[b] A) :
    Couple b A (pack (go s u x).2) (pack (go s v y).2) := by
  obtain ⟨T,r,R,hr,hx,hy⟩ := h.left.pair_legs h.right hu hv
  obtain ⟨C,_,e⟩ := Cabin.short T r R hr
  simpa only [stride_eq] using couple_legs hx hy ((e 1 zero_lt_one).mono fun h => h.flow s)
    (h.stride_delta dt)

variable [FlowTheory]

lemma Loaded.glide (s : Sense) (hx : Loaded x) (hu : u-x.1 ≲ 1) :
    Loaded (go s u x) := by
  refine hx.near ?_
  obtain ⟨T,r,R,hr,legs,_⟩ := hx.pair_legs hx hu hu
  obtain ⟨C,_,e⟩ := Cabin.short T r R hr
  have h (ε : ℝ) (he : 0 < ε) : Ev (‖x.2.2-(go s u x).2.2‖ ≤ ε) := by
    filter_upwards [legs,hx.nz,e ε he] with _ hg hx hh
    have d := (hh.flow_err s).norm hg
    rw [Pi.sub_apply,stride_eq] at d
    change ‖_ - liftFlow empty s _ _ (pack x.2)‖ ≤ ε at d
    rw [liftFlow_pack,flow_empty _ _ _ hx] at d
    rw [norm_sub_rev]
    exact (norm_snd_le _).trans d
  exact little_one_iff.mp (by intro ε he; simpa using h ε he)

lemma Cord.cruise (s : Sense) (h : Cord b A x y)
    (hu : u-x.1 ≲ 1) (hv : v-y.1 ≲ 1) (dt : u-v ≲[b] A) :
    Cord b A (go s u x) (go s v y) :=
  .mk' (h.left.glide s hu) (h.right.glide s hv) dt (h.glide s hu hv dt).delta

lemma Loaded.speed_eq (s : Sense) (hx : Loaded x) :
    Ev (speed bothMetric s (stride x x.1) = wide s x) := by
  filter_upwards [Cabin.good,hx.nz] with _ g hx
  rw [speed,stride_eq]
  unfold go flight
  rw [g.flow_self _ _ hx]
  rfl

lemma Cord.velocity (s : Sense) (h : Cord b A x y) :
    Couple b A (wide s x) (wide s y) := by
  obtain ⟨T,r,R,hr,hx,hy⟩ := h.left.pair_legs (u := x.1) (v := y.1) h.right
    (by simp only [sub_self]; ugrow []) (by simp only [sub_self]; ugrow [])
  obtain ⟨C,_,e⟩ := Cabin.short T r R hr
  exact (couple_legs hx hy ((e 1 zero_lt_one).mono fun h => h.speed s)
    (h.stride_delta h.temporal)).congr (h.left.speed_eq s) (h.right.speed_eq s)

end

lemma compact_annulus {k : ℕ} (r R : ℝ) :
    IsCompact {z : V k | rad z ∈ Icc r R} :=
  (isCompact_rad_le R).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) fun _ h => h.2

lemma compact_band (r R : ℝ) : IsCompact {z | band r R z} := by
  convert (compact_annulus r R (k := 4)).prod (compact_annulus r R (k := 3))
  ext; exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩

lemma Cord.read_phase (h : Cord b A x y) {f : Space → E}
    (hf : ∀ z ∈ valid, ContDiffAt ℝ 1 f z) :
    Couple b A (f (pack x.2)) (f (pack y.2)) := by
  obtain ⟨r,R,hr,hx,hy⟩ := h.left.pair_band h.right
  refine .ofPair (PairAt.of_compact (k := 0) (compact_band r R) ?_ hx hy h.spatial.delta)
  intro z hz
  simpa only [Nat.cast_zero,zero_add] using hf z ((show band .. from hz).valid hr)

def setVec : (ℝ × V 3) →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => vecT p.1 p.2
      map_add' := fun _ _ => vecT_add ..
      map_smul' := fun _ _ => vecT_smul .. }

def getSpace : V 4 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := space
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

section
variable [Stage] [Cabin]

lemma Loaded.zeta_eq (s : Sense) (hx : Loaded x) :
    Ev (setVec (-tautL (pack x.2) (wide s x),x.2.2) = (cover s x).ζ) := by
  filter_upwards [hx.nz,Cabin.good] with _ h g
  rw [tautL_apply, wide, g.taut_field _ _ (pack_valid h)]
  change (loftDeck s (x.1,pack x.2)).2 = (cover s x).ζ
  rw [loft_pack]
  rfl

variable [FlowTheory]

lemma Cord.zeta (s : Sense) (h : Cord b A x y) :
    Couple b A (cover s x).ζ (cover s y).ζ :=
  let g := h.read_phase fun _ hz => cd_taut hz.1
  ((((g.bil (h.velocity s) (.id ℝ _)).neg).prod h.spatial.snd).map setVec).congr
    (h.left.zeta_eq s) (h.right.zeta_eq s)

lemma Cord.deck (s : Sense) (h : Cord b A x y) :
    ‖place (cover s x)-place (cover s y)‖ ≲[b] A := by
  change ‖((x.1-y.1, (pack x.2).1-(pack y.2).1), (cover s x).ζ-(cover s y).ζ)‖ ≲[b] A
  vgrow [h.temporal,h.spatial.fst.delta,(h.zeta s).delta]

lemma Loaded.fat (s : Sense) (hx : Loaded x) : Fat (cover s x).ζ := by
  have e : Ev (getSpace (cover s x).ζ = x.2.2) := .of_forall (roof_μ s x.1 x.2)
  unfold Fat
  vgrow [e,hx.size,((Cord.refl (b := .base) (A := 1) hx).zeta s).left]

lemma Cord.cover_couple [HPeriod] (s : Sense) (h : Cord b A x y)
    {f : Hy (Panel E)} (hf : Ink b 1 m f) :
    Couple b A (f (cover s x)) (f (cover s y)) :=
  hf.glued (h.left.fat s) (h.right.fat s) (.of_forall (.inl (roof_alive ..)))
    (.of_forall (.inl (roof_alive ..))) (h.deck s)

end

/-! ## Cordal functions of order zero -/

def resize (x : Stop) (r : ℝ) : Stop := (x.1,x.2.1,r • x.2.2)

lemma Valid.resize {x : Stop} (h : Valid x) {r : ℝ} (hr : 0 < r) : Valid (resize x r) :=
  smul_ne_zero hr.ne' h

def heft (x : Stop) : ℝ := rad x.2.2

lemma Valid.pos {x : Stop} (h : Valid x) : 0 < heft x := rad_pos_iff.mpr h

lemma resize_heft (x : Stop) {r : ℝ} (hr : 0 < r) : heft (resize x r) = r * heft x := by
  simp only [heft,resize,rad_smul,abs_of_pos hr]

def Level (f : Stop → E) : Prop :=
  ∀ x : Stop, Valid x → ∀ r > 0, f (resize x r) = f x

/-- Uniform bounded and Lipschitz on standard annuli. -/
def Cordal (b : Budget) (f : Hy (Stop → E)) : Prop :=
  ∀ ⦃A : Hy ℝ⦄ ⦃x y : Hy Stop⦄, Cord b A x y → Couple b A (f x) (f y)

omit [NormedSpace ℝ E] in
lemma Cordal.val {f : Hy (Stop → E)} (hf : Cordal b f) (hx : Loaded x) : ‖f x‖ ≲[b] 1 :=
  (hf (.refl (A := 1) hx)).left

lemma Cord.heft (h : Cord b A x y) : Couple b A (heft x) (heft y) :=
  h.spatial.snd.rad

def slim (x : Stop) := resize x (heft x)⁻¹

lemma Valid.slim_heft {x : Stop} (hx : Valid x) : heft (slim x) = 1 := by
  rw [slim,resize_heft _ (inv_pos.mpr hx.pos),inv_mul_cancel₀ hx.pos.ne']

lemma Valid.slim {x : Stop} (hx : Valid x) : Valid (slim x) :=
  hx.resize (inv_pos.mpr hx.pos)

lemma slim_loaded (hx : Ev (Valid x)) : Loaded (slim x) :=
  fat_unit (hx.mono fun h => h.slim_heft)

lemma Cord.slim (h : Cord b A x y) : Cord b A (slim x) (slim y) :=
  .mk' (slim_loaded h.left.nz) (slim_loaded h.right.nz) h.temporal
    (h.spatial.fst.prod (h.spatial.snd.dir h.left h.right)).delta

lemma Valid.around {x : Stop} (hx : Valid x) : ∀ᶠ y in 𝓝 x, Valid y :=
  continuousAt_snd.snd.eventually_ne hx

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma Level.slim {f : Stop → E} (hf : Level f) {x : Stop} (hx : Valid x) :
    f (slim x) = f x :=
  hf _ hx _ (inv_pos.mpr hx.pos)

lemma chart_dist (x y : Stop) : ‖chart x - chart y‖ = dist x y := rfl

lemma chart_isometry : Isometry chart :=
  Isometry.of_dist_eq fun x y => chart_dist x y

lemma slim_cont {x : Stop} (hx : Valid x) : ContinuousAt slim x := by
  have h : Continuous heft := continuous_rad.comp continuous_snd.snd
  exact continuousAt_fst.prodMk
    (continuousAt_snd.fst.prodMk ((h.continuousAt.inv₀ hx.pos.ne').smul continuousAt_snd.snd))

omit [NormedSpace ℝ E] in
lemma Cordal.cont {f : Hy (Stop → E)} (hf : Cordal b f) (l : Ev (Level f)) :
    Ev (∀ x : Stop, Valid x → ContinuousAt f x) := by
  obtain ⟨C,_,hp,bd⟩ := b.uniform (fun p : Stop × Stop => heft p.1 = 1 ∧ heft p.2 = 1)
    (fun p => ‖f p.1 - f p.2‖) (fun p => ‖chart p.1 - chart p.2‖)
    (fun p hp =>
      (hf ⟨fat_unit (ev_and.mp hp).1, fat_unit (ev_and.mp hp).2, .refl _⟩).delta)
  filter_upwards [hp,bd,l] with _ hp bd l
  let s := {x | heft x = 1}
  have lip : LipschitzOnWith ⟨C,hp.le⟩ f s :=
    .of_dist_le_mul fun x hx y hy => by
      simpa only [dist_eq_norm, abs_norm,chart_dist,abs_of_nonneg dist_nonneg] using! bd (x,y) ⟨hx,hy⟩
  intro x hx
  have hc := lip.continuousOn _ (show slim x ∈ s from hx.slim_heft)
  have hm : Tendsto slim (𝓝 x) (𝓝[s] slim x) :=
    tendsto_nhdsWithin_iff.mpr ⟨slim_cont hx,hx.around.mono fun _ h => h.slim_heft⟩
  have hf' : ContinuousAt (fun x => f (slim x)) x :=
    Tendsto.comp hc hm
  exact hf'.congr (hx.around.mono fun _ h => l.slim h)

section
variable [StagePt]

lemma cover_resize (s : Sense) (x : Stop) {r : ℝ} (hr : 0 < r) :
    cover s (resize x r) = (cover s x).dil r := by
  unfold cover resize roof
  rw [rootCov_smul _ _ hr.le]
  rfl

variable [FlowTheory] (g : Good bothMetric)
include g

lemma go_self (s : Sense) {x : Stop} (hx : Valid x) : go s x.1 x = x :=
  Prod.ext rfl (g.flow_self _ _ hx)

lemma go_valid (s : Sense) (t : ℝ) {x : Stop} (hx : Valid x) :
    Valid (go s t x) := g.flow_ne _ _ _ hx

lemma go_comp (s : Sense) (t u : ℝ) {x : Stop} (hx : Valid x) :
    go s u (go s t x) = go s u x :=
  Prod.ext rfl (g.flow_comp _ _ _ _ hx)

lemma go_resize (s : Sense) (t : ℝ) {x : Stop} (hx : Valid x) {r : ℝ} (hr : 0 < r) :
    go s t (resize x r) = resize (go s t x) r :=
  Prod.ext rfl (g.flow_smul _ _ _ hx hr)

lemma go_deriv (s : Sense) (t : ℝ) {x : Stop} (hx : Valid x) :
    HasDerivAt (fun u => chart (go s u x)) (1,wide s (go s t x)) t :=
  (hasDerivAt_id' _).prodMk (g.flow_deriv s _ _ hx)

lemma go_cont (s : Sense) {x : Stop} (hx : Valid x) :
    Continuous (fun u => go s u x) :=
  chart_isometry.isEmbedding.isInducing.continuous_iff.mpr
    (continuous_iff_continuousAt.mpr fun t => (go_deriv g s t hx).continuousAt)

end
end

/-!
# Transport along ray segments

For the interpolation argument of ADS ysetup. We use Lipschitz matrix
cocycles, solving the linear equation along the ray. Here and in the
Lyapunov construction we work with three-component columns — for
scalar problems this just replicates the same transport.
-/

open SmoothBranching.Extensions

open Ultra RM Action Years _root_.Matrix WGeo.Ray
open _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget} {A B : Hy ℝ}

abbrev Square := Mat 3 3

lemma linear_ivp [CompleteSpace E] {L : ℝ → E →L[ℝ] E} (hL : Continuous L)
    (t : ℝ) (x : E) :
    ∃ f : ℝ → E, f t = x ∧ ∀ u, HasDerivAt f (L u (f u)) u := by
  obtain ⟨f,e,h⟩ := exists_homogeneous_ode isPreconnected_univ hL.continuousOn (mem_univ t) x
  exact ⟨f,e,fun u => (h u trivial).hasDerivAt univ_mem⟩

lemma linear_unique {L : ℝ → E →L[ℝ] E} (hL : Continuous L) {f g : ℝ → E}
    (hf : ∀ u, HasDerivAt f (L u (f u)) u)
    (hg : ∀ u, HasDerivAt g (L u (g u)) u)
    {t} (h : f t = g t) (u : ℝ) : f u = g u :=
  unique_homogeneous_ode isPreconnected_univ hL.continuousOn
    (fun _ _ => (hf _).hasDerivWithinAt) (fun _ _ => (hg _).hasDerivWithinAt)
    (mem_univ t) h (mem_univ u)

abbrev Rate := Stop → Square

section

variable [StagePt]

def kernel (s : Sense) (R : Rate) (x : Stop) : ℝ → Square :=
  Classical.epsilon fun f => f x.1 = 1 ∧ ∀ t, HasDerivAt f (R (go s t x) * f t) t

structure Line (R : Rate) : Prop where
  good : Good bothMetric
  cont {x : Stop} : Valid x → ContinuousAt R x
  level : Level R

namespace Line

variable [FlowTheory] {R : Rate} (l : Line R) (s : Sense) {x : Stop}
include l

lemma path (hx : Valid x) : Continuous (fun t => R (go s t x)) :=
  continuous_iff_continuousAt.mpr fun t => (l.cont (go_valid l.good s t hx)).comp
    (f := fun u => go s u x) (go_cont l.good s hx).continuousAt

lemma matrix (hx : Valid x) :
    Continuous (fun t => (matrixMulB (R (go s t x)) : Square →L[ℝ] Square)) :=
  matrixMulB.continuous.comp (l.path s hx)

lemma eqn (hx : Valid x) :
    kernel s R x x.1 = 1 ∧
      ∀ t, HasDerivAt (kernel s R x) (R (go s t x) * kernel s R x t) t :=
  Classical.epsilon_spec (linear_ivp (l.matrix s hx) x.1 1)

lemma self (hx : Valid x) : kernel s R x x.1 = 1 := (l.eqn s hx).1

lemma deriv (hx : Valid x) (t : ℝ) :
    HasDerivAt (kernel s R x) (R (go s t x) * kernel s R x t) t :=
  (l.eqn s hx).2 t

lemma unique (hx : Valid x) {f : ℝ → Square}
    (hf : ∀ t, HasDerivAt f (R (go s t x) * f t) t)
    {t} (e : kernel s R x t = f t) (u : ℝ) :
    kernel s R x u = f u :=
  linear_unique (l.matrix s hx) (l.deriv s hx) hf e u

lemma comp (hx : Valid x) (t u : ℝ) :
    kernel s R (go s t x) u * kernel s R x t = kernel s R x u := by
  have hy := go_valid l.good s t hx
  refine (l.unique s hx (f := fun u => _ * _) ?_ (t := t) ?_ u).symm
  · intro v
    simpa only [Matrix.mul_zero, add_zero, Matrix.mul_assoc, go_comp l.good _ _ _ hx] using
      (l.deriv s hy v).matrix_mul (hasDerivAt_const v (kernel s R x t))
  · change _ = kernel s R _ (go s t x).1 * _
    rw [l.self s hy, Matrix.one_mul]

lemma inverse (hx : Valid x) (t : ℝ) :
    kernel s R (go s t x) x.1 * kernel s R x t = 1 := by
  rw [l.comp s hx,l.self s hx]

lemma resize (hx : Valid x) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    kernel s R (resize x r) t = kernel s R x t := by
  refine l.unique s (hx.resize hr) ?_ (t := (Rays.resize x r).1) ?_ t
  · intro v
    rw [go_resize l.good s _ hx hr, l.level _ (go_valid l.good s _ hx) _ hr]
    exact l.deriv s hx v
  · exact (l.self s (hx.resize hr)).trans (l.self s hx).symm

lemma vector (hx : Valid x) {v : ℝ → V 3}
    (hv : ∀ t, HasDerivAt v (R (go s t x) *ᵥ v t) t) (t : ℝ) :
    v t = kernel s R x t *ᵥ v x.1 := by
  refine linear_unique (mulVecB.continuous.comp (l.path s hx)) hv
    (g := fun u => kernel s R x u *ᵥ v x.1) ?_ (t := x.1) ?_ t
  · intro u
    change HasDerivAt _ (R (go s u x) *ᵥ kernel s R x u *ᵥ v x.1) u
    rw [mulVec_mulVec]
    simpa using (l.deriv s hx u).matrix_mulVec (hasDerivAt_const u (v x.1))
  · rw [l.self s hx, one_mulVec]

lemma det_unit (hx : Valid x) (t : ℝ) : IsUnit (kernel s R x t).det :=
  isUnit_det_of_left_inverse (l.inverse s hx t)

lemma to_start (hx : Valid x) (t a : ℝ) :
    kernel s R x a * (kernel s R x t)⁻¹ = kernel s R (go s t x) a := by
  rw [← l.comp s hx t a, Matrix.mul_assoc,
    mul_nonsing_inv _ (l.det_unit s hx t), Matrix.mul_one]

lemma deriv_start (hx : Valid x) (t a : ℝ) :
    HasDerivAt (fun u => kernel s R (go s u x) a)
      (-(kernel s R (go s t x) a * R (go s t x))) t := by
  have d := (l.deriv s hx t).matrix_inv (l.det_unit s hx t).ne_zero
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ (l.det_unit s hx t),
    Matrix.mul_one] at d
  have e := (hasDerivAt_const t (kernel s R x a)).matrix_mul d
  simpa only [Matrix.zero_mul,zero_add,Matrix.mul_neg,← Matrix.mul_assoc,l.to_start s hx]
    using e

end Line
end

/-! ## Lipschitz estimates -/

lemma unit_gronwall {f : Hy (ℝ → E)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc (0:ℝ) 1) → ∃ v : Hy E,
      Ev (HasDerivAt f v t) ∧ ‖v‖ ≲ ‖f t‖ + |A|)
    (hi : ‖f 0‖ ≲ A) :
    ‖f 1‖ ≲ A := by
  let mem : Hy (ℝ → Prop) := (· ∈ Icc 0 1)
  have hd : Ev (∀ t, mem t → HasDerivAt f (deriv f t) t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨_,hd,_⟩ := h t ht
    exact hd.mono fun h => by rw [h.deriv]; exact h
  obtain ⟨K,hK,hpos,bd⟩ := Budget.base.uniform mem
    (fun t => ‖deriv f t‖) (fun t => ‖f t‖ + |A|) (by
      intro t ht
      obtain ⟨v,hd,b⟩ := h t ht
      have e : Ev (deriv f t = v) := hd.mono fun h => h.deriv
      vgrow [e,b])
  obtain ⟨C,hC,hKC⟩ := show K ≲ 1 from hK
  let m := Real.exp C
  have hb : Ev (‖f 1‖ ≤ ‖f 0‖ * m + |A| * (m-1)) := by
    filter_upwards [hKC,hd,bd] with _ hKC hd bd
    refine (norm_le_gronwall (s := 0) (f' := deriv f) ?_ le_rfl (K := C) (ε := C*|A|) ?_).trans ?_
    · rw [uIcc_of_le zero_le_one]
      exact fun t ht => (hd t ht).hasDerivWithinAt
    · rw [uIcc_of_le zero_le_one]
      intro t ht
      specialize bd t ht
      have hx := add_nonneg (norm_nonneg (f t)) (abs_nonneg A)
      rw [abs_norm,abs_of_nonneg hx] at bd
      rw [abs_one,mul_one] at hKC
      rw [← mul_add]
      exact bd.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hKC) hx)
    · rw [gronwallBound_of_K_ne_0 hC.ne',sub_zero,abs_one]
      dsimp only
      rw [mul_one,
        mul_div_cancel_left₀ _ hC.ne']
  ugrow [hb,hi]

lemma Couple.mm {x y z w : Hy Square} (h : Couple b A x y) (k : Couple b A z w) :
    Couple b A (x*z) (y*w) := h.bil k matrixMulB

def stopTime (x : Stop) (u t : ℝ) : ℝ := x.1 + t * (u - x.1)

lemma stopTime_near {x : Hy Stop} {u t : Hy ℝ} (hu : u - x.1 ≲ 1) (ht : t ≲ 1) :
    stopTime x u t - x.1 ≲ 1 := by
  simp only [stopTime,add_sub_cancel_left]
  ugrow [hu,ht]

lemma stopTime_pair {x y : Hy Stop} {u v t : Hy ℝ}
    (dx : x.1-y.1 ≲ A) (du : u-v ≲ A) (ht : t ≲ 1) :
    stopTime x u t-stopTime y v t ≲ A := by
  have e : Ev (stopTime x u t-stopTime y v t = x.1-y.1+t*((u-v)-(x.1-y.1))) :=
    .of_forall (by intro; unfold stopTime; ring)
  ugrow [e,dx,du,ht]

lemma mm_bound (x y : Hy Square) : ‖x * y‖ ≲ ‖x‖ * ‖y‖ := by
  change ‖matrixMulB x y‖ ≲ ‖x‖ * ‖y‖
  vgrow []

lemma unit_compare {f g : Hy (ℝ → Square)}
    (der : ∀ t : Hy ℝ, Ev (t ∈ Icc (0:ℝ) 1) → ∃ F G : Hy Square,
      Couple .base A F G ∧ Ev (HasDerivAt f (F * f t) t ∧ HasDerivAt g (G * g t) t))
    (bound : ∀ t : Hy ℝ, Ev (t ∈ Icc (0:ℝ) 1) → ‖g t‖ ≲ 1)
    (start : Ev (f 0 = g 0)) :
    ‖f 1-g 1‖ ≲ A := by
  refine unit_gronwall (f := fun t => f t - g t) (fun t ht => ?_) ?_
  · obtain ⟨F,G,h,d⟩ := der t ht
    refine ⟨F*(f t-g t)+(F-G)*g t,?_,?_⟩
    · filter_upwards [d] with _ d
      rw [Matrix.mul_sub, Matrix.sub_mul, ← add_sub_assoc, sub_add_cancel]
      exact d.1.sub d.2
    · have u : ‖F * (f t-g t)‖ ≲ ‖f t-g t‖ := by ugrow [mm_bound F (f t-g t),h.left]
      have v : ‖(F-G)*g t‖ ≲ A := by ugrow [mm_bound (F-G) (g t),bound t ht,h.delta]
      vgrow [u,v]
  · have e := start.mono fun e => sub_eq_zero.mpr e
    vgrow [e]

@[simp] lemma stop_one (x : Stop) (u : ℝ) : stopTime x u 1 = u := by simp [stopTime]
@[simp] lemma stop_zero (x : Stop) (u : ℝ) : stopTime x u 0 = x.1 := by simp [stopTime]

lemma Line.stop_deriv [StagePt] [FlowTheory] {R : Rate} (l : Line R) (s : Sense)
    {x : Stop} (hx : Valid x) (u t : ℝ) :
    HasDerivAt (fun t => kernel s R x (stopTime x u t))
      (((u-x.1) • R (go s (stopTime x u t) x)) * kernel s R x (stopTime x u t)) t := by
  have d : HasDerivAt (stopTime x u) (u-x.1) t := by
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (u-x.1)).const_add x.1
  rw [smul_mul_assoc]
  exact (l.deriv s hx _).scomp t d

section
variable [Stage]

structure Motor (R : Hy Rate) : Prop where
  line : Ev (Line R)
  cordal : Cordal .base R

namespace Motor

variable {R : Hy Rate}

lemma build [Cabin] (hl : Ev (Level R)) (hc : Cordal .base R) : Motor R where
  line := by
    filter_upwards [Cabin.good,hl,hc.cont hl] with _ g hl c
    exact ⟨g, c _, hl⟩
  cordal := hc

variable [FlowTheory] [Cabin] (m : Motor R) (s : Sense)
variable {x y : Hy Stop} {u v : Hy ℝ}
include m

lemma size (hx : Loaded x) (hu : u-x.1 ≲ 1) : ‖kernel s R x u‖ ≲ 1 := by
  suffices ‖kernel s R x (stopTime x u 1)‖ ≲ 1 by simpa only [stop_one] using this
  refine unit_gronwall (A := 1)
    (f := fun t => kernel s R x (stopTime x u t)) (fun t ht => ?_) ?_
  · have ht' : t ≲ 1 := by ugrow [(show Ev (0 ≤ t ∧ t ≤ 1) from ht)]
    let P : Hy Square := (u-x.1) • R (go s (stopTime x u t) x)
    have v := m.cordal.val (hx.glide s (stopTime_near hu ht'))
    have b : ‖P‖ ≲ 1 := by unfold P; vgrow [hu,v]
    refine ⟨P * kernel s R x (stopTime x u t), ?_, ?_⟩
    · exact (m.line.and hx.nz).mono fun h => h.1.stop_deriv s h.2 u t
    · ugrow [b, mm_bound P (kernel s R x (stopTime x u t))]
  · have e : Ev (kernel s R x x.1 = 1) :=
      (m.line.and hx.nz).mono fun h => h.1.self s h.2
    simp only [stop_zero]
    vgrow [e]

lemma kernel_base (d : Cord .base A x y)
    (hu : u-x.1 ≲ 1) (hv : v-y.1 ≲ 1) (dt : u-v ≲ A) :
    Couple .base A (kernel s R x u) (kernel s R y v) := by
  refine ⟨by ugrow [m.size s d.left hu], by ugrow [m.size s d.right hv],
    Budget.bound_base.mpr ?_⟩
  suffices ‖kernel s R x (stopTime x u 1)-kernel s R y (stopTime y v 1)‖ ≲ A by
    simpa only [stop_one] using this
  have lag : Couple .base A (u-x.1) (v-y.1) :=
    ⟨by ugrow [hu], by ugrow [hv], by
      have e : Ev ((u-x.1)-(v-y.1) = u-v-(x.1-y.1)) := .of_forall (sub_sub_sub_comm ..)
      ugrow [e,d.temporal,dt]⟩
  refine unit_compare (f := fun t => kernel s R x (stopTime x u t))
    (g := fun t => kernel s R y (stopTime y v t)) (fun t ht => ?_) (fun t ht => ?_) ?_
  · have ht' : t ≲ 1 := by ugrow [(show Ev (0 ≤ t ∧ t ≤ 1) from ht)]
    have e := d.cruise s (stopTime_near hu ht') (stopTime_near hv ht')
      (Budget.bound_base.mpr (stopTime_pair (Budget.bound_base.mp d.temporal) dt ht'))
    refine ⟨_,_,lag.smul (m.cordal e), ?_⟩
    filter_upwards [m.line,d.left.nz,d.right.nz] with _ l hx hy
    exact ⟨l.stop_deriv s hx _ _, l.stop_deriv s hy _ _⟩
  · exact m.size s d.right (stopTime_near hv (by ugrow [(show Ev (0 ≤ t ∧ t ≤ 1) from ht)]))
  · filter_upwards [m.line,d.left.nz,d.right.nz] with _ l hx hy
    rw [stop_zero,stop_zero,l.self s hx,l.self s hy]

lemma short (d : Cord b A x y) (hu : u-x.1 ≲ 1) (hv : v-y.1 ≲ 1) (dt : u-v ≲[b] A) :
    Couple b A (kernel s R x u) (kernel s R y v) := by
  have h := m.kernel_base s (A := ‖chart x-chart y‖ + |u-v|)
    ⟨d.left,d.right,by ugrow []⟩ hu hv (by ugrow [])
  exact h.lift.mono (by ugrow [d.delta,dt])

lemma continuous_lag {τ : Hy ℝ} (hτ : τ ≲ 1) :
    Ev (∀ x : Stop, Valid x →
      ContinuousAt (fun y : Stop => kernel s R y (y.1 + τ)) x) := by
  refine Cordal.cont (b := .base) (fun _ x y d => m.short s d ?_ ?_ ?_) ?_
  · simpa only [add_sub_cancel_left] using hτ
  · simpa only [add_sub_cancel_left] using hτ
  · simpa only [add_sub_add_right_eq_sub] using d.temporal
  · exact m.line.mono fun l x hx _ hr => l.resize s hx hr _

end Motor
end

/-! ## The boost cocycle -/

def covered [StagePt] (s : Sense) (f : Panel E) : Stop → E :=
  fun x => f (cover s x)

lemma Valid.cover [StagePt] {x : Stop} (hx : Valid x) (s : Sense) :
    (cover s x).valid := roof_valid s x.1 hx

lemma Ink.motor [HPeriod] [Stage] [Cabin] [FlowTheory]
    {F : Hy (Panel Square)} (h : Ink .base 1 0 F) (s : Sense) :
    Motor (covered s F) := by
  refine .build ?_ (fun _ _ _ d => d.cover_couple s h)
  filter_upwards [h.law] with _ h
  intro x hx r hr
  rw [covered,cover_resize _ _ hr,h.dil (hx.cover s) hr,zpow_zero,one_smul,covered]

section

variable [StagePt]

def Carries (s : Sense) (R : Rate) : Prop :=
  ∀ x : Stop, Valid x → ∀ t, badge (cover s (go s t x)) =
    kernel s R x t *ᵥ badge (cover s x)

lemma Carries.preserves {s : Sense} {R : Rate} (h : Carries s R) :
    Preserves s := by
  intro a t y hy hf
  change badge (cover s (go s t (a,y))) = 0
  rw [h _ hy, (show badge (cover s (a,y)) = 0 from hf), mulVec_zero]

lemma Leads.carries [Period] [DispersionAPI] [FlowTheory]
    {s : Sense} {F : Panel Square} (h : Leads s F) (w : World s)
    (l : Line (covered s F)) : Carries s (covered s F) := by
  intro x hx t
  conv_rhs => rhs; arg 1; arg 2; rw [← go_self w.good s hx]
  refine l.vector s hx (v := fun t => badge (cover s (go s t x))) ?_ t
  intro u
  rw [covered, ← h _ ((go_valid w.good s u hx).cover s) (w.roof_shell u _)]
  exact w.transport (fun _ _ => rfl) x.1 u hx (badge_c1 _)

end

section

variable [Request] [Design] [Scene] [Stage] [Studio]
  [Cabin] [DispersionAPI] [FlowTheory]

lemma carries {s : Sense} {F : Hy (Panel Square)} (hf : Ink .base 1 0 F)
    (h : Ev (Leads s F)) : Ev (Carries s (covered s F)) := by
  filter_upwards [h,world s,(hf.motor s).line] with _ h w l
  exact h.carries w l

lemma preserves (s : Sense) : Ev (Preserves s) := by
  obtain ⟨_,hf,h⟩ := lead_exists s
  exact (carries hf h).mono fun h => h.preserves

open WGeo in
theorem makeRayShape [Pace] [Yard] [YardOptics] [Soft.Geo.Match] :
    RayShape := shape preserves

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeRayShape

end

/-! ## Energy ratio cocycle -/

section
variable [StagePt]

def gain (s : Sense) (x : Stop) : ℝ :=
  (x.2.2 ⬝ᵥ (wide s x).2) * ((heft x)⁻¹ * (heft x)⁻¹)

def zoom (s : Sense) : Rate :=
  fun x => gain s x • (1 : Square)

variable {x : Stop} (g : Good bothMetric)
include g

lemma gain_level (s : Sense) : Level (gain s) := by
  intro x hx r hr
  have e : (wide s (resize x r)).2 = r • (wide s x).2 :=
    congrArg Prod.snd (g.field_smul s x.1 (pack_valid hx) hr)
  simp only [gain,e,resize_heft _ hr]
  change ((r • x.2.2) ⬝ᵥ _) * _ = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_inv]
  field_simp

variable [FlowTheory]

lemma heft_deriv (s : Sense) (hx : Valid x) (t : ℝ) :
    HasDerivAt (fun t => heft (go s t x))
      (gain s (go s t x) * heft (go s t x)) t := by
  let y := go s t x
  have hy := (go_valid g s t hx).pos
  have d : HasDerivAt (fun t => (go s t x).2.2) (wide s y).2 t :=
    g.flow_snd_deriv s x.1 t hx
  have ne : y.2.2 ⬝ᵥ y.2.2 ≠ 0 := (Real.sqrt_pos.mp hy).ne'
  convert! (d.dotProduct d).sqrt ne using 1
  change gain s y * heft y = (_ + _) / (2 * heft y)
  rw [dotProduct_comm _ y.2.2]
  unfold gain
  field_simp
  rw [mul_two]

omit g in
lemma Line.zoom_kernel {s : Sense} (l : Line (zoom s)) (hx : Valid x) (t : ℝ) :
    kernel s (zoom s) x t = (heft (go s t x) / heft x) • (1 : Square) := by
  refine l.unique s hx (f := fun t => (heft (go s t x) / heft x) • (1 : Square))
    (fun t => ?_) (t := x.1) ?_ t
  · rw [zoom, smul_mul_assoc, Matrix.one_mul, smul_smul, ← mul_div_assoc]
    exact ((heft_deriv l.good s hx t).div_const _).smul_const _
  · rw [go_self l.good s hx, l.self s hx, div_self hx.pos.ne', one_smul]

end

lemma zoom_motor [Stage] [Cabin] [FlowTheory] (s : Sense) : Motor (zoom s) := by
  refine .build ?_ ?_
  · exact Cabin.good.mono fun g x hx r hr => by simp only [zoom,gain_level g _ _ hx _ hr]
  · intro A x y h
    have t := h.heft.inv
      (Budget.bound_base.mpr h.left.rad.2) (Budget.bound_base.mpr h.right.rad.2)
    exact ((h.spatial.snd.bil (h.velocity s).snd dotProductB).mul
      (t.mul t)).smul (.const _)

/-!
## Linearization at a marked ray

Between two vertices, boosts coordinatize the horizontal variation.
The vertical variation pairs with this by symplecticity; on returns,
it has zero horizontal component. This identifies the boost cocycle
with the transpose derivative on the return fiber (including an energy
ratio).

The argument uses only C¹ dependence of the flow and *continuity*
of the cocycle, because we linearize along zeros.
-/

open WGeo.Yard (time)
open scoped Real

def Pole (q : S3) : Prop := q = 1 ∨ q = -1

lemma double_neg (q : S3) : - -q = q :=
  Subtype.ext (neg_neg q.1)

namespace Pole
variable {q : S3} (hq : Pole q)
include hq

lemma swap : Pole (-q) := by
  rcases hq with rfl|rfl
  · exact .inr rfl
  · exact .inl (double_neg _)

lemma value : reQ q.1 = 1 ∨ reQ q.1 = -1 := by
  rcases hq with rfl|rfl
  · exact .inl (reQ_packQ (0 : V 3) 1)
  · exact .inr (congrArg Neg.neg (reQ_packQ (0 : V 3) 1))

lemma nz : reQ q.1 ≠ 0 := by rcases hq.value with h|h <;> rw [h] <;> norm_num

lemma zero : imQ q.1 = 0 := by
  rcases hq with rfl|rfl
  · exact imQ_packQ ..
  · exact (congrArg Neg.neg (imQ_packQ (0 : V 3) 1)).trans (neg_zero)

lemma frame (v : V 4) :
    reQ q.1 • coframe q.1 v = imQ v := by
  rw [← coframe_smul, ← coframe_mul (show q.1 ≠ 0 from sph.incl_ne_zero q)]
  congr 1
  have e : q.1 = reQ q.1 • oneQ := by
    apply Qext
    · rw [hq.zero, imQ_smul, oneQ, imQ_packQ, smul_zero]
    · rw [reQ_smul, oneQ, reQ_packQ, mul_one]
  conv_rhs => rw [e,mulQ_smul,mulQ_one]

end Pole

lemma vanishing_factor (L : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} {v : F} (hc : ContinuousAt f 0)
    (hd : HasDerivAt g v 0) (he : g 0 = 0) :
    HasDerivAt (fun u => L (f u) (g u)) (L (f 0) v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  have hl : Continuous (fun p : E × F => L p.1 p.2) := L.continuous₂
  have h := (hl.tendsto _).comp ((hc.mono_left nhdsWithin_le_nhds).prodMk_nhds hd)
  refine h.congr' (.of_forall fun t => ?_)
  simp only [Function.comp_apply,slope_def_module,he,map_zero,sub_zero,map_smul]

lemma sin_time (j : ℤ) : Real.sin (time j) = 0 := Real.sin_int_mul_pi j

lemma cos_time_ne (j : ℤ) : Real.cos (time j) ≠ 0 := by
  intro h
  have := Real.sin_sq_add_cos_sq (time j)
  norm_num [h,sin_time] at this

lemma time_add (i j : ℤ) : time (i+j) = time i + time j := by simp [time,add_mul]

lemma time_step (j : ℤ) : time (j+1) = time j + π := by rw [time_add]; simp [time]

def orientation (s : Sense) (j : ℤ) (q : S3) : ℝ :=
  -s.val * Real.cos (time j) * reQ q.1

lemma orientation_step (s : Sense) (j : ℤ) (q : S3) :
    orientation s (j+1) (-q) = orientation s j q := by
  unfold orientation
  rw [time_step,Real.cos_add_pi]
  change _ * -reQ q.1 = _
  ring

lemma orientation_ne (s : Sense) (j : ℤ) {q : S3} (hq : Pole q) :
    orientation s j q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (val_ne s)) (cos_time_ne j)) hq.nz

lemma Pole.mark {q : S3} (hq : Pole q) (j : ℤ) : Mark (time j,q) := ⟨sin_time _,hq⟩

section
variable [StagePt]

def signet (s : Sense) (j : ℤ) (p : Space) : V 3 :=
  badge (roof s (time j) (unpack p))

lemma signet_eq (s : Sense) (j : ℤ) {p : Space} (hp : p.1 ≠ 0) :
    signet s j p =
      (-height s (time j,p) * Real.cos (time j) * (rad p.1)⁻¹) • imQ p.1 := by
  funext i
  change vecT (-height s (time j,p)) p.2 ⬝ᵥ
    vecT (Real.cos (time j) * imQ (unit p.1).1 i) (Real.sin (time j) • _) = _
  rw [sin_time,zero_smul,WGeo.Ray.dot_vecT,vecT_zero,space_vecT,
    dotProduct_zero,unit_val hp, dir, imQ_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma World.dsignet [Period] [DispersionAPI] {s : Sense} (w : World s)
    (j : ℤ) {p : Point} (hp : Pole p.1) (hn : p.2 ≠ 0)
    {y : ℝ → Space} (hy : y 0 = pack p) {v : Space} (d : HasDerivAt y v 0) :
    HasDerivAt (fun t => signet s j (y t))
      ((orientation s j p.1 * rad p.2) • coframe p.1.1 v.1) 0 := by
  let f := fun t => -height s (time j,y t) * Real.cos (time j) * (rad (y t).1)⁻¹
  have h := (w.height_cd (z := (time j,y 0)) (hy.symm ▸ pack_valid hn)).continuousAt
  have r : rad (y 0).1 = 1 := by rw [hy]; exact rad_eq_one.mpr p.1.2
  have ne : (y 0).1 ≠ 0 := by rw [hy]; exact sph.incl_ne_zero p.1
  have c := d.continuousAt
  have hf : ContinuousAt f 0 :=
    (((h.comp (f := fun t => (time j,y t)) (continuousAt_const.prodMk c)).neg.mul continuousAt_const).mul
      ((continuous_rad.continuousAt.comp c.fst).inv₀ (by simp [r])))
  have dv := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt 0 d
  have di : HasDerivAt (fun t => imQ (y t).1) (imQ v.1) 0 := by
    rw [hasDerivAt_pi]
    exact fun i => hasDerivAt_pi.mp dv i.castSucc
  have e : orientation s j p.1 * rad p.2 = f 0 * reQ p.1.1 := by
    unfold orientation f
    rw [r,hy,height,symbol,Function.comp_apply,unpack_pack,Ham,
      (w.vertex_badge _ _ hn (hp.mark j)).2]
    ring
  rw [e,mul_smul,hp.frame]
  refine (vanishing_factor (.lsmul ℝ ℝ) hf di (by rw [hy]; exact hp.zero)).congr_of_eventuallyEq ?_
  exact (c.fst.eventually_ne ne).mono fun _ h => signet_eq s j h

end

namespace Carries

variable [StagePt] [Period] [DispersionAPI] [FlowTheory]
  {s : Sense} {R : Rate} (h : Carries s R) (w : World s)
  {j k : ℤ} {p q : Point} (hp : p.2 ≠ 0)
  (f : flow bothMetric s (time j) (time k) p = q)
  (ap : Pole p.1) (aq : Pole q.1) (ao : orientation s j p.1 = orientation s k q.1)
  (c : ContinuousAt (fun x : Stop => kernel s R x (x.1 + (time k-time j))) (time j,p))

include h w hp f ap aq ao c

lemma horizontal (v : Space) :
    rad q.2 • coframe q.1.1
        (fderiv ℝ (liftFlow bothMetric s (time j) (time k)) (pack p) v).1 =
      rad p.2 • (kernel s R (time j,p) (time k) *ᵥ coframe p.1.1 v.1) := by
  have hq := f ▸ w.good.flow_ne s _ _ hp
  let L := liftFlow bothMetric s (time j) (time k)
  let y := fun t : ℝ => pack p + t • v
  have e : y 0 = pack p := by simp [y]
  have d : HasDerivAt y v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (pack p)
  have d₁ := w.dsignet j ap hp e d
  have hv : y 0 ∈ valid := e.symm ▸ pack_valid hp
  have e' : L (y 0) = pack q := by rw [e]; unfold L; rw [liftFlow_pack,f]
  have d₂ := w.dsignet k aq hq (y := fun t => L (y t)) e'
    ((w.good.diff_liftFlow s (time j) (time k) hv).hasFDerivAt.comp_hasDerivAt _ d)
  let x := fun t : ℝ => (time j,unpack (y t))
  have xc : ContinuousAt x 0 :=
    chart_isometry.isEmbedding.isInducing.continuousAt_iff.mpr
      (continuousAt_const.prodMk
        ((cd_normalize (k := 0) hv.1).continuousAt.comp d.continuousAt))
  have xe : x 0 = (time j,p) := by simp [x,e]
  rw [← xe] at c
  have kc : ContinuousAt (fun t => kernel s R (x t) (time k)) 0 := by
    simpa only [Function.comp_def,x,add_sub_cancel] using c.comp xc
  have z : signet s j (y 0) = 0 := by
    rw [signet,e,unpack_pack]
    exact (w.vertex_badge _ _ hp (ap.mark _)).1
  have a := vanishing_factor mulVecB kc d₁ z
  have r := d₂.unique (a.congr_of_eventuallyEq (f₁ := fun t => signet s k (L (y t)))
    ((d.continuousAt.eventually (valid_open.mem_nhds hv)).mono fun t h' => by
      change signet s k (L (y t)) = _
      unfold L
      rw [signet,liftFlow_eq,unpack_pack]
      exact h (x t) h'.2 (time k)))
  rw [e,xe,← ao,mul_smul] at r
  change _ = kernel _ _ _ _ *ᵥ (_ • _) at r
  rw [mulVec_smul,mul_smul] at r
  exact smul_right_injective _ (orientation_ne _ _ ap) r

lemma vertical (l : Line R) (v v' : V 3)
    (d : fderiv ℝ (liftFlow bothMetric s (time j) (time k)) (pack p) (0,v) = (0,v')) :
    (kernel s R (time k,q) (time j))ᵀ *ᵥ v = (rad p.2 / rad q.2) • v' := by
  have hf' : go s (time j) (time k,q) = (time j,p) :=
    Prod.ext rfl (f ▸ w.good.flow_cancel s _ _ hp)
  have hq : q.2 ≠ 0 := f ▸ w.good.flow_ne s _ _ hp
  let K := kernel s R (time k,q) (time j)
  have ki : kernel s R (time j,p) (time k) * K = 1 := by
    rw [← hf']
    exact l.inverse s (x := (time k,q)) hq (time j)
  suffices ∀ u : V 3, (Kᵀ *ᵥ v) ⬝ᵥ u = ((rad p.2 / rad q.2) • v') ⬝ᵥ u by
    funext i
    simpa only [dotProduct_single,mul_one] using this (Pi.single i 1)
  intro u
  let X : Space := (frame p.1.1 (K *ᵥ u),0)
  have kx : coframe p.1.1 X.1 = K *ᵥ u := coframe_frame (sph.incl_ne_zero _) _
  have hx := h.horizontal w hp f ap aq ao c X
  rw [kx,mulVec_mulVec,ki,one_mulVec] at hx
  have b := w.good.dtaut_liftFlow s (time j) (time k) (pack_valid hp) (0,v) X
  rw [d,liftFlow_pack,f,dtaut_vertical,dtaut_vertical] at b
  change v' ⬝ᵥ coframe q.1.1 _ = v ⬝ᵥ coframe p.1.1 X.1 at b
  rw [kx] at b
  apply mul_left_cancel₀ (rad_pos_iff.mpr hq).ne'
  rw [mulVec_transpose, ← dotProduct_mulVec, ← b,
    smul_dotProduct,smul_eq_mul,← mul_assoc,
    mul_div_cancel₀ _ (rad_pos_iff.mpr hq).ne',
    ← smul_eq_mul,← dotProduct_smul,hx,dotProduct_smul,smul_eq_mul]

end Carries

/-- Momentum in positive-ray conventions. -/
def label (s : Sense) (p : Point) : V 3 := s.val • p.2

lemma rad_label (s : Sense) (p : Point) : rad (label s p) = rad p.2 := by
  rw [label,rad_smul,Sense.abs_val,one_mul]

lemma label_ne (s : Sense) {p : Point} (hp : p.2 ≠ 0) : label s p ≠ 0 :=
  smul_ne_zero (val_ne s) hp

lemma unlabel (s : Sense) (p : Point) : s.val • label s p = p.2 := by
  rw [label,smul_smul,← sq,val_sq,one_smul]

def inlight (s : Sense) (p : Point) : Point := (p.1,label s p)

section

variable [StagePt] [FlowTheory] (g : Good bothMetric)
  (s : Sense) {T : ℝ} (r : Returns bothMetric T)
include g

lemma inlight_flight (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    inlight s (flight s a b p) = flow bothMetric .pos a b (inlight s p) := by
  simp only [inlight,label,flight]
  cases s
  · simp [Sense.val]
  · simp only [Sense.val,neg_smul,one_smul]
    exact (g.flow_neg .neg a b hp).symm

variable {j k : ℤ} (hj : |time j| ≤ T) (hk : |time k| ≤ T)
  {p : Point} (hp : p.2 ≠ 0) (ap : Pole p.1)
include r hj hk hp ap

lemma land :
    let q := flight s (time j) (time k) p
    label s q = mark bothMetric j k (label s p) ∧
      q.1 = if (k-j) % 2 = 0 then p.1 else -p.1 := by
  have e := (inlight_flight g s _ _ hp).trans (r.ray hj hk _ ap _ (label_ne s hp))
  exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩

lemma vert_return (v : V 3) :
    fderiv ℝ (liftFlow bothMetric s (time j) (time k)) (pack p) (0,v) =
      (0,fderiv ℝ (mark bothMetric j k) (label s p) v) := by
  let y := fun t : ℝ => (p.1,p.2 + t • v)
  have e : y 0 = p := by simp [y]
  rw [← e]
  have hp₀ : (y 0).2 ≠ 0 := e.symm ▸ hp
  have d : HasDerivAt (fun t => (y t).2) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p.2
  refine ((g.diff_liftFlow s _ _ (pack_valid hp₀)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => pack (y t)) _ ((hasDerivAt_const _ p.1.1).prodMk d)).unique ?_
  let q := if (k-j) % 2 = 0 then p.1 else -p.1
  have d' := ((r.smooth hj hk _ (label_ne s hp₀)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => label s (y t)) _ (d.const_smul s.val)
  have dv := d'.const_smul s.val
  rw [map_smul,smul_smul,← sq,val_sq,one_smul] at dv
  refine ((hasDerivAt_const _ q.1).prodMk dv).congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.eventually_ne hp₀] with t ht
  have h := land g s r hj hk ht ap
  simp only [Function.comp_apply,liftFlow_pack,Pi.smul_apply,← h.1,unlabel]
  exact Prod.ext (congrArg Subtype.val h.2) rfl

end

section

variable [StagePt] [FlowTheory] [Period] [DispersionAPI]
  {s : Sense} {R : Rate}

/-- Transpose return formula on successive marked sections. -/
lemma Carries.dual_step (h : Carries s R)
    (w : World s) (l : Line R)
    (c : ∀ x : Stop, Valid x → ContinuousAt (fun y : Stop => kernel s R y (y.1 + -π)) x)
    {T : ℝ} (r : Returns bothMetric T)
    {j : ℤ} (hj : |time j| ≤ T) (hk : |time (j+1)| ≤ T)
    {p : Point} (hp : p.2 ≠ 0) (ap : Pole p.1) :
    let q := flight s (time j) (time (j+1)) p
    mark bothMetric (j+1) j (label s q) = label s p ∧
      ∀ v, (kernel s R (time j,p) (time (j+1)))ᵀ *ᵥ v =
        (rad q.2 / rad p.2) • fderiv ℝ (mark bothMetric (j+1) j) (label s q) v := by
  intro q
  have eq : q.1 = -p.1 := (land l.good s r hj hk hp ap).2.trans (ite_eq_right (by omega))
  have aq : Pole q.1 := eq.symm ▸ ap.swap
  have hq : q.2 ≠ 0 := l.good.flow_ne s _ _ hp
  have f : flight s (time (j+1)) (time j) q = p := l.good.flow_cancel s _ _ hp
  refine ⟨(land l.good s r hk hj hq aq).1.symm.trans (congrArg (label s) f), fun v => ?_⟩
  refine h.vertical w hq f aq ap (by rw [eq,orientation_step]) ?_ l v _
    (vert_return l.good s r hk hj hq aq v)
  rw [show time j - time (j+1) = -π by rw [time_step]; ring]
  exact c _ hq

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
