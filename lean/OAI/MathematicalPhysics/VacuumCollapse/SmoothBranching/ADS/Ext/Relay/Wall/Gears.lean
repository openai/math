module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Contacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Instrument
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Merlin.Merlin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Staff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address.Dial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Gear for wall geometry

We collect tools providing access to the charts and to estimates,
before further checking of local contact claims.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KSolve KArith
open Ultra ZoomCalc

open Zinc hiding depth
open Silo Roads
open Room (Pin)

/-! ## Aperture edges -/

open scoped Light
open Set

section
variable [Zoom]

/-- Orientation of an edge. -/
def sigil (l : Bool) : K := if l then 1 else -1

theorem sigil_abs (l) : |sigil l| = 1 := by cases l <;> simp [sigil]

theorem sigil_sq (l) : sigil l ^ 2 = 1 := by cases l <;> simp [sigil]

theorem copy_abs (w : Copy) : |(w.sign : K)| = 1 := by cases w <;> simp [Copy.sign]

theorem sigil_dir (w l) : sigil l * w.sign = dir w l := by
  cases l <;> simp [dir, sigil]

theorem dir_abs (w l) : |dir w l| = 1 := by
  rw [← sigil_dir, abs_mul, sigil_abs, one_mul, copy_abs]

variable [Grain] {w v : Copy} {l j : Bool} {a b : K}

theorem depth_le (w l a) : depth w a ≤ lip w l a := by
  cases l
  · exact min_le_right ..
  · exact min_le_left ..

theorem lip_diff (w l a b) :
    lip w l a - lip w l b = sigil l * (a-b) := by
  cases l <;> simp [lip, sigil]

theorem lip_dist (w l a b) : |lip w l a - lip w l b| = |a-b| := by
  rw [lip_diff, abs_mul, sigil_abs, one_mul]

theorem lip_span (w : Copy) : high p w - low p w = 0.75*p := by
  unfold high low
  karith

/-- Matching the residual aperture between wedges doesn't
depend on which edge it is measured from. -/
theorem lip_gap (w v l a b) :
    |(a - low p w) - (b - low p v)| = |lip w l a - lip v l b| := by
  cases l
  · rw [abs_sub_comm]
    congr 1
    simp [lip]; karith [lip_span w, lip_span v]
  rfl

/-- Close to an aperture edge. -/
def Edge (w : Copy) (l : Bool) (a : K) := |lip w l a| ≤ p^2

private theorem hoist_shape (w : Copy) (a : K) :
    hoist p w a = w.sign * 6600 * ep *
      (K.smoothTransition (10 * (a/p - 0.75)) - K.smoothTransition (50 * (0.38 - a/p))) := by
  rw [polar_len]
  rfl

variable [Starlight]

theorem rims (w : Copy) :
    low p w ∈ Icc (0.25*p) (0.25*p+p^18) ∧ high p w ∈ Icc p (p+p^18) := by
  unfold low high
  split <;> wks []

omit [Starlight] in
theorem edges (h : |depth w a| ≤ p^2) : ∃ l, Edge w l a := by
  unfold depth at h
  rcases min_choice (a-low p w) (high p w-a) with h'|h' <;> rw [h'] at h
  · exact ⟨true,h⟩
  exact ⟨false,h⟩

namespace Edge

theorem depth_eq (h : Edge w l a) : depth w a = lip w l a := by
  unfold depth
  cases l <;> simp only [Edge, lip, Bool.false_eq_true, ↓reduceIte] at *
  · exact min_eq_right (by wks [h, lip_span w])
  exact min_eq_left (by wks [h, lip_span w])

theorem low_side (h : Edge w true a) : a ∈ Icc (0.24*p) (0.26*p) := by
  change |a - low p w| ≤ _ at h
  wks [h, (rims w).1]

theorem high_side (h : Edge w false a) : a ∈ Icc (0.99*p) (1.01*p) := by
  change |high p w - a| ≤ _ at h
  wks [h, (rims w).2]

theorem angle (h : Edge w l a) : a ∈ Icc (0.24*p) (1.01*p) := by
  cases l
  · wks [h.high_side]
  wks [h.low_side]

theorem side (h : Edge w l a) : decide (a ≤ 0.5*p) = l := by
  cases l
  · exact decide_eq_false (by wks [h.high_side])
  exact decide_eq_true (by wks [h.low_side])

theorem side_eq (h : Edge w l a) (g : Edge v j b) (k : |a-b| ≤ 0.1*p) : l = j := by
  cases l <;> cases j
  · rfl
  · exfalso; wks [h.high_side, g.low_side, k]
  · exfalso; wks [h.low_side, g.high_side, k]
  · rfl

theorem launch (h : Edge w l a) :
    hoist p w a = -(dir w l * 6600 * ep) := by
  rw [hoist_shape]
  cases l
  · rw [K.smoothTransition.one_of_one_le (by wks [h.high_side]),
      K.smoothTransition.zero_of_nonpos (by wks [h.high_side])]
    simp [dir]
  · rw [K.smoothTransition.zero_of_nonpos (by wks [h.low_side]),
      K.smoothTransition.one_of_one_le (by wks [h.low_side])]
    simp [dir]

end Edge

theorem hoist_small (w a) : |hoist p w a| ≤ 6600*ep := by
  rw [hoist_shape, abs_mul, abs_mul, abs_mul, copy_abs]
  simp only [abs_of_pos positive_ep, one_mul]
  generalize (10:K) * _ = t
  generalize (50:K) * _ = r
  wks [K.smoothTransition.nonneg t, K.smoothTransition.le_one t,
    K.smoothTransition.nonneg r, K.smoothTransition.le_one r]

/-! ## Bands -/

theorem sight.sheet {z} (h : sight z) : z ∈ Course.sheet p :=
  ⟨by wks [h.1], h.2.trans (by norm_num)⟩

theorem band_of_sheet {z} (h : z ∈ Course.sheet p) : z ∈ band p :=
  ⟨by wks [h.1], h.2.trans (by norm_num)⟩

theorem sight.band {z} (h : sight z) : z ∈ band p :=
  band_of_sheet h.sheet

theorem near_aperture (h : -(p^5) ≤ depth w a) :
    a ∈ Icc (0.24*p) (1.01*p) := by
  rw [depth, le_min_iff] at h
  wks [h, rims w]

theorem sight_of {z} (h : -(p^5) ≤ depth w (z.1 1)) (t : |z.2| ≤ 1.15) : sight z :=
  ⟨by wks [near_aperture h], t⟩

theorem Roads.Clear.sight {z d} (h : Clear w d 1.15 z) (hd : -(p^5) ≤ d) : sight z :=
  sight_of (hd.trans h.1) h.2

end

/-! ## Frames and tangents -/

namespace Polder

open Hall (radius)
open Room.Zones (ray)

variable [Zoom]

/-- Use the appropriate hemisphere to get normalized coordinates. -/
def wing (x : K4) := decide (x 3 < 0)

/-- Obtain state coordinates, already accounting for hemisphere. -/
def state (h : Hall K) (x : K4) := Address.frame h.s (wing x) x

theorem wing_eq {x e} (h : 0 < unflip e (x 3)) : wing x = e := by
  cases e <;> simp_all [wing, unflip]
  exact h.le

theorem vertical (s : K) (e) (x) :
    (Address.frame s e x).2.1 2 = unflip e (ray x 3) := by
  rw [Staff.ray_three, div_eq_inv_mul]
  cases e
  · rfl
  · exact mul_neg _ _

theorem z (h : Hall K) (x : K4) : (state h x).2.1 2 = zed x := by
  rw [state, vertical, Staff.zed_eq]
  by_cases k : x 3 < 0 <;> simp [unflip, wing, Staff.hand, k]

theorem radial (h : Hall K) (x : K4) :
    (state h x).2.2 = h.R x := rfl

theorem incl [Grain] (h : Hall K) (x : K4) :
    Merlin.ratio p (state h x) = u x := by
  rw [Merlin.ratio, z, zed, sq_abs]; rfl

theorem scale [Grain] : Merlin.ep p = ep := polar_len.symm

variable {x : K4}

theorem back {h : Hall K} (hs : 0 < h.s) (hx : 0 < radius x) :
    flip (wing x) (cart h.s (state h x)) = x :=
  Address.frame_left hs.ne' hx.ne' _

theorem sphere [AxK.Theory] (hx : 0 < radius x) (h : Hall K) :
    (state h x).2.1 ⬝ᵥ (state h x).2.1 = 1 :=
  Address.spherical_frame hx.ne' _ _

theorem hemisphere {e : Bool} {s : K} (hr : 2 ≤ radius x)
    (hz : 0.39 ≤ (Address.frame s e x).2.1 2) :
    0.78 ≤ |x 3| ∧ wing x = e := by
  rw [vertical, Staff.ray_three] at hz
  have d : 0.78 ≤ unflip e (x 3) := by
    cases e <;> simp only [unflip, Bool.false_eq_true, ↓reduceIte] at * <;> ksolve [hr,hz]
  exact ⟨d.trans (by cases e; exact le_abs_self _; exact neg_le_abs _),
    wing_eq ((by norm_num : (0:K) < 0.78).trans_le d)⟩

theorem radius_good {h : Hall K} (hs : 0 < h.s) (hx : 0 ≤ h.R x) :
    3 ≤ radius x := by
  rw [Hall.R, le_div_iff₀ hs] at hx
  karith [hx]

open ZoomCalc.Cart ZoomCalc.BigZ

/-- Normalization of physical tangents. -/
def stem (h : Hall K) (x : K4) (τ : K4) :=
  difZ (Address.frame h.s (wing x)) x τ

/-- A tangent in frame coordinates and some consequences. -/
structure Gauge (h : Hall K) (x : K4) (τ : K4) (k : State K) : Prop where
  id : k = stem h x τ
  radial : k.2.2 = dR h x τ
  vertical : k.2.1 2 = dz x τ
  length : size k ≤ size τ + |dR h x τ|
  physical : size τ ≤ 5 * size k

private theorem lens_vertical (hz : 0.1 ≤ |x 3|) (s : K) :
    (fun y => (Address.frame s (wing x) y).2.1 2) =ᶠ[nhdsZ x] zed := by
  refine Filter.EventuallyEq.trans ?_ (Staff.zed_loc hz)
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only
  rw [vertical]
  by_cases k : x 3 < 0 <;> simp [wing, unflip, Staff.hand, k]

variable [GenericTheory]

private theorem length {s : K} (hs : s ∈ Icc 0 1) (q k : State K)
    (hq : size q.2.1 ≤ 1) (hr : 3 + s * q.2.2 ∈ Icc 1 4)
    (e : Bool) (τ : K4) (hv : τ = flip e (packVar s q k)) :
    size k ≤ size τ + |k.2.2| ∧ size τ ≤ 5 * size k := by
  have ts := size_nonneg τ
  have ks := size_nonneg k
  have t : |τ 0| = |k.1| := by rw [hv, Address.all_le_flip]; rfl
  have eq (i : Fin 3) :
      |τ i.succ| = |(s * k.2.2)*q.2.1 i + (3+s*q.2.2)*k.2.1 i| := by
    rw [hv, Address.all_le_flip, packVar, Matrix.cons_val_succ]
    rfl
  have first (i : Fin 3) : |(s*k.2.2)*q.2.1 i| ≤ |k.2.2| := by
    ksolve [hs.1, hs.2, size_vector_le_iff.mp hq i]
  constructor
  · refine size_prod_le ?_ (size_prod_le (size_vector_le_iff.mpr ?_) ?_)
    · rw [size_k, ← t]
      exact (abs_apply_le_size ..).trans (le_add_of_nonneg_right (abs_nonneg _))
    · intro i
      have h := abs_apply_le_size τ i.succ
      rw [eq] at h
      ksolve [first i,hr.1,h]
    · rw [size_k]
      exact le_add_of_nonneg_left ts
  · have kr : |k.2.2| ≤ size k :=
      (size_k _).ge.trans ((size_snd_le _).trans (size_snd_le _))
    have kh : size k.2.1 ≤ size k := (size_fst_le _).trans (size_snd_le _)
    apply size_vector_le_iff.mpr
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [t, ← size_k]
      exact (size_fst_le _).trans (by karith [ks])
    | succ i =>
      rw [eq]
      ksolve [(first i).trans kr,size_vector_le_iff.mp kh i,hr.1,hr.2]

variable [ArcTheory] [AxK.Theory]

private theorem gauge_of {h : Hall K} (hs : h.s ∈ Ioc 0 1)
    (hr : radius x ∈ Icc 2 4) (hz : 0.1 ≤ |x 3|)
    (τ : K4) (k : State K)
    (hd : k = stem h x τ)
    (hv : τ = flip (wing x) (packVar h.s (state h x) k)) :
    Gauge h x τ k := by
  have r : 0 < radius x := by karith [hr.1]
  have q : Address.Spherical (state h x) := sphere r h
  have f : HolAt (Address.frame h.s (wing x)) x :=
    ⟨0, Address.hol_frame hr _ _⟩
  have d := (f.hasDifZ τ).congr_value hd.symm
  have j : k.2.2 = dR h x τ := d.snd.snd.difZ.symm
  have hy : 3 + h.s * (state h x).2.2 ∈ Icc 1 4 := by
    rw [radial, Hall.R, mul_div_cancel₀ _ hs.1.ne', add_sub_cancel]
    exact ⟨by karith [hr.1], hr.2⟩
  have m := length ⟨hs.1.le,hs.2⟩ _ k q.le hy _ τ hv
  exact ⟨hd,j, ((d.snd.fst.apply 2).congr (lens_vertical hz h.s)).difZ.symm, j ▸ m.1, m.2⟩

end Polder

/-! ## Gear

To use estimates we normally have a kit (`gears`), together
with some typeclasses like Guidebook.
-/

/-- These margins give access to the meridian results. -/
class Guidebook [Grain] : Prop where
  merlin [Zoom] : Merlin.Book Grain.p

/-- Likewise, the address of a place on the wall can be read. -/
class Recipe [Grain] [AddressBook] : Prop where
  address [Zoom] : Address.Book AddressBook.print Grain.p

section

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory] [Zoom]

abbrev path (b : Brochure) (w : Copy) (e : Bool) (v : K) : Course K :=
  Factory.studio.chart b w e v

/-- Resolution available for meridian estimates. -/
def Precise (h : Hall K) (δ : K) : Prop :=
  h.d ^ s 385 ≤ δ ∧ δ ≤ p^500

structure Kit (b : Brochure) : Prop where
  light : Light b.hall
  arm (w e) : Arm Factory.studio b w e

end

variable [Request] [Design] [Forecast] [Block] [Grain] [Factory]

section

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista] [T.Bridge.Outlook]
variable [Bell] [Geod.RoundTheory] [Margin] [Rider] [Province.Trust] [Credit]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem light {p : Province} (hp : p.OK) : Light p.hall where
  dpos := hp.depot.d_pos
  ps := hp.margin.trans (K.real_strictMono.monotone Credit.small)
  spin := by
    have hd : KSolve.Dial p.hall.d season.pow := {
      add := season.add
      pos := season.pos
      anti := season.anti
      one := season.one.trans hp.depot.d_eq.symm
      small := hp.depot.d_small.trans (by norm_num)
    }
    rw [hp.depot.s_eq]
    ksolve (dial := hd) []

variable [Broker]

/-- Gear available for the year. -/
theorem gears {p : Province} {s : Stagebill} (hp : p.OK) (hs : s.OK p) : Kit s.b :=
  ⟨hs.hall.symm ▸ light hp, fun w => ((launching hp).pair hs w).arm⟩

end

open Polder

namespace Kit

variable [Zoom]
variable {b : Brochure} (k : Kit b) {δ : K}
include k

theorem scale : b.hall.s ∈ Ioc 0 1 :=
  ⟨k.light.width.1, k.light.width.2.trans (by norm_num)⟩

theorem hol (w e v) {z} (hz : z ∈ band p) : HolAt (path b w e v) z := by
  obtain ⟨r,h⟩ := ((k.arm w e).ready v).temper
  exact ⟨r, h z hz⟩

variable [Starlight]

theorem fitAddr (w e v) : Address.Fit p b.hall.s w (path b w e v) :=
  ⟨k.scale.1, k.scale.2, _, _, (k.arm w e).ready v, by wks k.light [], by wks k.light []⟩

theorem fine : Precise b.hall (b.hall.d ^ s 385) :=
  ⟨le_rfl, by wks k.light []⟩

theorem coarse : Precise b.hall (p^500) :=
  ⟨k.fine.2, le_rfl⟩

theorem fit (h : Precise b.hall δ) (w e v) :
    Merlin.FitChart p δ w (path b w e v) :=
  ⟨_, _, (by wks k.light [h.1]), (k.arm w e).ready v⟩

variable {x : Pin} {w : Copy} {e : Bool} {z : Param K}

section

variable [Guidebook]

omit [Starlight] in
theorem merlin (h : Precise b.hall δ) : Merlin.Page p δ (roofK Grain.p) :=
  Guidebook.merlin.page ((pow_pos k.light.dpos _).trans_le h.1) h.2

theorem atlas (h : Precise b.hall δ) (w e v) :
    Merlin.Atlas p δ (roofK Grain.p) w (path b w e v) :=
  (k.merlin h).atlas (k.fit h w e v)

theorem sound (w e v) : (path b w e v).Sound p b.hall.s :=
  (k.atlas k.fine w e v).sound k.scale.1 k.scale.2

end

variable [AddressBook] [Recipe]

theorem span (w e v) :
    Address.Span AddressBook.print p b.hall.s e (path b w e v) :=
  Recipe.address.span (k.fitAddr w e v) e

theorem frame (hz : z ∈ Course.sheet p) (hx : Place b w e z x) :
    path b w e x.1 z = Address.frame b.hall.s e x.2 :=
  ((k.span w e x.1).pose hz).frame_eq.symm.trans (congrArg _ hx)

theorem radius (hz : z ∈ Course.sheet p) (hx : Place b w e z x) :
    Hall.radius x.2 ∈ Icc 2 4 := by
  rw [← hx]
  exact ((k.span w e x.1).pose hz).lens.rad

theorem onto (hz : z ∈ Course.sheet p) (w e v) :
    Function.Surjective (vec b w e v z) := by
  intro τ
  obtain ⟨m,hm,_⟩ := ((k.span w e v).pose hz).moving τ
  exact ⟨m,hm⟩

theorem hol_place (hz : z ∈ Course.sheet p) (w e v) :
    HolAt (Factory.studio.place b w e v) z :=
  ((k.span w e v).pose hz).hol

variable [Guidebook]

theorem hemisphere (hz : z ∈ Course.sheet p) (hx : Place b w e z x) :
    0.78 ≤ |x.2 3| ∧ wing x.2 = e := by
  have q := ((k.atlas k.coarse w e x.1).read hz).vertical
  rw [k.frame hz hx] at q
  exact Polder.hemisphere (k.radius hz hx).1 q

theorem state_eq (hz : z ∈ Course.sheet p) (hx : Place b w e z x) :
    path b w e x.1 z = state b.hall x.2 := by
  rw [k.frame hz hx, state, (k.hemisphere hz hx).2]

/-- Reading in state coordinates. -/
theorem read (h : Precise b.hall δ) (hz : z ∈ Course.sheet p)
    (hx : Place b w e z x) :
    Merlin.Reading p δ w (path b w e x.1) z (state b.hall x.2)
      (roofK Grain.p (zed x.2)) := by
  have q := (k.atlas h w e x.1).read hz
  rwa [k.state_eq hz hx, Polder.z] at q

theorem gauge [GenericTheory] [ArcTheory] [AxK.Theory]
    (hz : z ∈ Course.sheet p) (hx : Place b w e z x) (m) :
    Gauge b.hall x.2 (vec b w e x.1 z m) (difZ (path b w e x.1) z m) := by
  have hp := k.hemisphere hz hx
  refine gauge_of k.scale (k.radius hz hx) ((by norm_num : (0.1:K) ≤ 0.78).trans hp.1)
    _ _ ?_ ?_
  · rw [stem, hp.2, ← hx]
    exact (((k.span w e x.1).pose hz).dif m).symm
  · rw [hp.2]
    exact (k.read k.coarse hz hx).place ..

/-! ## Through the polar trench -/

omit [AddressBook] [Recipe] [Guidebook] [Starlight] in
theorem of_state (hx : 0 < Hall.radius x.2)
    (hy : path b w (wing x.2) x.1 z = state b.hall x.2) :
    Place b w (wing x.2) z x :=
  (congrArg (fun q => flip (wing x.2) (cart b.hall.s q)) hy).trans
    (back k.scale.1 hx)

theorem align (hz : z ∈ Course.sheet p) (hx : Place b w e z x)
    (hu : u x.2 ≤ 0.8) (hr : |b.hall.R x.2 - 0.116| ≤ 2*ep) :
    |z.1 1 / p - u x.2| ≤ 1e-6 ∧ |z.2| ≤ 1e5*ep ∧
      |b.hall.R x.2 - 0.116 - 0.0001*z.2| ≤ 1e-8*ep := by
  rw [← incl b.hall] at hu ⊢
  rw [← Polder.scale] at hr ⊢
  have a := (k.read k.coarse hz hx).alignment hu hr
  exact ⟨a.aperture,a.time,a.radial⟩

theorem trench [AxK.Theory] (x : Pin)
    (hu : u x.2 ∈ Icc 0.12 0.8) (hr : |b.hall.R x.2 - 0.116| ≤ 2*ep)
    (w : Copy) : ∃ z ∈ Address.inset p, Place b w (wing x.2) z x := by
  have hx : 0 < Hall.radius x.2 :=
    (by norm_num : (0:K) < 3).trans_le (radius_good k.scale.1 (by wks [hr]))
  obtain ⟨z,hz,g⟩ := (k.atlas k.coarse w (wing x.2) x.1).trench (sphere hx b.hall)
    (by rw [Polder.z]; exact abs_nonneg _)
    (by rw [incl]; exact hu)
    (by rw [Polder.scale]; exact hr)
  have t := k.of_state hx g
  refine ⟨z,?_,t⟩
  obtain ⟨a,l,_⟩ := k.align hz t hu.2 hr
  exact ⟨by wks [a,hu], by wks [l]⟩

end Kit

end

/-! ## Preparing the smallness margins -/

section
open Ultra ZoomCalc

/-! ## First smallness margin -/

private theorem pre_lowness (b : ℝ) (hb : 0 < b) :
    PreGrains (fun g => ∀ [Zoom], K.real b ≤ (K.real g.p).sqrt⁻¹) := by
  refine ⟨b⁻¹ ^ 2, pow_pos (inv_pos.mpr hb) _, ?_⟩
  intro g hg _
  have hp : 0 < K.real g.p := by simpa only [map_zero] using K.real_strictMono g.pos
  have he : 0 < K.real b := by simpa only [map_zero] using K.real_strictMono hb
  rw [← inv_le_inv₀ (inv_pos.mpr (K.sqrt_pos.mpr hp)) he,
    inv_inv, K.sqrt_le_left (inv_pos.mpr he).le]
  simpa only [map_pow, map_inv₀] using K.real_strictMono.monotone hg

private theorem pre_starlight [Asterism] : PreGrains (@Starlight) := by
  have a := pre_lowness ((2:ℝ) ^ Nat.pow 2 256) (pow_pos zero_lt_two _)
  have b := pre_lowness ((10:ℝ) ^ 400) (pow_pos (by norm_num) _)
  have c : PreGrains (fun g => ∀ [Zoom], Aster.Scene g.p) := by
    obtain ⟨u,hu,h⟩ := Asterism.small
    exact ⟨u,hu,fun g hg _ => h g.pos hg⟩
  refine ((a.and b).and c).mono ?_
  intro g hg
  exact {
    scene := hg.2
    tiny := g.tiny.trans (by norm_num)
    small := by
      intro _
      simpa only [map_pow, map_ofNat] using hg.1.1
    low := by
      intro _
      simpa only [map_pow, map_ofNat] using hg.1.2
  }

/-! ## Second smallness margin -/

variable [Request] [Design] [Forecast] [Block] [Factory]

private theorem pre_credit :
    PreGrains (fun g => Prepares (fun m =>
      @Credit _ _ _ _ _ g m)) := by
  refine Factory.prep.mono ?_
  intro g hg
  have sm : Prepares (fun m => m.ceiling ≤ g.p) :=
    ⟨g.p,g.pos,fun _ => id⟩
  exact (hg.and sm).mono fun _ h => ⟨h.1,h.2⟩

/-! ## Combining the margins -/

variable [Asterism] [Merlin.Table] [AddressBook]

@[instance_reducible] def investment : Favor where
  grants g m := by
    letI := g
    letI := m
    exact (Starlight ∧ Guidebook ∧ Recipe) ∧ Credit
  preparation := by
    have bk : PreGrains (@Guidebook) := by
      obtain ⟨u,hu,h⟩ := Merlin.Table.uniform
      exact ⟨u,hu,fun g hg => ⟨fun [_] => h g.p g.pos hg⟩⟩
    have rc : PreGrains (fun g => @Recipe g _) := by
      obtain ⟨u,hu,h⟩ := AddressBook.uniform
      exact ⟨u,hu,fun g hg => ⟨fun [_] => h g.p g.pos hg⟩⟩
    have st := pre_starlight.and (bk.and rc)
    exact (st.and pre_credit).mono fun _ h => h.2.mono fun _ c => ⟨h.1,c⟩

attribute [local instance] investment
variable [Grain] [Margin] [Honored]

theorem grant_light : Starlight := Honored.ok.1.1
theorem grant_book : Guidebook := Honored.ok.1.2.1
theorem grant_recipe : Recipe := Honored.ok.1.2.2
theorem grant_credit : Credit := Honored.ok.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Wall.investment
  SmoothBranching.ADS.Ext.Relay.Wall.grant_light
  SmoothBranching.ADS.Ext.Relay.Wall.grant_book
  SmoothBranching.ADS.Ext.Relay.Wall.grant_recipe
  SmoothBranching.ADS.Ext.Relay.Wall.grant_credit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
