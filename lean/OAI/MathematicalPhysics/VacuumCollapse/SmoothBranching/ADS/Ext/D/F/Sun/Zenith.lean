module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Scanner
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame

/-!
# The meridian divisor

For meridional waves in ADS emission. See `Warp` also, on the (much
shorter sweep of directions of the) glider divisor.

* `squareFrame` is the triangular orthonormal frame relating our
  tangent null directions to the geometry of the spreading regime.
  For instance, `projection` expresses scanner drift in this frame.
* `merGain` inverts scanner pairing with the unit-time-component
  meridian heading (seen in pocket coordinates). It includes the
  aperture cutoff `stop`. Also `exchange` converts the meridian
  frequency conventions.
* Organize all multipliers for use on spectra. Check holomorphic
  widths – especially the distinction between meridian and glider
  requirements – representedness and covariance upon descent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide Geo Geo.Meridian
open scoped Matrix

variable [Zoom]

section Frame
variable {g : G}

theorem mink_eq : (mink : G) = keta 4 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem mink_square : (mink : G) * mink = 1 := by
  rw [mink_eq,keta,Matrix.diagonal_mul_diagonal]
  simp [←Matrix.diagonal_one]
  intro i; split <;> simp

theorem mink_price : Price 0 (mink : G) := by
  rw [mink_eq, keta]
  intro i j; rw [Matrix.diagonal_apply]; split_ifs <;> zprice []

variable (h : IsOrtho g)
include h

theorem ortho_diagonal (i) : 0.9 ≤ ortho g i i := by
  have a := (abs_le.mp (h.bound i i)).1
  rw [Matrix.one_apply_eq] at a
  linarith only [a]

theorem ortho_price : Price 0 (ortho g) := by
  have hp : Price 0 (ortho g - 1) :=
    fun i j => Price.of_abs_le (b := 0.01) (by zprice []) <| by
      exact (h.bound i j).trans (le_abs_self _)
  simpa using hp.add (show Price 0 (1 : G) by zprice [])

theorem ortho_exact (i) : ExactPrice 0 (ortho g i i) := by
  refine ⟨ortho_price h i i, Low.of_abs_le (a := 0.9) (by zprice []) ?_⟩
  rw [abs_of_pos (by norm_num)]
  exact (ortho_diagonal h i).trans (le_abs_self _)

theorem ortho_triad : E.Place.Lamp.Triad g (ortho g) :=
  ⟨h.basis.trans mink_eq,h.ez _ (by decide),⟨h.et_x,h.et_y⟩,
    ⟨h.ez _ (by decide),h.ez _ (by decide)⟩,h.ey,fun i => lt_of_lt_of_le (by norm_num) (ortho_diagonal h i)⟩

theorem forward_frame (neg) :
    Geo.forward g neg 0 = ortho g 0 0 • (ortho g *ᵥ stdRay neg) := by
  let s : K := sign neg
  have eq : (stdRay neg : Posn) = Pi.single 0 1 + s • Pi.single 3 1 := by
    ext i; fin_cases i <;> simp [stdRay,s]
  have t : Meridian.time g 0 = ortho g 0 0 := by
    change _ = et g 0
    simp [Meridian.time,et,stripZ,ez]
  have yp : yaw g neg 0 = s * ortho g 0 0 := by
    rw [yaw,t,zero_pow (by decide),sub_zero]
    exact congrArg (s * ·) (K.sqrt_sq ((ortho_triad h).positive 0).le)
  rw [forward, t, zero_smul, sub_zero, yp, eq, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one, smul_add, smul_smul, mul_comm s]
  rfl

theorem frame_dot (neg) (v) :
    heading g neg 0 ⬝ᵥ (ortho g *ᵥ v) = ortho g 0 0 * (v 0 - sign neg * v 3) := by
  rw [heading,forward_frame h,Matrix.mulVec_smul,neg_dotProduct,smul_dotProduct,
    Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    h.basis]
  simp [dotProduct,Fin.sum_univ_four,mink_eq,keta,Matrix.mulVec_diagonal,stdRay]
  ring

end Frame

namespace Yard

open Shell

section
variable (b : Ann K)

def squareFrame (u) := ortho (b.gPocket u)
def cartFrame (u) := Mer.N b u * squareFrame b u
def column (neg) (u) := (mer b u neg).col 0

def merFreq (neg : Bool) (u) (p : Mom) :=
  let g := b.gCart (b.pocketChart u);
  -((ν g p ⬝ᵥ column b neg u) / Shell.speed g p)

/-- Meridional divider before pocket-unit conversion. -/
def share (neg) (u) (p) := stop (b.pocketChart u) p / merFreq b neg u p

def merGain (neg) (u) (p) := b.pocketUnit * share b neg u p

/-- Convert fan pitch into heading normalization. A factor of clock pitch
and a pocket-unit conversion are left out. -/
def exchange (u) := 3 * squareFrame b u 0 0 / squareFrame b u 1 1

def royalty (u) (p) := share b false u p * exchange b u

/-- Scanner velocity in triangular frame components. -/
def projection (u) (p : Mom) :=
  let g := b.gCart (b.pocketChart u)
  (mink * ((cartFrame b u)ᵀ * g)) *ᵥ Shell.vel g p

end

section

variable {b : Ann K} {w} (y : Yard b w) {u : Posn} (hu : u ∈ site b w)
include y hu

theorem mink_close : Meridian.Close (b.gPocket u) := by
  have h := y.site_band hu
  refine ⟨y.pocket_symm h,?_⟩
  intro i j; rw [mink_eq]
  exact (y.close h i j).trans (by norm_num)

omit hu in
theorem spatial {X : Posn} (hx : X ∈ turf b w) : Price 0 (ksp X) := by
  have ht := y.tube hx
  have a := y.locus ht
  have c : Price 0 (AxK.cylrad X) := Price.of_abs_le (b := 4) (by zprice []) <|
    le_trans (abs_le.mpr (by constructor <;> linarith only [(abs_lt.mp a.1).1,(abs_lt.mp a.1).2]))
      (le_abs_self _)
  obtain ⟨q,hq,rfl⟩ := y.onto ht
  intro i; fin_cases i <;> simp [ksp]
  · rw [(y.longitude hq).1]; zprice [c, Price.cos (q 1)]
  · rw [(y.longitude hq).2]; zprice [c, Price.sin (q 1)]
  · exact Price.of_abs_le (by zprice []) (a.2.le.trans (le_abs_self _))

omit hu in
theorem line [StaffTheory] : Mer.Line b w := StaffTheory.line y.regular

theorem bars [StaffTheory] : Mer.Bars b u := y.line.bars (y.site_band hu)

theorem staff [StaffTheory] (neg) : Mer.Staff b u neg := y.line.staff (y.site_band hu) neg

theorem ortho_ok [OrthoTheory] : IsOrtho (b.gPocket u) := OrthoTheory.isOrtho (y.mink_close hu)

local notation "gc" => b.gCart (b.pocketChart u)
local notation "F" => squareFrame b u
local notation "C" => cartFrame b u

section
variable [OrthoTheory]

theorem triad : E.Place.Lamp.Triad (b.gPocket u) (F) := ortho_triad (y.ortho_ok hu)

theorem frame_price : Price 0 (F) := ortho_price (y.ortho_ok hu)

theorem frame_exact (i) : ExactPrice 0 ((F) i i) := ortho_exact (y.ortho_ok hu) i

theorem exchange_price : Price 0 (exchange b u) := by
  unfold exchange; zprice [y.frame_exact hu 0,y.frame_exact hu 1]

variable [StaffTheory]

theorem basis : (C)ᵀ * gc * (C) = mink := by
  rw [cartFrame, Matrix.transpose_mul, mul_assoc _ _ gc, mul_assoc, ←mul_assoc _ (Mer.N b u),
    (y.bars hu).basis,←mul_assoc,(y.triad hu).gram,mink_eq]

theorem cart_frame_price : Price 0 (C) := by
  unfold cartFrame; zprice [(y.bars hu).price,y.frame_price hu]

theorem via_projection (p) : (C) *ᵥ projection b u p = Shell.vel gc p := by
  have a : (C) * (mink * ((C)ᵀ * gc)) = 1 := by
    rw [mul_eq_one_comm,mul_assoc,y.basis hu,mink_square]
  rw [projection]
  rw [Matrix.mulVec_mulVec, a, Matrix.one_mulVec]

theorem jac_projection (p) :
    T.Glide.jac b.pocketChart u *ᵥ (F) *ᵥ projection b u p =
      b.pocketUnit • Shell.vel gc p := by
  rw [←y.via_projection hu,cartFrame, ←Matrix.mulVec_mulVec,Mer.N,
    Matrix.smul_mulVec, smul_inv_smul₀ y.pu.pos.ne']

variable [ArcTheory] [Silo.Warden.LowTheory] {p : Mom} (hp : p ≠ 0)
include hp

theorem projection_price : Price 0 (projection b u p) := by
  have h := y.healthy (y.site_turf hu)
  rw [projection]
  zprice [mink_price,y.cart_frame_price hu,h.price, price_vel h hp]

theorem drift_projection : (F) *ᵥ projection b u p =
    b.pocketUnit • (drift b u p).1 := by
  rw [drift,runVec,(y.world (y.site_turf hu) le_rfl).charVec hp]
  change _ = b.pocketUnit • (undo b u *ᵥ Shell.vel gc p)
  rw [←Matrix.mulVec_smul,←y.jac_projection hu]
  exact (y.undo_left hu _).symm

end

local notation "N" => Mer.N b u
local notation "hd" neg:arg => Geo.heading (b.gPocket u) neg 0

omit y hu in
theorem column_eq (neg) : column b neg u = (N) *ᵥ forward (b.gPocket u) neg 0 := by
  rw [column,←Matrix.mulVec_single_one,mer,←Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
  rfl

variable [StaffTheory] [ArcTheory] [Silo.Warden.LowTheory] {p : Mom}

theorem freq_eq (hp : p ≠ 0) (neg) :
    b.pocketUnit * ((hd neg) ⬝ᵥ (drift b u p).1) = merFreq b neg u p := by
  have h := y.healthy (y.site_turf hu)
  have k : (N) *ᵥ b.pocketUnit • (drift b u p).1 = Shell.vel gc p := by
    rw [Mer.N,Matrix.smul_mulVec,Matrix.mulVec_smul,inv_smul_smul₀ y.pu.pos.ne',
      jac_mulVec (y.sight.atZ hu),drift,runVec,y.rolls hu,
      (y.world (y.site_turf hu) le_rfl).charVec hp]
  have a : hd neg = -((N)ᵀ *ᵥ gc *ᵥ column b neg u) := by
    rw [column_eq,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(y.bars hu).basis]
    rfl
  rw [←smul_eq_mul, ←dotProduct_smul,a,neg_dotProduct, Matrix.mulVec_transpose,
    ←Matrix.dotProduct_mulVec,k, ←shift_dot h.symm,Shell.vel, Matrix.mulVec_smul,
    mulVec_raised h, dotProduct_smul, dotProduct_comm]
  rw [merFreq,div_eq_inv_mul]; rfl

/-- The heading pairing in frame components, for fan leap. -/
theorem freq_frame [OrthoTheory] (hp : p ≠ 0) :
    (F) 0 0 * (projection b u p 0 - projection b u p 3) = merFreq b false u p := by
  rw [←y.freq_eq hu hp false,←smul_eq_mul b.pocketUnit,←dotProduct_smul,←y.drift_projection hu hp,
    squareFrame,frame_dot (y.ortho_ok hu)]
  simp [sign]

omit [ArcTheory] [Silo.Warden.LowTheory] in
theorem column_price (neg) : Price 0 (column b neg u) := fun i => (y.staff hu neg).price i 0

theorem freq_price (hp : p ≠ 0) (neg) : Price 0 (merFreq b neg u p) := by
  have h := y.healthy (y.site_turf hu)
  obtain ⟨_,e⟩ := exists_exact hp
  rw [merFreq]
  zprice [price_ν h e, y.column_price hu neg, exact_speed h e]

omit [StaffTheory] in
theorem freq_smul (neg) {a : K} (ha : 0 < a) :
    merFreq b neg u (a • p) = merFreq b neg u p := by
  have h := y.healthy (y.site_turf hu)
  rw [merFreq,merFreq,ν_smul h ha.le,speed_smul h ha.le, smul_dotProduct,smul_eq_mul,
    mul_div_mul_left _ _ ha.ne']

local notation "X" => b.pocketChart u

theorem freq_low (hp : p ≠ 0) (hs : stop X p ≠ 0) (neg) :
    Low 0 (merFreq b neg u p) := by
  obtain ⟨a,ha,e⟩ : ∃ a : K, 0 < a ∧ ExactPrice 0 (a • p) := by
    obtain ⟨w0,h⟩ := exists_exact hp
    exact ⟨mon (-w0),mon_pos _,by zprice [h]⟩
  rw [←y.freq_smul hu neg ha]
  rw [← stop_smul _ _ ha.ne'] at hs
  have h := y.healthy (y.site_turf hu)
  have l : ExactPrice 0 (ν gc (a • p) ⬝ᵥ column b neg u) :=
    (Campaign.mer_neg y.regular (y.site_band hu) h e (low_stop e hs)
      (by rw [energy, neg_add_cancel]; exact High.zero) neg).2.1
  rw [merFreq]
  zprice [l, exact_speed h e]

variable (hp : p ≠ 0)
include hp

theorem share_freq (neg) : share b neg u p * merFreq b neg u p = stop X p := by
  by_cases e : stop X p = 0
  · simp only [share,e,zero_div,zero_mul]
  exact div_mul_cancel₀ _ (y.freq_low hu hp e neg).ne_zero

theorem merGain_eq (neg) :
    merGain b neg u p * ((hd neg) ⬝ᵥ (drift b u p).1) = stop X p := by
  rw [merGain,mul_comm b.pocketUnit,mul_assoc,y.freq_eq hu hp,y.share_freq hu hp]

theorem share_price (neg) : Price 0 (share b neg u p) := by
  rw [share]
  by_cases e : stop X p = 0
  · rw [e,zero_div]; exact Price.zero
  zprice [y.freq_low hu hp e neg,stop_price X p]

theorem merGain_price (neg) : Price (-(2*w)) (merGain b neg u p) := by
  rw [merGain]; zprice [y.pu.val,y.share_price hu hp neg]

variable [OrthoTheory]

theorem royalty_price : Price 0 (royalty b u p) := by
  rw [royalty]; zprice [y.share_price hu hp false,y.exchange_price hu]

/-- Factor to use with leap of axial primitive. The remaining factor
is (card pitch times pocket unit); together they make lamp pitch
times royalty. -/
def leapShare (b : Ann K) (u) (p) := share b false u p * squareFrame b u 0 0

theorem leapShare_price : Price 0 (leapShare b u p) := by
  rw [leapShare]; zprice [y.share_price hu hp false,y.frame_exact hu 0]

theorem leapShare_eq :
    leapShare b u p * (projection b u p 0 - projection b u p 3) = stop X p := by
  rw [leapShare,mul_assoc,y.freq_frame hu hp,y.share_freq hu hp]

omit [StaffTheory] [OrthoTheory] [Silo.Warden.LowTheory] [ArcTheory] hu hp in
theorem royalty_eq (h : K) :
    h * royalty b u p =
      leapShare b u p * (h * 3 / (b.pocketUnit * (F) 1 1)) * b.pocketUnit := by
  rw [royalty,exchange,leapShare, div_mul_eq_div_div_swap,←mul_div_assoc _ _ b.pocketUnit,
    div_mul_cancel₀ _ y.pu.pos.ne']
  ring

end

end Yard

open Shell Yard J.Eye

/-! ## The multipliers -/

/-- Which phase-space divisor or mask, before frequency-dependent
operations. The overall aperture cutoff is built into each. -/
inductive Coin where
  | aperture
  | meridian (neg : Bool)
  | fan
  | shadow
  | glider

namespace Coin

def localPay (b : Ann K) (cap : ℝ) (u : Posn) (p : Mom) : Coin → K
  | aperture => stop (b.pocketChart u) p
  | meridian neg => merGain b neg u p
  | fan => royalty b u p
  | shadow => stop (b.pocketChart u) p *
      shade cap (b.gCart (b.pocketChart u)) p (ghost b u)
  | glider => stop (b.pocketChart u) p * glGain b cap u p

/-- Sensitive to glider direction? -/
def sharp : Coin → Bool
  | shadow | glider => true
  | _ => false

end Coin

open Coin

namespace Yard

section

variable {b : Ann K} {w : ℝ} (y : Yard b w) {u v : Posn} (hu : u ∈ site b w)
include y hu

local notation "X" => b.pocketChart u

variable [ArcTheory]

theorem localPay_smul [Silo.Warden.LowTheory] (cap) (p) {a : K} (ha : 0 < a) (j) :
    localPay b cap u (a • p) j = localPay b cap u p j := by
  have h := y.healthy (y.site_turf hu)
  cases j <;> simp only [localPay,stop_smul _ _ ha.ne',merGain,royalty,share,y.freq_smul hu _ ha,
    shade,gap_smul h ha,glGain,lamp_smul h ha]

variable [StaffTheory]

theorem deck_localPay (hv : v ∈ site b w) (e : X = b.pocketChart v) (cap p j) :
    localPay b cap u p j = localPay b cap v p j := by
  have bars := (y.bars hu).deck (y.site_band hv) e
  have met : b.gPocket u = b.gPocket v := by
    rw [← (y.bars hu).basis, bars, e, (y.bars hv).basis]
  have cols neg := (y.staff hu neg).deck (y.site_band hv) e
  cases j <;> simp only [localPay,merGain,royalty,exchange,squareFrame,share,merFreq,column,glGain,
    e,met,cols,y.ghost_deck hu hv e]

theorem hop_localPay (a : Sky) (cap p j) :
    localPay b cap (hop b a u) (swing a p) j = localPay b cap u p j := by
  have gv := turn_gCart y.regular.toRegular (y.tube (y.site_turf hu)) a
  have rot : AxK.rotM (3 / b.pocketUnit * a 1 * b.pocketUnit / 3) = a.turn.m := by
    rw [←turn_rotM]
    congr 1
    have := y.pu.pos.ne'
    field_simp
  have cols neg : column b neg (hop b a u) = a.turn.m *ᵥ column b neg u := by
    rw [column,column,hop_slide,(y.staff hu neg).slide,rot,
      ←Matrix.mulVec_single_one, ←Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
  have met : b.gPocket (hop b a u) = b.gPocket u := by
    have N : Mer.N b (hop b a u) = a.turn.m * Mer.N b u := by
      rw [hop_slide,(y.bars hu).slide,rot]
    have rot2 (W : G) : a.turn.mᵀ * (a.turn.m * W) = W := by
      rw [←mul_assoc,a.turn.orth,one_mul]
    rw [←(y.bars (y.hop_site hu a)).basis, ←(y.bars hu).basis,N,y.hop_chart hu,gv,
      Matrix.transpose_mul]
    simp only [mul_assoc,rot2]
  cases j <;> simp only [localPay,merGain,royalty,exchange,squareFrame,share,merFreq,
    shade,glGain,y.hop_chart hu,y.hop_ghost hu,met,cols,turn_stop,turn_gap gv,turn_lamp gv,
    turn_speed gv,turn_ν gv] <;> rw [turn_dot]

end

section

variable {b : Ann K} {w cap s : ℝ} {u : K → Posn} {p : K → Mom}
    (y : Yard b w) (k : Peep b w s u p)
include y k

theorem exchange_arc [OrthoTheory] [ArcTheory] :
    Arc fun t => exchange b (u t) := by
  have site t := y.peep_site k (t := t)
  have f : Arc fun t => squareFrame b (u t) := by
    apply OrthoTheory.arc _ (fun t h => y.mink_close (site t h))
    exact y.pocket_reg.hol _ (y.site_band k.head) k.arc
      (fun _ h => disc_anti (by linarith only [y.width]) (k.range _ h))
  exact ((Arc.const _).mul ((f.apply 0).apply 0)).div ((f.apply 1).apply 1)
    (fun _ h => (y.frame_exact (site _ h) 1).price) (y.frame_exact k.head 1).low

variable (short : Set.MapsTo u delta (disc (1000*w) (u 0)))
include short

theorem column_arc [StaffTheory] (neg) : Arc fun t => column b neg (u t) := by
  have a := y.line.hol (y.site_band k.head) neg k.arc
    (fun _ h => ⟨short h, y.site_band (y.peep_site k h)⟩)
  exact fun i => (a.apply i).apply 0

variable [StaffTheory] [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]
variable [OrthoTheory] [ElemTheory]

local notation "X" t:arg => b.pocketChart (u t)
local notation "gc" t:arg => b.gCart (X t)

theorem localPay_arc (j : Coin)
    (f : j.sharp = true → ∃ r, ∀ t ∈ delta, Faces cap r (gc t) (p t) (ghost b (u t))) :
    Arc fun t => localPay b cap (u t) (p t) j := by
  have site t := y.peep_site k (t := t)
  have ne t ht := (k.exact t ht).ne_zero
  have d := y.peep_track k
  have z := arc_stop (y.peep_chart k) k.momentum
    (fun _ h => y.spatial (y.site_turf (site _ h))) k.exact
  have g neg : Arc fun t => merFreq b neg (u t) (p t) :=
    ((ZMove.arcDot d.ν_arc (y.column_arc k short neg)).div d.speed_arc
      (fun _ h => (d.speed_exact _ h).price) (d.speed_exact _ High.zero).low).neg
  have sh neg : Arc fun t => share b neg (u t) (p t) :=
    arc_fee z (g neg) (fun _ h => y.freq_price (site _ h) (ne _ h) neg)
      (fun _ h hs => y.freq_low (site _ h) (ne _ h) hs neg)
  cases j
  · exact z
  · exact (Arc.const _).mul (sh _)
  · exact (sh _).mul (y.exchange_arc k)
  · obtain ⟨_,f⟩ := f rfl
    obtain ⟨_,m⟩ := y.peep_mirror k
    exact z.mul (arc_clear_gap d m f)
  · obtain ⟨_,f⟩ := f rfl
    exact z.mul (y.glGain_peep k f)

end

section

variable {b : Ann K} {w : ℝ} (y : Yard b w)
include y

theorem frame_lifts [OrthoTheory] : LiftsOn (squareFrame b) (site b w) := by
  obtain ⟨f,h⟩ := y.pocket_reg.lifts
  refine ⟨fun u => ortho (f u), ?_⟩
  intro u hu _ xr
  exact OrthoTheory.reads (h (y.site_band hu) xr) (y.mink_close hu)

theorem exchange_lifts [OrthoTheory] : LiftsOn (exchange b) (site b w) :=
  ((LiftsOn.const _).mul ((y.frame_lifts.apply 0).apply 0)).div ((y.frame_lifts.apply 1).apply 1)
    (fun _ h => (y.frame_exact h 1).ne_zero)

theorem column_lifts [StaffTheory] (neg) : LiftsOn (column b neg) (site b w) :=
  let f := y.line.lifts y.wide_site y.site_band neg
  LiftsOn.pi (fun i => (f.apply i).apply 0)

variable [StaffTheory] [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]
variable [OrthoTheory]

theorem localPay_lifts {A R : Type} [Reps A R] {u : A → Posn} {p : A → Mom} {S : Set A}
    (hu : LiftsOn u S) (hp : LiftsOn p S) (m : Set.MapsTo u S (site b w))
    (ne : ∀ t ∈ S, p t ≠ 0) (cap) (j : Coin) :
    LiftsOn (fun t => localPay b cap (u t) (p t) j) S := by
  have s := lifts_stop (y.sight.lifts.comp hu m) hp ne
  have d := y.render hu hp (fun _ h => m h) ne
  have n := lifts_ktx d.energy.neg hp
  have g neg : LiftsOn (fun t => merFreq b neg (u t) (p t)) S :=
    ((ZMove.liftDot n ((y.column_lifts neg).comp hu m)).div
      ((lift_mulVec d.inv n).apply 0)
      (fun _ h => (speed_pos (d.healthy _ h) (ne _ h)).ne')).neg
  have sh neg : LiftsOn (fun t => share b neg (u t) (p t)) S :=
    lifts_fee s (g neg) (fun _ h hs => y.freq_low (m h) (ne _ h) hs neg)
  cases j
  · exact s
  · exact (LiftsOn.const _).mul (sh _)
  · exact (sh _).mul (y.exchange_lifts.comp hu m)
  · exact s.mul (lifts_clear _ (d.gap (y.mirror_render hu (fun _ h => m h))))
  · exact s.mul (y.glGain_lifts hu hp (fun _ h => m h) ne cap)

end

end Yard

namespace Coin

/-- Upper cost of multiplier if the mismatch has gauge r.
Local prices from chamber to chamber may be very different. -/
def cost (w r : ℝ) : Coin → ℝ
  | aperture | fan | shadow => 0
  | meridian _ => 2*w
  | glider => 2*r+3*w

omit [Zoom]
theorem cost_mono (j : Coin) (w) : Monotone fun r => j.cost w r := by
  intro a b h; cases j <;> simp only [cost] <;> linarith only [h]

theorem cost_le (j : Coin) {w r} (hw : 0 ≤ w) (hr : 0 ≤ r) : j.cost w r ≤ 2*r + 3*w := by
  cases j <;> unfold cost <;> linarith only [hw,hr]

/-- On a plain disc pay the angular cutoff width if sharp. -/
def radius (w cap : ℝ) (j : Coin) := 1000*w + if j.sharp then cap else 0

theorem radius_le (j : Coin) {w cap} (h : 0 ≤ cap) : radius w cap j ≤ 1000*w + cap := by
  unfold radius; split <;> linarith only [h]

end Coin

namespace Yard

section

variable {b : Ann K} {w : ℝ} (y : Yard b w) {u : Posn} (hu : u ∈ site b w) {p : Mom}
include y hu

variable [StaffTheory] [ArcTheory] [Silo.Warden.LowTheory]
variable [OrthoTheory]

local notation "X" => b.pocketChart u
local notation "face" c:arg r:arg => Faces c r (b.gCart X) p (ghost b u)

theorem localPay_price {cap r} (h : face cap r) (j : Coin) :
    Price (-(j.cost w r)) (localPay b cap u p j) := by
  have s := stop_price X p
  cases j <;> simp only [cost,localPay,neg_zero]
  · exact s
  · exact y.merGain_price hu h.probe _
  · exact y.royalty_price hu h.probe
  · exact (s.mul (clear_price ..)).mono (by norm_num)
  · zprice [s, y.glGain_price hu h]

omit [StaffTheory] [OrthoTheory] in
theorem face_exists (hp : p ≠ 0) {cap} (hc : 0 ≤ cap) : ∃ r, face cap r :=
  ⟨_,Faces.self (y.healthy (y.site_turf hu)) hp (y.normalize hu).1 hc⟩

variable [TransferTheory] [FilterTheory] [ElemTheory]

theorem localPay_hol (ep : ExactPrice 0 p) {cap} (hc : 0 ≤ cap) (j : Coin) :
    Hol (fun z => localPay b cap z.1 z.2 j) (disc (j.radius w cap) (u,p)) := by
  intro a ha m
  have d : 1000*w ≤ j.radius w cap := by unfold radius; split <;> linarith only [hc]
  have du t ht := high_prod_iff.mp (show a t ∈ disc _ (u,p) from disc_anti d (m ht))
  have short t ht := (du t ht).1.sub_trans (du 0 High.zero).1.sub_symm
  have k : Peep b w 0 (fun t => (a t).1) (fun t => (a t).2) :=
    ⟨ha.fst,ha.snd,fun _ ht => (short _ ht).mono (by linarith only [y.width]),
      y.disc_site hu ((du _ High.zero).1.mono (by linarith only [y.width])),
      fun _ ht => exact_disc ep ((du _ ht).2.mono (by linarith only [y.width]))⟩
  apply y.localPay_arc k (fun t => short t)
  intro sharp
  obtain ⟨_,l⟩ := y.advected hu
  obtain ⟨r,h⟩ := y.face_exists hu ep.ne_zero hc
  have v : r + 14*w ≤ j.radius w cap := by
    rw [radius,ite_eq_left sharp]
    linarith only [y.width,h.bound]
  exact ⟨r,fun _ ht => l.faces_disc ep h _ (disc_anti v (m ht))⟩

end

end Yard

namespace Yard

/-- Lift a function by rendering it on all pocket preimages. -/
theorem descend [Locate] [ArcTheory] {b : Ann K} {w} (y : Yard b w)
    {A R B Q : Type} [Reps A R] [Reps B Q] {S : Set A}
    {X : A → Posn} {f : A → B} (lx : LiftsOn X S) (m : Set.MapsTo X S (turf b w))
    (h : LiftsOn (f ∘ Prod.snd)
      {z | z.2 ∈ S ∧ z.1 ∈ site b w ∧ b.pocketChart z.1 = X z.2}) :
    LiftsOn f S := by
  obtain ⟨r,hr⟩ := y.regular.toRegular.exists_reader
  obtain ⟨c,hc⟩ := (y.inn_rate b.band).lifts
  obtain ⟨x,hx⟩ := lx
  obtain ⟨g,hg⟩ := h
  refine ⟨fun t => g (c (r (x t)),t), ?_⟩
  intro a ha t ht
  obtain ⟨q,hq,e,h⟩ := hr _ (y.tube (m ha)) (hx ha ht)
  have p : b.pocketChart (b.unpocket q) = X a := by
    rw [Ann.pocketChart,Function.comp_apply,y.pocket_unpocket,e]
  exact hg (a := (b.unpocket q,a)) ⟨ha,y.site_of_turf
    (show b.pocket _ ∈ b.band from (y.pocket_unpocket q).symm ▸ hq)
    (p.symm ▸ m ha),p⟩ ((hc hq h).pair ht)

end Yard

variable [Request] [Design] [Forecast]

def Coin.pay (c : Chance) (j : Coin) (z : Pt) :=
  localPay c.b (angular c)
    (Classical.epsilon (fun u => u ∈ site c.b (g c) ∧ c.b.pocketChart u = z.1)) z.2 j

namespace Clock

variable {c : Chance} (h : Clock c) (j : Coin) {z : Pt}
variable [ArcTheory] [StaffTheory]
include h

local notation "U" => turf c.b (g c)
local notation "Y" => Yard.site c.b (g c)

theorem pay_eq {u} (hu : u ∈ Y) {p} : j.pay c (c.b.pocketChart u,p) =
    localPay c.b (angular c) u p j :=
  let s := Classical.epsilon_spec (show ∃ v ∈ Y, c.b.pocketChart v = c.b.pocketChart u from ⟨_,hu,rfl⟩)
  h.yard.deck_localPay s.1 hu s.2 ..

theorem pay_aperture (hz : z.1 ∈ U) : aperture.pay c z = stop z.1 z.2 := by
  obtain ⟨X,p⟩ := z
  obtain ⟨u,hu,rfl⟩ := h.yard.onto_site (show X ∈ U from hz)
  exact h.pay_eq _ hu

theorem pay_yaw (hz : z.1 ∈ U) (a) : j.pay c (J.Eye.yaw a z) = j.pay c z := by
  obtain ⟨X,p⟩ := z
  obtain ⟨u,hu,rfl⟩ := h.yard.onto_site (show X ∈ U from hz)
  rw [yaw_eq]
  dsimp only
  rw [← h.yard.hop_chart hu,h.pay_eq j (h.yard.hop_site hu a),h.pay_eq j hu,h.yard.hop_localPay hu]

variable [Silo.Warden.LowTheory]

theorem pay_zoom (hz : z.1 ∈ U) {a} (ha : 0 < a) : j.pay c (Plate.zoom a z) = j.pay c z := by
  obtain ⟨X,p⟩ := z
  obtain ⟨u,hu,rfl⟩ := h.yard.onto_site (show X ∈ U from hz)
  change j.pay c (_,a • p) = _
  rw [h.pay_eq j hu,h.pay_eq j hu,h.yard.localPay_smul hu _ p ha]

variable [OrthoTheory]

theorem pay_price (hz : z.1 ∈ U) (ne : z.2 ≠ 0) :
    Price (-j.cost (g c) (angular c)) (j.pay c z) := by
  obtain ⟨X,p⟩ := z
  obtain ⟨u,hu,rfl⟩ := h.yard.onto_site (show X ∈ U from hz)
  obtain ⟨_,f⟩ := h.yard.face_exists hu ne (angular_nonneg c)
  rw [h.pay_eq j hu]
  exact (h.yard.localPay_price hu f j).mono (neg_le_neg (j.cost_mono _ f.bound))

theorem pay_here (hz : Place c z) :
    Price (-j.cost (g c) (looks c z)) (j.pay c (view c z)) := by
  rw [view, h.pay_eq j (h.site hz.watch)]
  exact h.yard.localPay_price (h.site hz.watch) (h.faces hz) j

variable [TransferTheory] [FilterTheory]

theorem pay_lifts [Locate] : LiftsOn (j.pay c) (U ×ˢ {p | p ≠ 0}) := by
  apply h.yard.descend (X := Prod.fst) (LiftsOn.id.fst) (fun _ e => e.1)
  refine (h.yard.localPay_lifts LiftsOn.id.fst LiftsOn.id.snd.snd
    (fun _ e => e.2.1) (fun _ e => e.1.2) (angular c) j).congr ?_
  rintro ⟨u,X,p⟩ ⟨_,hu,e⟩
  change c.b.pocketChart u = X at e
  subst X
  exact (h.pay_eq j hu).symm

variable [ElemTheory]

theorem pay_hol (hz : z.1 ∈ U) (ep : ExactPrice 0 z.2) :
    Hol (j.pay c) (disc (j.radius (g c) (angular c) + 3*g c) z) := by
  obtain ⟨X,p⟩ := z
  obtain ⟨u,hu,rfl⟩ := h.yard.onto_site (show X ∈ U from hz)
  have d : 12*g c ≤ j.radius (g c) (angular c) := by
    unfold radius; split <;> price [cheap c]
  apply h.yard.cart_hol hu ((show 8*g c ≤ 12*g c by price [cheap c]).trans d)
  refine (h.yard.localPay_hol hu ep (angular_nonneg c) j).congr fun z hz => ?_
  exact (h.pay_eq j (h.yard.disc_site hu ((high_prod_iff.mp hz).1.mono d))).symm

theorem pay_room (hz : Place c z) : Hol (j.pay c ∘ view c) (room c z) := by
  intro a ha m
  have p : Pair c z (a 0) := m High.zero
  refine (h.yard.localPay_arc (h.peep hz ha m) (fun _ ht =>
    (p.symm.trans (m ht)).wide.mono ((show 1000*g c ≤ crest c by price [cheap c]).trans
      (crest_le_range ..))) j (fun _ => ⟨_,fun _ ht => h.faces_room hz (m ht)⟩)).congr ?_
  exact fun _ ht => (h.pay_eq j (h.site (hz.move (m ht)).watch)).symm

end Clock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
