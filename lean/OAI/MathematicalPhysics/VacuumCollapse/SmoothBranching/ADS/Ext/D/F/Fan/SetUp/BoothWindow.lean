module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.BoothCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Observation windows at final splitting (ADS demit)

Elementary geometry to go with `Booth.Codec`:

* the floor-tapered shelf and hard core
* movement on cones; carriers and Penrose sites
* deck movements
* joint lifting at ray windows

Clock, secondary and primary phases. This includes analytic movement
estimates at two different scales:

* An amplitude cost scale, where the secondary/key phase is slow.
* A finer scale where the full phase is slow. For example, this
  applies when varying in postage-sized Cartesian neighborhoods,
  as opposed to the larger windows in the Penrose geometry.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay ZoomCalc.ZMove

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

section

variable {p : SetUp}

namespace OK

variable (h : p.OK)
include h

theorem valid : p.scene.Valid := h.ready.valid

theorem regular : p.t.b.Regular p.t.w := h.valid.regular

theorem lamp : p.t.l.Clear p.t.b p.t.w p.t.db := h.ready.cast.lamp

theorem geometry (c : p.S.Clause) :
    p.t.Geometry (p.C.eye (p.S.ray c)) (p.pane c) :=
  h.ready.ray _

theorem ink {y} (hy : y ∈ Glass.eyes p.t.b) : (p.plate y).Ink :=
  ⟨h.regular, h.lamp, (h.ready.geometry y hy).toLit,
   h.ready.port.comp ((LiftsOn.const y).pair .id) fun _ hz => ⟨hy,hz⟩⟩

theorem ray_ink (r : p.C.Ray) : (p.plate (p.C.eye r)).Ink :=
  h.ink (h.ready.cast.eye _)

theorem stage_ink (c) : (p.stagePlate c).Ink := h.ray_ink _

end OK

section

variable (p)

theorem width_pos : 0 < width p.t.y := by xpay p.t.y.pos []
theorem dfee_le : p.t.dfee ≤ p.t.db := by xpay p.t.y.pos []

end

variable {q q' : K4} {n n' : Spot} {c : p.S.Clause}

/-! ## Observation band -/

theorem Core.shelf (e : p.Core q) : p.Shelf q := by
  refine ⟨e.2.1, (Frame.within_iff (mul_nonneg (by norm_num) p.t.L_pos.le)).mpr (.of_le ?_)⟩
  refine (le_abs_self _).trans ((p.scene.workX_bound e.1).trans ?_)
  gcongr
  norm_num

namespace OK

variable (h : p.OK)
include h

theorem band (s : p.Shelf q) : p.t.Band q := by
  have hi := s.2 (1/4) (by norm_num)
  simp only [map_div₀,map_one,map_ofNat] at hi
  have lo := ((p.scene.wake_iff h.valid).mp s.1).two_mul (p.scene.base_pos h.valid _).le
  have b : p.scene.base (q 3) ≤ 1e-6 * p.t.L :=
    mul_le_mul_of_nonneg_left (p.scene.floor_bounds h.valid _).2 (by norm_num)
  have d : 0 < p.t.L := p.t.L_pos
  apply abs_le.mpr
  constructor <;> linarith only [hi,lo,b,d]

theorem depth (s : p.Shelf q) : Price (2*p.t.db) (q 2) :=
  have d : Price (2*p.t.db) (2.9 * p.t.L) := by zprice [p.t.L_exact]
  d.of_abs_le ((h.band s).trans (le_abs_self _))

theorem shelf_pocket (s : p.Shelf q) : q ∈ p.t.b.pocketBand :=
  h.valid.halo_band (p.t.db_halo₂ (h.depth s))

end OK

/-- Radial length on the shelf; the floor is in pocket coordinates. -/
abbrev radius (p : SetUp) (q : K4) :=
  max (q 2) (p.scene.floor p.scene.span (q 3))

namespace OK

variable (h : p.OK)
include h

theorem radius_pos (q) : 0 < p.radius q :=
  (p.scene.floor_pos h.valid _).trans_le (le_max_right ..)

theorem radius_exact (q) : ExactPrice (p.bandFee q) (p.radius q) :=
  p.t.price_floorPrice (h.radius_pos q).ne'

theorem floor_price (q) :
    Price (p.bandFee q) (p.scene.floor p.scene.span (q 3)) :=
  (h.radius_exact q).price.of_le (p.scene.floor_pos h.valid _).le (le_max_right ..)

theorem bandFee_lo (s : p.Shelf q) : 2*p.t.db ≤ p.bandFee q := by
  refine Price.le ?_ (h.radius_exact q).low
  unfold SetUp.radius
  rcases max_choice (q 2) (p.scene.floor p.scene.span (q 3)) with e | e
  · exact e.symm ▸ h.depth s
  · exact e.symm ▸ p.scene.floor_price h.valid _

theorem bandFee_hi (q) : p.bandFee q ≤ p.t.f*10 :=
  (h.floor_price q).le (p.scene.floor_low h.valid _)

theorem bandFee_full (s : p.Shelf q) (a : p.Porch q) :
    p.bandFee q = 2*p.t.db := by
  have g := h.floor_price q
  rw [p.scene.floor_inner h.valid (a.mono p.t.Δ_pos.le (by norm_num))] at g
  exact (g.le p.t.L_exact.low).antisymm (h.bandFee_lo s)

section

variable [ArcTheory] [ElemTheory]

private theorem bandFee_le (dx : High (p.bandFee q) (q' 2-q 2))
    (dy : High p.t.dfee (q' 3-q 3)) :
    p.bandFee q ≤ p.bandFee q' := by
  refine Price.le ?_ (h.radius_exact q').low
  refine Fuzzy.price ?_ (h.radius_pos q').le (h.radius_exact q).price
  unfold SetUp.radius
  rcases max_choice (q' 2) (p.scene.floor p.scene.span (q' 3)) with e | e <;> rw [e]
  · exact (Fuzzy.of_le (le_max_left ..)).perturb (h.radius_exact q).low dx
  · exact (p.scene.floor_fuzzy h.valid dy).trans (.of_le (le_max_right ..))

theorem bandFee_move (dx : High (p.bandFee q) (q' 2-q 2))
    (dy : High p.t.dfee (q' 3-q 3)) :
    p.bandFee q' = p.bandFee q := by
  refine le_antisymm ?_ (h.bandFee_le dx dy)
  refine Price.le ?_ (h.radius_exact q).low
  refine Fuzzy.price ?_ (h.radius_pos q).le (h.radius_exact q').price
  have e : p.radius q = q 2 ∨ p.radius q = p.scene.floor p.scene.span (q 3) :=
    max_choice ..
  rcases e with e | e
  · exact ((Fuzzy.of_le e.le).perturb_right (h.radius_exact q).low dx).trans
      (.of_le (le_max_left ..))
  · have d : High p.t.dfee (q 3-q' 3) := by simpa using dy.neg
    rw [e]
    exact (p.scene.floor_fuzzy h.valid d).trans (.of_le (le_max_right ..))

theorem shelf_move (s : p.Shelf q)
    (dx : High (p.bandFee q) (q' 2-q 2)) (dy : High p.t.dfee (q' 3-q 3)) :
    p.Shelf q' := by
  constructor
  · have e : p.radius q = q 2 ∨ p.radius q = p.scene.floor p.scene.span (q 3) :=
      max_choice ..
    have d := (h.radius_exact q).low
    rcases e with e|e
    · have k := dx.abs_lt d
      rw [abs_of_pos (h.radius_pos _),e] at k
      exact (p.scene.wake_iff h.valid).mpr (.of_le (le_trans
        (by linarith only [(abs_lt.mp k).1]) (p.scene.base_pos h.valid _).le))
    · rw [e] at d
      exact p.scene.wake_perturb h.valid s.1 dx (by zprice [d]) dy
  · have d : 0 ≤ 2*p.t.L := mul_nonneg (by norm_num) p.t.L_pos.le
    exact (Frame.within_iff d).mpr (((Frame.within_iff d).mp s.2).perturb
      (by zprice [p.t.L_exact]) (dx.mono (h.bandFee_lo s)))

end

/-! ## Core -/

theorem cone_eq (s : p.Core n.q) : p.cone n = p.zone n := by
  rw [cone, h.bandFee_full s.shelf s.2.2]

theorem core_iff (a : p.Porch q) :
    p.Core q ↔ p.scene.workX (q 2) ∧ Fuzzy (-(q 2)) (1e-6*p.t.L) := by
  unfold Core
  rw [and_iff_left a, p.scene.wake_iff h.valid,Frame.base,
    p.scene.floor_inner h.valid (a.mono p.t.Δ_pos.le (by norm_num))]
  rfl

theorem core_move (e : p.Core q)
    (dx : High (2*p.t.db) (q' 2-q 2)) (dy : High p.t.dfee (q' 3-q 3)) :
    p.Core q' := by
  have a : p.Porch q' := e.2.2.perturb p.t.Δ_pos.le p.t.Δ_exact.low dy
  refine (h.core_iff a).mpr ⟨p.scene.workX_perturb e.1 dx,
    ((h.core_iff e.2.2).mp e).2.perturb (p := 2*p.t.db) ?_ ?_⟩
  · zprice [p.t.L_exact]
  · simpa only [neg_sub_neg,neg_sub] using dx.neg

end OK

/-! ## Cones -/

variable {r : ℝ}

theorem boxAt_self : n ∈ p.boxAt r n := ⟨mem_box_self, mem_box_self, mem_box_self⟩

theorem boxAt_eq (d : n' ∈ p.boxAt r n) :
    p.boxAt r n' = p.boxAt r n := by
  dsimp only [boxAt]
  rw [box_eq d.1, box_eq d.2.1, box_eq d.2.2]

theorem boxAt_x (d : n' ∈ p.boxAt r n) : High r (n'.q 2 - n.q 2) :=
  High.mono (d.2.2 2) (le_add_of_nonneg_right p.width_pos.le)

theorem boxAt_y (d : n' ∈ p.boxAt r n) : High p.t.dfee (n'.q 3 - n.q 3) :=
  High.mono (d.2.2 3) (p.dfee_le.trans (le_add_of_nonneg_right p.width_pos.le))

theorem boxAt_porch (d : n' ∈ p.boxAt r n) (a : p.Porch n.q) :
    p.Porch n'.q :=
  a.perturb p.t.Δ_pos.le p.t.Δ_exact.low (boxAt_y d)

theorem OK.zone_core (h : p.OK) (e : p.Core n.q) (d : n' ∈ p.zone n) :
    p.Core n'.q :=
  h.core_move e (boxAt_x d) (boxAt_y d)

section

variable [ArcTheory] [ElemTheory]

theorem OK.cone_shelf (h : p.OK) (s : p.Shelf n.q) (d : n' ∈ p.cone n) :
    p.Shelf n'.q :=
  h.shelf_move s (boxAt_x d) (boxAt_y d)

theorem OK.cone_move (h : p.OK) (d : n' ∈ p.cone n) :
    p.cone n' = p.cone n := by
  rw [cone, h.bandFee_move (boxAt_x d) (boxAt_y d)]
  exact boxAt_eq d

end

/-! ## Fibers -/

@[simp] theorem starPt_x (p : SetUp) (n : Spot) : p.starPt n 2 = n.q 2 := by
  simp [starPt, starPoint, slide]

@[simp] theorem starPt_y (p : SetUp) (n : Spot) : p.starPt n 3 = n.q 3 := by
  simp [starPt, starPoint, slide]

@[simp] theorem porch_star : p.Porch (p.starPt n) ↔ p.Porch n.q := by
  simp [Porch]

@[simp] theorem shelf_star : p.Shelf (p.starPt n) ↔ p.Shelf n.q := by
  simp [Shelf]

@[simp] theorem core_star : p.Core (p.starPt n) ↔ p.Core n.q := by
  simp [Core]

/-! ## Incidence -/

@[simp] theorem here_zero (p : SetUp) (n) : p.here n 0 := trivial

theorem here_ink : p.here n (.ink c) ↔ p.t.At c n.ξ n.η (p.starPt n) :=
  Iff.rfl

variable {ξ η ξ' η' : K} {z z' : K4}

namespace OK

variable (h : p.OK)
include h

theorem porch (l : p.t.At c ξ η q) : p.Porch q :=
  (h.ready.separation.aperture l.window).mono p.t.Δ_pos.le (by norm_num)

theorem here_porch (l : p.here n (.ink c)) : p.Porch n.q :=
  porch_star.mp (h.porch (here_ink.mp l))

theorem heard_core (l : p.t.At c ξ η q) (w : p.scene.workX (q 2)) : p.Core q := by
  refine (h.core_iff (h.porch l)).mpr ⟨w,.of_le ?_⟩
  have d := h.ready.ruling.live_depth l
  have s : 0 < p.t.L := p.t.L_pos
  linarith only [d,h.ready.ruling.depth_small,s]

theorem cone_shift (s : p.Shelf n.q) (d : n' ∈ p.cone n) :
    p.t.Shift n.ξ n.η n'.ξ n'.η (p.starPt n) (p.starPt n') := by
  refine ⟨d.1 0,d.1 1,?_⟩
  rw [Theater.Glimpse, starPt_x, starPt_x, starPt_y, starPt_y,
    add_comm (width _) (2*_),
    add_comm (width _) p.t.db]
  exact ⟨High.mono (d.2.2 2) (by exact add_le_add_left (h.bandFee_lo s) _),
    d.2.2 3⟩

theorem here_move (s : p.Shelf n.q) {a} (l : p.here n a) (d : n' ∈ p.cone n) :
    p.here n' a := by
  cases a with
  | zero => trivial
  | ink c =>
    exact here_ink.mpr (h.ready.separation.shift (h.band (shelf_star.mpr s))
      (h.cone_shift s d) (here_ink.mp l))

/-! ## Site -/

theorem window (c) : p.t.window (p.S.ray c) = Glass.window p.t.db (p.pane c).y := by
  rw [(h.geometry c).eye_eq]

theorem port (c) : Set.MapsTo (p.pane c).port Glass.patch (p.t.window (p.S.ray c)) := by
  rw [h.window]
  exact (h.geometry c).into

theorem back (c) :
    Set.MapsTo (p.pane c).back (p.t.window (p.S.ray c)) Glass.patch := by
  rw [h.window]
  exact (h.geometry c).into_back

theorem right (c) :
    Set.LeftInvOn (p.pane c).port (p.pane c).back (p.t.window (p.S.ray c)) := by
  rw [h.window]
  exact (h.geometry c).right

theorem port_at (m : z ∈ Glass.patch) :
    p.t.At c ξ η ((p.pane c).port z) ↔ p.S.Live p.t.y c ξ η z := by
  have e := (h.geometry c).left m
  exact ⟨fun l => (show p.S.Live p.t.y c ξ η z by rw [← e]; exact l.live),
    fun l => ⟨h.port c m, (show p.S.Live p.t.y c ξ η
      ((p.pane c).back ((p.pane c).port z)) by rwa [e])⟩⟩

theorem site_at (a : p.Site c ξ η z) : p.t.At c ξ η ((p.pane c).port z) :=
  (h.port_at a.1).mpr a.2.2

theorem site_core (a : p.Site c ξ η z) : p.Core ((p.pane c).port z) :=
  h.heard_core (h.site_at a) a.2.1

theorem at_site (a : p.t.At c ξ η q) (w : p.scene.workX (q 2)) :
    p.Site c ξ η ((p.pane c).back q) :=
  ⟨h.back c a.window, by rwa [h.right c a.window], a.live⟩

omit h [Request] [Design] [Forecast] in
theorem patch_move (hz : z ∈ Glass.patch)
    (dx : High 0 (z' 2-z 2)) (ds : High 0 (z' 3-z 3)) : z' ∈ Glass.patch :=
  ⟨by simpa using dx.price.add hz.1, by simpa using ds.price.add hz.2⟩

/-- A site for an axial amplitude stays a site. No cost
for fiber changes. -/
theorem site_move (a : p.Site c ξ η z)
    (du : High (width p.t.y) (ξ'-ξ)) (dv : High (width₂ p.t.y) (η'-η))
    (dx : High (width p.t.y) (z' 2-z 2))
    (ds : High (width p.t.y) (z' 3-z 3)) :
    p.Site c ξ' η' z' := by
  have w := p.width_pos.le
  have m := patch_move a.1 (dx.mono w) (ds.mono w)
  have g := ((h.geometry c).go a.1 m w).mpr (high_pi_iff.mpr (by
    intro i; fin_cases i; exact dx; exact ds))
  have k := h.band (h.site_core a).shelf
  have l := h.ready.separation.shift k ⟨du,dv,g⟩ (h.site_at a)
  exact ⟨m, p.scene.workX_perturb a.2.1 (g.1.mono (le_add_of_nonneg_left w)),
    (h.port_at m).mp l⟩

theorem site_fiber (ex : z' 2 = z 2) (es : z' 3 = z 3) :
    p.Site c ξ η z' ↔ p.Site c ξ η z := by
  constructor <;> intro a <;> apply h.site_move a <;> simp only [ex,es,sub_self] <;> exact .zero

theorem onAir (v) :
    p.OnAir c (p.air c v ξ η z) ↔ p.Site c ξ η z :=
  h.site_fiber rfl rfl

variable {u : Air}

theorem onAir_move (a : p.OnAir c u) {u'} (d : u' ∈ box p.humid u) :
    p.OnAir c u' :=
  h.site_move a (d 2) (d 3) (d 4) (d 5)

theorem site_spec (c) (m : stub u ∈ Glass.patch) :
    p.site c u ∈ Glass.patch ∧
      (p.pane c).port (p.site c u) = Theater.slice (p.pane c) (u 0) 0 (u 4) (u 5) ∧
      p.site c u 2 = u 4 ∧ p.site c u 3 = u 5 := by
  have k := h.geometry c
  obtain ⟨e,r⟩ := k.slice_into (T := u 0) (Z := 0) (X := u 4) (s := u 5) m.1 m.2
  exact ⟨h.back c e, h.right c e, congrFun r 0, congrFun r 1⟩

theorem site_air (a : p.OnAir c u) : p.Site c (u 2) (u 3) (p.site c u) := by
  obtain ⟨_,_,x,s⟩ := h.site_spec c a.1
  exact (h.site_fiber (z := stub u) x s).mpr a

theorem air_site (c) (m : stub u ∈ Glass.patch) :
    p.air c (u 1) (u 2) (u 3) (p.site c u) = u := by
  obtain ⟨-,e,x,s⟩ := h.site_spec c m
  rw [air,e,x,s]
  funext i; fin_cases i <;> rfl

theorem pane_flip (c) : p.pane (p.S.flip c) = p.pane c := by
  unfold pane; rw [h.book.roster.flip_ray]

theorem site_flip (a : p.Site c ξ η z) : p.Site (p.S.flip c) ξ η z :=
  ⟨a.1,by rw [h.pane_flip]; exact a.2.1, h.book.live_flip a.2.2⟩

theorem onAir_flip : p.OnAir (p.S.flip c) u ↔ p.OnAir c u :=
  ⟨fun e => by rw [← h.book.flip_flip c]; exact h.site_flip e, fun e => h.site_flip e⟩

end OK

/-! ## Sheet choice -/

theorem site_old (a : p.Site c ξ η z) (e : p.S.atTx c = none) (η') :
    p.Site c ξ η' z :=
  ⟨a.1,a.2.1,a.2.2.old, by simp [e]⟩

theorem at_old (a : p.t.At c ξ η q) (e : p.S.atTx c = none) (η') :
    p.t.At c ξ η' q :=
  ⟨a.window,a.live.old,by simp [e]⟩

omit [Request] [Design] [Forecast] in
theorem turn_neg {v} (ev : Turn v) : Turn (-v) := by
  rw [Turn,neg_div]; exact (show IntK _ from ev).neg

omit [Request] [Design] [Forecast] in
theorem turn_zero : Turn 0 := by rw [Turn,zero_div]; exact .zero

omit [Request] [Design] [Forecast] in
theorem ints {i : KV 2} : CartInt i ↔ ∀ j, IntK (i j) := by
  simp only [cartInt_pi,cartInt_k]

section

variable (p n)

@[simp] theorem deck_zero : p.deck n 0 0 = n := by simp [deck,Spot.q]

theorem deck_add (i v i' v') :
    p.deck (p.deck n i v) i' v' = p.deck n (i+i') (v+v') := by
  simp only [deck,Spot.q,add_assoc,mul_add,Pi.single_add]

@[simp] theorem deck_ξ (i v) : (p.deck n i v).ξ = n.ξ + i 0 := rfl
@[simp] theorem deck_η (i v) : (p.deck n i v).η = n.η + i 1 := rfl
@[simp] theorem deck_q (i v) :
    (p.deck n i v).q = n.q + Pi.single 3 (p.t.b.a*v) := rfl

@[simp] theorem deck_star (i v) :
    p.starPt (p.deck n i v) = p.starPt n + Pi.single 3 (p.t.b.a*v) :=
  add_right_comm ..

end

variable {i : KV 2} {v : K} {a : p.S.Letter}

/-- Another sheet. -/
def Also (p : SetUp) (n n' : Spot) : Prop :=
  ∃ i v, CartInt i ∧ Turn v ∧ n' = p.deck n i v

namespace Also

theorem refl : p.Also n n := ⟨0,0,.zero,turn_zero,by simp⟩

theorem deck (ei : CartInt i) (ev : Turn v) : p.Also n (p.deck n i v) :=
  ⟨i,v,ei,ev,rfl⟩

theorem symm (e : p.Also n n') : p.Also n' n := by
  obtain ⟨i,v,ei,ev,rfl⟩ := e
  exact ⟨-i,-v,ei.neg,turn_neg ev,by simp [deck_add]⟩

theorem trans {n''} (e : p.Also n n') (d : p.Also n' n'') :
    p.Also n n'' := by
  obtain ⟨i,v,ei,ev,rfl⟩ := e
  obtain ⟨i',v',ei',ev',rfl⟩ := d
  exact ⟨i+i',v+v',ei.add ei',by rw [Turn,add_div]; exact IntK.add ev ev', deck_add ..⟩

theorem porch (e : p.Also n n') (g : p.Porch n.q) : p.Porch n'.q := by
  obtain ⟨i,v,_,ev,rfl⟩ := e
  rw [Porch,deck_q,Pi.add_apply,Pi.single_eq_same]
  exact g.turn ev

end Also

/-- Present on some sheet. -/
def On (p : SetUp) (n : Spot) (a : p.S.Letter) : Prop :=
  ∃ n', p.Also n n' ∧ p.here n' a

/-- A common sheet. -/
def View (p : SetUp) (n : Spot) : Prop :=
  ∀ {a}, p.On n a → p.here n a

theorem On.here (l : p.here n a) : p.On n a := ⟨_,.refl,l⟩

theorem On.also (l : p.On n a) (e : p.Also n n') : p.On n' a := by
  obtain ⟨m,d,g⟩ := l
  exact ⟨m,e.symm.trans d,g⟩

theorem allowed_iff {A j} :
    p.Allowed A n j ↔ ∃ a ∈ A, a.ax = j ∧ p.On n a := by
  constructor
  · rintro ⟨a,h,e,i,v,s,t,r⟩
    exact ⟨a,h,e,_,⟨i,v,s,t,rfl⟩,r⟩

  · rintro ⟨a,h,e,_,⟨i,v,s,t,rfl⟩,r⟩
    exact ⟨a,h,e,i,v,s,t,r⟩

namespace OK

variable (h : p.OK)
include h

theorem shelf_turn (s : p.Shelf q) (dx : q' 2 = q 2)
    (dy : q' 3 = q 3 + p.t.b.a*v) (ev : Turn v) : p.Shelf q' := by
  rw [Shelf,dx,dy,Frame.wake,p.scene.base_turn h.valid _ ev]
  exact s

theorem core_turn (s : p.Core q) (dx : q' 2 = q 2)
    (dy : q' 3 = q 3 + p.t.b.a*v) (ev : Turn v) : p.Core q' := by
  refine ⟨by rw [dx]; exact s.1, (h.shelf_turn s.shelf dx dy ev).1,?_⟩
  rw [Porch,dy]
  exact s.2.2.turn ev

theorem shelf_deck (s : p.Shelf n.q) (ev : Turn v) :
    p.Shelf (p.deck n i v).q :=
  h.shelf_turn s (by simp) (by simp) ev

theorem shelf_also (s : p.Shelf n.q) (e : p.Also n n') : p.Shelf n'.q := by
  obtain ⟨_,_,_,ev,rfl⟩ := e
  exact h.shelf_deck s ev

theorem core_also (s : p.Core n.q) (e : p.Also n n') : p.Core n'.q := by
  obtain ⟨_,_,_,ev,rfl⟩ := e
  exact h.core_turn s (by simp) (by simp) ev

theorem reader_mono {r l l'} (e : p.t.Reader r ξ q l) (d : l ≤ l') :
    p.t.Reader r ξ q l' := by
  have a : 0 ≤ pulse p.t.y := (mon_pos _).le
  have b := K.sqrt_nonneg p.t.S.ε
  have u := h.ready.pos.le
  exact ⟨e.1.trans (by gcongr),e.2.trans (by gcongr)⟩

theorem reader (b : p.t.Band q) (l : p.t.At c ξ η q) :
    p.t.Reader (p.S.ray c) ξ q 2 :=
  h.reader_mono (h.ready.separation.heard b l) (by norm_num)

theorem hear (s : p.Shelf n.q) (l : p.here n (.ink c)) :
    p.t.Reader (p.S.ray c) n.ξ (p.starPt n) 2 :=
  h.reader (h.band (shelf_star.mpr s)) (here_ink.mp l)

theorem hear_lock {r} (s : p.Shelf n.q) (u : p.t.Reader r n.ξ (p.starPt n) 2)
    (ei : CartInt i) (ev : Turn v)
    (l : p.here (p.deck n i v) (.ink c)) :
    r = p.S.ray c ∧ i 0 = 0 ∧ v = 0 := by
  have w := h.hear (h.shelf_deck s ev) l
  rw [deck_star,deck_ξ] at w
  exact h.ready.separation.unique (h.band (shelf_star.mpr s)) (ints.mp ei 0) ev u w

/-- Reader on this sheet and letter sounding on some sheet force
agreement through ray, first clock and pocket angle. -/
theorem hear_also {r} (s : p.Shelf n.q) (u : p.t.Reader r n.ξ (p.starPt n) 2)
    (e : p.Also n n') (l : p.here n' (.ink c)) :
    r = p.S.ray c ∧ n'.ξ = n.ξ ∧ p.starPt n' = p.starPt n := by
  obtain ⟨i,v,ei,ev,rfl⟩ := e
  obtain ⟨hr,di,rfl⟩ := h.hear_lock s u ei ev l
  exact ⟨hr,by simp [di],by simp⟩

omit h in
theorem slot_small {x} (k : Price (slit p.t.y) x) : |x| ≤ p.t.ticket := by
  have e := k.high (show 0.00015*p.t.db < slit p.t.y from by xpay p.t.y.pos [])
  exact ((e.abs_lt (ExactPrice.mon _).low).le.trans
    (abs_of_pos (mon_pos _)).le)

theorem slot {t} (l : p.here n (.ink c)) (g : p.S.atTx c = some t) :
    |n.η - p.S.slot t| ≤ p.t.ticket :=
  slot_small (h.ready.separation.slot (here_ink.mp l) g)

/-- If also in a particular slot, agreement through second clock. -/
theorem hear_slot {t t'} (s : p.Shelf n.q)
    (u : p.t.Reader (p.S.onRay t) n.ξ (p.starPt n) 2)
    (d : |n.η - p.S.slot t| ≤ 2*p.t.ticket)
    (ei : CartInt i) (ev : Turn v)
    (l : p.here (p.deck n i v) (.ink c)) (g : p.S.atTx c = some t') :
    t = t' ∧ i = 0 ∧ v = 0 := by
  obtain ⟨r,z,k⟩ := h.hear_lock s u ei ev l
  have j := h.slot l g
  rw [deck_η] at j
  obtain ⟨m,x⟩ := h.ready.separation.slot_unique (a := t) (b := t')
    (r.trans (h.book.roster.new g).1) (ints.mp ei 1)
    (by
      apply abs_le.mpr
      have w : 0 < p.t.ticket := mon_pos _
      obtain ⟨d₁,d₂⟩ := abs_le.mp d
      obtain ⟨j₁,j₂⟩ := abs_le.mp j
      constructor <;> linarith only [d₁,d₂,j₁,j₂,w])
  exact ⟨m,by funext o; fin_cases o; exact z; exact x,k⟩

theorem hear_old {r} (s : p.Shelf n.q) (u : p.t.Reader r n.ξ (p.starPt n) 2)
    (l : p.On n (.ink c)) (g : p.S.atTx c = none) : p.here n (.ink c) := by
  obtain ⟨m,e,w⟩ := l
  obtain ⟨-,x,z⟩ := h.hear_also s u e w
  rw [here_ink, ← x, ← z]
  exact at_old (here_ink.mp w) g _

theorem view_slot {t} (s : p.Shelf n.q)
    (u : p.t.Reader (p.S.onRay t) n.ξ (p.starPt n) 2)
    (d : |n.η - p.S.slot t| ≤ 2*p.t.ticket) : p.View n := by
  rintro (_|c) l
  · trivial
  cases g : p.S.atTx c with
  | none => exact h.hear_old s u l g
  | some _ =>
    obtain ⟨m,⟨i,v,ei,ev,rfl⟩,w⟩ := l
    obtain ⟨-,rfl,rfl⟩ := h.hear_slot s u d ei ev w g
    rwa [deck_zero] at w

theorem view_new {t} (s : p.Shelf n.q) (l : p.here n (.ink c))
    (g : p.S.atTx c = some t) : p.View n :=
  h.view_slot s (t := t) (by rw [← (h.book.roster.new g).1]; exact h.hear s l)
    ((h.slot l g).trans (le_mul_of_one_le_left (mon_pos _).le (by norm_num)))

theorem view (s : p.Shelf n.q) : ∃ m, p.Also n m ∧ p.View m := by
  by_cases k : ∃ c t, p.On n (.ink c) ∧ p.S.atTx c = some t
  · obtain ⟨_,_,⟨m,e,w⟩,g⟩ := k
    exact ⟨m,e,h.view_new (h.shelf_also s e) w g⟩
  by_cases j : ∃ c, p.On n (.ink c)

  · obtain ⟨_,m,e,w⟩ := j
    have b := h.shelf_also s e
    refine ⟨m,e,?_⟩
    rintro (_|c) l
    · trivial
    cases g : p.S.atTx c with
    | none => exact h.hear_old b (h.hear b w) l g
    | some _ => exact (k ⟨_,_,l.also e.symm,g⟩).elim
  · refine ⟨n,.refl,?_⟩
    rintro (_|c) l
    · trivial
    · exact (j ⟨_,l⟩).elim

theorem desk (s : p.Shelf n.q) :
    p.S.Site p.t.y n.ξ n.η (p.starPt n) :=
  h.ready.separation.site (h.band (shelf_star.mpr s)) _ _

theorem on_unique {b} (s : p.Shelf n.q)
    (l : p.On n a) (r : p.On n b) (g : a.ax = b.ax) : a = b := by
  obtain ⟨_,e,w⟩ := h.view s
  exact (h.desk (h.shelf_also s e)).unique h.book (w (l.also e)) (w (r.also e)) g

end OK

theorem boxAt_deck (d : n' ∈ p.boxAt r n) (i v) :
    p.deck n' i v ∈ p.boxAt r (p.deck n i v) := by
  refine ⟨fun j => ?_,d.2.1,fun j => ?_⟩
  · simp only [deck,Pi.add_apply,add_sub_add_right_eq_sub]
    exact d.1 j
  · simp only [deck_q,Pi.add_apply,add_sub_add_right_eq_sub]
    exact d.2.2 j

namespace OK

variable (h : p.OK)
include h

theorem bandFee_deck (ev : Turn v) :
    p.bandFee (p.deck n i v).q = p.bandFee n.q := by
  change RoadRates.price (p.radius (p.deck n i v).q) = RoadRates.price (p.radius n.q)
  simp [SetUp.radius,p.scene.floor_turn h.valid _ ev]

theorem cone_deck (d : n' ∈ p.cone n) (ev : Turn v) :
    p.deck n' i v ∈ p.cone (p.deck n i v) := by
  rw [cone,h.bandFee_deck ev]
  exact boxAt_deck d ..

theorem on_move (s : p.Shelf n.q) (l : p.On n a) (d : n' ∈ p.cone n) :
    p.On n' a := by
  obtain ⟨m,⟨i,v,ei,ev,rfl⟩,w⟩ := l
  exact ⟨_,.deck ei ev,h.here_move (h.shelf_deck s ev) w (h.cone_deck d ev)⟩

theorem hear_lock_new {t} (s : p.Shelf n.q)
    (l : p.here n (.ink c))
    (ei : CartInt i) (ev : Turn v)
    (w : p.here (p.deck n i v) (.ink c)) (g : p.S.atTx c = some t) :
    i = 0 ∧ v = 0 :=
  (h.hear_slot s (t := t)
    (by rw [← (h.book.roster.new g).1]; exact h.hear s l)
    ((h.slot l g).trans (le_mul_of_one_le_left (mon_pos _).le (by norm_num)))
    ei ev w g).2

/-- The sound agrees through any sheet agreement. -/
theorem sound_also (s : p.Shelf n.q)
    (l : p.here n a) (e : p.Also n n') (w : p.here n' a) :
    p.sound a n' = p.sound a n := by
  cases a with
  | zero => rfl
  | ink c =>
    cases g : p.S.atTx c with
    | none =>
      obtain ⟨-,x,z⟩ := h.hear_also s (h.hear s l) e w
      simp [sound,x,z,Stage.theme,Stage.secondary,g]
    | some t =>
      obtain ⟨_,_,ei,ev,rfl⟩ := e
      obtain ⟨rfl,rfl⟩ := h.hear_lock_new s l ei ev w g
      rw [deck_zero]

end OK

/-! ## Clocks -/

namespace OK

variable (h : p.OK)
include h

theorem clock_slide (q) (t z) :
    p.clock (slide t z q) = p.clock q + ![p.t.l.M*t,p.S.beats*(p.t.l.M*t)] := by
  have e' : slide t z q 3 = q 3 := by simp [slide]
  have e₁ : p.t.l.χ (slide t z q) = p.t.l.χ q + p.t.l.M*t := by
    rw [Lamp.χ,h.lamp.slide_eq,mul_add]; rfl
  have e₂ : p.S.ν (slide t z q) = p.S.ν q + p.S.beats*(p.t.l.M*t) := by
    change p.S.beats * p.t.l.χ (slide t z q) + _ =
      p.S.beats * p.t.l.χ q + _ + _
    rw [e₁,e',mul_add,add_right_comm]
  funext j; fin_cases j; exact e₁; exact e₂

theorem clock_turn (q) (ev : Turn v) :
    CartInt (p.clock (q + Pi.single 3 (p.t.b.a*v)) - p.clock q) := by
  let q' := q + Pi.single 3 (p.t.b.a*v)
  have e : IntK (p.C.lamp.χ q' - p.C.lamp.χ q) := h.lamp.period q ev
  have d : IntK (p.S.turn*(q' 3-q 3)) := by
    have w : IntK (2*K.pi*p.t.b.a*p.S.turn) := h.ready.stage.clock.turn
    convert w.mul ev using 1
    dsimp only [q']
    rw [Pi.add_apply,Pi.single_eq_same,add_sub_cancel_left]
    have := K.pi_pos
    field_simp
  apply ints.mpr
  intro j; fin_cases j
  · exact e
  · change IntK (p.S.ν q' - p.S.ν q)
    have b : IntK p.S.beats := h.ready.stage.clock.beats
    rw [Stage.ν, Stage.ν, add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact (b.mul e).add d

theorem shift_deck (n) (ei : CartInt i) (ev : Turn v) :
    CartInt (p.shift (p.deck n i v) - p.shift n) := by
  rw [shift,shift,deck_star,sub_sub_sub_comm]
  exact (show CartInt ((p.deck n i v).1 - n.1) from
    show CartInt (n.1+i-n.1) by simpa using ei).sub (h.clock_turn _ ev)

theorem inherited_pos : 0 < p.t.y.time.inherited := by
  obtain ⟨_,s⟩ := h.valid.time
  exact s.inherited_pos

theorem refrain_M {t} (k : p.refrain t v) : IntK (p.t.l.M*t) := by
  have m : IntK
      (2*K.pi*p.t.l.M / (p.t.b.red*p.t.b.pocketUnit*p.t.y.time.inherited)) :=
    h.ready.cast.clock
  convert m.mul k.fast using 1
  have := h.inherited_pos
  have := K.pi_pos
  have := h.regular.pocketUnit_pos
  have := h.regular.red_pos
  field_simp

theorem clock_refrain (q) {t} (k : p.refrain t v) (z) :
    CartInt (p.clock (slide t z q) - p.clock q) := by
  rw [h.clock_slide,add_sub_cancel_left]
  apply ints.mpr; intro j
  fin_cases j
  · exact h.refrain_M k
  · exact h.ready.stage.clock.beats.mul (h.refrain_M k)

omit h in
theorem beat {b : Sky} :
    p.scene.beat b ↔
      IntK (p.t.mz*b 1/(2*K.pi)) ∧
      Round p.t.y.time.inherited p.t.y.time.slow (b 2) (b 0) :=
  ⟨fun g => ⟨g.spin,g.round⟩,fun g => ⟨g.1,g.2⟩⟩

theorem beat_turn (ev : Turn v) : p.scene.beat ![0,v,0] := by
  refine beat.mpr ⟨?_,?_⟩
  · rw [mul_div_assoc]
    exact h.valid.mz_int.mul ev
  · constructor <;> simp only [Matrix.cons_val_zero,Matrix.cons_val, mul_zero,
      add_zero,zero_div] <;> exact .zero

theorem spin_divides (c) : IntK (p.S.ax c / p.t.mz) := by
  cases g : p.S.atTx c with
  | none =>
    rw [(h.book.roster.old g).1]
    exact h.ready.cast.ax _
  | some t =>
    suffices d : ∀ s : Finset Leg, IntK ((∑ j ∈ s,
        (p.S.key c j : K)*p.S.pitch t j) / p.t.mz) by
      rw [(h.book.roster.new g).2.1,add_div]
      exact (h.ready.cast.ax _).add (d _)
    intro s; induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,zero_div]; exact .zero
    | insert j s k ih =>
      rw [Finset.sum_insert k,add_div,mul_div_assoc]
      exact ((IntK.intCast _).mul (h.ready.stage.bank.pitch t j)).add ih

/-! ## Clock fees -/

omit h [Request] [Design] [Forecast] in
private theorem money {a b : K} {j k m : ℝ}
    (d : Price j (a*b)) (l : Low k b) (le : m ≤ j-k) : Price m a := by
  have e := d.div l
  rw [mul_div_cancel_right₀ _ l.ne_zero] at e
  exact e.mono le

theorem M_price : Price (-(2.41*p.t.db)) p.t.l.M :=
  money h.lamp.high (h.lamp.price.low.pow 12) (by xpay p.t.y.pos [])

theorem beats_price : Price (-(0.01*p.t.db)) p.S.beats :=
  money h.ready.stage.clock.freq.price h.lamp.low (by xpay p.t.y.pos [])

theorem turn_price : Price (-(1.01*p.t.db)) p.S.turn :=
  money h.ready.stage.clock.shift.price h.ready.exact_unit.low (by xpay p.t.y.pos [])

theorem hol_clock (q) : Hol p.clock (disc (100*p.t.w) q) := by
  have e : Hol p.t.l.χ (disc (100*p.t.w) q) :=
    (Hol.const _).mul (h.lamp.hol q)
  apply hol_pi_iff.mpr; intro j; fin_cases j
  · exact e
  · exact ((Hol.const p.S.beats).mul e).add
      ((Hol.const p.S.turn).mul (Hol.id.apply 3))

theorem lifts_clock : Lifts p.clock := by
  have e : LiftsOn p.t.l.χ Set.univ :=
    (LiftsOn.const _).mul h.lamp.lifts
  apply LiftsOn.pi; intro j; fin_cases j
  · exact e
  · exact ((LiftsOn.const p.S.beats).mul e).add
      ((LiftsOn.const p.S.turn).mul (LiftsOn.id.apply 3))

theorem clock_sub [ArcTheory] (lo : High (100*p.t.w) (q 2))
    (le : 100*p.t.w ≤ r) (d : High r (q'-q)) :
    High (r-2.43*p.t.db) (p.clock q'-p.clock q) := by
  have e := ((h.lamp.hol q).sub (.const (p.t.l.C q))).high_sub_disc
    (fun _ hx => (h.lamp.shift lo _ hx).price) (d.mono le) mem_disc_self d
  simp only [sub_self,sub_zero] at e
  have k : High (-(2.41*p.t.db)+(0+r-100*p.t.w)) (p.t.l.χ q'-p.t.l.χ q) := by
    rw [Lamp.χ,Lamp.χ, ← mul_sub]
    exact h.M_price.mul_high e
  have w : 100*p.t.w ≤ 0.001*p.t.db := by xpay p.t.y.pos []
  have b : 0 < p.t.db := p.t.db_pos
  apply high_pi_iff.mpr; intro j; fin_cases j
  · exact k.mono (by linarith only [w,b])
  · change High _ (p.S.ν q'-p.S.ν q)
    rw [Stage.ν,Stage.ν,add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact ((h.beats_price.mul_high k).mono (by linarith only [w,b])).add
      ((h.turn_price.mul_high (high_pi_iff.mp d 3)).mono (by linarith only [w,b]))

theorem red_exact : ExactPrice 0 p.t.b.red := by
  rw [h.regular.red]; zprice []

theorem time_unit : Low (2*p.t.w) (p.t.b.red*p.t.b.pocketUnit) := by
  have d : Low p.t.w p.t.b.len := by
    simpa using h.regular.len.inv.inv (inv_ne_zero h.regular.len.pos.ne')
  have e : Low p.t.w p.t.b.a⁻¹ := by
    simpa using h.regular.a.val.inv h.regular.a.pos.ne'
  rw [Spine.pocketUnit,div_eq_mul_inv]
  simpa only [zero_add,two_mul] using h.red_exact.low.mul (d.mul e)

/-- Cost of moving the clock time in the observation window. -/
theorem boxAt_star_t (d : n' ∈ p.boxAt r n) :
    High (time p.t.y) (p.starPt n' 0 - p.starPt n 0) := by
  rw [starPt,starPt,starPoint,starPoint,slide,slide,
    Pi.add_apply, Pi.add_apply, add_sub_add_comm,
    Matrix.cons_val_zero,Matrix.cons_val_zero, ← sub_div]
  have t : High (2*time p.t.y) (n'.τ-n.τ) := d.2.1 0
  exact High.add (d.2.2 0) ((t.div h.time_unit).mono (by xpay p.t.y.pos []))

theorem boxAt_star (lr : 2*p.t.db ≤ r) (d : n' ∈ p.boxAt r n) :
    High (time p.t.y) (p.starPt n'-p.starPt n) := by
  apply high_pi_iff.mpr; intro j; rw [Pi.sub_apply]
  fin_cases j
  · exact h.boxAt_star_t d
  · simp only [starPt,starPoint,slide,Pi.add_apply]
    simpa using (show High (time p.t.y) (n'.q 1 - n.q 1) from d.2.2 1)
  · change High _ (p.starPt n' 2 - p.starPt n 2)
    rw [starPt_x,starPt_x]
    exact (boxAt_x d).mono (le_trans (by xpay p.t.y.pos []) lr)
  · change High _ (p.starPt n' 3 - p.starPt n 3)
    rw [starPt_y,starPt_y]
    exact (show High (p.t.db + width p.t.y) _ from d.2.2 3).mono (by xpay p.t.y.pos [])

end OK

variable (p)

theorem lifts_star : Lifts p.starPt := by
  unfold starPt starPoint slide Spot.q Spot.τ
  zmove

theorem hol_star (s) : Hol p.starPt s := by
  unfold starPt starPoint slide Spot.q Spot.τ
  simp only [div_eq_mul_inv]
  zmove

variable {p}

namespace OK

variable (h : p.OK)
include h

theorem lifts_shift : Lifts p.shift := by
  unfold shift
  zmove [h.lifts_clock,p.lifts_star]
  exact fun _ _ => trivial

theorem hol_shift (lr : 2*p.t.db ≤ r) (n) : Hol p.shift (p.boxAt r n) := by
  unfold shift
  exact Hol.sub (by zmove) ((h.hol_clock (p.starPt n)).comp (p.hol_star _) fun _ d =>
    (h.boxAt_star lr d).mono (by xpay p.t.y.pos []))

theorem cone_shift_hol (s : p.Shelf n.q) : Hol p.shift (p.cone n) :=
  h.hol_shift (h.bandFee_lo s) n

end OK
end

variable {p : SetUp}

variable {c : p.S.Clause} {t : p.S.Tx} {η η' : K} {z z' q q' : K4}
variable {n n' : Spot}

/-! ## The secondary phase -/

variable (p)

abbrev secondTone (c : p.S.Clause) (s : K × K4) : K :=
  p.S.secondary p.t.y c s.1 s.2

theorem hol_second (c) (U) : Hol (p.secondTone c) U := by
  unfold secondTone Stage.secondary
  cases p.S.atTx c with
  | none => exact .const _
  | some t =>
    dsimp only [Stage.keyFreq,Stage.offset]
    zmove

theorem secondary_fiber (c η) (x : z' 2 = z 2) (s : z' 3 = z 3) :
    p.S.secondary p.t.y c η z' = p.S.secondary p.t.y c η z := by
  simp only [Stage.secondary,Stage.offset,x,s]

theorem freq_price (k : Price (slit p.t.y) (η - p.S.slot t)) :
    Price (-extra p.t.y) (p.S.keyFreq p.t.y t η) := by
  unfold Stage.keyFreq
  simpa only [sub_add_cancel] using (Price.mon (-extra p.t.y - slit p.t.y)).mul k

theorem freq_sub (t)
    (e : High (width₂ p.t.y) (η'-η)) :
    High 0 (p.S.keyFreq p.t.y t η' - p.S.keyFreq p.t.y t η) := by
  rw [Stage.keyFreq,Stage.keyFreq, ← mul_sub, sub_sub_sub_cancel_right]
  exact ((Price.mon _).mul_high e).mono (by xpay p.t.y.pos [])

variable {p}

namespace OK

variable (h : p.OK)
include h

theorem offset_price (t i) (m : z ∈ Glass.patch) :
    Price 0 (p.S.offset t i z) := by
  have u := h.ready.ruling
  unfold Stage.offset
  exact (m.1.sub (u.core _)).sub
    (by simpa using (u.travel t i).mul (m.2.sub (u.meeting _)))

theorem offset_sub (t i) {r} (d : High r (Glass.xs z' - Glass.xs z)) :
    High r (p.S.offset t i z' - p.S.offset t i z) := by
  have dx := high_pi_iff.mp d
  rw [Stage.offset, Stage.offset, sub_sub_sub_comm, sub_sub_sub_cancel_right,
    ← mul_sub,sub_sub_sub_cancel_right]
  exact (dx 0).sub (by simpa [Glass.xs] using (h.ready.ruling.travel t i).mul_high (dx 1))

/-- Even if the secondary frequency in the Penrose chart costs
slightly more than the envelope, the phase varies slowly when
budgeting `extra` instead of `width`. Variation in the second
clock still uses the usual second-clock width. -/
theorem secondary_sub
    (k : ∀ t, p.S.atTx c = some t → Price (slit p.t.y) (η - p.S.slot t))
    (m' : z' ∈ Glass.patch)
    (d : High (extra p.t.y) (Glass.xs z' - Glass.xs z))
    (e : High (width₂ p.t.y) (η'-η)) :
    High 0 (p.S.secondary p.t.y c η' z' - p.S.secondary p.t.y c η z) := by
  cases g : p.S.atTx c with
  | none => simp [Stage.secondary,g]
  | some t =>
    simp only [Stage.secondary,g]
    rw [mul_assoc,mul_assoc, ← mul_sub, ← sub_add_sub_cancel
      _ (p.S.keyFreq p.t.y t η * p.S.offset t second z'), ← sub_mul, ← mul_sub]
    have o := h.offset_price t second m'
    have s := h.offset_sub t second d
    have u := p.freq_price (k t g)
    have v := p.freq_sub t e
    have a : Price 0 (p.S.key c second : K) := .intCast _
    have b := v.mul_price o; have l := u.mul_high s
    rw [add_zero] at b; rw [neg_add_cancel] at l
    exact (add_zero (0 : ℝ)) ▸ a.mul_high (b.add l)

end OK

/-! ## In pocket coordinates -/

/-- The key/secondary term as a function of observations. -/
def tail (p : SetUp) (c : p.S.Clause) (n : Spot) : K :=
  p.secondTone c (n.η,(p.pane c).back (p.starPt n))

theorem sound_eq (p : SetUp) (c) (n) :
    p.sound (.ink c) n =
      p.primary c (p.shift n) ((p.pane c).back (p.starPt n)) + p.tail c n := rfl

theorem sound_base (p : SetUp) (c) (n) :
    2*K.pi * p.sound (.ink c) n =
      p.t.base c (p.starPt n) +
        2*K.pi * ((p.S.phase c).k * p.shift n 0 + p.tail c n) := by
  rw [sound_eq,primary,add_assoc,mul_add]
  rfl

namespace OK

variable (h : p.OK)
include h

theorem go {r} (l : 0 ≤ r)
    (m : q ∈ p.t.window (p.S.ray c)) (m' : q' ∈ p.t.window (p.S.ray c))
    (d : p.t.Glimpse q q' r) :
    High r (Glass.xs ((p.pane c).back q') - Glass.xs ((p.pane c).back q)) := by
  rw [← (h.geometry c).go (h.back c m) (h.back c m') l,h.right c m,h.right c m']
  exact d

/-- Through extra-cost movements, the key part of the phase
has infinitesimal variation. -/
theorem tail_sub
    (l : p.here n (.ink c)) (m : p.starPt n' ∈ p.t.window (p.S.ray c))
    (d : p.t.Glimpse (p.starPt n) (p.starPt n') (extra p.t.y))
    (e : High (width₂ p.t.y) (n'.η-n.η)) :
    High 0 (p.tail c n'-p.tail c n) := by
  rw [here_ink] at l
  exact h.secondary_sub (fun _ => h.ready.separation.slot l)
    (h.back c m) (h.go (by xpay p.t.y.pos []) l.window m d) e

theorem hol_back (c) : Hol (p.pane c).back (p.t.window (p.S.ray c)) := by
  rw [h.window]
  exact (h.geometry c).hol_back

theorem hol_base (c) : Hol (p.t.base c) (p.t.window (p.S.ray c)) :=
  (Hol.const _).mul ((p.S.phase c).hol_base.comp (h.hol_back c) fun _ _ => trivial)

theorem cone_back (s : p.Shelf n.q) (l : p.here n (.ink c)) :
    Hol (fun x => (p.pane c).back (p.starPt x)) (p.cone n) :=
  (h.hol_back c).comp (p.hol_star _) fun _ d =>
    (here_ink.mp (h.here_move s l d)).window

theorem hol_tail (s : p.Shelf n.q) (l : p.here n (.ink c)) :
    Hol (p.tail c) (p.cone n) :=
  (p.hol_second c Set.univ).comp
    ((show Hol Spot.η (p.cone n) by unfold Spot.η; zmove).pair (h.cone_back s l))
    fun _ _ => trivial

theorem hol_sound (s : p.Shelf n.q) {a} (l : p.here n a) :
    Hol (p.sound a) (p.cone n) := by
  cases a with
  | zero => exact .const _
  | ink c =>
    rw [show p.sound (.ink c) = _ from funext (p.sound_eq c)]
    unfold primary
    exact (((p.S.phase c).hol_base.comp (h.cone_back s l) (fun _ _ => trivial)).add
      ((Hol.const _).mul ((h.cone_shift_hol s).apply 0))).add (h.hol_tail s l)

/-! ## Tiny movements -/

omit h in
theorem slow_le (p : SetUp) (c) : p.t.slow c ≤ fast p.t.y := by
  unfold Theater.slow; split
  · exact le_rfl
  · xpay p.t.y.pos []

theorem carrier (c) : p.t.Carrier c := h.ready.sound.carrier c

theorem energy_price (c) : Price (-1.01 * fast p.t.y) (p.S.phase c).energy := by
  have e := (h.carrier c).energy_price
  have d : Low 0 (2*K.pi) := by zprice []
  have u := e.div d
  rw [Theater.energy,mul_div_cancel_left₀ _ d.ne_zero, sub_zero] at u
  exact u.mono (mul_le_mul_of_nonpos_left (slow_le p c) (by norm_num))

theorem cov_price (c) (m : z ∈ Glass.patch) :
    Price (-1.01 * fast p.t.y) ((p.S.phase c).cov z) := by
  have e : (p.S.phase c).energy ≠ 0 :=
    right_ne_zero_of_mul (h.carrier c).energy_low.ne_zero
  rw [← smul_inv_smul₀ e ((p.S.phase c).cov z)]
  have d := (h.energy_price c).smul ((h.carrier c).bounded m)
  rw [add_zero] at d; exact d

theorem phase_sub [ArcTheory] (c) (m : z ∈ Glass.patch)
    (d : High (2*fast p.t.y) (z'-z)) :
    High 0 ((p.S.phase c).base z'-(p.S.phase c).base z) := by
  have e : Hol (p.S.phase c).base (disc 0 z) :=
    (p.S.phase c).hol_base.mono (Set.subset_univ _)
  refine (e.high_sub_of_difZ (p := -1.01*fast p.t.y) ?_
    (d.mono (by xpay p.t.y.pos [])) mem_disc_self d).mono (by xpay p.t.y.pos [])
  intro x k w r
  rw [((p.S.phase c).diff_base x w).difZ]
  have m' := high_pi_iff.mp (mem_disc.mp k)
  zprice [h.cov_price c (patch_move m (m' 2) (m' 3)),r]

end OK

/-- Motion at a fine scale, given by costs in pocket and passive coordinates. -/
structure Tiny (p : SetUp) (n n' : Spot) : Prop where
  point : High (20*p.t.f) (n'.q-n.q)
  weather : High (20*p.t.f) (n'.2.1-n.2.1)
  shift : High (20*p.t.f) (p.shift n'-p.shift n)

namespace OK

variable (h : p.OK)
include h

theorem star_high {r} (dx : High r (n'.q-n.q))
    (dt : High (r+2*p.t.w) (n'.τ-n.τ)) :
    High r (p.starPt n'-p.starPt n) := by
  rw [starPt,starPt,starPoint,starPoint,slide,slide,add_sub_add_comm]
  refine dx.add (high_pi_iff.mpr ?_)
  intro i; fin_cases i
  · change High _ (n'.τ / _ - n.τ / _)
    rw [← sub_div]
    simpa only [add_sub_cancel_right] using dt.div h.time_unit
  all_goals change High r (0 - (0 : K)); simp

theorem tiny_star (d : p.Tiny n n') :
    High (19*p.t.f) (p.starPt n'-p.starPt n) :=
  h.star_high (d.point.mono (by xpay p.t.y.pos []))
    ((high_pi_iff.mp d.weather 0).mono (by xpay p.t.y.pos []))

theorem clock_shallow (s : p.Shelf q) : High (100*p.t.w) (q 2) :=
  (h.depth s).high (by xpay p.t.y.pos [])

variable [ArcTheory]

theorem tiny_clocks (s : p.Shelf n.q) (d : p.Tiny n n') :
    High (18*p.t.f) (n'.1-n.1) := by
  have e := h.clock_sub (h.clock_shallow (shelf_star.mpr s))
    (by xpay p.t.y.pos []) (h.tiny_star d)
  have g := d.shift.mono (show 18*p.t.f ≤ _ by xpay p.t.y.pos [])
  rw [SetUp.shift,SetUp.shift,sub_sub_sub_comm] at g
  simpa only [sub_add_cancel] using g.add (e.mono (by xpay p.t.y.pos []))

omit [Request] [Design] [Forecast] h [ArcTheory] in
private theorem box_from_disc {ι : Type} [Finite ι] {w : ι → ℝ} {x y : ι → K} {r}
    (d : High r (y-x)) (le : ∀ i, w i ≤ r) : y ∈ box w x :=
  fun i => (high_pi_iff.mp d i).mono (le i)

theorem tiny_cone (s : p.Shelf n.q) (d : p.Tiny n n') :
    n' ∈ p.cone n := by
  refine ⟨box_from_disc (h.tiny_clocks s d) ?_,box_from_disc d.weather ?_,
    box_from_disc d.point ?_⟩
  · intro i; fin_cases i <;> simp <;> xpay p.b.c.y.pos []
  · intro i; fin_cases i <;> simp <;> xpay p.b.c.y.pos []
  · intro i; fin_cases i <;> simp
    · xpay p.b.c.y.pos []
    · xpay p.b.c.y.pos []
    · change p.bandFee n.q + width p.t.y ≤ 20*p.t.f
      exact (add_le_add_left (h.bandFee_hi _) _).trans (by xpay p.t.y.pos [])
    · xpay p.b.c.y.pos []

theorem tiny_sound (s : p.Shelf n.q) {a} (l : p.here n a)
    (d : p.Tiny n n') : High 0 (p.sound a n' - p.sound a n) := by
  cases a with
  | zero => change High 0 ((0:K)-0); simp
  | ink c =>
    have e := h.tiny_cone s d
    have m := (here_ink.mp l).window
    have m' := (here_ink.mp (h.here_move s l e)).window
    have w := h.tiny_star d
    rw [sound_eq,sound_eq,primary,primary,add_sub_add_comm]
    refine High.add ?_ (h.tail_sub l m' ?_ (e.1 1))
    · rw [add_sub_add_comm, ← mul_sub]
      apply High.add
      · exact h.phase_sub c (h.back c m) ((h.geometry c).cost_back m m'
          (by xpay p.t.y.pos []) (w.mono (by xpay p.t.y.pos [])))
      · exact ((h.carrier c).twist.mul_high (high_pi_iff.mp d.shift 0)).mono
          (by xpay p.t.y.pos [])
    · exact ⟨(high_pi_iff.mp w 2).mono (by xpay p.t.y.pos []),
        (high_pi_iff.mp w 3).mono (by xpay p.t.y.pos [])⟩

end OK

/-! ## Joint liftability at ray windows -/

abbrev glassPlate (p : SetUp) (r : p.C.Ray) := p.plate (p.C.eye r)

abbrev rayDomain (p : SetUp) : Set (p.C.Ray × K4) :=
  {x | x.2 ∈ Glass.patch}

namespace OK

variable (h : p.OK)
include h

theorem lifts_pocket : LiftsOn p.t.b.pocketChart p.t.b.pocketBand := by
  have e : LiftsOn p.t.b.pocket p.t.b.pocketBand := by
    unfold Ann.pocket Ann.atDepth
    zmove
  exact h.regular.chart_reg.lifts.comp e (fun _ m => m)

theorem lifts_chart :
    LiftsOn (fun x => (p.glassPlate x.1).chart x.2) p.rayDomain :=
  h.lifts_pocket.comp h.ready.port_ray fun x m =>
    (h.ready.ray x.1).band ((h.ready.ray x.1).into m)

theorem lifts_unit : Lifts (fun r => (p.glassPlate r).unit) :=
  h.ready.unit_ray

variable [Pane.Factory] [TransferTheory] [FilterTheory]

theorem lifts_jac : LiftsOn (fun x => (p.glassPlate x.1).jac x.2) p.rayDomain := by
  refine .matrix (fun i j => ?_)
  let k := LiftsOn.difZ_family (a := Prod.snd) (v := fun _ => Pi.single j 1)
    (U := p.rayDomain) (f := fun x y => (p.glassPlate x.1).chart y i) (r := 0)
  refine k ?_ (fun x m => ((Pane.Factory.plate (h.ray_ink x.1)).chart.hol _ m).apply i)
    LiftsOn.id.snd (.const _)
  refine (h.lifts_chart.apply i).comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun x m => ?_)
  have w := high_pi_iff.mp (mem_disc.mp m.2)
  exact patch_move m.1 (w 2) (w 3)

omit [TransferTheory] [FilterTheory] in
private theorem lifts_at_chart :
    LiftsOn (fun x => p.t.b.gCart ((p.glassPlate x.1).chart x.2)) p.rayDomain :=
  h.regular.cart_reg.lifts.comp h.lifts_chart fun x m =>
    (Pane.Factory.plate (h.ray_ink x.1)).into m

omit [TransferTheory] [FilterTheory] in
private theorem lifts_unit_inv (m : ℕ) :
    LiftsOn (fun x => ((p.glassPlate x.1).unit ^ m)⁻¹) p.rayDomain := by
  have g : LiftsOn (fun r => (p.glassPlate r).unit) Set.univ := h.lifts_unit
  exact ((g.comp LiftsOn.id.fst (fun _ _ => trivial)).pow m).inv fun x _ =>
    pow_ne_zero _ (Pane.Factory.plate (h.ray_ink x.1)).unit_pos.ne'

theorem lifts_M :
    LiftsOn (fun x => (p.glassPlate x.1).M x.2) p.rayDomain := by
  have e := h.lifts_jac
  have et : LiftsOn (fun x => ((p.glassPlate x.1).jac x.2)ᵀ) p.rayDomain :=
    .matrix (fun _ _ => e.entry ..)
  exact ((h.lifts_unit_inv 2).smul ((et.mul h.lifts_at_chart).mul e)).congr fun x m =>
    ((Pane.Factory.plate (h.ray_ink x.1)).metric m).symm

omit [Request] [Design] [Forecast] h [Pane.Factory] [TransferTheory] [FilterTheory] in
theorem lifts_det {A R : Type} [Reps A R] {f : A → KMat 4 4}
    {U} (e : LiftsOn f U) : LiftsOn (fun x => (f x).det) U := by
  have b (σ : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
      LiftsOn (fun x => ∏ i ∈ s, f x (σ i) i) U := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact .const _
    | insert i s n ih =>
      simp only [Finset.prod_insert n]
      exact (e.entry ..).mul ih
  simp only [Matrix.det_apply']
  exact .sum fun σ _ => (LiftsOn.const _).mul (b σ _)

theorem lifts_vol :
    LiftsOn (fun x => (p.glassPlate x.1).vol x.2) p.rayDomain :=
  ((h.lifts_unit_inv 4).mul (lifts_det h.lifts_jac)).mul (lifts_det h.lifts_at_chart).neg.sqrt

end OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
