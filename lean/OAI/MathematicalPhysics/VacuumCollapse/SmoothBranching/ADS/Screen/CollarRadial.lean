module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarGaussTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarThrough

/-!
# Radial tools for Gaussian readings

Here and in the rest of the collar calculation (ADS qscreen):

* The spacetime arguments include through-halos.
* Fields will be **cells** (see `Tile`) on a room in a hall `H`.
  That is, they have price, liftability, analytic width and synchronization,
  with the spatial rules tied to a width `H.w`. We prove operator estimates
  in this context, for instance that the radial primitive preserves cells.
* We construct the Gaussian sampling chart itself using a
  radial fixed point in this class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set Tile StageFloor AxK Kin Kiosk
open scoped Matrix

variable [Zoom]

variable {X X' : Type}

namespace Tile.Cell

variable [Reps X X'] {S : Tile X} {p d : ℝ}
  {A A' : Type} [Reps A A'] [Arcs A] [Prices A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

/-- Fixed point in cells by price contraction. -/
theorem fixed {F : (X → A) → X → A}
    (step : ∀ g, S.Cell p g → S.Cell p (F g)) (gain : 0 < d)
    (lip : ∀ g, S.Cell p g → ∀ h, S.Cell p h → ∀ q,
      (∀ x ∈ S.dom, Price q (g x - h x)) →
        ∀ x ∈ S.dom, Price (q + d) (F g x - F h x)) :
    ∃ g, S.Cell p g ∧ EqOn (F g) g S.dom := by
  classical
  let B := {g : X → A | S.Cell p g ∧ Price p g}
  let G (g : X → A) (x : X) := if x ∈ S.dom then F g x else 0
  have e g : EqOn (F g) (G g) S.dom := fun _ hx => (ite_eq_left hx).symm
  suffices hc : BasinZ G B from ⟨_, hc.mem.1, (e _).trans (fun _ _ => congrFun hc.fixed _)⟩
  exact {
    nonempty := ⟨_, .zero, Price.zero⟩
    finite := fun _ hg _ hh => ⟨_, hg.2.sub hh.2⟩
    complete := (CompleteZ.price p).of_subset (fun _ h => h.2)
      fun _ _ hs h hx => ⟨.limit fun q =>
        let ⟨n, hn⟩ := (h.limZ q).exists
        ⟨_, (hs n).1, fun x _ => hn.sub_symm.apply x⟩, hx⟩
    mapsTo := fun g hg => ⟨(step g hg.1).congr (e g), fun x => by
      by_cases hx : x ∈ S.dom
      · rw [← e g hx]
        exact (step g hg.1).price hx
      rw [show G g x = 0 from ite_eq_right hx]
      exact .zero⟩
    contraction := ⟨_, gain, fun g hg h hh q hp x => by
      by_cases hx : x ∈ S.dom
      · rw [Pi.sub_apply, ← e g hx, ← e h hx]
        exact lip g hg.1 h hh.1 q (fun x _ => hp x) x hx
      simp only [Pi.sub_apply, G, ite_eq_right hx, sub_zero]
      exact .zero⟩
  }

end Tile.Cell

namespace Tram

abbrev unitSeg : Set K := Icc 0 1

theorem zero_in : (0 : K) ∈ unitSeg := ⟨le_rfl, zero_le_one⟩
theorem one_in : (1 : K) ∈ unitSeg := ⟨zero_le_one, le_rfl⟩

theorem unit_price {t} (ht : t ∈ unitSeg) : Price 0 t :=
  Price.one.of_le ht.1 ht.2

variable {w : ℝ}

theorem floor_four : (4:K) ∈ floors w :=
  subset_kThick ⟨by norm_num, le_rfl⟩

theorem floors_connected : (floors w).OrdConnected where
  out' := by
    rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩ c ⟨ac, cb⟩
    rcases le_total c 3 with h|h
    · refine ⟨x, hx, High.sub_symm ?_⟩
      obtain ⟨_, hw, ha⟩ := High.sub_symm ha
      exact ⟨_, hw, ha.of_le (sub_nonneg.mpr (h.trans hx.1)) (sub_le_sub_left ac x)⟩
    rcases le_total 4 c with g|g
    · refine ⟨y, hy, ?_⟩
      obtain ⟨_, hw, hb⟩ := hb
      exact ⟨_, hw, hb.of_le (sub_nonneg.mpr (hy.2.trans g)) (sub_le_sub_right cb _)⟩
    exact subset_kThick ⟨h, g⟩

/-- Radial argument with the same time and angles as `x`. -/
def ride (x : KV 4) (r : K) := ktx (x 0) (r • (pointer x).1)

/-- Outward radial integral from radius `a`. -/
def wind {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (a : K) (F : KV 4 → A) (x : KV 4) : A :=
  ∫ᶻ r in a..(srad x), F (ride x r)

variable {x : KV 4} {r : K}

theorem ride_self (x : KV 4) : ride x (srad x) = x := by
  rw [ride, pointer, srad_eq, KSph.krad_smul_toSph, ktx_ksp]

theorem ride_face (x : KV 4) : ride x 3 = face (x 0) (pointer x) := rfl

theorem radius_ride (x) (hr : 0 ≤ r) : srad (ride x r) = r := by
  rw [ride, srad_tx, krad_ray hr]

theorem pointer_ride (x) (hr : 0 < r) : pointer (ride x r) = pointer x := by
  rw [ride, pointer, ksp_ktx, toSph_ray hr]

theorem ride_ride (x) (hr : 0 < r) (s) : ride (ride x r) s = ride x s := by
  rw [ride, pointer_ride x hr]
  rfl

theorem sdir_pointer (hx : 0 < srad x) : sdir x = (pointer x).1 := by
  have h : ksp x ≠ 0 := fun e => hx.ne' (by rw [srad_eq, e, krad_zero])
  rw [sdir, srad_eq, pointer, KSph.val_toSph h]

theorem dr_pointer (hx : 0 < srad x) : dr x = ktx 0 (pointer x).1 := by
  rw [← sdir_pointer hx]; rfl

theorem foot_ride (hx : 0 < srad x) : foot x = ride x 3 := by
  rw [foot, sdir_pointer hx]; rfl

theorem dr_ride (hx : 0 < srad x) (hr : 0 < r) : dr (ride x r) = dr x := by
  rw [dr_pointer (by rwa [radius_ride x hr.le]), pointer_ride x hr, ← dr_pointer hx]

theorem ride_add (hx : 0 < srad x) (r s) :
    ride x (r+s) = ride x r + s • dr x := by
  rw [dr_pointer hx, ← ktx_smul, ride, ride, ← ktx_add, mul_zero, add_zero, add_smul]

theorem ride_step (hx : 0 < srad x) (r) :
    ride x (srad x+r) = x + r • dr x := by rw [ride_add hx, ride_self]

theorem ride_high [KGeom] {s} (h : High w (r-s)) :
    High w (ride x r - ride x s) := by
  rw [ride, ride, ← ktx_sub, sub_self, ← sub_smul]
  apply High.ktx .zero
  simpa only [add_zero] using h.smul_price (exactPrice_ksph_val _).price

theorem lifts_ride (x) {D} : LiftsOn (ride x) D :=
  lifts_tx (.const _) (LiftsOn.id.smul (.const _))

theorem arc_ride (x) {f} (hf : Arc f) : Arc (fun z => ride x (f z)) :=
  (Arc.const _).ktx (hf.smul (.const _))

theorem hol_ride (x) {D} : Hol (ride x) D :=
  fun _ hf _ => arc_ride x hf

theorem boxMap (a b t : K) :
    Cart.boxMap a b t = a + (b-a)*t := rfl

theorem mix_mem (a b : K) {t} (ht : t ∈ unitSeg) :
    a + (b-a)*t ∈ uIcc a b := by
  simpa only [boxZ_set_k, boxMap] using
    Cart.mapsTo_boxMap a b (show t ∈ unitZ.set by rw [unitZ_set_k]; exact ht)

theorem mix_floor {a b t} (ha : a ∈ floors w) (hb : b ∈ floors w) (ht : t ∈ unitSeg) :
    a + (b-a)*t ∈ floors w :=
  floors_connected.uIcc_subset ha hb (mix_mem a b ht)

theorem dif_ride (hx : 0 < srad x) (r s : K) : HasDifZ (ride x) r s (s • dr x) := by
  have e : ride x = fun t => ride x 0 + t • dr x := by
    ext1 t
    simpa only [zero_add] using ride_add hx 0 t
  rw [e]
  simpa only [smul_zero, add_zero, zero_add] using
    (HasDifZ.const (ride x 0)).add ((HasDifZ.id (x := r) (v := s)).smul (.const (dr x)))

variable {A A' : Type} [Reps A A'] [Arcs A] [Prices A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

theorem dif_wind [IntegrationTheory] [KGeom] {F : KV 4 → A}
    (h : LiftsOn (fun s => F (ride x s)) (floors w))
    (hw : 0 ≤ w) {a} (ha : a ∈ floors w) (hr : r ∈ floors w) :
    HasDifZ (fun s => wind a F (ride x s)) r 1 (F (ride x r)) := by
  refine (hasDifZ_primitive h (floors_connected.uIcc_subset ha hr)
    ⟨w, fun _ => floor_high hr⟩).congr ?_
  filter_upwards [disc_mem_nhdsZ w] with s hs
  have hs' := floor_pos hw (floor_high hr hs)
  simp only [wind, radius_ride x hs'.le, ride_ride x hs']

end Tram
open Tram

namespace Hall

variable [AxK.Theory]
variable (H : Hall X)

theorem floor_pos {a} (h : a ∈ H.room.dom) : 0 < srad a.2 :=
  StageFloor.floor_pos H.hw (H.floor_mem h)

theorem ride_mem {a r} (h : a ∈ H.room.dom) (hr : r ∈ floors H.w) :
    (a.1, ride a.2 r) ∈ H.room.dom := by
  refine ⟨h.1, ?_⟩
  rw [← srad_eq, radius_ride _ (StageFloor.floor_pos H.hw hr).le]
  exact hr

variable [KGeom] [Reps X X'] {Y Y' : Type} [Reps Y Y'] {T : Tile Y}

theorem ride_at {b : Y → X × KV 4} {r : Y → K}
    (hb : T.Map H.room b) (hr : T.Val r)
    (h : MapsTo r T.dom (floors H.w))
    (g : ∀ p, T.path p → ∀ z ∈ delta, High H.w (r (p z)-r (p 0))) :
    T.Map H.room (fun y => ((b y).1, ride (b y).2 (r y))) := by
  refine H.in_tx (H.clock.comp hb) (hr.smul (H.direction.toVal.comp hb)) ?_
  intro p hp
  refine ((hb.path hp).2.resize H.hw (h (T.mem hp zero_mem_delta))).close
    ((hr.arc hp).smul (H.direction.arc (hb.path hp))) ?_
  intro z hz
  simp only [pointer, ← sub_smul]
  simpa only [add_zero] using!
    (g p hp z hz).smul_price (H.direction.price (hb.mem (T.mem hp hz)))

theorem ride_frozen :
    (H.room.prod (frozen (floors H.w))).Map H.room
      (fun a => (a.1.1, ride a.1.2 a.2)) :=
  H.ride_at .fst ((Val.frozen .id).comp .snd) (fun _ h => h.2)
    fun p h z _ => by
      obtain ⟨_, _, e⟩ := h.2
      rw [show (p z).2 = (p 0).2 from (congrFun e z).trans (congrFun e 0).symm, sub_self]
      exact .zero

theorem radius_high {p z} (h : H.room.path p) (hz : z ∈ delta) :
    High H.w (srad (p z).2 - srad (p 0).2) := by
  rw [srad_eq, srad_eq]
  exact h.2.radius_sub hz zero_mem_delta

theorem ride_mix {a} (ha : a ∈ floors H.w) :
    (H.room.prod (frozen unitZ.set)).Map H.room
      (fun b => (b.1.1, ride b.1.2 (a + (srad b.1.2-a)*b.2))) := by
  rw [unitZ_set_k]
  refine H.ride_at .fst ((Val.const _).add
    (((H.radius.toVal.comp .fst).sub (.const _)).smul ((Val.frozen .id).comp .snd))) ?_ ?_
  · exact fun _ h => mix_floor ha (H.floor_mem h.1) h.2
  · intro p h z hz
    obtain ⟨x, hx, e⟩ := h.2
    have e' t : (p t).2 = x := congrFun e t
    simp only [e', add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right]
    simpa only [add_zero] using (H.radius_high h.1 hz).mul_price (unit_price hx)

section
variable {A A' : Type} [Reps A A'] [Arcs A]
  {F : X × KV 4 → A} {a : K}

theorem lifts_ride {b} (hf : H.room.Val F) (hb : b ∈ H.room.dom) :
    LiftsOn (fun r => F (b.1, ride b.2 r)) (floors H.w) :=
  ((hf.comp H.ride_frozen).comp (.pair (.const hb) .id)).lifts

variable [Prices A] [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
  [GenericTheory] [IntegrationTheory] {u v : ℝ}

theorem cell_smul_wind (ha : a ∈ floors H.w)
    {q : X × KV 4 → K} (hq : H.room.Cell u (fun b => q b * (srad b.2-a)))
    (hf : H.room.Cell v F) :
    H.room.Cell (u+v) (fun b => q b • wind a (fun x => F (b.1, x)) b.2) := by
  have h := (hf.comp (H.ride_mix ha)).integral₀ (by rw [unitZ_mass]; exact .one)
  refine (hq.smul h).congr fun b hb => ?_
  rw [wind, boxZ_eq_unitZ, Cart.content_k, ← mul_smul]
  · rfl
  rw [boxZ_set_k]
  exact (H.lifts_ride hf.toVal hb).mono
    (floors_connected.uIcc_subset ha (H.floor_mem hb))

theorem cell_wind (ha : a ∈ floors H.w) (hf : H.room.Cell v F) :
    H.room.Cell v (fun b => wind a (fun x => F (b.1, x)) b.2) := by
  simpa only [zero_add, one_smul] using H.cell_smul_wind (q := fun _ => 1)
    ha (Cell.one.mul (H.radius.sub (.const (floor_exact H.hw ha).price))) hf

end
end Hall

/-! ## Radial profiles -/

namespace Tram

structure Rim (w v : ℝ) (f : K → K) : Prop where
  reg : RegularZ w f univ
  price (r) : Price v (f r)

variable {w v : ℝ} {r : K}

namespace Rim

variable {f : K → K}

theorem neg (hf : Rim w v f) : Rim w v (fun r => -f r) :=
  ⟨hf.reg.neg, fun _ => (hf.price _).neg⟩

theorem mono {u} (hf : Rim w v f) (hu : u ≤ v) : Rim w u f :=
  ⟨hf.reg, fun _ => (hf.price _).mono hu⟩

theorem deriv [ArcTheory] [KCartDiff] (hf : Rim w v f) :
    Rim w (v-w) (fun r => difZ f r 1) where
  reg := hf.reg.difZ_self (.const _)
  price r := by
    have h : Hol f (disc w r) := hf.reg.hol _ trivial
    simpa only [add_zero] using h.price_difZ_disc (fun _ _ => hf.price _) mem_disc_self Price.one

theorem transition [ElemTheory] (hf : RegularZ w f univ)
    (h : ∀ s t, High w (s-t) → Price 0 (f s - f t)) :
    Rim w 0 (fun s => K.smoothTransition (f s)) where
  price _ := .smoothTransition _
  reg := {
    lifts := hf.lifts.smoothTransition
    hol := fun x hx _ ha m =>
      (hf.hol x hx ha m).smoothTransition fun _ hz =>
        h _ _ (High.sub_trans (m hz) (High.sub_symm (m zero_mem_delta)))
  }

theorem cell [KGeom] [AxK.Theory] [Reps X X'] {H : Hall X} (hf : Rim H.w v f) :
    H.room.Cell v (fun b => f (srad b.2)) where
  lifts := H.radius.lifts.post hf.reg.liftsOn
  arc h := hf.reg.hol _ trivial (H.radius.arc h) (fun _ hz => H.radius_high h hz)
  eq h := congrArg f (H.radius.eq h)
  price _ := hf.price _

end Rim

/-- Cutoff at distance `d` in collar units. -/
def fade (w : ℝ) (d r : K) :=
  K.smoothTransition (d - (r-3)/mon w)

theorem regular_id : RegularZ w (fun r : K => r) univ :=
  ⟨.id, fun _ _ => .id⟩

theorem rim_fade [ElemTheory] (w d) : Rim w 0 (fade w d) := by
  unfold fade
  apply Rim.transition
  · simp only [div_eq_mul_inv]
    exact (RegularZ.const _).sub ((regular_id.sub (.const _)).mul (.const _))
  intro s t h
  rw [sub_sub_sub_cancel_left, ← sub_div, sub_sub_sub_cancel_right]
  have g := h.sub_symm
  zprice [g]

def rise (w : ℝ) (r : K) :=
  K.smoothTransition (10*(r-3)/mon w - 1)

theorem rim_rise [ElemTheory] (w) : Rim w 0 (rise w) := by
  unfold rise
  apply Rim.transition
  · simp only [div_eq_mul_inv]
    exact (((RegularZ.const _).mul (regular_id.sub (.const _))).mul (.const _)).sub (.const _)
  intro s t h
  rw [sub_sub_sub_cancel_right, ← sub_div, ← mul_sub, sub_sub_sub_cancel_right]
  zprice [h]

/-! ### Support -/

theorem fade_zero {d} (h : d*mon w ≤ r-3) : fade w d r = 0 :=
  K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ (mon_pos _)).mpr h))

theorem fade_one {d} (h : r-3 ≤ (d-1)*mon w) : fade w d r = 1 :=
  K.smoothTransition.one_of_one_le (le_sub_comm.mp ((div_le_iff₀ (mon_pos _)).mpr h))

theorem floor_price_sub {c} (hr : r ∈ floors w) (hc : Price w c) (h : r-3 ≤ c) :
    Price w (r-3) := by
  rcases le_total 3 r with g|g
  · exact hc.of_le (sub_nonneg.mpr g) h
  obtain ⟨x, hx, e⟩ := hr
  exact ((High.price (High.sub_symm e)).of_le (sub_nonneg.mpr g)
    (sub_le_sub_right hx.1 _)).sub_symm

theorem fade_price {d} (hr : r ∈ floors w) (hd : Price 0 d) :
    Price w (fade w d r * (r-3)) := by
  rcases le_total (d*mon w) (r-3) with h|h
  · rw [fade_zero h, zero_mul]
    exact .zero
  have g := floor_price_sub hr (by zprice [hd]) h
  have e : Price 0 (fade w d r) := Price.smoothTransition _
  simpa only [zero_add] using e.mul g

theorem cell_fade_mul [KGeom] [AxK.Theory] [ElemTheory] [Reps X X'] {H : Hall X}
    {d} (hd : Price 0 d) :
    H.room.Cell H.w (fun a => fade H.w d (srad a.2) * (srad a.2 - 3)) where
  toVal := (rim_fade ..).cell.toVal.smul (H.radius.toVal.sub (.const _))
  price ha := fade_price (H.floor_mem ha) hd

theorem rise_start (w) {s} (hs : High w (s-3)) : rise w s = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  zprice +sign [hs]

theorem rise_stop (hr : 3+mon w ≤ r) {s} (hs : High w (s-r)) : rise w s = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ (mon_pos _)]
  have g : 10*(r-s) ≤ mon w := by zprice +sign [hs.sub_symm]
  have := mon_pos w
  linarith

theorem bead0_zero {c} (h : ∀ s ∈ disc w r, rise w s = c) :
    bead0 w r = 0 := by
  have g : HasDifZ (rise w) r 1 0 := (HasDifZ.const c).congr (by
    filter_upwards [disc_mem_nhdsZ w] with s hs using (h s hs).symm)
  exact g.difZ

theorem bead0_start (w) : bead0 w 3 = 0 := bead0_zero (fun _ => rise_start w)

theorem bead_zero {c} (h : ∀ s ∈ disc w r, rise w s = c) (i) :
    bead w i r = 0 := by
  have g : HasDifZ (bead0 w) r 1 0 := (HasDifZ.const 0).congr (by
    filter_upwards [disc_mem_nhdsZ w] with s hs
    exact (bead0_zero (fun t ht => h t (High.sub_trans ht hs))).symm)
  rw [bead, bead0_zero h, g.difZ, neg_zero, ite_self]

theorem bead_start (w i) : bead w i 3 = 0 :=
  bead_zero (fun _ => rise_start w) i

theorem bead_stop (hr : 3+mon w ≤ r) (i) : bead w i r = 0 :=
  bead_zero (fun _ => rise_stop hr) i

/-! ### Moment approximation -/
variable [ElemTheory] [ArcTheory] [KCartDiff]

theorem rim_bead0 (w) : Rim w (-w) (bead0 w) := by
  simpa only [zero_sub] using! (rim_rise w).deriv

theorem rim_bead (hw : 0 ≤ w) (i) : Rim w (-2*w) (bead w i) := by
  unfold bead
  split_ifs
  · exact (rim_bead0 w).mono (by linarith)
  · exact (rim_bead0 w).deriv.neg.mono (by linarith)

variable [IntegrationTheory]

theorem rise_total (w) :
    (∫ᶻ r in 3..(3+mon w), bead0 w r) = 1 := by
  have h (r) : HasDifZ (rise w) r 1 (bead0 w r) :=
    (show HolAt _ r from ⟨_, (rim_rise w).reg.hol r trivial⟩).hasDifZ 1
  rw [integralZ_eq_sub ((rim_rise w).reg.liftsOn.mono (subset_univ _))
      ((rim_bead0 w).reg.liftsOn.mono (subset_univ _)) (fun r _ => h r),
    rise_stop le_rfl (by rw [sub_self]; exact .zero),
    rise_start _ (by rw [sub_self]; exact .zero), sub_zero]

variable {A A' : Type} [Reps A A'] [Arcs A] [Prices A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
  {F G : K → A}

theorem bead_ibp
    (hf : LiftsOn F (uIcc 3 (3+mon w))) (hg : LiftsOn G (uIcc 3 (3+mon w)))
    (h : ∀ r ∈ uIcc 3 (3+mon w), HasDifZ F r 1 (G r)) :
    (∫ᶻ r in 3..(3+mon w), bead w 1 r • F r) =
      ∫ᶻ r in 3..(3+mon w), bead0 w r • G r := by
  let d r := difZ (bead0 w) r 1
  let h0 := (rim_bead0 w).reg.liftsOn.mono (subset_univ (uIcc 3 (3+mon w)))
  have hd : LiftsOn d _ := ((rim_bead0 w).deriv.reg.liftsOn.mono (subset_univ (uIcc 3 (3+mon w))))
  have stop : bead0 w (3 + mon w) = 0 := bead0_zero fun _ => rise_stop le_rfl
  have g (r) : HasDifZ (bead0 w) r 1 (d r) :=
    (show HolAt _ r from ⟨_, (rim_bead0 w).reg.hol r trivial⟩).hasDifZ 1
  have e := integralZ_eq_sub (h0.smul hf) ((hd.smul hf).add (h0.smul hg))
    (fun r hr => (g r).smul (h r (uIoo_subset_uIcc_self hr)))
  rw [integralZ_add, stop, bead0_start, zero_smul, zero_smul, sub_zero] at e
  simp only [bead, ite_eq_right (show (1:Fin 2) ≠ 0 from by decide), neg_smul, integralZ_neg]
  exact neg_eq_of_add_eq_zero_right e

theorem bead_short (hw : 0 < w) (hf : LiftsOn F (Icc 3 4)) (i) :
    (∫ᶻ r in 3..4, bead w i r • F r) =
      ∫ᶻ r in 3..(3+mon w), bead w i r • F r := by
  have hm : 3 + mon w ∈ Icc 3 4 := ⟨le_add_of_nonneg_right (mon_pos w).le,
    by have : mon w ≤ 1 := by zprice +sign [hw]
       linarith⟩
  have z : (∫ᶻ r in (3+mon w)..4, bead w i r • F r) = 0 := by
    refine (integralZ_congr' (g := fun _ => 0) ?_).trans ?_
    · rw [boxZ_set_k, uIcc_of_le hm.2]
      exact fun _ hr => by rw [bead_stop hr.1, zero_smul]
    · rw [integralZ_zero]
  rw [← boxZ_add_k (b := 3+mon w), z, add_zero]
  exact ((rim_bead hw.le i).reg.liftsOn.mono (subset_univ _)).smul
    (hf.mono (union_subset
      (ordConnected_Icc.uIcc_subset ⟨le_rfl, by norm_num⟩ hm)
      (ordConnected_Icc.uIcc_subset hm ⟨by norm_num, le_rfl⟩)))

variable [GenericTheory]

theorem bead_estimate {x : A} (hf : LiftsOn F (uIcc 3 (3+mon w)))
    (h : ∀ r ∈ uIcc 3 (3+mon w), Price w (F r - x)) :
    Price w ((∫ᶻ r in 3..(3+mon w), bead0 w r • F r) - x) := by
  let μ := boxZ (3:K) (3+mon w)
  have g : Price w (∫ᶻ r, bead0 w r • (F r - x) ∂μ) := by
    refine (price_integralZ_finite (p := w) (q := -w+w) ?_ ?_ ?_).mono (by linarith)
    · rw [show μ.mass = mon w from (boxZ_mass_k ..).trans (add_sub_cancel_left ..)]
      exact Price.mon _
    · unfold μ
      rw [boxZ_set_k]
      exact ((rim_bead0 w).reg.liftsOn.mono (subset_univ _)).smul (hf.sub (.const _))
    · unfold μ
      rw [boxZ_set_k]
      exact fun _ hr => ((rim_bead0 w).price _).smul (h _ hr)
  simp only [smul_sub, μ, integralZ_sub, integralZ_smul_const, rise_total, one_smul] at g
  exact g

end Tram

/-! ## Background estimates -/

namespace Tram
open Ext

theorem floors₀ {w : ℝ} {r} (hw : 0 ≤ w) (h : r ∈ floors w) : r ∈ floors 0 :=
  let ⟨_, ha, g⟩ := h
  ⟨_, ha, High.mono g hw⟩

variable {x : KV 4}

theorem floor_ext {w : ℝ} (hx : srad x ∈ floors w) : x ∈ extAF w := by
  rcases le_total 3 (srad x) with h|h
  · exact .inl h
  obtain ⟨s, hs, hw⟩ := hx
  obtain ⟨_, hw, g⟩ := High.sub_symm hw
  exact .inr (High.sub_symm ⟨_, hw, g.of_le (sub_nonneg.mpr h) (sub_le_sub_right hs.1 _)⟩)

theorem price_dir (i : Fin 4) : Price 0 (Pi.single i 1 : KV 4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

namespace Background

variable [SS.ToolsTheory]

theorem det (hx : srad x ∈ floors 0) : ExactPrice 0 (schwarz 1 x).det :=
  ((SS.schwarz_okay le_rfl).facts.det (floor_ext hx)).2

theorem hol (hx : srad x ∈ floors 0) : Hol (schwarz 1) (disc 0 x) :=
  ((SS.schwarz_okay le_rfl).facts.reg.hol _ (floor_ext hx)).mono fun _ h => by
    have g : Price 0 (srad x)⁻¹ := by
      simpa only [neg_zero] using (floor_exact le_rfl hx).low.inv
    simpa only [zero_add] using! g.smul_high (mem_disc.mp h)

theorem price (hx : srad x ∈ floors 0) : Price 0 (schwarz 1 x) := by
  have h := (SS.schwarz_okay le_rfl).facts.g _ (floor_ext hx) 0
    (by simpa only [neg_zero] using floor_exact le_rfl hx) 0 (by decide) 0 Price.zero
  simpa only [iterZ_zero, mul_zero, add_zero] using! h

theorem price_deriv (hx : srad x ∈ floors 0) (i) :
    Price 0 (kDderiv i (schwarz 1) x) := by
  have h := (SS.schwarz_okay le_rfl).facts.g _ (floor_ext hx) 0
    (by simpa only [neg_zero] using floor_exact le_rfl hx) 1 (by decide)
      (fun _ => Pi.single i 1) (fun _ => price_dir i)
  simpa only [iterZ_one, mul_zero, add_zero] using! h

omit [SS.ToolsTheory] in
theorem factor (hx : srad x ∈ floors 0) :
    ExactPrice 0 (1-2*(srad x)⁻¹) ∧ 0 < (1-2*(srad x)⁻¹) := by
  have p := floor_pos le_rfl hx
  have e := floor_exact le_rfl hx
  rw [show 1 - 2 * (srad x)⁻¹ = (srad x-2) * (srad x)⁻¹
    from by rw [sub_mul, mul_inv_cancel₀ p.ne']]
  obtain ⟨s, ⟨hs, hs'⟩, g⟩ := hx
  change High 0 _ at g
  have t : s-srad x ≤ 1/2 := by zprice +sign [g.sub_symm]
  have d : 1/2 ≤ srad x - 2 := by linarith
  zprice +sign [d, p, e]

theorem inv_radial [AxK.Theory] (hx : srad x ∈ floors 0) :
    (schwarz 1 x)⁻¹ *ᵥ dr x = (1-2*(srad x)⁻¹) • dr x := by
  have d0 : dr x 0 = 0 := rfl
  have dt0 : dt ⬝ᵥ dr x = 0 := by
    simp [dotProduct, dt, vec4, d0]
  have eta : keta 4 *ᵥ dr x = dr x := by
    ext i
    rw [keta, Matrix.mulVec_diagonal]
    cases i using Fin.cases with
    | zero => rw [d0, mul_zero]
    | succ i => simp
  let z := (srad x)⁻¹
  have m : (schwarz 1 x) *ᵥ ((1-2*z) • dr x) = dr x := by
    rw [Matrix.mulVec_smul, schwarz, schwarzFar, mul_one,
      show ktx 0 (sdir x) = dr x from rfl, KerrK.square, KerrK.square,
      Matrix.add_mulVec, Matrix.add_mulVec, eta, Matrix.smul_mulVec, Matrix.smul_mulVec]
    rw [Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, dt0, MulOpposite.op_zero,
      zero_smul, smul_zero, add_zero, dr_dot_self (floor_pos le_rfl hx),
      MulOpposite.op_one, one_smul, smul_add, smul_smul]
    dsimp only [z]
    rw [mul_div_cancel₀ _ (factor hx).2.ne', ← add_smul, sub_add_cancel, one_smul]
  have e := congrArg ((schwarz 1 x)⁻¹ *ᵥ ·) m
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (det hx).low.ne_zero.isUnit,
    Matrix.one_mulVec, eq_comm] at e

end Background

section Disc

variable {A A' B B' : Type} [Reps A A'] [Reps B B']
  [Arcs A] [Prices A] [AddCommGroup A] [Module K A] [Cart A]
  [Arcs B] [Prices B] [AddCommGroup B] [Module K B] [Cart B]
  {a b : A} {f : A → B}

theorem disc_cell (h : Price 0 a) : (analytic (disc 0 a)).Cell 0 (fun x => x) :=
  ⟨.analytic_id, fun g => by simpa using (High.price g).add h⟩

theorem disc_lip [ArcTheory] (h : (analytic (disc 0 a)).Cell 0 f) :
    PriceLip 0 f (disc 0 a) :=
  (h.toVal.hol.priceLip_disc (fun _ g => h.price g)).weaken (by rw [sub_self])

theorem disc_high [ArcTheory] (h : (analytic (disc 0 a)).Cell 0 f)
    (g : b ∈ disc 0 a) : High 0 (f b - f a) := by
  simpa only [zero_add] using (disc_lip h).high g mem_disc_self (mem_disc.mp g)

end Disc

/-- Unscaled radial squared length in inverse metric. -/
def power (G : KMat 4 4) (e : KV 4) : K := e ⬝ᵥ G⁻¹ *ᵥ e

structure Strong (G : KMat 4 4) (e : KV 4) : Prop where
  det : ExactPrice 0 G.det
  pos : 0 < power G e
  exact : ExactPrice 0 (power G e)

def unit (G : KMat 4 4) (e : KV 4) : KV 4 :=
  (K.sqrt 3 / K.sqrt (power G e)) • (G⁻¹ *ᵥ e)

variable [ArcTheory]

theorem unit_cell [ElemTheory] [Reps X X'] {S : Tile X} {G e}
    (hG : S.Cell 0 G) (he : S.Cell 0 e)
    (h : ∀ y ∈ S.dom, Strong (G y) (e y)) :
    S.Cell 0 (fun y => unit (G y) (e y)) := by
  have n := (hG.matrix_inv (fun y hy => (h y hy).det.low)).mulVec he
  have W : S.Cell 0 (fun y => power (G y) (e y)) :=
    (he.dot n).mono (by simp)
  have w := (W.sqrt (fun y hy => (h y hy).exact.low)).inv
    (fun y hy => (h y hy).exact.low.sqrt (h y hy).pos.le)
  have u : Price (0/2) (K.sqrt 3) := Price.sqrt (by zprice [])
  simp only [unit, div_eq_mul_inv]
  exact (((Cell.const u).mul w).smul n).mono (by simp)

variable [AxK.Theory] [SS.ToolsTheory]

theorem strong (hx : srad x ∈ floors 0) {G} (g : G ∈ disc 0 (schwarz 1 x)) :
    Strong G (dr x) := by
  let S := analytic (disc 0 (schwarz 1 x))
  have G0 := disc_cell (Background.price hx)
  have e0 : S.Cell 0 (fun _ => dr x) := .const (price_dr x)
  have d M (h : M ∈ S.dom) : ExactPrice 0 M.det := by
    have e : High 0 (M.det - (schwarz 1 x).det) := disc_high G0.det h
    zprice [e, Background.det hx]
  have p : S.Cell 0 (fun M => power M (dr x)) :=
    (e0.dot ((G0.matrix_inv (fun M h => (d M h).low)).mulVec e0)).mono (by simp)
  have e := disc_high p g
  rw [show power (schwarz 1 x) (dr x) = 1-2*(srad x)⁻¹ from by
    rw [power, Background.inv_radial hx, dotProduct_smul,
      dr_dot_self (floor_pos le_rfl hx), smul_eq_mul, mul_one]] at e
  obtain ⟨p', p''⟩ := Background.factor hx
  exact ⟨d G g, by zprice +sign [e, p', p''], by zprice [e, p']⟩

omit [ArcTheory] in
theorem unit_face (hx : srad x = 3) :
    unit (schwarz 1 x) (dr x) = dr x := by
  have g : srad x ∈ floors 0 := hx.symm ▸ floor_three
  let k : K := 1/3
  have hk : 0 < k := by unfold k; norm_num
  rw [unit, power, Background.inv_radial g, hx, show (1:K) - 2*3⁻¹ = k by unfold k; norm_num,
      dotProduct_smul, dr_dot_self (floor_pos le_rfl g), smul_eq_mul, mul_one, smul_smul]
  have e : K.sqrt 3 * k = K.sqrt k := by
    apply (sq_eq_sq₀ (mul_nonneg (K.sqrt_pos.mpr (by norm_num)).le hk.le)
      (K.sqrt_pos.mpr hk).le).mp
    rw [mul_pow, K.sq_sqrt (by norm_num), K.sq_sqrt hk.le]
    unfold k; norm_num
  rw [div_mul_eq_mul_div, e, div_self (K.sqrt_pos.mpr hk).ne', one_smul]

theorem unit_close [ElemTheory] (hx : srad x = 3) {G v} (hv : 0 < v)
    (h : Price v (G - schwarz 1 x)) :
    Price v (unit G (dr x) - dr x) := by
  have g : srad x ∈ floors 0 := hx.symm ▸ floor_three
  have u := unit_cell (disc_cell (Background.price g)) (.const (price_dr x))
    (fun _ => strong g)
  simpa only [add_zero, unit_face hx] using (disc_lip u).price (h.high hv) mem_disc_self h

end Tram

namespace Tram
open Ext

theorem dm_D [ArcTheory] {g : Inn} {x} (h : HolAt g x) (i) :
    EE.Spot.dm g x i = kDderiv i g x := by
  ext j k
  have a : HasDifZ (fun y => (g y : Fin 4 → Fin 4 → K)) x (Pi.single i 1)
      (kDderiv i g x) :=
    h.hasDifZ _
  exact ((a.apply j).apply k).difZ

theorem niceM {g : Inn} {x} (h : HolAt g x) : Cal.niceM g x :=
  let a : HolAt (fun y => (g y : Fin 4 → Fin 4 → K)) x := h
  fun j k => (a.apply j).apply k

theorem half : (EE.half : K) = (2 : K)⁻¹ := by
  rw [EE.half, map_inv₀, map_ofNat]

variable [AxK.Theory] [Reps X X']

/-- Metric input for the collar construction. `p` is some positive gain,
which we also take no larger than the width. -/
structure Line (H : Hall X) (p : ℝ) (G : X → Inn) : Prop where
  cell : H.room.Cell 0 (fun a => G a.1 a.2)
  pos : 0 < p
  le : p ≤ H.w
  sym {a} : a ∈ H.room.dom → (G a.1 a.2).IsSymm
  close {a} : a ∈ H.room.dom → Price p (G a.1 a.2 - schwarz 1 a.2)

namespace Line

-- Shared background for internal collar estimates.

set_option linter.unusedSectionVars false

variable [KGeom] [ArcTheory] [SS.ToolsTheory]
  {H : Hall X} {p : ℝ} {G : X → Inn}
  (L : Line H p G) {i : X} {x : KV 4}

include L

theorem hol (h : (i, x) ∈ H.room.dom) :
    HolAt (G i) x :=
  ⟨_, H.hol L.cell.toVal h⟩

theorem strong_at {a} (h : a ∈ H.room.dom) :
    Strong (G a.1 a.2) (dr a.2) :=
  strong (floors₀ H.hw (H.floor_mem h)) ((L.close h).high L.pos)

theorem metric (h : (i, x) ∈ H.room.dom) :
    EE.Spot.IsMetricAt (G i) x where
  nice := niceM (L.hol h)
  eventually_isSymm := ⟨H.w, fun _ g => L.sym (H.mem_near h g)⟩
  det_ne := (L.strong_at h).det.low.ne_zero

theorem inv :
    H.room.Cell 0 (fun a => (G a.1 a.2)⁻¹) :=
  L.cell.matrix_inv fun _ h => (L.strong_at h).det.low

theorem deriv (j) :
    H.room.Cell (p-H.w) (fun a => kDderiv j (G a.1) a.2) where
  toVal := (H.deriv L.cell j).toVal
  price := by
    rintro ⟨i, x⟩ h
    have h0 := floors₀ H.hw (H.floor_mem h)
    have s := Background.hol h0
    have s' : HolAt (schwarz 1) x := ⟨_, s⟩
    have a : Hol (G i) (disc H.w x) := H.hol L.cell.toVal h
    have b := (a.sub (s.mono (disc_anti H.hw))).price_difZ_disc
      (fun _ g => L.close (H.mem_near h g)) mem_disc_self (price_dir j)
    rw [add_zero, ((L.hol h).hasDifZ _ |>.sub (s'.hasDifZ _)).difZ] at b
    have c := (Background.price_deriv h0 j).mono (sub_nonpos.mpr L.le)
    simpa only [kDderiv, sub_add_cancel] using! b.add c

theorem dm (j) :
    H.room.Cell (p-H.w) (fun a => EE.Spot.dm (G a.1) a.2 j) :=
  (L.deriv j).congr fun _ h => (dm_D (L.hol h) j).symm

theorem christ :
    H.room.Cell (p-H.w) (fun a => EE.Spot.christ (G a.1) a.2) := by
  refine Cell.pi fun i => Cell.pi fun j => Cell.pi fun k => ?_
  unfold EE.Spot.christ EE.christ
  have h : Price 0 (EE.half : K) := by rw [half]; zprice []
  exact ((Cell.const h).mul (Cell.sum_all fun l => (L.inv.entry i l).mul
    ((((L.dm j).entry k l).add ((L.dm k).entry j l)).sub ((L.dm l).entry j k)))).mono (by simp)

theorem bore_cell [ElemTheory] :
    H.room.Cell 0 (fun a => bore (G a.1) a.2) :=
  unit_cell L.cell H.radial fun _ h => L.strong_at h

/-- Launch velocity defect, extended constantly along radii. -/
theorem launch [ElemTheory] :
    H.room.Cell p (fun a => bore (G a.1) (ride a.2 3) - dr a.2) where
  toVal := ((L.bore_cell.comp H.trace_face).sub H.radial).toVal
  price := by
    intro a h
    have g := L.close (H.ride_mem h floor_three)
    rw [← dr_ride (H.floor_pos h) (by norm_num : (0:K) < 3)]
    exact unit_close (radius_ride _ (by norm_num)) L.pos g

/-- Evaluate acceleration in the cell class. -/
theorem grav {Y Y' : Type} [Reps Y Y'] {T : Tile Y} {b : Y → X × KV 4} {v}
    (hb : T.Map H.room b) (hv : T.Cell 0 v) :
    T.Cell (p-H.w) (fun y => gravity (G (b y).1) (b y).2 (v y)) := by
  have c := L.christ.comp hb
  unfold gravity
  exact (Cell.pi fun i => Cell.sum_all fun j => Cell.sum_all fun k =>
    ((((c.apply i).apply j).apply k).mul (hv.apply j)).mul (hv.apply k)).neg.mono (by simp)

omit L in
theorem room_lip {A A' : Type} [Reps A A'] [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] {f : X × KV 4 → A}
    (hf : H.room.Cell p f) (h : (i, x) ∈ H.room.dom)
    {y z} (hy : y ∈ disc H.w x) (hz : z ∈ disc H.w x) {q}
    (g : Price (H.w+q) (y-z)) :
    Price (p+q) (f (i, y)-f (i, z)) :=
  ((H.hol hf.toVal h).price_sub_disc (fun _ hm => hf.price (H.mem_near h hm)) hy hz g).mono
    (by linarith only)

theorem grav_lip (h : (i, x) ∈ H.room.dom)
    {y z v u : KV 4} (hy : y ∈ disc H.w x) (hz : z ∈ disc H.w x)
    (hv : Price 0 v) (hu : Price 0 u) {q}
    (hv' : Price q (v-u)) (hy' : Price (H.w+q) (y-z)) :
    Price (p-H.w+q) (gravity (G i) y v - gravity (G i) z u) := by
  have e := L.christ.price (H.mem_near h hz)
  have g' : Price (p-H.w+q) (EE.Spot.christ (G i) y - EE.Spot.christ (G i) z) :=
    room_lip L.christ h hy hz hy'
  intro l
  rw [gravity, gravity, ← neg_sub', Pi.neg_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Price.neg
  refine Price.sum fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun k _ => ?_
  have mul {a b c d : K} (ab : Price (p-H.w+q) (a-b)) (bb : Price (p-H.w) b)
      (cc : Price 0 c) (cd : Price q (c-d)) : Price (p-H.w+q) (a*c-b*d) := by
    have p1 := ((ab.mul cc).mono (le_of_eq (add_zero _).symm)).add (bb.mul cd)
    rwa [sub_mul, mul_sub, sub_add_sub_cancel] at p1
  exact mul (mul (g' l j k) (e l j k) (hv j) (hv' j))
    (((e l j k).mul (hu j)).mono (by rw [add_zero])) (hv k) (hv' k)

/-! ## Construct the congruence, by price contraction

The unknown is the deviation of velocity from straight radial motion.
We can solve for it in the cell class using a radial antiderivative with
a cutoff on its output. The Christoffel symbols are smaller than the
inverse thickness, which is what provides the contraction.
-/

abbrev Stack (X : Type) := X × KV 4 → KV 4

def scoop (w : ℝ) (U : Stack X) : Stack X :=
  fun a => fade w 16 (srad a.2) • wind 3 (fun y => U (a.1, y)) a.2

def acceleration (w : ℝ) (G : X → Inn) (U : Stack X) : Stack X :=
  fun a => gravity (G a.1) (a.2 + scoop w U a) (dr a.2 + U a)

def recompute (w : ℝ) (G : X → Inn) (U : Stack X) : Stack X :=
  fun a => bore (G a.1) (ride a.2 3) - dr a.2 + scoop w (acceleration w G U) a

variable [ElemTheory] [GenericTheory] [IntegrationTheory] {U : Stack X}

omit L in
theorem cell_scoop (h : H.room.Cell p U) :
    H.room.Cell (H.w+p) (scoop H.w U) :=
  H.cell_smul_wind (q := fun a => fade H.w 16 (srad a.2))
    floor_three (cell_fade_mul (by zprice [])) h

omit L in
theorem diff_scoop {V : Stack X} (h : H.room.Val U) (g : H.room.Val V)
    (e : ∀ a ∈ H.room.dom, Price p (U a - V a)) :
    H.room.Cell (H.w+p) (fun a => scoop H.w U a - scoop H.w V a) :=
  (cell_scoop ((h.sub g).cell e)).congr fun a _ => by
    simp only [scoop, wind, integralZ_sub, smul_sub]

theorem scoop_high (h : H.room.Cell p U) {a} (ha : a ∈ H.room.dom) :
    High H.w (scoop H.w U a) :=
  ((cell_scoop h).price ha).high (lt_add_of_pos_right _ L.pos)

theorem speed (h : H.room.Cell p U) :
    H.room.Cell 0 (fun a => dr a.2 + U a) :=
  H.radial.add (h.mono L.pos.le)

omit L in
theorem accel_eq :
    acceleration H.w G U =
      (fun a =>
        let b := (a.1, a.2+scoop H.w U a)
        gravity (G b.1) b.2 (dr a.2 + U a)) :=
  rfl

theorem accel (h : H.room.Cell p U) :
    H.room.Cell (p-H.w) (acceleration H.w G U) := by
  rw [accel_eq]
  exact L.grav (H.shift .id (cell_scoop h).toVal (fun _ => L.scoop_high h)) (L.speed h)

theorem solved :
    ∃ U, H.room.Cell p U ∧ EqOn (recompute H.w G U) U H.room.dom := by
  refine Cell.fixed (fun _ h => L.launch.add
    ((cell_scoop (L.accel h)).mono (by linarith only))) L.pos ?_
  intro U h V g q e a ha
  rw [recompute, recompute, add_sub_add_left_eq_sub]
  refine Price.mono ((diff_scoop (p := p-H.w+q) (L.accel h).toVal
    (L.accel g).toVal ?_).price ha) (by linarith only)
  intro b hb
  exact L.grav_lip hb
    (by rw [mem_disc, add_sub_cancel_left]; exact L.scoop_high h hb)
    (by rw [mem_disc, add_sub_cancel_left]; exact L.scoop_high g hb)
    ((L.speed h).price hb) ((L.speed g).price hb)
    (by rw [add_sub_add_left_eq_sub]; exact e b hb)
    (by rw [add_sub_add_left_eq_sub]; exact (diff_scoop h.toVal g.toVal e).price hb)

omit L in
theorem integral_self {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (a : K) (f : K → A) : integralZ (boxZ a a) f = 0 := by
  refine (integralZ_congr' (g := fun _ => f a) ?_).trans ?_
  · simp only [boxZ_set_k, uIcc_self]
    exact fun _ hx => congrArg f hx
  rw [integralZ_const, boxZ_mass_k, sub_self, zero_smul]

omit L in
theorem scoop_face {w : ℝ} (h : srad x = 3) :
    scoop w U (i, x) = 0 := by
  simp only [scoop, wind, h, integral_self, smul_zero]

omit L in
theorem dif_scoop (hu : H.room.Val U) (h : (i, x) ∈ H.room.dom)
    {r} (hr : r ∈ floors H.w) (he : r - 3 ≤ 12*mon H.w) :
    HasDifZ (fun t => scoop H.w U (i, ride x t)) r 1 (U (i, ride x r)) := by
  have g : HasDifZ (fun t => wind 3 (fun y => U (i, y)) (ride x t)) r 1 (U (i, ride x r)) :=
    dif_wind (H.lifts_ride hu h) H.hw floor_three hr
  refine g.congr ?_
  filter_upwards [disc_mem_nhdsZ H.w] with t ht
  have hp := StageFloor.floor_pos H.hw (floor_high hr ht)
  have le : t-r ≤ mon H.w := by zprice +sign [mem_disc.mp ht]
  simp only [scoop, radius_ride _ hp.le, fade_one
    (show t-3 ≤ (16-1)*mon H.w by linarith only [he, le, mon_pos H.w]), one_smul]

/-- The radial congruence. We only care about its geometric properties
through collar distance 12. Outside that range this is merely a regular
extension, and the actual chute map returns to identity. -/
structure Congruence (H : Hall X) (p : ℝ) (G : X → Inn)
    (Y V : X → KV 4 → KV 4) : Prop where
  line : Line H p G
  space : H.room.Cell (H.w+p) (fun a => Y a.1 a.2 - a.2)
  speed : H.room.Cell p (fun a => V a.1 a.2 - dr a.2)
  launch {i : X} {x : KV 4} : (i, x) ∈ H.room.dom → srad x = 3 →
    Y i x = x ∧ V i x = bore (G i) x
  motion {i : X} {x : KV 4} {r : K} : (i, x) ∈ H.room.dom → r ∈ floors H.w → r - 3 ≤ 12*mon H.w →
    HasDifZ (fun t => Y i (ride x t)) r 1 (V i (ride x r)) ∧
    HasDifZ (fun t => V i (ride x t)) r 1
      (gravity (G i) (Y i (ride x r)) (V i (ride x r)))

theorem field : ∃ Y V, Congruence H p G Y V := by
  obtain ⟨U, h, e⟩ := L.solved
  let A := acceleration H.w G U
  let V i x := dr x + U (i, x)
  have eq {i x} (hx : (i, x) ∈ H.room.dom) :
      V i x = bore (G i) (ride x 3) + scoop H.w A (i, x) := by
    simp only [V]
    rw [← e hx, recompute, ← add_assoc, add_sub_cancel]
  refine ⟨fun i x => x + scoop H.w U (i, x), V, L,
      (cell_scoop h).congr (fun _ _ => (add_sub_cancel_left ..).symm),
      h.congr (fun _ _ => (add_sub_cancel_left ..).symm), ?_, ?_⟩
  · intro i x hx h3
    have id3 : ride x 3 = x := by rw [← h3, ride_self]
    rw [eq hx, id3, scoop_face h3, scoop_face h3, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  intro i x r hx hr he
  constructor
  · have d := dif_ride (H.floor_pos hx) r 1
    rw [one_smul, ← dr_ride (H.floor_pos hx) (floor_pos H.hw hr)] at d
    exact d.add (dif_scoop h.toVal hx hr he)
  · change HasDifZ _ _ _ (A (i, ride x r))
    have d := (HasDifZ.const (bore (G i) (ride x 3))).add
      (dif_scoop (U := A) (L.accel h).toVal hx hr he)
    rw [zero_add] at d
    refine d.congr ?_
    filter_upwards [disc_mem_nhdsZ H.w] with t ht
    have g := floor_high hr ht
    rw [eq (H.ride_mem hx g), ride_ride x (floor_pos H.hw g)]

end Line
end Tram

/-! ## Comparison of rays -/

namespace Tram

/-- A path `f` with unit derivative `d`; for use with the mean value theorem. -/
structure Runs {A A' : Type} [Reps A A'] [AddCommGroup A] [Module K A] [Prices A]
    (I : Set K) (f d : K → A) : Prop where
  lifts : LiftsOn f I
  step (t) : t ∈ I → HasDifZ f t 1 (d t)

namespace Runs

variable {A A' : Type} [Reps A A'] [Arcs A] [Prices A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
  {I : Set K} {f g d e : K → A}

theorem sub (h : Runs I f d) (k : Runs I g e) :
    Runs I (fun t => f t - g t) (fun t => d t - e t) :=
  ⟨h.lifts.sub k.lifts, fun t ht => (h.step t ht).sub (k.step t ht)⟩

variable [IntegrationTheory] {a b : K} {v w : ℝ}

private theorem meet_le (h : Runs I f d) (hab : Icc a b ⊆ I) (le : a ≤ b) (i) :
    ∃ t ∈ I, Cart.coord (f b - f a) i = Cart.coord (d t) i * (b-a) := by
  rcases le.eq_or_lt with rfl|lt
  · exact ⟨_, hab ⟨le_rfl, le_rfl⟩, by simp⟩
  have s t (ht : t ∈ Ioo a b) :
      HasDifZ (fun u => Cart.coord (f u) i) t 1 (Cart.coord (d t) i) :=
    ((h.step t (hab (Ioo_subset_Icc_self ht))).linear Cart.coord.toLinearMap).apply i
  obtain ⟨t, ht, k⟩ := mean_valueZ lt ((LiftsOn.coord_iff.mp h.lifts i).mono hab) s
  exact ⟨t, hab (Ioo_subset_Icc_self ht), by rw [map_sub]; exact k⟩

theorem meet (h : Runs I f d) (hab : uIcc a b ⊆ I) (i) :
    ∃ t ∈ I, Cart.coord (f b - f a) i = Cart.coord (d t) i * (b-a) := by
  rcases le_total a b with le|le
  · exact h.meet_le (Icc_subset_uIcc.trans hab) le i
  rw [uIcc_comm] at hab
  obtain ⟨t, ht, k⟩ := h.meet_le (Icc_subset_uIcc.trans hab) le i
  exact ⟨t, ht, by rw [← neg_sub (f a), map_neg, Pi.neg_apply, k, ← mul_neg, neg_sub]⟩

theorem price (h : Runs I f d) (hab : uIcc a b ⊆ I)
    (hw : Price w (b-a)) (hd : ∀ t ∈ I, Price v (d t)) :
    Price (v+w) (f b - f a) :=
  Cart.price_iff.mpr fun i =>
    let ⟨t, ht, k⟩ := h.meet hab i
    k.symm ▸ (Cart.price_iff.mp (hd t ht) i).mul hw

theorem high (h : Runs I f d) (hab : uIcc a b ⊆ I)
    (hw : Price w (b-a)) (hd : ∀ t ∈ I, High v (d t)) :
    High (v+w) (f b - f a) :=
  Cart.high_iff.mpr fun i =>
    let ⟨t, ht, k⟩ := h.meet hab i
    k.symm ▸ (Cart.high_iff.mp (hd t ht) i).mul_price hw

theorem price_sub (h : Runs unitSeg f d) (k : Runs unitSeg g e) (m : f 0 = g 0)
    (hd : ∀ t ∈ unitSeg, Price v (d t - e t)) {b} (hb : b ∈ unitSeg) :
    Price v (f b - g b) := by
  simpa only [m, sub_self, sub_zero, add_zero] using
    (h.sub k).price (w := 0) (ordConnected_Icc.uIcc_subset zero_in hb)
      (by simpa only [sub_zero] using unit_price hb) hd

theorem high_sub (h : Runs unitSeg f d) (k : Runs unitSeg g e) (m : f 0 = g 0)
    (hd : ∀ t ∈ unitSeg, High v (d t - e t)) {b} (hb : b ∈ unitSeg) :
    High v (f b - g b) := by
  simpa only [m, sub_self, sub_zero, add_zero] using
    (h.sub k).high (w := 0) (ordConnected_Icc.uIcc_subset zero_in hb)
      (by simpa only [sub_zero] using unit_price hb) hd

end Runs

section

variable [ArcTheory] {g : Inn} {u d} {z v}

theorem path_run (h : Boring g u d z v) :
    Runs unitSeg z (fun t => d • v t) where
  lifts := h.smooth.liftsOn.fst
  step t ht := by
    obtain ⟨_, hr⟩ := h.smooth
    rw [← h.step t ht]
    exact (show HolAt z t from ⟨_, (hr.hol t ht).fst⟩).hasDifZ _

theorem vel_run (h : Boring g u d z v) :
    Runs unitSeg v (fun t => d • gravity g (z t) (v t)) where
  lifts := h.smooth.liftsOn.snd
  step t ht := by
    obtain ⟨_, hr⟩ := h.smooth
    rw [← h.step_vel t ht]
    exact (show HolAt v t from ⟨_, (hr.hol t ht).snd⟩).hasDifZ _

end

-- Shared background for internal collar estimates.

set_option linter.unusedSectionVars false

variable [Reps X X'] [AxK.Theory] [KGeom] [SS.ToolsTheory]
  [ArcTheory] [IntegrationTheory]
  {H : Hall X} {p : ℝ} {G : X → Inn} {i : X}

/-- Uniqueness versus one admissible ray. -/
theorem Line.ray_unique (L : Line H p G) {u d z v} (hd : Price H.w d)
    (h : Boring (G i) u d z v)
    (room : ∀ t ∈ unitSeg, (i, z t) ∈ H.room.dom)
    {y b} (k : Boring (G i) u d y b) : EqOn y z unitSeg := by
  have start := k.start.trans h.start.symm
  have vel t (ht : t ∈ unitSeg) : High 0 (b t - v t) :=
    (k.vel t ht).sub_trans (h.vel t ht).sub_symm
  have speed t (ht : t ∈ unitSeg) : Price 0 (v t) := by
    simpa using (h.vel t ht).price.add (price_dr u)
  have near t (ht : t ∈ unitSeg) : High H.w (y t - z t) :=
    (path_run k).high_sub (path_run h) start (fun r hr => by
      simpa only [smul_sub, add_zero] using hd.smul_high (vel r hr)) ht
  let M q := ∀ t ∈ unitSeg, Price q (b t - v t)
  have pos {q} (m : M q) t (ht : t ∈ unitSeg) : Price (H.w+q) (y t - z t) :=
    (path_run k).price_sub (path_run h) start (fun r hr => by
      simpa only [smul_sub] using hd.smul (m r hr)) ht
  have up (n : ℕ) : M (n*p) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]; exact fun t ht => (vel t ht).price
    | succ n ih =>
      intro t ht
      refine (vel_run k).price_sub (vel_run h) (k.launch.trans h.launch.symm) ?_ ht
      intro r hr
      have a : Price 0 (b r) := by simpa using (vel r hr).price.add (speed r hr)
      rw [← smul_sub]
      exact (hd.smul (L.grav_lip (room r hr) (near r hr) mem_disc_self a (speed r hr)
        (ih r hr) (pos ih r hr))).mono (by rw [Nat.cast_succ]; linarith only)
  intro t ht
  apply eq_of_price
  intro q
  obtain ⟨n, hn⟩ := exists_nat_gt ((q-H.w)/p)
  exact (pos (up n) t ht).mono (by linarith only [(div_lt_iff₀ L.pos).mp hn])

namespace Line.Congruence

variable {Y V : X → KV 4 → KV 4} (C : Congruence H p G Y V)
include C

theorem high_Y {x} (hx : (i, x) ∈ H.room.dom) :
    High H.w (Y i x - x) :=
  (C.space.price hx).high (lt_add_of_pos_right _ C.line.pos)

theorem mem_Y {x} (hx : (i, x) ∈ H.room.dom) :
    (i, Y i x) ∈ H.room.dom :=
  H.mem_near hx (C.high_Y hx)

theorem cell_V : H.room.Cell 0 (fun a => V a.1 a.2) :=
  ((C.speed.mono C.line.pos.le).add H.radial).congr fun _ _ => sub_add_cancel ..

theorem reg_Y (i) : RegularZ H.w (Y i) {x | (i, x) ∈ H.room.dom} := by
  let D := {x | (i, x) ∈ H.room.dom}
  have h : RegularZ H.w (fun x => Y i x - x) D := H.reg C.space.toVal i
  have id : RegularZ H.w (fun x => x) D := ⟨.id, fun _ _ => .id⟩
  simpa only [sub_add_cancel] using h.add id

theorem reg_V (i) : RegularZ H.w (V i) {x | (i, x) ∈ H.room.dom} :=
  H.reg C.cell_V.toVal i

theorem hol_Y {x} (hx : (i, x) ∈ H.room.dom) : HolAt (Y i) x :=
  ⟨_, (C.reg_Y i).hol _ hx⟩

theorem hol_V {x} (hx : (i, x) ∈ H.room.dom) : HolAt (V i) x :=
  ⟨_, (C.reg_V i).hol _ hx⟩

omit C in
private theorem chain {f : K → KV 4} {r : K → K} {d b t}
    (hf : HolAt f (r t)) (hr : HasDifZ r t 1 d)
    (h : HasDifZ f (r t) 1 b) :
    difZ (fun z => f (r z)) t 1 = d • b := by
  have k := h.dir_smul d
  rw [smul_eq_mul, mul_one] at k
  rw [(hr.comp hf).difZ, k.difZ]

theorem ray {x} (hx : (i, x) ∈ H.room.dom) (he : srad x - 3 ≤ 12*mon H.w) :
    ∃ z v, Boring (G i) (foot x) (srad x - 3) z v ∧
      z 1 = Y i x ∧ ∀ t ∈ unitSeg, (i, z t) ∈ H.room.dom := by
  have floor : srad x ∈ floors H.w := H.floor_mem (a := (i, x)) hx
  let d := srad x-3
  have hd : Price H.w d := floor_price_sub floor (by zprice []) he
  let r t := 3 + d*t
  have drt t : HasDifZ r t 1 d := by
    simpa using (HasDifZ.const 3).add ((HasDifZ.const d).mul (HasDifZ.id (x := t) (v := 1)))
  have hr t (ht : t ∈ unitSeg) : r t ∈ floors H.w :=
    mix_floor floor_three floor ht
  have le t (ht : t ∈ unitSeg) : r t - 3 ≤ 12*mon H.w := by
    simp only [r, add_sub_cancel_left]
    exact (mul_le_mul he ht.2 ht.1 (mul_nonneg (by norm_num) (mon_pos _).le)).trans
      (by rw [mul_one])
  let c t := ride x (r t)
  have reg : RegularZ 0 c unitSeg := {
    lifts := (lifts_ride x).comp
      ((LiftsOn.const 3).add ((LiftsOn.const d).mul .id)) (mapsTo_univ ..)
    hol := fun _ _ _ ha _ => arc_ride x ((Arc.const 3).add ((Arc.const d).mul ha))
  }
  have m : MapsTo c unitSeg {w | (i, w) ∈ H.room.dom} :=
    fun _ ht => H.ride_mem hx (hr _ ht)
  have h : ∀ t ∈ unitSeg, MapsTo c (kBall 0 t) (kBall H.w (c t)) := by
    intro t _ u hu
    refine ride_high ?_
    simp only [r, add_sub_add_left_eq_sub, ← mul_sub]
    simpa only [add_zero] using hd.mul_high (show High 0 (u-t) from hu)
  rw [foot_ride (H.floor_pos hx)]
  have z : c 0 = ride x 3 := by simp [c, r]
  have o : c 1 = x := by simp [c, r, d, ride_self]
  have start := C.launch (H.ride_mem hx floor_three) (radius_ride _ (by norm_num))
  refine ⟨fun t => Y i (c t), fun t => V i (c t), ?_, congrArg _ o, fun _ ht => C.mem_Y (m ht)⟩
  refine ⟨(((C.reg_Y i).comp reg m h).pair ((C.reg_V i).comp reg m h)).smoothZ,
    (congrArg _ z).trans start.1, (congrArg _ z).trans start.2, ?_, ?_, ?_⟩
  · intro t ht
    exact chain (f := fun a => Y i (ride x a))
      ((C.hol_Y (m ht)).comp (f := ride x) (x := r t) ⟨0, hol_ride _⟩)
      (drt t) (C.motion hx (hr _ ht) (le _ ht)).1
  · intro t ht
    exact chain (f := fun a => V i (ride x a))
      ((C.hol_V (m ht)).comp (f := ride x) (x := r t) ⟨0, hol_ride _⟩)
      (drt t) (C.motion hx (hr _ ht) (le _ ht)).2
  · intro t ht
    have e : dr (c t) = dr (ride x 3) :=
      (dr_ride (H.floor_pos hx) (floor_pos H.hw (hr _ ht))).trans
        (dr_ride (H.floor_pos hx) (by norm_num)).symm
    rw [← e]
    exact (C.speed.price (m ht)).high C.line.pos

theorem endpoint {x} (hx : (i, x) ∈ H.room.dom) (he : srad x - 3 ≤ 12*mon H.w)
    {z v} (h : Boring (G i) (foot x) (srad x - 3) z v) :
    z 1 = Y i x := by
  obtain ⟨_, _, k, e, g⟩ := C.ray hx he
  have hd := floor_price_sub (H.floor_mem (a := (i, x)) hx) (by zprice []) he
  exact (C.line.ray_unique hd k g h one_in).trans e

theorem target_eq {x} (hx : (i, x) ∈ H.room.dom) (he : srad x - 3 ≤ 12*mon H.w) :
    target (G i) x = Y i x := by
  have h : ∃ z v, Boring (G i) (foot x) (srad x - 3) z v ∧ z 1 = target (G i) x := by
    obtain ⟨_, _, k, _⟩ := C.ray hx he
    unfold target
    let P y := ∃ z v, Boring (G i) (foot x) (srad x - 3) z v ∧ z 1 = y
    exact Classical.epsilon_spec (show ∃ y, P y from ⟨_, _, _, k, rfl⟩)
  obtain ⟨_, _, k, e⟩ := h
  exact e.symm.trans (C.endpoint hx he k)

theorem chute_eq {x} (hx : (i, x) ∈ H.room.dom) (he : srad x - 3 ≤ 11*mon H.w) :
    chute H.w (G i) x = Y i x := by
  have h : srad x - 3 ≤ 12*mon H.w := by linarith only [he, mon_pos H.w]
  change x + fade H.w 12 (srad x) • _ = _
  rw [C.target_eq hx h, fade_one (by linarith only [he]), one_smul, add_sub_cancel]

end Line.Congruence

variable [ElemTheory] [GenericTheory]

theorem Line.chute_cell (L : Line H p G) :
    H.room.Cell (H.w+p) (fun a => chute H.w (G a.1) a.2 - a.2) := by
  obtain ⟨Y, V, C⟩ := L.field
  refine (((rim_fade H.w 12).cell.smul C.space).mono (by rw [zero_add])).congr ?_
  intro a ha
  dsimp only
  rw [chute, add_sub_cancel_left]
  rcases le_total (srad a.2-3) (12*mon H.w) with h|h
  · rw [C.target_eq ha h]
    rfl
  · have e := fade_zero h
    rw [e]
    unfold fade at e
    rw [e, zero_smul, zero_smul]

end Tram

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
