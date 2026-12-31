module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSaint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.AeonCoast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.Squall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetKnife

/-!
# Riding through a charged region

* Sorting charges, high replies, motion and paint payment.
* Keeping the crown against the downwind flow at bridge tops.
* Criteria for transversality on charged labels.
* Equatorial incidence and collar routing.

With the trajectory and cost information taken for granted
(`Horizon`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Buoy ZoomCalc.KLinear TrigBox

open scoped ZoomCalc.Fast

section

open Ultra ZoomCalc

open Silo Stage Lantern Room Room.Zones DSL Stave

open VistaTop Zinc Wax

variable [Request] [Design] [Forecast] [Block] [Grain] [Zoom] [Tube]

namespace Coast

variable {dw : ℝ} {μ : K} {b : Brochure} (z : Coast dw μ b)
variable {i : Track} {q : KV 4}
include z

lemma fleck : Fleck b.hall.d := ⟨z.tiny.d_pos,z.tiny.d_small⟩

lemma haven (h : q ∈ (plate i).slab 0) (e v) :
    Haven b.hall (run i b e v q) :=
  have r := (z.spool h e v).range
  ⟨z.tiny.s_pos.ne', (le_trans (by norm_num) r.1), r.2.trans (by norm_num),
    (z.shape i e v).latitude h⟩

variable [AxK.Theory]

lemma crown_zero {x : Pin} (k : VistaTop.pose i b x) (c : x.2 ∈ Panel.crown b.hall) :
    i = 0 := by
  obtain ⟨e,q,u,r⟩ := k
  rw [← r] at c
  have n := (z.haven u.porch.inside e x.1).near z.fleck c
  by_contra t
  have s := z.shape i e x.1
  have l : |Wing.sign e * run i b e x.1 q 3| ≤ 4 * b.hall.d ^ ADS.s 270 := by
    rwa [abs_mul,s.sign_abs,one_mul]
  buoy z.tiny [l,(u.porch.band s).2 t]

end Coast

variable [Peaks] [PiecerAll] [Iron] [Screen]

/-- The year(s), as viewed from the bridge. -/
structure Horizon (c : Coupon) (μ : K) : Prop where
  coast (d) : Coast c.dw μ (c.day d)
  weather (i : Track) : Weathered (stick i) c μ
  year (i : Track) (d) : ∃ w, Veil.Year i (stick i) (c.day d) w
  view : View c
  rich : Rich c

variable {c : Coupon} {μ : K} {i : Track} {d e : Bool} {v : K} {q : KV 4}
variable {s₀ : Seal} {x : Pin}

namespace Horizon
variable (H : Horizon c μ)
include H

lemma hall (d) : (c.day d).hall = c.y.hall := (H.weather 0).hall d

lemma good (i d e v) :
    Veil.Good (plate i) e (lamp i (c.day d) e v) (veil i (c.day d) e v) :=
  let ⟨_,u⟩ := H.year i d
  u.good e v

lemma inside {α} (l : α ∈ Veil.levels) (p : 0 < (veil i (c.day d) e v).P α q) :
    q ∈ (plate i).slab 0 :=
  Plate.slab_mono (by norm_num) ((H.good i d e v).slab l p)

variable [AxK.Theory]

lemma outlook (k : windward s₀ ∨ s₀ = .opening)
    (pr : 0 < (veil i (c.day d) e v).P 42 q)
    (h : s₀.charge c (pin i (c.day d) e v q)) : Outlook i q := by
  have haven := (H.coast d).haven (H.inside (by constructor <;> norm_num) pr) e v
  refine (H.view.blue i d).high e v q pr ?_
  have tny := (H.coast d).tiny
  rcases k with k|rfl
  · have a : crown c.y.hall (pin i (c.day d) e v q).2 := (k.location h).2.2
    rw [← H.hall d] at a
    unfold crown at a
    have t : cut (pin i (c.day d) e v q).2 =
        Zinc.peak (pin i (c.day d) e v q).2 - p^30 := haven.cut
    unfold high
    unfold gamma at a
    buoy tny [t,a]
  · have a := h.2.resolve_left haven.hood
    rw [← H.hall d] at a
    have t : Peaks.peakK (ray (pin i (c.day d) e v q).2 3) =
        Zinc.peak (pin i (c.day d) e v q).2 := haven.peak
    unfold high
    buoy tny [t,a]

lemma classify (chooses : s₀.chooses (role i))
    (pr : 0 < (veil i (c.day d) e v).P 42 q)
    (h : s₀.charge c (pin i (c.day d) e v q)) : windward s₀ ∨ s₀ = .opening := by
  have haven := (H.coast d).haven (H.inside (by constructor <;> norm_num) pr) e v
  cases s₀ with
  | wide | upper | roost => left; trivial
  | opening => right; rfl
  | cap | porch => exact (haven.hood h.2).elim
  | floor | lower =>
    unfold role at chooses
    split at chooses <;> contradiction

/-! ## Downwind -/

/-- Focus the downwind test at the two ends. At each end of the
swing we have enough loaded geometry to that high level. -/
lemma lock (pr : 0 < (veil 0 (c.day d) e v).P 42 q)
    (h : roostReady c (idx 0) d (pin 0 (c.day d) e v q)) :
    Outlook 0 q ∧
      |Peaks.peakK (ray (pin 0 (c.day d) e v q).2 3) -
        (c.day d).hall.R (pin 0 (c.day d) e v q).2| ≤
        (c.day d).hall.d ^ s 271.7 := by
  have u := H.outlook (Or.inl (show windward .wide from trivial)) pr h.1
  have k := H.rich.located h.2.1.valid d false _ (Or.inr h.2.2.1)
  have haven := (H.coast d).haven u.porch.inside e v
  have t : Peaks.peakK (ray (pin 0 (c.day d) e v q).2 3) =
      Zinc.peak (pin 0 (c.day d) e v q).2 := haven.peak
  rw [H.hall]
  exact ⟨u, by klinear [t,h.2.2.2,k.top (by decide)]⟩

lemma swing_end [ArcTheory] [IntegrationTheory] [Peaks.OK] [Mounts] {r : KV 4}
    (start : roostReady c (idx 0) d (pin 0 (c.day d) e v q))
    (finish : roostReady c (idx 0) d (pin 0 (c.day d) e v r))
    (pr : 0 < (veil 0 (c.day d) e v).P 42 q)
    (last : 0 < (veil 0 (c.day d) e v).P 42 r)
    (same : r = Function.update q 3 (r 3))
    (orient : (q 3 ≤ r 3 ∧ 0 < (veil 0 (c.day d) e v).dial q) ∨
      (r 3 ≤ q 3 ∧ (veil 0 (c.day d) e v).dial q < 1))
    (tail : (pin 0 (c.day d) e v r).2 ∈ Panel.crown c.y.hall) :
    (pin 0 (c.day d) e v q).2 ∈ Panel.crown c.y.hall := by
  obtain ⟨u,b⟩ := H.lock pr start
  have u' := (H.lock last finish).1
  have Q := u.porch.inside
  have R := u'.porch.inside
  have z := H.coast d
  have e₀ := z.haven Q e v
  have e₁ := z.haven R e v
  have g := z.shape 0 e v
  rw [← H.hall d] at tail ⊢
  refine e₀.finish z.fleck b (Wallet.peak_le _) ?_
  refine sways (s₀ := q 3) z.fleck e₀.lat e₁.lat g.sign ?_ ?_ (e₁.crown_iff.mp tail).1
  · rw [← board.plate_zero]
    exact (g.pos Q).near (by decide : (3 : Fin 4) ≠ 1)
  · rw [(H.view.blue _ _).dial _ _ _ u.porch] at orient
    obtain ⟨w,a⟩ := Plate.slab_iff.mp Q
    have a' := (Plate.slab_iff.mp R).2
    rw [VistaTop.update_eq] at same
    rcases orient with ⟨l,h⟩|⟨l,h⟩
    · have t := g.track_gain w l a a'
      rw [Plate.atTime_self,← same] at t
      exact .inl ⟨h,by klinear [t,l]⟩
    · have t := g.track_gain w l a' a
      rw [Plate.atTime_self,← same] at t
      exact .inr ⟨h,by klinear [t,l]⟩

lemma downwind [ArcTheory] [IntegrationTheory] [Peaks.OK] [Mounts] (w)
    (k : Zinc.Step c (idx 0) w) (swing : w.swing)
    (ready : ∀ t ∈ Set.Icc 0 w.length, roostReady c (idx 0) w.day (w.trace t))
    (tail : (w.trace w.length).2 ∈ Panel.crown c.y.hall) :
    (w.trace 0).2 ∈ Panel.crown c.y.hall := by
  obtain ⟨e,q,r,t,y,u,v,a,b⟩ := H.view.pair.swing k swing
  rw [← t]; rw [← y] at tail
  refine H.swing_end ?_ ?_ u v a b tail
  · rw [t]; exact ready 0 ⟨le_rfl,k.length.le⟩
  · rw [y]; exact ready _ ⟨k.length.le,le_rfl⟩

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] [Drizzle.Theory]

lemma polished [Peaks.OK] [Mounts] (i : Track) : Polished c μ (idx i) where
  lid := H.view.lid i
  gleam s₀ earned P e x charge due := by
    have k := (H.rich.slot due.valid).high due rfl
    have top : Top c.y.hall (s₀.query x) := by
      rcases due.anchor.high rfl with t|⟨_,a⟩
      · exact t
      · have r : role i = .wall ∨ role i = .pole := k.polar_only a
        unfold role at r
        split at r <;> rcases r with z|z <;> cases z
    have win : windward s₀ := by
      cases s₀ with
      | wide | upper | roost => trivial
      | lower => exact (charge.2.2.1 top).elim
      | _ => cases e
    have look := H.view.look _ _ due rfl top
    refine Aeon.gleam H.coast (H.weather i) win earned e look (k.top top).2 ?_
    intro t
    have zero := (H.coast false).crown_zero (look.pose false) t
    rw [zero]; rfl
  downwind _ r := by
    change role i = .bridge at r
    have z : i = 0 := by simpa [role] using r
    subst i
    exact H.downwind

/-! ## The ride at luminous poses -/

omit [Drizzle.Theory] in
lemma stance (a : Heel.Step) (h : Within (stick i) (c.day d) e a) :
    (dressed i (c.day d) e a.1).win.pos a.2 = pose (stick i) (c.day d) e a :=
  (((H.coast d).day i).win h : _)

lemma ride {r : Gear} (earned : s₀.earned c μ) (chooses : s₀.chooses (role i))
    (F : Painted (stick i) c.dw (c.day d) e r (dressed i (c.day d) e))
    (hop : ∀ v, Hop c (idx i) d v (dressed i (c.day d) e v))
    (short : Bool) :
    ∃ skid, Ride s₀ c μ (idx i) d r short (dressed i (c.day d) e) skid := by
  have z := H.coast d
  have day := z.day i
  refine ⟨_,F.ride (m := crest i (c.day d) e) day ?_ ?_⟩
  · intro a lit
    have pr : 0 < (veil i (c.day d) e a.1).P 42.4 (decode (c.day d) e a) := Glint.lit lit
    exact H.inside (by constructor <;> norm_num) pr
  intro a lit charge
  have pr : 0 < (veil i (c.day d) e a.1).P 42 (decode (c.day d) e a) := Glint.lit lit
  have slab : Within (stick i) (c.day d) e a :=
    H.inside (by constructor <;> norm_num) pr
  have p : Heel.pin (charts (dressed i (c.day d) e)) a =
      spot (stick i) (c.day d) e a :=
    Prod.ext rfl (H.stance a slab)
  rw [p] at charge
  have ch := charge
  rw [day.spot slab] at ch
  have k := H.classify chooses pr ch
  have out := H.outlook k pr ch
  have W := H.weather i
  have pay := W.access k earned d
  have sd := z.toSeason
  refine ⟨out.porch.warm z.locale e a.1,pay,sd.moist pay.sharp i e a,?_,?_,?_⟩
  · intro w mv
    exact mark_reads (H.view.blue i d) (H.good i d e w.1) (sd.stay pay.sharp out mv) short
  · intro n w mv
    rcases k with k|rfl
    · exact (n k.exposed).elim
    · have f : c.Fresh := earned
      have age : (c.day d).slip.age = 0 := by rw [W.solo f.solo]; exact f.age
      exact sd.free pay.sharp age le_rfl i mv
  intro exp
  have u : windward s₀ := k.resolve_right (by rintro rfl; cases exp)
  obtain ⟨anchor,top⟩ := u.location charge
  let x := spot (stick i) (c.day d) e a
  have due : Due c (s₀.query x) (idx i) := by
    refine ⟨(hop 0).valid,?_,anchor,?_⟩
    · rw [top.1]
      change ((role i).rank.val : ℤ) ≤ _
      unfold role
      split <;> decide
    · refine ⟨_,Or.inl rfl,d,.inr (.inr ?_)⟩
      change (Iron.get c (idx i)).flag d (spot _ _ _ _)
      rw [← p]
      exact (hop a.1).flag (.inr (.inr ⟨short,Glint.lit lit⟩))
  intro _ _ w mv
  exact ReadsTop.spot ((H.view.look i _ due rfl top).depth d) day (sd.stay pay.sharp out mv)

end Horizon

end

section
open Ultra ZoomCalc

/-! ## Sight -/

variable [Zoom]

open scoped ZoomCalc.Ferry in
private lemma central {f : Plate} (h : f.Ready) (y : K) (b : |y| < 0.01) :
    0.999 ≤ K.cos y ^ 2 ∧
    1.151 ≤ lapRateK (K.real f.pitch) y := by
  have bb : |y| < 0.97 := by klinear [b]
  revert b
  ferry [y] via [Plate.Ready.rate_reads]
  · intro y a
    unfold lapRate
    constructor <;> trigbox [h.pitch, abs_le.mp a.le]
  all_goals assumption

open Plate ZoomCalc.Cart

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

open scoped ZoomCalc.Ferry in
private lemma passing {f : Plate} {σ ε : K} {m : KV 4 → KV 4}
    (h : f.Shape σ ε m) {q} (range : q ∈ f.slab 2e-6)
    (small : |m q 3| < 0.01) {s : K} (hs : |s| ≤ 1e-6) :
    Passing (bodily s (heading m q)) := by
  let w := heading m q
  let y := σ * m q 3
  have lat : |y| < 0.01 := by rwa [show |y| = _ from abs_mul ..,h.sign_abs,one_mul]
  have a : q ∈ f.slab 0 := slab_mono (by norm_num) range
  have l : f.Line σ ε q (m q) w := h.line a
  have inp (i) : |forwardV i| ≤ (1 : K) := by
    fin_cases i
    all_goals first | exact (show |(0:K)| ≤ 1 by norm_num) | exact (show |(1:K)| ≤ 1 by norm_num)
  constructor
  · change |w 0| ∈ _
    have r : K.sqrt 27 ∈ Set.Icc (5.195:K) 5.198 := by
      ferry []
      constructor <;> trigbox []
    have b : |σ * K.sqrt 27| ∈ Set.Icc 5.195 5.198 := by
      rwa [abs_mul,h.sign_abs,one_mul,abs_of_nonneg (K.sqrt_nonneg _)]
    klinear [l.time,h.tiny,b]
  · change |w 1| ≤ _
    have c := (central h.ready _ small).1
    have t : |σ * K.real f.pitch / K.cos (m q 3)^2| ≤ 0.509 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (K.cos (m q 3))), abs_mul,h.sign_abs,one_mul,
        div_le_iff₀ (by klinear [c])]
      klinear [h.ready.pitch,c]
    klinear [t,l.pitch,h.tiny]
  · change |s * w 2| ≤ _
    have b : size w ≤ 300 * size forwardV := h.diff_le range _
    have n : |w 2| ≤ 300 := by klinear [entry w 2, b,by_entries inp]
    rw [abs_mul]
    exact (mul_le_mul hs n (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · change |w 3| ≤ _
    have n := (central h.ready y lat).2
    have t : |lapRateK (K.real f.pitch) y * (σ * w 3) - 1| ≤ ε :=
      (h.rate a inp).near (by decide : (3:Fin 4) ≠ 1)
    have z : 0 ≤ σ * w 3 := by klinear [l.pace]
    rw [← one_mul |w 3|,← h.sign_abs,← abs_mul,abs_of_nonneg z]
    klinear [mul_le_mul_of_nonneg_right n z,t,h.tiny]

open Wax Zinc Silo Stage Lantern Room DSL Stave
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Peaks] [PiecerAll] [Iron] [Screen]
variable {c : Coupon} {μ : K} {d e : Bool} {v : K} {q : KV 4} {l : Coord K}

namespace Horizon

variable (H : Horizon c μ)
include H

section
omit [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma mast (lit : Bright ((dressed 0 (c.day d) e v).flag l)) :
    decode (c.day d) e (v,l) ∈ (plate 0).slab 2e-6 :=
  Plate.slab_mono (by norm_num)
    ((H.good 0 d e v).slab (by constructor <;> norm_num : (42:ℝ) ∈ Veil.levels) (Glint.lit lit))

lemma launch (slab : decode (c.day d) e (v,l) ∈ (plate 0).slab 0) :
    (dressed 0 (c.day d) e v).win.pos l =
      (pin 0 (c.day d) e v (decode (c.day d) e (v,l))).2 := by
  obtain ⟨_,g⟩ := (H.coast d).glow 0
  have t := g.pos slab e v
  rw [(H.coast d).toSeason.enc] at t
  exact t

lemma rises (lit : Bright ((dressed 0 (c.day d) e v).flag l)) (e' : Bool) :
    ∃ l', (dressed 0 (c.day d) e' v).win.pos l' = (dressed 0 (c.day d) e v).win.pos l ∧
      Bright ((dressed 0 (c.day d) e' v).flag l') := by
  have o : e' = e ∨ e' = !e := by cases e <;> cases e' <;> simp
  rcases o with rfl|rfl
  · exact ⟨_,rfl,lit⟩
  let q := decode (c.day d) e (v,l)
  let l' := enc (c.day d).hall.s (!e) (back q)
  have ed : decode (c.day d) (!e) (v,l') = back q := (H.coast d).toSeason.decode ..
  have eq : (stick 0).plate = Plate.eq := board.plate_zero
  have lit' : Bright ((dressed 0 (c.day d) (!e) v).flag l') := by
    change Bright ((veil 0 (c.day d) (!e) v).P 42 (decode (c.day d) (!e) (v,l')))
    obtain ⟨_,t⟩ := H.year 0 d
    rw [ed,t.opposite eq (by constructor <;> norm_num)]
    exact lit
  refine ⟨l', ?_, lit'⟩
  have s : q ∈ (plate 0).slab 0 := slab_mono (by norm_num) (H.mast lit)
  rw [H.launch (slab_mono (by norm_num) (H.mast lit')),ed,H.launch s]
  obtain ⟨_,g⟩ := (H.coast d).glow 0
  have r := (g.opposite eq v).run (show q ∈ Plate.eq.slab 0 from board.plate_zero ▸ s) e
  exact congrArg (cart (c.day d).hall.s) r

end

variable [AxK.Theory]

lemma looks
    (health : ∀ v' x, Wholesome 1e-7 ((c.day d).nom v' x))
    {x : KV 4} (loc : (dressed 0 (c.day d) e v).win.pos l = x)
    (lit : Bright ((dressed 0 (c.day d) e v).flag l))
    (charge : Seal.roost.charge c (v,x))
    {p : KV 4} (hp : Price 0 p) (ask : Coupon.ask x p) :
    let f := dressed 0 (c.day d) e v
    ExactPrice 0 (p ⬝ᵥ f.guide.heading l) ∧
    ExactPrice 0 (p ⬝ᵥ ((f.guide.g x)⁻¹ *ᵥ f.grad l)) := by
  intro f
  have z := H.coast d
  let b := c.day d
  let m := run 0 b e v
  let q := decode b e (v,l)
  have range := H.mast lit
  have slab : q ∈ (plate 0).slab 0 := slab_mono (by norm_num) range
  have haven := z.haven slab e v
  rw [H.launch slab] at loc
  have X : cart b.hall.s (m q) = x := loc
  have small : |m q 3| < 0.01 := by
    have r : cart (c.day d).hall.s (m q) ∈ Panel.crown (c.day d).hall := by
      rw [X,H.hall]; exact charge.2.2.2
    have t : |m q 3| ≤ 4 * (c.day d).hall.d ^ s 270 := haven.near z.fleck r
    klinear [t,z.fleck.hair 270]
  have w : Passing (bodily (c.day d).hall.s (heading m q)) :=
    passing (z.shape 0 e v) range small (by klinear [z.tiny.s_pos,z.tiny.s_d,z.tiny.d_small])
  refine w.looks haven.air ?_ hp ?_ ?_ ?_
  · have t := (z.follows 0).speed slab e v
    dsimp only at t
    rw [z.toSeason.enc] at t
    exact t
  · change Coupon.ask (cart _ _) _
    rw [X]; exact ask
  · obtain ⟨_,g⟩ := z.glow 0
    have eq : f.guide.g = _ := g.metric e v
    rw [eq]; exact health ..
  · obtain ⟨_,u⟩ := z.lit 0
    have s : Within (stick 0) (c.day d) e (v,l) := slab
    obtain ⟨_,t⟩ := s.bright z.toSeason (u e)
    have loc' := (z.follows 0).position slab e v
    dsimp only at loc'
    rw [z.toSeason.enc] at loc'
    have y : f.guide.Z l = x := loc'.trans X
    rw [← y]
    exact t.symbol.trans (by
      rw [map_pow]
      have k : (Zinc.p:K) ^ 20 ≤ 1e-20 := by klinear [Buoy.pp 1 20 (by decide),Buoy.start]
      exact k)

end Horizon
end

open Ultra ZoomCalc

open Silo Stage Lantern Room Room.Zones
open VistaTop Zinc Wax Wind RSky

variable [Request] [Design] [Forecast] [Block] [Grain] [Zoom] [Tube]

abbrev levy (b : Brochure) := tax b.slip.width.past
abbrev wind (c : Coupon) (μ τ : K) := vane (stick 0) c μ τ (levy c.z)

variable [Peaks] [PiecerAll] [Iron] [Screen]

namespace Horizon

variable {c : Coupon} {μ τ : K}
variable (H : Horizon c μ)
include H

/-! ## Equatorial incidence and collar routing -/

lemma point (d z) : c.point z = cart (c.day d).hall.s z := by
  rw [H.hall]
  unfold Coupon.point cart
  congr 1
  funext i
  fin_cases i <;> rfl

lemma sense (d e v q) (k : Porch 0 q ∨ Nook q) :
    sensed c (idx 0) d v (run 0 (c.day d) e v q) =
      score (c.day d) (levy (c.day d)) v q := by
  unfold sensed
  rw [H.point d]
  exact H.view.pair.sensor d e v q k

variable [AxK.Theory] [Peaks.OK]

open scoped ZoomCalc.Ferry in
lemma high_pose {d z v}
    (r : z 2 ∈ Set.Icc (0.24 - (c.day d).hall.d ^ s 273) 1.3)
    (lat : |z 3| ≤ 1.52)
    (read : -60 ≤ sensed c (idx 0) d v z) :
    ∃ e q,
      let y := run 0 (c.day d) e v q
      Outlook 0 q ∧ cart (c.day d).hall.s y = c.point z ∧
        y 2 = z 2 ∧ y 3 = z 3 := by
  let h := (c.day d).hall
  have t := (H.coast d).tiny
  have dom : physical h.s z ∈ AxK.polarDom := by
    have n : 0 ≤ z 2 := by buoy t [r]
    exact ⟨add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg t.s_pos.le n),
      lat.trans_lt ((by norm_num : (1.52:K)<1.53).trans_le (by ferry []; trigbox []; norm_num))⟩
  have R : (c.day d).hall.R (c.point z) = z 2 := by
    rw [H.point d,R_eq,cart,AxK.srad_polar dom]
    change (3 + _ - 3) / _ = _
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ t.s_pos.ne']
  have high : high (c.day d) (v,c.point z) := by
    unfold high
    dsimp only
    rw [R]
    have b : Zinc.peak (c.point z) ≤ 0.24 := Wallet.peak_le _
    buoy t [r,b]
  obtain ⟨e,q,out,loc⟩ := H.view.pair.high _ _ read high
  have m := (H.coast d).spool out.porch.inside e v
  refine ⟨e,q,out,congrArg Prod.snd loc, ?_⟩
  rw [← m.R_eq,← m.lat,loc]
  refine ⟨R,?_⟩
  rw [H.point d]
  exact AxK.latitude_polar dom

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma signal (d) :
    Signal (stick 0) c.dw μ (c.day d) (levy (c.day d)) (sensed c (idx 0) d) := by
  have z := H.coast d
  refine ⟨z.day 0, board.plate_zero,z.fleck,z.tiny.m_eq,z.toSeason.taxed, ?_, ?_, ?_⟩
  · intro x h v
    have k := z.shape 0 false v
    rw [plate,board.plate_zero] at k
    exact k.root_spec ⟨h.1,Plate.slab_mono (by norm_num) h.2⟩
  · intro q n v
    exact H.sense d false v q (.inr n)
  · intro x v r y read
    obtain ⟨e,q,o,loc,a,b⟩ := H.high_pose r y read
    refine ⟨e,q,board.plate_zero ▸ o.porch.inside, a,b,?_⟩
    unfold sensed
    rw [← loc]
    exact H.view.pair.sensor d e v q (.inl o.porch)

lemma bank {z} (h : (wind c μ τ).Collar z) (v) :
    Bank (stick 0) c.z v z ∧ Porch 0 (foot (stick 0) c.z v z) := by
  have S : Bank (stick 0) c.z v z :=
    (H.signal true).bank (congrArg Hall.d (H.hall true).symm) h v
  refine ⟨S, ?_⟩
  have t : Tiny c.z.hall := (H.coast true).tiny
  refine ⟨?_,?_,fun n => (n rfl).elim⟩
  · rw [board.hi_zero]
    buoy t [S.porch.1]
  · rw [VistaTop.lap,plate,board.plate_zero,Plate.eq_start,map_zero,zero_add]
    klinear [S.aff]

/-- A porch of the collar reads off this same equatorial depth. -/
lemma depth {f : Reply} {Q} (k : Look 0 c Q f) {z}
    (h : (wind c μ τ).Collar z) (v) :
    f.D true (v,c.point z) = (wind c μ τ).q v z ∧
    f.E true (v,c.point z) =
      floorE c.z (levy c.z) v (foot (stick 0) c.z v z) := by
  obtain ⟨S,porch⟩ := H.bank h v
  have loc : pin 0 (c.day true) false v (foot (stick 0) c.z v z) = (v,c.point z) := by
    rw [H.point true,pin]
    exact congrArg (fun y => (v,cart (c.day true).hall.s y)) S.run
  rw [← loc]
  exact k.depth true false v _ porch

abbrev Sweep (c : Coupon) (μ : K) :=
  Lookout (stick 0) c μ (levy c.y) (levy c.z)
    (sensed c (idx 0) false) (sensed c (idx 0) true)

lemma sweep (k : Evolving c.dw μ c.y c.z)
    (a : Abides (stick 0) c.y c.z) :
    Sweep c μ :=
  ⟨H.signal false,H.signal true,congrArg Hall.d (H.hall true).symm,k,a⟩

lemma beam (k : Sweep c μ) (only : ∀ X, bridge X ↔ X = idx 0) (τ) :
    Beam c (wind c μ τ) where
  needed slot h := ((only _).mp slot).symm ▸ k.needed h
  early slot h := ((only _).mp slot).symm ▸ k.early h
  safe slot h := ((only _).mp slot).symm ▸ k.safe h
  awash h := ⟨_,(only _).mpr rfl,k.awash h⟩
  collar {X v z} slot _ collar charge due := by
    obtain rfl := (only _).mp slot
    have look := H.view.look _ _ due rfl ((show windward .roost from trivial).location charge).2
    exact ⟨fun _ _ h => (H.depth look h _).1, fun h =>
      by rw [(H.depth look collar v).2]; exact k.pays h⟩

lemma spinning [Drizzle.Theory] (k : Sweep c μ) (upper : c.Upper μ)
    (az : ∀ j, IntK j → ∀ v, Sym.Az c.z v v (j*τ) 0) :
    Spinning (stick 0) c μ τ (levy c.z) where
  bank v _ h := (H.bank h v).1
  wage := breezy board.plate_zero k.right.toLitDay ((H.weather 0).sun upper true) <| by
    intro v _ h
    obtain ⟨s,u⟩ := H.bank h v
    exact ⟨s,u.warm (H.coast true).locale false v⟩
  periods {j l} hj hl v q h := by
    have eq (t z r) : shift t z r = shift t 0 (shift 0 z r) := by simp [shift]
    have f : Follows (stick 0) c.z := (H.coast true).follows 0
    have eq0 : (stick 0).plate = .eq := board.plate_zero
    have s : q ∈ (stick 0).plate.slab 0 := eq0.symm ▸ h
    rw [eq, f.az (az _ hj _), f.az (f.deck _ hl) false s, ← eq]
    exact s
  pos := k.right.tax.pos
  exact_price := k.surcharge

end Horizon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon
