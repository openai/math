module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Ramp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.VistaTop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.Slipstream
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Poses near bridge top

Working with a near-aperture pose, its analytic motion
and location. `Porch`: room to work, and entitlement to
the weather tests.

On sharp profiles we can move between labels and positions;
with `Outlook` descriptions, read off aperture replies and
hence pay label cuts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.Fast

open scoped ZoomCalc.KLinear

open Ultra ZoomCalc

open Silo Stage Lantern Room Room.Zones DSL Stave

open Set Zinc

/-! ## The viewing porch -/

namespace VistaTop
open scoped RealLinear TrigBox

variable [Grain] [Zoom]
variable {i : Track} {q : KV 4}

lemma Outlook.porch (h : Outlook i q) : Porch i q :=
  ⟨by klinear [h.gap], by klinear [h.endpt], fun n => by klinear [h.left n]⟩

lemma Porch.close (h : Porch i q) : |q 2 - K.real (board.hi i)| ≤ 1e-10 := by
  klinear [h.gap, Buoy.pp 1 12 (by decide), Buoy.start]

lemma Porch.viable (h : Porch i q) : board.viable i (q 2) := by
  klinear (expand := [Board.viable,Board.head,Board.foot])
    [h.close, board.depth_gap i 0 0, board.posK 3]

lemma Porch.slab (h : Porch i q) : q ∈ (plate i).slab 0.001 := by
  refine ⟨?_, ?_⟩
  · klinear (expand := [Plate.width]) [board.width i h.viable]
  · klinear (expand := [lap]) [h.endpt]

lemma Porch.inside (h : Porch i q) : q ∈ (plate i).slab 0 :=
  Plate.slab_mono (by norm_num) h.slab

open scoped ZoomCalc.Ferry in
omit [Grain] in
private lemma mild (f : Plate) (r : f.Ready) (t : K) :
    |t| < 0.700001 → |f.latAtK t| ≤ 0.593 ∧ (0.565999 < t → 0.482 ≤ f.latAtK t) := by
  ferry [t] via [Plate.latAt_reads]
  intro t h
  unfold Plate.latAt
  constructor
  · trigbox [r.pitch, show t ∈ Icc (-0.700001) 0.700001 by rlinear [h]]
  · intro k
    trigbox [r.pitch, show t ∈ Icc 0.565999 0.700001 by rlinear [h,k]]

variable {σ ε : K} {m : KV 4 → KV 4}

lemma Porch.band (h : Porch i q) (s : (plate i).Shape σ ε m) :
    |m q 3| ≤ 0.593 ∧ (i ≠ 0 → 0.482 ≤ σ * m q 3) := by
  let t := lapK (K.real (plate i).pitch) (σ * m q 3)
  have k : |t - K.real (plate i).start - q 3| ≤ ε :=
    (s.pos h.inside).near (by decide : (3 : Fin 4) ≠ 1)
  have b := mild (plate i) s.ready t (by klinear (expand := [lap]) [k,h.endpt,s.tiny])
  rw [show (plate i).latAtK t = _ from s.ready.latAt_lapK (s.view h.inside).lat,
      abs_mul,s.sign_abs,one_mul] at b
  exact ⟨b.1, fun n => b.2 (by klinear (expand := [lap]) [k,h.left n,s.tiny])⟩

private lemma roomy (s : (plate i).Shape σ ε m)
    (a : q ∈ (plate i).slab 0) (via : board.viable i (q 2))
    (g : |q 2 - K.real (board.hi i)| ≤ 1e-10) (b : |σ * m q 3| ≤ 0.65) :
    m q 2 ∈ Icc 0.155 0.240004 := by
  have u := Board.berth s a via
  refine ⟨u.mids ?_ b, u.cap⟩
  have k : |(board.plate i).labelK (m q 2) (σ * m q 3) - q 2| ≤ ε :=
    (s.pos a).near (by decide : (2 : Fin 4) ≠ 1)
  klinear (expand := [Board.head]) [k,g,s.tiny]

lemma Porch.room (h : Porch i q) (s : (plate i).Shape σ ε m) :
    m q 2 ∈ Icc 0.155 0.240004 := by
  refine roomy s h.inside h.viable h.close ?_
  rw [abs_mul, s.sign_abs, one_mul]
  exact (h.band s).1.trans (by norm_num)

open Plate (atTime)

omit [Grain] in
lemma update_eq (q : KV 4) (u : K) : Function.update q 3 u = atTime q u := by
  funext j
  fin_cases j <;> rfl

lemma Porch.path [ArcTheory] [IntegrationTheory] (h : Porch i q)
    (s : (plate i).Shape σ ε m)
    (start : |σ * m (atTime q 0) 3| ≤ 0.65)
    {u} (hu : u ∈ uIcc 0 (q 3)) :
    m (Function.update q 3 u) 2 ∈ Icc 0.155 0.240004 := by
  obtain ⟨w,b⟩ := Plate.slab_iff.mp h.inside
  have a := s.ready.range_zero
  have c : u ∈ (plate i).range 0 := uIcc_subset_Icc a b hu
  rw [update_eq]
  refine roomy s (Plate.atTime_mem w c) h.viable h.close ?_
  have k : |σ * m (atTime q (q 3)) 3| ≤ 0.593 := by
    rw [Plate.atTime_self, abs_mul, s.sign_abs, one_mul]
    exact (h.band s).1
  rcases mem_uIcc.mp hu with ⟨l,r⟩|⟨l,r⟩
  · klinear [k,start,s.track_gain w l a c,s.track_gain w r c b,l,r]
  · klinear [k,start,s.track_gain w l b c,s.track_gain w r c a,l,r]

variable [Request] [Design] [Forecast] [Block] [Tube]
variable [ArcTheory] [IntegrationTheory]

lemma Porch.warm (h : Porch i q) {b : Brochure} (L : Locale b) (e v) :
    Lantern.warm (stick i) b e v q := by
  refine ⟨Plate.slab_mono (by norm_num) h.slab, fun u hu => ?_⟩
  refine Icc_subset_Icc (by norm_num) (by norm_num)
    (h.path (L.shape i e v) ?_ hu)
  rw [L.start (Plate.atTime_mem (Plate.slab_iff.mp h.inside).1
    (L.shape i e v).ready.range_zero) rfl]
  rw [abs_mul,abs_mul,(L.shape i e v).sign_abs,one_mul,one_mul]
  exact abs_le.mpr ⟨(by norm_num : -(0.65:K) ≤ 0).trans (L.shape i e v).ready.latK.1,
    (L.shape i e v).ready.latK.2⟩

end VistaTop

namespace VistaTop
variable [Grain] [Zoom] {i : Track} {q r : KV 4}

lemma Outlook.nudge (h : Outlook i q) (k : High 0 (r 2 - q 2)) (j : High 0 (r 3 - q 3)) :
    Porch i r where
  gap := by
    have sm : |r 2 - q 2| < p ^ 12 := by
      rw [p, ← map_pow]
      exact Aeon.tiny k (pow_pos Grain.pos _)
    klinear [sm,h.gap]
  endpt := by
    klinear (expand := [lap]) [h.endpt,Aeon.tiny j (show (0:ℝ) < 0.001 by norm_num)]
  left a := by
    klinear (expand := [lap]) [h.left a,Aeon.tiny j (show (0:ℝ) < 0.001 by norm_num)]

end VistaTop

namespace Aeon
open scoped Buoy

open VistaTop

/-! ## A single day -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Zoom] [Tube]

/-- The finance and coarse geometry we can use throughout the day. -/
structure Coast (dw : ℝ) (μ : K) (b : Brochure) : Prop extends Season dw μ b where
  locale : Locale b
  glow (i : Track) : ∃ w, Glows (stick i) b w
  lit (i : Track) : ∃ t, Lit (stick i) b t
  follows (i : Track) : Follows (stick i) b

variable {dw : ℝ} {μ : K} {b : Brochure} {i : Track} {e : Bool} {v w : K} {q r : KV 4}

namespace Coast
variable (z : Coast dw μ b)
include z

lemma tiny : Tiny b.hall := z.locale.tiny

lemma shape (i e v) : (plate i).Shape (Wing.sign e) (b.hall.d ^ s 280) (run i b e v) :=
  z.locale.shape i e v

lemma spool (h : q ∈ (plate i).slab 0) (e v) :
    Spool b.hall (pin i b e v q).2 (run i b e v q) := by
  have s := z.shape i e v
  have k := s.view h
  exact ⟨⟨z.tiny.s_pos,z.tiny.s_d.trans (z.tiny.d_small.trans (by norm_num))⟩, rfl,
    (s.ready.radiusBox k.lat k.label).trans (by norm_num),
    k.abs.le.trans (by norm_num)⟩

lemma day [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    (i : Track) : LitDay (stick i) dw μ b where
  toSeason := z.toSeason
  glow := z.glow i
  lit := z.lit i
  place {e v _} h := by
    have t := z.spool h e v
    refine ⟨t.R_eq, ?_, ?_⟩
    · change ExactPrice 0 (AxK.srad (pin _ _ _ _ _).2)
      exact ⟨(show Price 0 (4:K) from Price.ofNat 4).of_abs_le (by klinear [t.srad_bounds]),
        ExactPrice.one.low.of_abs_le (by klinear [t.srad_bounds])⟩
    · change Low 0 (AxK.cylrad (pin _ _ _ _ _).2)
      exact (ExactPrice.real (by norm_num : (0.2:ℝ) ≠ 0)).low.of_abs_le
        (by klinear [t.cyl])
  nearby e v _ _ a b _ := ((z.shape i e v).high a b).symm

end Coast

section

variable [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar]
variable [PaidLantern]

lemma tests {π : Province} (hp : π.OK) (i : Track) : Tests π (stick i) :=
  PaidLantern.ok hp _ (board.ready _)

lemma coast [Forecast.Ready] [OrbitalTheory]
    {π : Province} {a : Stagebill} (hp : π.OK) (ha : a.OK π)
    (t : Tiny π.hall) (m : Arch.Markers a) :
    Coast Calendar.dw Calendar.slow a.b := by
  obtain ⟨_, l⟩ := exists_budget a
  exact ⟨season hp ha, locale_of (ha.hall.symm ▸ t) m (fun i => (tests hp i).glows ha),
    fun i => ⟨_,(tests hp i).glows ha⟩, fun i => ⟨_,(tests hp i).lit ha _ l⟩,
    fun i => (OrbitalTheory.orbital hp (tests hp i)).follows ha⟩

end

/-! ## Motion in launch labels -/

variable {P : Drizzle.Profile} {a a' : Heel.Step}

/-- The top depth and retreat only see labels. -/
def crest (i : Track) (b : Brochure) (e : Bool) : Crest where
  D t := topD i b t.1 (dec b.hall.s e (t.2,0))
  E t := topE i b t.1 (dec b.hall.s e (t.2,0))

section
omit [Tube]

lemma crest_d (i b e a) :
    (crest i b e).d a = topD i b a.1 (decode b e a) := rfl
lemma crest_e (i b e a) :
    (crest i b e).e a = topE i b a.1 (decode b e a) := rfl

namespace Season
variable (sd : Season dw μ b)
include sd

lemma crest_D [GenericTheory] [ArcTheory] [IntegrationTheory] (h : Sharp dw μ b P)
    (i : Track) (mv : P.run (unit b e) a a') :
    High P.T ((crest i b e).d a' - (crest i b e).d a) := by
  have m := (run_iff sd.coins.s.ne_zero).mp mv
  rw [crest_d, crest_d]
  by_cases z : i = 0
  · rw [z, topD_eq]
    exact sd.floorD_moves h m
  · rw [mateD _ _ z,mateD _ _ z,sub_sub_sub_cancel_left]
    exact m.start.sub_symm

lemma moist [ArcTheory] (h : Sharp dw μ b P) (i : Track) (e : Bool) (a : Heel.Step) :
    (crest i b e).Moist P (unit b e) a where
  pos := by rw [crest_e]; exact sd.edge_pos i true _ _
  slow mv := by
    rw [crest_e,crest_e]
    by_cases z : i = 0
    · rw [z,topE_eq]
      exact sd.floorE_moves sd.taxed h ((run_iff sd.coins.s.ne_zero).mp mv)
    · rw [mateE _ _ z,mateE _ _ z,sub_self,zero_div]
      exact High.zero
  depth := by
    intro x hx sub
    simp_rw [crest_d]
    have w : Arc (fun t => Aeon.decode b e (x t)) := dec_arc _ _ hx.snd
    by_cases z : i = 0
    · rw [z,topD_eq]
      exact (sd.arc h hx.fst w (fun _ ht =>
        (run_iff sd.coins.s.ne_zero).mp (sub ht))).1
    · simp_rw [mateD _ _ z]
      exact (Arc.const _).sub (w.apply 2)
  width := by
    intro x hx sub
    simp_rw [crest_e]
    by_cases z : i = 0
    · rw [z,topE_eq]
      exact sd.floorE_arc h hx.fst (dec_arc _ _ hx.snd)
        (fun _ ht => (run_iff sd.coins.s.ne_zero).mp (sub ht))
    · simp_rw [mateE _ _ z]; exact Arc.const _

lemma free [GenericTheory] [ArcTheory] [IntegrationTheory] (h : Sharp dw μ b P)
    (fresh : b.slip.age = 0) (cost : Wage.dome ≤ P.T)
    (i : Track) (mv : P.run (unit b e) a a') :
    (crest i b e).follows a a' := by
  have l : Low P.T ((crest i b e).e a) := by
    rw [crest_e]
    exact (sd.edge_low i true _ _).mono ((sd.burden_narrow i).trans
      ((sd.cheap_narrow fresh).trans (le_trans (by unfold Wage.dome; eprice []) cost)))
  refine ((sd.crest_D h i mv).div (l.of_abs_le ?_)).mono (by rw [sub_self])
  klinear [(sd.moist h i e a).pos]

lemma stay (h : Sharp dw μ b P) (k : Outlook i (Aeon.decode b e a))
    (mv : P.run (unit b e) a a') : Porch i (Aeon.decode b e a') :=
  have t := (run_iff sd.coins.s.ne_zero).mp mv
  k.nudge (t.start.mono h.valid.t) (t.aff.mono h.valid.t)

end Season
end

/-! ## From label motion to position motion -/

variable {x y : Pin} {D E : Pin → K}

/-- Depths and widths reading correctly on the porch. -/
def ReadsTop (i : Track) (b : Brochure) (D E : Pin → K) :=
  ∀ e v q, Porch i q →
    D (pin i b e v q) = topD i b v q ∧ E (pin i b e v q) = topE i b v q

lemma LitDay.spot (day : LitDay (stick i) dw μ b)
    (h : Within (stick i) b e a) :
    spot (stick i) b e a = pin i b e a.1 (decode b e a) :=
  Prod.ext rfl (day.pose_eq h)

lemma ReadsTop.spot (h : ReadsTop i b D E) (day : LitDay (stick i) dw μ b)
    (k : Porch i (decode b e a)) :
    D (Aeon.spot (stick i) b e a) = (crest i b e).d a ∧
    E (Aeon.spot (stick i) b e a) = (crest i b e).e a := by
  rw [day.spot k.inside,crest_d,crest_e]
  exact h _ _ _ k

lemma ReadsTop.stamp (h : ReadsTop i b D E) (sd : Season dw μ b)
    (k : VistaTop.pose i b x) :
    Wax.stamp (role i) true b.slip (E x) := by
  obtain ⟨e,q,hq,r⟩ := k
  rw [← r,(h _ _ _ hq.porch).2]
  by_cases t : i = 0
  · subst i
    exact show Low _ _ ∧ _ from
      ⟨sd.edge_low 0 true _ _,fun _ => (sd.edge_high 0 true _ _).price⟩
  · rw [mateE _ _ t,role,ite_eq_right t]
    exact show ExactPrice b.slip.fee.narrow _ from
      ⟨sd.card.stamps.narrow.price,sd.card.stamps.narrow.low⟩

/-- At the pin, regularity of the reply on a motion box. -/
structure OnDeck (i : Track) (b : Brochure) (x : Pin) (D E : Pin → K)
    (P : Drizzle.Profile) : Prop where
  motion (y : Pin) : P.grid.near x y →
    (∃ e v q, Porch i q ∧ pin i b e v q = y) ∧
    High P.T (D y - D x) ∧ High 0 ((E y - E x) / E x)
  hol : Hol D {y | P.grid.near x y} ∧ Hol E {y | P.grid.near x y}

namespace Coast

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable (z : Coast dw μ b)
include z

lemma on_deck [Drizzle.Theory] (pay : Access (stick i) dw μ b P)
    (h : ReadsTop i b D E) (loc : VistaTop.pose i b x) : OnDeck i b x D E P := by
  have day := z.day i
  obtain ⟨e,a,k,r⟩ : ∃ e a, Outlook i (decode b e a) ∧ spot (stick i) b e a = x := by
    obtain ⟨e,q,p,t⟩ := loc
    refine ⟨e, (x.1,enc b.hall.s e q), ?_, ?_⟩
    · rw [z.toSeason.decode]; exact p
    · rw [day.spot,z.toSeason.decode]
      · exact t
      · rw [Within,z.toSeason.decode]; exact p.porch.inside
  subst x
  have trust := day.trust (a := a) (k.porch.warm z.locale e a.1) pay
  have stay {w} := z.toSeason.stay (a' := w) pay.sharp k
  have see := h.spot day k.porch
  have m := z.toSeason.moist pay.sharp i e a
  constructor
  · intro y hy
    obtain ⟨w,mv,r⟩ := trust.bij.surjOn hy
    change spot (stick i) b e w = y at r
    subst y
    have t := h.spot day (stay mv)
    rw [see.1,see.2,t.1,t.2]
    exact ⟨⟨_,_,_,stay mv,(day.spot (stay mv).inside).symm⟩,
      z.toSeason.crest_D pay.sharp _ mv,m.slow mv⟩
  · suffices ∀ y : K → Pin, Arc y →
        (∀ t ∈ delta, P.grid.near (spot (stick i) b e a) (y t)) →
        Arc (fun t => D (y t)) ∧ Arc (fun t => E (y t)) from
      ⟨fun {y} hy u => (this y hy (fun _ h => u h)).1,fun {y} hy u => (this y hy (fun _ h => u h)).2⟩
    intro y hy u
    obtain ⟨w,hw,t⟩ := trust.pull hy u
    have n : MapsTo w delta (P.box (unit b e) a) := fun _ hs => (t _ hs).1
    refine ⟨(m.depth hw n).congr ?_, (m.width hw n).congr ?_⟩
    · intro s hs; beta_reduce; rw [← (t _ hs).2]
      exact (h.spot day (stay (t _ hs).1)).1.symm
    · intro s hs; beta_reduce; rw [← (t _ hs).2]
      exact (h.spot day (stay (t _ hs).1)).2.symm

/-- Even for some larger discs we want precision (not arc claims),
on the same leaf. We can work directly with geometry. -/
lemma dawn (age : b.slip.age = 0) (h : ReadsTop i b D E) (loc : VistaTop.pose i b x)
    {l : ℝ} (hl : 0 ≤ l) (v : y.1 = x.1)
    (dx : High l (y.2 - x.2)) (dr : High l (b.hall.R y.2 - b.hall.R x.2)) :
    High l (D y - D x) ∧ High 0 ((E y - E x) / E x) := by
  obtain ⟨e,q,u,t⟩ := loc
  let m := run i b e x.1
  let a := Bridge.spool b.hall (m q 1) y.2
  have s : Spool b.hall x.2 (m q) := by
    conv => lhs; rw [← t]
    exact z.spool u.porch.inside e x.1
  have k : a ∈ disc l (m q) := by
    refine high_pi_iff.mpr fun j => ?_
    by_cases n : j = 2
    · rw [n,Pi.sub_apply,← s.R_eq]
      exact dr
    refine High.of_abs_le ?_ ((s.shift_lip ?_ j n).trans (le_abs_self _))
    · exact ((Price.ofNat 1000).mul_high (Cart.high_size.mpr dx)).mono (by simp)
    · exact (Plate.tiny (dx.mono hl)).trans (by norm_num)
  let r := (plate i).root m a
  have range : q ∈ (plate i).slab 2e-6 :=
    Plate.slab_mono (by norm_num) u.porch.slab
  have g := z.shape i e x.1
  have near : High l (r-q) := g.root_disc range hl k
  have ok := u.nudge ((near.mono hl).apply 2) ((near.mono hl).apply 3)
  have yy : pin i b e x.1 r = y := by
    have mr : m r = a := (g.root_spec (g.porch_disc range hl k)).2
    refine Prod.ext v.symm (show cart b.hall.s (m r) = _ from ?_)
    rw [mr]; exact s.disc_inv (dx.mono hl)
  have ys := h e x.1 r ok
  have xs := h e x.1 q u.porch
  rw [yy] at ys; rw [t] at xs
  rw [xs.1,xs.2,ys.1,ys.2]
  refine ⟨z.toSeason.edgeD_high i true (by simp) near, ?_⟩
  by_cases n : i = 0
  · rw [n,topE_eq]
    exact z.toSeason.floorE_dawn z.toSeason.taxed age ..
  · rw [mateE _ _ n,mateE _ _ n,sub_self,zero_div]
    exact High.zero

end Coast

/-! ## Looking at the guards -/

section
variable [Screen]

abbrev dressed (i : Track) (b : Brochure) (e : Bool) (v : K) :=
  dress b.hall.s e (veil i b e v) (lamp i b e v)

lemma mark_reads [Peaks] (blue : Blue i b)
    (good : Veil.Good (plate i) e (lamp i b e a.1) (veil i b e a.1))
    (h : Porch i (decode b e a)) (short : Bool) :
    Marks (crest i b e) b (dressed i b e) short a := by
  let u := veil i b e a.1
  let q := decode b e a
  have flat {α} (r : α ∈ Veil.levels) : u.P α q = u.L α q := by
    have t : u.G α q = 1 := (blue.paint e a.1 q h α r).1
    rw [Veil.P,t,mul_one]
  have dye {α} (r : α ∈ Veil.levels) : u.P α q = (crest i b e).dye a α :=
    (flat r).trans (blue.paint e a.1 q h α r).2
  have dial_eq : u.dial q = dial b a := blue.dial e a.1 q h
  exact {
    ink := by
      change Bright (u.P 42 q) → u.P 41 q = 1
      have l : 41 ∈ Veil.levels := by constructor <;> norm_num
      have m : 42 ∈ Veil.levels := by constructor <;> norm_num
      rw [flat l,flat m]
      intro t
      exact good.L.nested l m (by norm_num) (Glint.lit t)
    haze := dye (by constructor <;> norm_num)
    mark := dye (by constructor <;> norm_num)
    light := dye (by constructor <;> norm_num)
    canvas := dye (by constructor <;> norm_num)
    shine := by
      have r : 43 ∈ Veil.levels := by constructor <;> norm_num
      change u.L 43 (along q 0) = _
      exact (good.label r q 0).trans ((flat r).symm.trans (dye r))
    hinge := congrArg shutter dial_eq
    plus := congrArg forward dial_eq
    minus := congrArg backward dial_eq }

end

/-! ## Looking at the reply -/

open Wax

def flash (f : Reply) (P : Panel) (d : Bool) (x : Pin) : K :=
  if f.tag = some P then min 1 (max 0 (2 - |f.D d x| / p^20)) else 0

section
omit [Request] [Design] [Forecast] [Block] [Tube]

lemma flash_motion (f : Reply) (P : Panel) (d : Bool)
    (h : High 0 (f.D d y - f.D d x)) :
    High 0 (flash f P d y - flash f P d x) := by
  unfold flash
  split
  · have low : Low 0 (p^20) := by
      rw [Zinc.p,← map_pow]
      exact (ExactPrice.real (pow_ne_zero _ Grain.pos.ne')).low
    have u := h.of_abs_le (abs_abs_sub_abs_le_abs_sub ..)
    have v := (u.div low).mono (show (0:ℝ) ≤ 0-0 by simp)
    rw [sub_div] at v
    exact v.of_abs_le (by klinear)
  · simp
end

variable [PiecerAll] {c : Coupon} {Q : Query} {f : Reply}

lemma shine (look : Look i c Q f) (tag : f.tag = topPanel (role i))
    (P : Panel) (d : Bool)
    (ok : ∃ e v q, Porch i q ∧ pin i (c.day d) e v q = y) :
    eye c (idx i) P d y = flash f P d y ∧
    (0.3 ≤ eye c (idx i) P d y →
      f.tag = some P ∧
      (glimpse c (idx i) P d y).depth y.2 = f.D d y ∧
      (glimpse c (idx i) P d y).retreat y.2 = f.E d y) := by
  obtain ⟨e,v,q,h,rfl⟩ := ok
  have l := look.glimpse d e v q P h
  have t : eye c (idx i) P d (pin i (c.day d) e v q) = _ := l.1
  refine ⟨?_,fun k => ⟨?_,l.2 k⟩⟩
  · rw [flash,tag,(look.depth _ _ _ _ h).1]; exact t
  · rw [tag]
    by_contra n
    rw [t,ite_eq_right n] at k
    norm_num at k

lemma gleam [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    [Drizzle.Theory] [Peaks] {s₀ : Seal}
    (z : ∀ d, Coast c.dw μ (c.day d)) (w : Weathered (stick i) c μ)
    (win : windward s₀) (earned : s₀.earned c μ) {P : Panel} (facing : s₀.panel = some P)
    (look : Look i c Q f) (tag : f.tag = topPanel (role i))
    (crown : Q.x.2 ∈ Panel.crown c.y.hall → role i = .bridge) :
    Gleam s₀ c μ (idx i) P Q.x f := by
  have read (d) : ReadsTop i (c.day d) (f.D d) (f.E d) := look.depth d
  have deck d := (z d).on_deck (w.upper win earned d) (read d) (look.pose d)
  have ctr (d) : eye c (idx i) P d Q.x = flash f P d Q.x := by
    obtain ⟨_,_,h,r⟩ := look.pose d
    exact (shine look tag P d ⟨_,_,_,h.porch,r⟩).1
  refine {
    crown := crown
    stamps d := by
      rw [win.top facing]
      exact (read d).stamp (z d).toSeason (look.pose d)
    ride := ?_
    patch := by rw [demand_grid]; exact fun _ d => (deck d).hol
    light := ?_
    depth := by
      rw [demand_grid]
      exact fun d y k => (shine look tag P d ((deck d).motion y k).1).2
    normal := fun d => look.normal d P
    dawn := fun _ a _ _ => (z false).dawn a (read false) (look.pose false) (by positivity)
  }
  · rw [demand_grid]
    intro d y k
    have m := (deck d).motion y k
    rw [(shine look tag P d m.1).1,ctr]
    exact ⟨m.2.1.mono (win.cost w.first _),m.2.2,
      flash_motion f P d (m.2.1.mono (w.upper win earned d).sharp.valid.t)⟩
  · intro e d h
    rw [ctr,flash,ite_eq_left e]
    have t : Tiny c.y.hall := (z false).tiny
    have n : |f.D d Q.x| / p^20 ≤ 1 := by
      rw [div_le_iff₀ (pow_pos p_pos _),one_mul]
      buoy t [h]
    klinear [n]

end Aeon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
