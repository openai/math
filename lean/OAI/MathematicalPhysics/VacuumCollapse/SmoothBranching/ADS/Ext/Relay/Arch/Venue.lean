module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Blue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSoft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Running the arch

A venue provides all the services of the arch and runs the
illumination, given admissible years with appropriate fees.
We give some convenient access to these results, and show
how they verify the solo requirements and simple symmetry
requirements of a relay piece. The geometric estimates and
more elaborate symmetry and crossing properties will come later.

* The setup: Matinee and Playback for renderings and symmetry;
  Theatre and Service for geometry.
* Using a take: offers made by a Venue. House is our contract.
* Booking and unpacking the piece, as a Guest.
* Seeing: quantitative facts about margins and depth, and getting
  to the actual running waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open Ultra Set ZoomCalc Geod DSL Silo

namespace Matinee

/-! ## The factor: a thousandth root -/

private theorem factorR {h : Hall ℝ} (p : 0 < h.h) :
    0 < factor h ∧ factor h ^ 1000 = h.h := by
  rw [factor_def]
  exact Classical.epsilon_spec (p := fun z => 0 < z ∧ z^1000 = h.h)
    ⟨_, Real.rpow_pos_of_pos p _, Real.rpow_inv_natCast_pow p.le (by decide)⟩

variable [Zoom]

/-- As in the bulb root of `Leaflet`. -/
theorem factor_read {h : Hall K} (p : 0 < h.h) {r : Hy (Hall ℝ)} (hr : Reads h.h r.h) :
    Reads (factor h) (factor r) := by
  have ev := (hr.ev_pos p).mono (fun e => factorR e)
  have m : Moderate (factor r) := (hr.moderate.add (.const 1)).of_bound
    (.of_le (ev.mono (·.1.le)) (ev.mono (by
      intro _ e
      rcases le_total (factor r) 1 with l|u
      · rw [←e.2]
        exact l.trans (le_add_of_nonneg_left (pow_nonneg e.1.le _))
      · exact (show factor r ≤ r.h from by
          rw [←e.2]; exact le_self_pow₀ u (by decide)).trans
            (le_add_of_nonneg_right zero_le_one))))
  obtain ⟨x, hx⟩ := m.exists_value
  have l := hx.nonneg (ev.mono (·.1.le))
  have e := (hx.pow 1000).eq hr (ev.mono (·.2))
  have lx : 0 < x := l.lt_of_ne (by rintro rfl; exact p.ne ((zero_pow (by decide)).symm.trans e))
  have f := Classical.epsilon_spec (p := fun z => 0 < z ∧ z^1000 = h.h) ⟨x, lx, e⟩
  rw [factor_def, (pow_left_inj₀ f.1.le l (by decide)).mp (f.2.trans e.symm)]
  exact hx

/-! ## The targets -/

theorem radius_read {x : K4} {y : Hy (Fin 4 → ℝ)} (h : Reads x y) :
    Reads (Hall.radius x) (Hall.radius y) := by
  unfold Hall.radius Hall.length
  apply Reads.sqrt
  apply Reads.sum
  intro i _
  exact (h.apply i.succ).mul (h.apply i.succ)

variable [Request] [Design] [Forecast] [Block]

omit [Forecast] in
theorem target_read {h : Hall K} {r : Hy (Hall ℝ)} (hr : h.Link r)
    {p : K × K} {q : Hy (ℝ × ℝ)} (hp : Reads p q)
    (s : 0 < h.s) (ha : h.ann.a ≠ 0)
    (hw : h.ann.Wide (h.ann.atDepth (mouth h ^ 2 * p.1)))
    (R : |(axis h p).2 - 0.005| ≤ 1e-13) :
    Reads (axis h p) (axis r q) := by
  have nz : Hall.radius (land h p) ≠ 0 := by
    have z : 0 ≤ (axis h p).2 := by karith [abs_le.mp R]
    change 0 ≤ (_-3)/_ at z
    rw [le_div_iff₀ s] at z
    karith [z]
  have b := hr.ann
  have land_reads : Reads (land h p) (land r q) := by
    have un : Reads h.ann.pocketUnit r.ann.pocketUnit := b.len.div b.a ha
    have m : Reads (mouth h) (mouth r) := hr.d.pow _
    apply b.chart.reads hw
    rw [reads_pi_iff]
    intro i
    fin_cases i
    · exact (Reads.zero.mul un).mul b.red
    · exact (Reads.zero.mul un).div (.ofNat 3) (by karith)
    · exact b.pdag.add (((m.pow 2).mul hp.fst).div b.a ha)
    · exact ((b.a.mul b.offR).add (m.mul hp.snd)).div b.a ha
  exact ((land_reads.apply 3).div (radius_read land_reads) nz).pair
    (((radius_read land_reads).sub (.ofNat 3)).div hr.s s.ne')

/-! ## One year -/

variable [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar]

variable {p : Province} {y : Stagebill} {C E : K}
variable (hp : p.OK) (hy : y.OK p)

omit [Rider] in
theorem link (hy : y.OK p) : p.hall.Link y.b.print.hall := by
  rw [←hy.hall]
  exact hy.edition.link

include hp hy

theorem margin : p.hall.Margin y.b.slip.X y.b.slip.x := by
  have hi : 0 ≤ y.i := by rcases hy.index with h|h <;> rw [h]; decide
  rw [hy.edition.slip]
  exact hp.conditions.margin (Calendar.stage.mono fun h => add_nonneg h hi)

theorem leaf : y.b.slip.toAlmanac.leaflet.Good y.b.slip.year :=
  let a := margin hp hy
  ⟨rfl, a.X_pos, a.X_exact⟩

theorem marked [Rim.Corner] : Marked p.hall :=
  fun b => let h := Rim.Corner.targeted hp hy b; ⟨h.1, h.2.1⟩

/-- Condition for reading cap placements through their chart. -/
def Dry (h : Hall K) : Prop :=
  h.ann.a ≠ 0 ∧ ∀ b, h.ann.Wide (h.ann.atDepth (mouth h ^ 2 * (Rim.targetAt h b).1))

theorem base_read [Rim.Corner] (dry : Dry p.hall) (targets : (base p).Targets) :
    (base p).Read (floorRaw y.b.print.card) :=
  let h := link hy
  let a b := target_read h (Rim.Corner.targeted hp hy b).2.2
    (margin hp hy).s_pos dry.1 (dry.2 b)
  { S := h.s
    metric := hy.edition.models
    d := h.d
    m := factor_read hp.conditions.coins.h.pos h.h
    up := a true targets.up_R
    down := a false targets.down_R }

theorem raster_ok :
    Fine (Forge.fee Calendar.dw 608) (raster y.b.print.card) ∧
    ∃ t : K, 0 < t ∧ High (Forge.boothCost Calendar.dw y.w) t ∧ Reads t (raster y.b.print.card) := by
  have m := margin hp hy
  have d := hp.conditions.coins.d
  have dval : ExactPrice Calendar.dw p.hall.d := ⟨d.price, d.low⟩
  let t := p.hall.d ^ s 1000 / y.b.slip.X ^ s 199
  let v := s 1000 * Calendar.dw - s 199 * -y.b.slip.x
  have rd : Reads t (raster y.b.print.card) :=
    ((link hy).d.pow _).div (hy.edition.date.X.pow _) (pow_ne_zero _ m.X_pos.ne')
  have vt : ExactPrice v t := (dval.pow _).div (m.X_exact.pow _)
  have gt : 0 < v ∧ Forge.fee Calendar.dw 608 ≤ v ∧
      Forge.boothCost Calendar.dw y.w < v := by
    unfold v Forge.boothCost Forge.fee
    price [Calendar.dw_nonneg, m.x_pos, hy.width]
  exact ⟨⟨_, _, rd, vt, gt.1, gt.2.1⟩, _,
    div_pos (pow_pos d.pos _) (pow_pos m.X_pos _), vt.high_iff.mpr gt.2.2, rd⟩

variable [Rim.Corner] [CoreTheory] (dry : Dry p.hall) (craft : (base p).Crafted Calendar.dw)

include dry craft

theorem made : (base p).Made (artifact y.b.print.card) :=
  factory_makes craft (base_read hp hy dry craft.toTargets) (raster_ok hp hy).1

theorem ink (z) :
    Green.Label (base p) (copy z) (pigment y.b.slip.toAlmanac z)
      (stock y.b.print.card z) :=
  let L := hy.edition.date.leaflet
  let good := leaf hp hy
  let m := made hp hy dry craft
  { tau := L.knob good _ _
    mesh := L.knob good _ _
    ratio := L.ratio good _
    deep := hy.edition.date.width.deep
    d := (link hy).d
    m := (base_read hp hy dry craft.toTargets).m
    dial := m.dial
    pendant := m.pendant _ }

theorem clipboard (i : Beam) :
    (base p).Clipboard i
      ((floorRaw y.b.print.card).easelRaw (artifact y.b.print.card).dial i) := by
  have d := (link hy).d
  have r := d.pow (s 620)
  refine ⟨r, d.pow _, ?_, d.pow _, (made hp hy dry craft).dial⟩
  have k : Reads (1.25:K) (fun [_] => 1.25) := by
    have r := Reads.real 1.25
    rw [show K.real 1.25 = 1.25 by norm_num [map_ofNat]] at r
    exact r
  rcases i with ⟨(_|_|_), _⟩
  · exact k.neg.mul r
  · exact r.neg
  · exact r.neg

omit craft in
theorem render [CanvasTheory]
    (hs : (base p).Strung Calendar.dw C E) (i : Beam)
    {v : K} (hg : (base p).Season C E (y.b.nom v))
    (hw : UniformZ y.w (y.b.nom v))
    {m : Hy (Ledger ℝ)} (hm : (y.b.ledger v).Link m) :
    Models ((base p).dust i (y.b.nom v)) (paintRaw ⟨y.b.print.card, m⟩ i) := by
  obtain ⟨_, p, t, r⟩ := (raster_ok hp hy).2
  exact Forge.written hs hg hy.nonneg hw p t r
    (clipboard hp hy dry hs.toCrafted i)
    ((made hp hy dry hs.toCrafted).pendant _) hm.nom

end Matinee

/-! ## Echoes -/

namespace Playback

open Turnover AxK Matrix Filter

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

variable [Zoom]

def orbit (flip : Bool) (t z : K) : Motion :=
  ⟨rotM z * turn flip, t • dt⟩

def angle (e : Bool) (t : K) := (Wing.sign e : K) * t

def jog (e : Bool) (t z : K) : Launch K := jump (angle e t) (angle e z)

theorem jog_two (e : Bool) (t z : K) : jog e t z 2 = 0 := rfl

theorem jog_coord (a : Coord K) (e : Bool) (t z : K) :
    (a + (jog e t z, 0)).1 2 = a.1 2 ∧
    (a + (jog e t z, 0)).2 = a.2 :=
  ⟨add_zero _, add_zero _⟩

section
variable [AxK.Theory]

theorem turn_x (e : Bool) (x : K4) : turn e *ᵥ x = sided e x := by
  cases e
  · exact one_mulVec _
  · exact revM_mulVec _

theorem turn_mul (e e' : Bool) : turn e * turn e' = turn (e ^^ e') := by
  cases e <;> cases e' <;> simp [turn, revM_mul_self]

theorem turn_rot (e : Bool) (z : K) :
    turn e * rotM (angle e z) = rotM z * turn e := by
  cases e
  · simp [turn, angle, Wing.sign]
  simp only [turn, angle, Wing.sign, ite_true, neg_one_mul]
  apply Matrix.ext_of_mulVec_single
  intro i
  simp only [← mulVec_mulVec, rotM_mulVec, revM_mulVec, rev_rot, neg_neg]

omit [AxK.Theory] in
theorem sided_time (e : Bool) (t : K) :
    sided e (angle e t • dt) = t • dt := by
  ext i
  cases e <;> fin_cases i <;> simp [angle, Wing.sign, sided, vec4, dt]

theorem as_orbit (e e' : Bool) (t z : K) :
    motion e e' (angle e' t) (angle e' z) = orbit (e' ^^ e) t z := by
  unfold orbit motion
  rw [turn_rot, sided_time, mul_assoc, turn_mul]

theorem orbit_pos (flip : Bool) (t z : K) (x : K4) :
    (orbit flip t z).pos x = shiftT t (rot z (sided flip x)) := by
  simp only [orbit, Motion.pos, ← mulVec_mulVec, turn_x, rotM_mulVec, shiftT_eq_add_smul]

theorem orbit_inj (flip : Bool) (t z : K) : Function.Injective (orbit flip t z).pos := by
  intro x y e
  rw [orbit_pos, orbit_pos, shiftT_eq_add_smul, shiftT_eq_add_smul] at e
  have eq := rot_injective z (add_right_cancel e)
  cases flip
  · exact eq
  · exact Function.LeftInverse.injective rev_rev eq

end

variable [Request] [Design] [Block]

structure Replay (f : Forge K) (i j : Beam) (g g' : Background K) (x y : K4) : Prop where
  dust : f.dust j g' y = f.dust i g x
  post (m) : f.post j g' m y = f.post i g m x

variable [AxK.Theory] {f : Forge K} {dw : ℝ} {C E : K}
variable {g g' : Background K}
variable (tk : f.Tickets dw C E) (us : ∀ k e, f.Usable dw C E k e)
variable (hg : f.Season C E g) (hg' : f.Season C E g')
include tk us hg hg'

theorem replay (k : Copy) (e e' : Bool) {t z : K}
    (echo : ∀ y,
      let m := orbit (e' ^^ e) t z
      m.Aᵀ * g' (m.pos y) * m.A = g y)
    (x : K4) :
    Replay f ⟨k, e⟩ ⟨k, e'⟩ g g' x ((orbit (e' ^^ e) t z).pos x) := by
  let m := orbit (e' ^^ e) t z
  let d : Coord K := (jog e' t z, 0)
  have shift (a) :
      f.reads ⟨k, e'⟩ g' (m.pos x) (a+d) ↔ f.reads ⟨k, e⟩ g x a := by
    have run : f.runs (a+d) ↔ f.runs a := by
      rw [Forge.runs, (jog_coord a e' t z).1, (jog_coord a e' t z).2]
      rfl
    rw [Forge.reads, Forge.reads, run]
    apply and_congr_right
    intro h
    have b := (us k e).echo (t := angle e' t) (z := angle e' z) (south' := e') hg hg' h
    dsimp only at b
    rw [as_orbit] at b
    have p : f.lineAt ⟨k, e'⟩ g' (a+d) = m.pos (f.lineAt ⟨k, e⟩ g a) :=
      congrArg Prod.fst (b fun _ _ => Eventually.of_forall fun y => (echo y).symm)
    rw [p]
    exact (orbit_inj _ _ _).eq_iff
  change Replay _ _ _ _ _ _ (m.pos x)
  by_cases he : ∃ a, f.reads ⟨k, e⟩ g x a
  · obtain ⟨a, ha⟩ := he
    have hb := (shift a).mpr ha
    have ax : (a+d).1 2 = a.1 2 := (jog_coord a e' t z).1
    have hue : f.hue ⟨k, e'⟩ (a+d) = f.hue ⟨k, e⟩ a := by
      rw [Forge.hue, ax, (jog_coord a e' t z).2]
      rfl
    constructor
    · rw [(tk.plain hg).dust ha, (tk.plain hg').dust hb, hue]
    · intro _
      rw [(tk.plain hg).post ha, (tk.plain hg').post hb, Forge.postAt, hue, ax]
      rfl
  · have he' : ¬ ∃ b, f.reads ⟨k, e'⟩ g' (m.pos x) b := by
      rintro ⟨b, hb⟩
      exact he ⟨_, (shift (b-d)).mp (by rwa [sub_add_cancel])⟩
    constructor
    · rw [Forge.dust_def, Forge.dust_def, dite_eq_right he, dite_eq_right he']
    · intro _
      rw [Forge.post, Forge.post, dite_eq_right he, dite_eq_right he']

theorem spin {t z : K}
    (h : ∀ x, (rotM z)ᵀ * g' (shiftT t (rot z x)) * rotM z = g x)
    (i : Beam) (x : K4) :
    Replay f i i g g' x (shiftT t (rot z x)) := by
  have w := replay tk us hg hg' i.copy i.south i.south (t := t) (z := z)
  rw [Bool.xor_self] at w
  have A : (orbit false t z).A = rotM z := mul_one _
  rw [← show (orbit false t z).pos x = shiftT t (rot z x) from orbit_pos _ _ _ _]
  exact w (fun y => by dsimp only; rw [A, orbit_pos]; exact h y) x

theorem tick {t : K} (h : ∀ x, g' (shiftT t x) = g x)
    (i : Beam) (x : K4) :
    Replay f i i g g' x (shiftT t x) := by
  simpa only [rot_zero] using spin tk us hg hg' (t := t) (z := 0)
    (fun y => by simp only [rotM_zero, rot_zero, transpose_one, mul_one, one_mul, h]) i x

theorem mirror (h : ∀ x, revMᵀ * g' (rev x) * revM = g x)
    (k : Copy) (e : Bool) (x : K4) :
    Replay f ⟨k, e⟩ ⟨k, !e⟩ g g' x (rev x) := by
  have w := replay tk us hg hg' k e (!e) (t := 0) (z := 0)
  rw [show ((!e) ^^ e) = true by cases e <;> rfl] at w
  have A : (orbit true 0 0).A = revM := by simp [orbit, turn, rotM_zero]
  have p y : (orbit true 0 0).pos y = rev y := by
    rw [orbit_pos, shiftT_zero, rot_zero]
    rfl
  simpa only [p] using w (fun y => by dsimp only; rw [A, p]; exact h y) x

end Playback

/-! ## Engaging all the lower-level services -/

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Auxiliary constants fixed when setting up the venue. -/
structure Ceiling where
  C : K
  E : K

/-- The forge is completely set up. -/
structure Theatre (p : Province) (c : Ceiling) : Prop where
  ok : p.OK
  strung : (base p).Strung Calendar.dw c.C c.E
  horizon : (base p).Horizon p.hall Calendar.dw
  curb (x) : x ∈ curbY → Curb x ((base p).hook x) (difZ (base p).hook x 1)
  tickets : (base p).Tickets Calendar.dw c.C c.E
  usable : ∀ k e, (base p).Usable Calendar.dw c.C c.E k e
  assured : Green.Assured Green.recipe (base p) Calendar.dw c.C c.E

/-- It runs for this year, and models the raw work. -/
structure Service (p : Province) (c : Ceiling) (y : Stagebill) : Prop extends Theatre p c where
  event : y.OK p
  cycle : (base p).Cycle c.C c.E y.b.nom
  drifts : Forge.Drifts y.b.nom
  made : (base p).Made (artifact y.b.print.card)
  label (z) : Green.Label (base p) (copy z) (pigment y.b.slip.toAlmanac z)
    (stock y.b.print.card z)
  render (i) {v} {m : Hy (Ledger ℝ)} : (y.b.ledger v).Link m →
    Models ((base p).dust i (y.b.nom v)) (paintRaw ⟨y.b.print.card, m⟩ i)

variable {p : Province} {c : Ceiling} {y : Stagebill}

theorem Service.of [CanvasTheory] [Rim.Corner] [CoreTheory]
    (t : Theatre p c) (hy : y.OK p)
    (dry : Matinee.Dry p.hall)
    (cycle : (base p).Cycle c.C c.E y.b.nom)
    (drifts : Forge.Drifts y.b.nom)
    (width : ∀ v, UniformZ y.w (y.b.nom v)) :
    Service p c y :=
  ⟨t, hy, cycle, drifts, Matinee.made t.ok hy dry t.strung.toCrafted,
    Matinee.ink t.ok hy dry t.strung.toCrafted,
    fun i {_ _} hm => Matinee.render t.ok hy dry t.strung i (cycle.at_each _) (width _) hm⟩

namespace Service

variable (u : Service p c y)
include u

theorem season (v) : (base p).Season c.C c.E (y.b.nom v) :=
  u.cycle.at_each v

theorem booth (i) : (base p).Booth i y.b.nom Calendar.dw y.w :=
  u.tickets.booth u.cycle u.drifts u.event.nonneg u.event.taut.width

theorem plain (i v) : (base p).Plain i (y.b.nom v) :=
  u.tickets.plain (u.season v)

theorem floor_eq : floorK (shadowCard y.b.print) = base p := by
  rw [u.event.card]
  rfl

theorem hook_eq : coreK (shadowCard y.b.print) = (base p).hook :=
  congrArg Forge.hook u.floor_eq

theorem dust_eq (v e) :
    dustK (paper y v) e = (base p).dust ⟨.d, e⟩ (y.b.nom v) :=
  congrArg (fun f => Forge.dust f ⟨.d, e⟩ (y.b.nom v)) u.floor_eq

theorem sticker_eq (e) : sticker y e = (base p).seat ⟨.d, e⟩ y.b.nom :=
  funext fun _ => congrFun (u.dust_eq _ e) _

variable [AxK.Theory]
open AxK Playback

theorem tick {v w t} (h : ∀ x, y.b.nom w (shiftT t x) = y.b.nom v x) (i x) :
    Replay (base p) i i (y.b.nom v) (y.b.nom w) x (shiftT t x) :=
  Playback.tick u.tickets u.usable (u.season _) (u.season _) h i x

theorem markers : Markers y where
  hook := by
    rw [u.hook_eq]
    exact u.made.hook.mono (Icc_subset_Icc (by karith) (by karith))
  curb := by
    rw [u.hook_eq]
    exact fun x hx =>
      ⟨u.strung.hook.hol (Icc_subset_Icc le_rfl (by karith) hx), u.curb x hx⟩
  width e := by rw [u.sticker_eq]; exact (u.booth _).dust
  lip e x z := by rw [u.sticker_eq, u.event.hall]; exact (u.booth _).lip x z
  render hm e := by rw [u.dust_eq]; exact u.render _ hm
  tick h e x := by rw [u.sticker_eq]; exact (u.tick h _ _).dust
  spin h e x := by
    rw [u.sticker_eq]
    exact (Playback.spin u.tickets u.usable (u.season _) (u.season _) h _ x).dust
  rev h e x := by
    rw [u.sticker_eq, u.sticker_eq]
    exact (mirror u.tickets u.usable (u.season _) (u.season _) h _ e x).dust

end Service

end

section

open Ultra Set ZoomCalc Geod DSL Silo Green

variable [Request] [Design] [Forecast] [Block]

/-! ## Using a take -/

section
variable [Zoom]

/-- Which copy. -/
def who (a : Take) := copy a.color
def beamOf (a : Take) (e : Bool) : Beam := ⟨who a, e⟩
def bottle (a : Take) := pigment a.b.slip.toAlmanac a.color
def can (a : Take) : Hy Stock := stock a.b.print.card a.color
def brush (p : Province) (a : Take) := tint (base p) a.b.slip.toAlmanac a.b.print a.color
def gate (p : Province) (a : Take) := recipe.gate (base p) (shade a.color)
def atLine (p : Province) (a : Take) := (brush p a).align (who a)
def rate (a : Take) := Toll.base a.b.slip.year

def take (b : Brochure) (k : Copy) (c : Bool) (crop : Crop) (short : Bool) : Take :=
  ⟨.arc, color k c, crop, short, b⟩

variable {p : Province} {a : Take}

theorem brush_eq {b} (h : a.Same b) : brush p a = brush p b := by
  unfold brush
  rw [h.ticket, h.color]

section
variable (b : Brochure) (k : Copy) (sh : Bool) (crop : Crop) (short : Bool)

omit [Block] in
theorem who_take : who (take b k sh crop short) = k :=
  copy_color k sh

omit [Block] in
theorem beamOf_take (e) : beamOf (take b k sh crop short) e = ⟨k, e⟩ :=
  congrArg (Beam.mk · e) (who_take ..)

theorem gate_take :
    gate p (take b k sh crop short) = recipe.gate (base p) sh :=
  congrArg _ (shade_color k sh)

variable [PiecerAll]

theorem plays_take [Fit] : (take b k sh crop short).plays := by
  change color k sh ∈ (Piecer.piece .arc).colors
  rw [Fit.colors]
  exact color_mem k sh

end

variable [PiecerAll] [Fit]

theorem half_eq (hr : a.role = .arc)
    (hc : shadowCard a.b.print = ⟨p.hall, a.b.slip.toAlmanac, p.venue⟩)
    (e v) :
    a.half e v = (brush p a).half e (a.b.nom v) := by
  rw [Take.half, hr, Fit.eq]
  simp only [showPiece, deckK, hc]
  rfl

theorem file_width (hr : a.role = .arc)
    (hc : shadowCard a.b.print = ⟨p.hall, a.b.slip.toAlmanac, p.venue⟩) :
    a.band = fun _ _ => p.hall.d ^ s 649 := by
  funext v
  rw [Take.band, hr, Fit.eq]
  simp only [showPiece, deckK, hc]

end

variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- An arch take at which we can deliver (gear indicated).
It needn't actually be playing. -/
structure Guest (p : Province) (c : Ceiling) (a : Take) (t : Toll) : Prop
    extends Theatre p c where
  role : a.role = .arc
  event : ∃ i w, Event p i a.b w
  order : ∃ u, Ordered (base p) (who a) (bottle a) (can a) Calendar.dw u c.C c.E a.b.nom (a.gear t)

/-- Runs at stage bills and offers performances to all guests. -/
structure Venue (p : Province) (c : Ceiling) : Prop where
  ok : p.OK
  serve {y : Stagebill} : y.OK p → Service p c y
  bid {y : Stagebill} {a : Take} {t : Toll} : y.OK p → a.role = .arc → a.b = y.b →
    (Fees t y.i a.b.slip y.w a.crop a.role.rank ∨ t = rate a) →
      Bids (base p) (bottle a) Calendar.dw y.w (a.gear t)

end

class House : Prop where
  hire [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} : p.OK → ∃ c, Venue p c

/-! ## Booking -/

variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {c : Ceiling} {a : Take} {t : Toll}

namespace Venue
variable (v : Venue p c)
include v

theorem order {y : Stagebill} (hy : y.OK p) (hr : a.role = .arc) (he : a.b = y.b)
    (ht : Fees t y.i a.b.slip y.w a.crop a.role.rank ∨ t = rate a) :
    Ordered (base p) (who a) (bottle a) (can a) Calendar.dw y.w c.C c.E a.b.nom (a.gear t) := by
  have u := v.serve hy
  refine ⟨?_, v.bid hy hr he ht, ?_, ?_, ?_⟩
  · unfold bottle can
    rw [he]
    exact u.label _
  · rw [he]; exact u.cycle
  · rw [he]; exact u.drifts
  · rw [he]; exact hy.taut.width

theorem book {y : Stagebill} (hy : y.OK p) (hr : a.role = .arc) (he : a.b = y.b)
    (ht : Fees t y.i a.b.slip y.w a.crop a.role.rank ∨ t = rate a) : Guest p c a t :=
  ⟨(v.serve hy).toTheatre, hr, ⟨y.i, y.w, by rw [he]; exact hy⟩, _, v.order hy hr he ht⟩

theorem paying {y : Stagebill} (hy : y.OK p) (hr : a.role = .arc) (ha : a.Pays y t) :
    Guest p c a t :=
  v.book hy hr ha.eq (.inl ha.fees)

theorem engage {y : Stagebill} (hy : y.OK p) (hr : a.role = .arc) (ha : a.At y t) :
    Guest p c a t :=
  v.paying hy hr ha.pays

theorem guest {y : Stagebill} (hy : y.OK p) (hr : a.role = .arc) (he : a.b = y.b) :
    Guest p c a (rate a) :=
  v.book hy hr he (.inr rfl)

theorem valid (hr : a.role = .arc) (ha : a.Valid p) : Guest p c a (rate a) :=
  let ⟨i, w, he⟩ := ha.event
  v.guest (y := ⟨i, a.b, w⟩) he hr rfl

end Venue

/-! ## Unpacking the piece -/

variable [Fit]

theorem Service.port {y} (u : Service p c y) (hr : a.role = .arc) (he : a.b = y.b)
    (e v) : (a.half e v).port = (base p).port := by
  rw [half_eq (p := p) hr (by rw [he]; exact u.event.card)]
  exact u.assured.port ..

namespace Guest
variable (h : Guest p c a t)
include h

section
omit [Fit]

theorem shadow_eq : shadowCard a.b.print = ⟨p.hall, a.b.slip.toAlmanac, p.venue⟩ :=
  let ⟨_, _, e⟩ := h.event
  e.card

theorem hall : a.b.hall = p.hall :=
  let ⟨_, _, e⟩ := h.event
  e.hall

theorem link : p.hall.Link a.b.print.hall := by
  rw [← h.hall]
  obtain ⟨_, _, e⟩ := h.event
  exact e.edition.link

theorem season (v) : (base p).Season c.C c.E (a.b.nom v) :=
  let ⟨_, o⟩ := h.order
  o.cycle.at_each _

theorem plain (e v) : (base p).Plain (beamOf a e) (a.b.nom v) :=
  h.tickets.plain (h.season _)

theorem completed : Completed recipe (base p) Calendar.dw c.C c.E (who a)
    (shade a.color) (bottle a) (can a) a.b.nom (a.gear t) (brush p a) :=
  let ⟨_, o⟩ := h.order
  h.assured.deliver o _

theorem display (v) :
    Display (base p) (who a) (bottle a) (a.b.nom v) (brush p a) (gate p a) :=
  h.completed.display _

theorem deep : 0 < a.b.slip.width.deep :=
  let ⟨_, o⟩ := h.order
  o.bids.deep.1

theorem band_paid :
    Price (-ask (a.gear t)) (p.hall.d ^ s 649) ∧ Low (ask (a.gear t)) (p.hall.d ^ s 649) := by
  obtain ⟨_, o⟩ := h.order
  have z : ExactPrice Calendar.dw p.hall.d := h.strung.exact_d
  have ch := o.bids.charge
  unfold Forge.fee at ch
  have v := z.pow (s 649)
  refine ⟨v.price.mono ?_, v.low.mono ?_⟩ <;>
    unfold ask <;> price [ch, o.bids.metric, Calendar.dw_nonneg]

end

theorem half (e v) : a.half e v = (brush p a).half e (a.b.nom v) :=
  half_eq h.role h.shadow_eq e v

theorem half_fn (e) : a.half e = fun v => (brush p a).half e (a.b.nom v) :=
  funext (h.half e)

theorem port (e v) : (a.half e v).port = (base p).port := by
  rw [h.half]
  exact h.assured.port ..

theorem band_fn : a.band = fun _ _ => p.hall.d ^ s 649 :=
  file_width h.role h.shadow_eq

theorem band (v x) : a.band v x = p.hall.d ^ s 649 :=
  congrFun (congrFun h.band_fn _) _

/-! ### Solo -/

theorem broad (e) : Half.Broad (a.gear t) (a.half e) := by
  rw [h.half_fn]
  exact h.completed.fit.broad _

theorem groom (e v) : Half.Groom (a.gear t) (a.half e v) :=
  (h.broad e).groom _

theorem duo (v) : Half.Duo (a.gear t) (fun e => a.half e v) := by
  simp only [h.half]
  exact h.completed.fit.duo _

theorem metric (e v) : (a.half e v).guide.g = a.b.nom v := by
  rw [h.half]
  exact h.completed.fit.metric ..

theorem theta (e v) : (a.half e v).shot.theta = (brush p a).theta := by
  rw [h.half]
  exact h.completed.fit.theta ..

theorem tau (e v) : (a.half e v).tau = a.tau := by
  rw [h.half, h.completed.tau, Take.tau, Take.cell, h.role]
  rfl

theorem fit : (a.costume t).Fit a.band := by
  rw [h.band_fn]
  exact ⟨rfl, h.broad, h.duo, h.metric, LiftsOn.const _,
    fun _ => ⟨pow_pos h.ok.conditions.coins.d.pos _, h.band_paid.1, h.band_paid.2, Hol.const _⟩⟩

theorem sharp : (a.costume t).Sharp := by
  intro e
  change Half.SharpThrough (a.gear t) (a.half e)
  rw [h.half_fn]
  exact h.completed.fit.sharp _

theorem solo : a.Solo t where
  fit := h.fit
  sharp _ := h.sharp
  tau := h.tau
  half hm e := by
    rw [h.half, h.role, Fit.eq]
    exact h.completed.render hm.nom e
  band _ := by
    rw [h.band_fn, h.role, Fit.eq]
    exact ModelsOn.const (h.link.d.pow _)

/-! ### Comparing takes -/

variable {b : Take} {t' : Toll}

theorem refresh (k : Guest p c b t') (hs : a.Same b) : a.Refresh b where
  port := (h.port false 0).trans (k.port false 0).symm
  crop hb _ _ v := by
    apply Take.Tip.of_eq
    · intro e
      rw [h.half, k.half, brush_eq hs, hb]
    · rw [h.band, k.band]

end Guest

theorem runs [House] : Role.arc.Runs :=
  fun _ hp _ hy _ hr _ ha => let ⟨_, v⟩ := House.hire hp; (v.engage hy hr ha).solo

theorem refresh [House] : Role.arc.Refresh := by
  intro _ hp _ _ hr hs ha hb
  obtain ⟨_, v⟩ := House.hire hp
  exact (v.valid hr ha).refresh (v.valid (hs.role.symm.trans hr) hb) hs

omit [AlmanacTables] [Zoom] [Desk] [Calendar] [Fit] in
theorem makeFastener [House] [AxK.Theory] : Fastener where
  markers hp hy :=
    let ⟨_, v⟩ := House.hire hp
    (v.serve hy).markers

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.makeFastener

end

/-! ## Seeing through the beams -/

open scoped KSolve

open Ultra Set ZoomCalc Geod DSL Silo Green

variable [Request] [Design] [Block] [Zoom]

/-! ### Scales and margins -/

namespace Forge
variable {f : Forge K} {dw : ℝ}

theorem Tiny.dialSeed (h : f.Tiny dw) : 0 < f.d ∧ f.d ≤ 0.5 :=
  ⟨h.d_pos, h.d_le⟩

namespace Tiny

variable (h : f.Tiny dw)
include h

theorem w_pos : 0 < f.w := pow_pos h.d_pos _
theorem toe_pos : 0 < f.toe := pow_pos h.d_pos _

theorem w_range : 10*f.w ≤ f.range / 2 := by
  unfold w range
  ksolve (dial := h.dialSeed) []

theorem range_pos : 0 < f.range := pow_pos h.d_pos _

theorem range_breadth : f.range ≤ f.breadth := by
  unfold range breadth
  ksolve (dial := h.dialSeed) []

theorem runway_span : f.runway ⊆ f.span :=
  Icc_subset_Icc (by karith [h.toe_pos]) (by karith [h.toe_pos])

theorem board_runway : f.board ⊆ f.runway :=
  Icc_subset_Icc (by karith [h.toe_pos]) (by karith [h.toe_pos])

theorem card_mono : Monotone (card f) :=
  fun _ _ hn =>
    let a := mul_le_mul_of_nonneg_right hn h.toe_pos.le
    Icc_subset_Icc (sub_le_sub_left a _) (add_le_add_right a _)

theorem card_board : card f 1.3 ⊆ f.board :=
  h.card_mono (by karith : (1.3:K) ≤ 1.4)

theorem card_le : card f 1.2 ⊆ card f 1.3 := h.card_mono (by karith)
theorem card_one : card f 1 ⊆ card f 1.3 := h.card_mono (by karith)

theorem bottom (i) : -1.25*f.w ≤ f.bottom i ∧ f.bottom i ≤ -f.w := by
  unfold Forge.bottom
  split <;> constructor <;> karith [h.w_pos]

theorem border_pos {i : Beam} {x} (hb : 0 < f.border i x) :
    f.bottom i.copy < x ∧ x < f.w := by
  rw [border, lt_div_iff₀ h.w_pos, zero_mul] at hb
  rcases mul_pos_iff.mp hb with ⟨l, r⟩|⟨l, r⟩
  · exact ⟨sub_pos.mp l, sub_pos.mp r⟩
  · exfalso; karith [l, r, (h.bottom i.copy).2, h.w_pos]

theorem abs_of_border {i : Beam} {x} (hb : 0 < f.border i x) : |x| ≤ 1.25*f.w :=
  let ⟨l, r⟩ := h.border_pos hb
  abs_le.mpr ⟨by karith [l, (h.bottom i.copy).1], by karith [r, h.w_pos]⟩

theorem runs {i : Beam} {a : Coord K} (hb : 0 < f.border i (a.1 2))
    (ht : a.2 ∈ f.board) : f.runs a :=
  ⟨(h.abs_of_border hb).trans (by karith [h.w_range, h.w_pos]), h.board_runway ht⟩

theorem shoulder {t} (ht : t ∈ f.board) : f.shoulder t = 0 := by
  have l : (f.dial.1.1 - t) / f.toe ≤ 1.4 := (div_le_iff₀ h.toe_pos).mpr (by karith [ht.1])
  have u : (t - f.dial.1.2) / f.toe ≤ 1.4 := (div_le_iff₀ h.toe_pos).mpr (by karith [ht.2])
  rw [Forge.shoulder, K.smoothTransition.zero_of_nonpos (by karith [l]),
    K.smoothTransition.zero_of_nonpos (by karith [u]), add_zero]

theorem hue {a : Coord K} (ht : a.2 ∈ f.board) (i) :
    f.hue i a = f.border i (a.1 2) / f.w := by
  rw [Forge.hue, h.shoulder ht, mul_zero, sub_zero]

end Tiny

theorem shoulder_nonneg (t : K) : 0 ≤ f.shoulder t :=
  add_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

omit [Request] [Design] [Block] in
theorem retire_eq {z : K} (h : -4 ≤ z) : retire z = z := by
  rw [retire, K.smoothTransition.one_of_one_le (by karith [h])]
  karith

omit [Request] [Design] [Block] in
theorem unretire {z : K} (h : -3 ≤ retire z) : retire z = z := by
  apply retire_eq
  let t := (5+z).smoothTransition
  change -3 ≤ -5+(z+5)*t at h
  by_contra! low
  have m : z+5 ≤ 1 := by karith [low]
  have l : 0 ≤ t := K.smoothTransition.nonneg _
  have u : t ≤ 1 := K.smoothTransition.le_one _
  karith [h, m * l, u]

namespace Plain

variable {i : Beam} {g : Background K}
variable {x : K4} {a : Coord K}

theorem off_min (k : f.Plain i g) (h : f.Tiny dw) (l : -3*f.w ≤ f.dust i g x) :
    ∃ a, f.reads i g x a ∧ |a.1 2| ≤ 10*f.w ∧ f.apron a :=
  k.low (by karith [h.w_pos, l])

theorem inside (k : f.Plain i g) (h : f.Tiny dw) (hx : f.reads i g x a)
    (l : -3*f.w ≤ f.dust i g x) :
    f.dust i g x = f.w * f.hue i a := by
  rw [k.dust hx] at l ⊢
  rw [unretire (le_of_mul_le_mul_left _ h.w_pos)]
  exact (mul_comm _ _).le.trans l

theorem no_deeper (k : f.Plain i g) (h : f.Tiny dw) (hx : f.reads i g x a)
    (l : -3*f.w ≤ f.dust i g x) :
    f.dust i g x ≤ f.border i (a.1 2) := by
  rw [k.inside h hx l, hue, mul_sub, mul_div_cancel₀ _ h.w_pos.ne']
  exact sub_le_self _ (mul_nonneg h.w_pos.le (mul_nonneg (by karith) (shoulder_nonneg _)))

theorem frame (k : f.Plain i g) (h : f.Tiny dw) (hx : f.reads i g x a)
    (ha : a.2 ∈ f.board)
    (l : -3*f.w ≤ f.dust i g x) :
    f.dust i g x = f.border i (a.1 2) := by
  rw [k.inside h hx l, h.hue ha, mul_div_cancel₀ _ h.w_pos.ne']

theorem depth (k : f.Plain i g) (h : f.Tiny dw) (hx : f.reads i g x a)
    (ha : a.2 ∈ f.board)
    (l : -4*f.w ≤ f.border i (a.1 2)) :
    f.dust i g x = f.border i (a.1 2) := by
  rw [k.dust hx, h.hue ha, retire_eq ((le_div_iff₀ h.w_pos).mpr l),
    mul_div_cancel₀ _ h.w_pos.ne']

theorem bill (k : f.Plain i g) (h : f.Tiny dw) (hx : f.reads i g x a)
    (l : -f.w ≤ f.dust i g x) (m) :
    f.post i g m x = m (a.1 2) := by
  rw [k.inside h hx (by karith [l, h.w_pos])] at l
  have t : -1 ≤ f.hue i a := le_of_mul_le_mul_left (by karith [l]) h.w_pos
  rw [k.post hx, postAt, K.smoothTransition.one_of_one_le (by karith [t]), one_mul]

end Plain

theorem Drawn.dial_range [GenericTheory] (draw : f.Drawn) :
    f.dial.1.1 ∈ Icc (-1.571) (-1.570) ∧ f.dial.1.2 ∈ Icc 1.570 1.571 := by
  have h := draw.box
  rw [Dial.box, Set.mem_ofPred_eq, BigZ.size_prod, max_le_iff, BigZ.size_prod, max_le_iff] at h
  simp only [Prod.fst_sub, Prod.snd_sub, Dial.center, Cart.size_k] at h
  exact ⟨⟨by karith [abs_le.mp h.1.1], by karith [abs_le.mp h.1.1]⟩,
    ⟨by karith [abs_le.mp h.1.2], by karith [abs_le.mp h.1.2]⟩⟩

theorem Crafted.center [GenericTheory] (craft : f.Crafted dw) : Icc (-1.5) 1.5 ⊆ card f 1 :=
  let ⟨a, b⟩ := craft.dial_range
  Icc_subset_Icc (by karith [a.2, craft.toe_pos]) (by karith [b.1, craft.toe_pos])

end Forge

omit [Request] [Design] [Block] in
theorem Copy.hinge_range (k : Copy) : (k.hinge : K) ∈ Icc (-0.87) 1.35 := by
  cases k <;> rw [hinge] <;> constructor <;> karith

/-! ### At a needle -/

variable [Forecast] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar]
variable {p : Province} {c : Ceiling}

namespace Theatre
variable (u : Theatre p c)
include u

theorem craft : (base p).Crafted Calendar.dw := u.strung.toCrafted
theorem tiny : (base p).Tiny Calendar.dw := u.strung.toTiny

variable {i : Beam} {g : Background K} {a : Coord K} {x : K4}

theorem needle (i : Beam) (ha : (base p).runs a) :
    (base p).Needle i.copy (a.1 2) a.2 :=
  u.craft.needle (ha.1.trans u.tiny.range_breadth) (u.tiny.runway_span ha.2)

theorem meets (hg : (base p).Season c.C c.E g) (ha : (base p).reads i g x a) :
    (base p).Meets p.hall i (a.1 2) a.2 x := by
  refine u.horizon.meets u.craft _ _ _ _ (ha.1.1.trans u.tiny.range_breadth)
    (u.tiny.runway_span ha.1.2) ?_
  rw [← ha.2]
  exact (((u.tickets.plain hg).merid ha.1).2.1).trans (by ksolve (dial := u.tiny.dialSeed) [])

theorem time_or_wet (hg : (base p).Season c.C c.E g) (ha : (base p).reads i g x a) :
    a.2 ∈ card (base p) 1 ∨ Rim.Wet p.hall x := by
  by_cases h : a.2 ∈ card (base p) 1
  · exact .inl h
  · refine .inr ((u.meets hg ha).wet ?_)
    by_contra! bad
    apply h
    simpa only [card, mem_Icc, one_mul] using And.intro bad.1.le bad.2.le

end Theatre

/-! ### What guests see -/

variable [PiecerAll] [Fit] {a : Take} {t : Toll}

namespace Guest

variable (h : Guest p c a t)
include h

section
omit [Fit]

theorem pace (x) : (brush p a).pace x ∈ Icc (0.5:K) 0.7 :=
  (h.display 0).pace x

theorem pace_pos (x) : 0 < (brush p a).pace x := by
  karith [(h.pace x).1]

theorem mono (l : Launch K) : StrictMono (fun s => (atLine p a (l, s)).2) :=
  fun _ _ hlt => add_lt_add_right (mul_lt_mul_of_pos_left hlt (h.pace_pos _)) _

theorem hinge_mem [GenericTheory] (l) : (atLine p a (l, 0)).2 ∈ card (base p) 1 := by
  apply h.craft.center
  simp only [atLine, Paint.align, mul_zero, add_zero]
  exact Icc_subset_Icc (by karith) (by karith) (who a).hinge_range

end

theorem switch (e v b) :
    let f := a.half e v
    ((0 < f.minus b ∨ 0 < f.hinge b) → -0.001 ≤ b.2) ∧
    ((0 < f.plus b ∨ f.hinge b < 1) → b.2 ≤ 0.001) := by
  rw [h.half]
  exact (h.display v).switch e b

variable {e : Bool} {v : K} {b : Coord K}

theorem visible_light (l : 0 < (a.half e v).light b) :
    (a.half e v).Visible b :=
  .inl ⟨false, ((h.groom e v).haze_light false l).symm ▸ zero_lt_one⟩

theorem visible_canvas (l : 0 < (a.half e v).canvas b) :
    (a.half e v).Visible b :=
  h.visible_light (zero_lt_one.trans_eq ((h.groom e v).aperture.light l).symm)

theorem visible_shows (l : (a.half e v).Shows b) : (a.half e v).Visible b :=
  l.elim h.visible_light Or.inr

variable (hb : (a.half e v).Visible b)
include hb

theorem glimpse :
    Green.Glimpse (base p) (beamOf a e) (bottle a) (a.b.nom v) (a.half e v) (brush p a) b := by
  rw [h.half] at hb ⊢
  exact (h.display v).glimpse hb

theorem border :
    43 * a.b.slip.width.deep ≤ (base p).border (beamOf a e) (b.1 2) :=
  (h.glimpse hb).depth

theorem border_pos : 0 < (base p).border (beamOf a e) (b.1 2) :=
  (mul_pos (by karith) h.deep).trans_le (h.border hb)

theorem time : (atLine p a b).2 ∈ card (base p) 1.2 :=
  (h.glimpse hb).time

theorem time' : (atLine p a b).2 ∈ card (base p) 1.3 :=
  h.tiny.card_le (h.time hb)

theorem board : (atLine p a b).2 ∈ (base p).board :=
  h.tiny.card_board (h.time' hb)

theorem further {s : K} (hs : (atLine p a (b.1, s)).2 ∈ card (base p) 1.3) :
    (base p).reads (beamOf a e) (a.b.nom v) ((a.half e v).win.pos (b.1, s)) (atLine p a (b.1, s)) ∧
    (a.half e v).guide.Z (b.1, s) = (a.half e v).win.pos (b.1, s) :=
  let ⟨p1, p2⟩ := (h.glimpse hb).pos s hs
  ⟨⟨h.tiny.runs (h.border_pos (b := b) hb) (h.tiny.card_board hs), p1.symm⟩, p2.trans p1.symm⟩

theorem reads :
    (base p).reads (beamOf a e) (a.b.nom v) ((a.half e v).win.pos b) (atLine p a b) :=
  (h.further hb (h.time' hb)).1

theorem flight :
    (base p).Flight (who a) e (a.b.nom v) (atLine p a b) :=
  (h.usable _ _).flight (h.season _) (h.reads hb).1

theorem meetsAt :
    (base p).Meets p.hall (beamOf a e) (b.1 2) (atLine p a b).2 ((a.half e v).win.pos b) :=
  h.meets (h.season _) (h.reads hb)

theorem duration [GenericTheory] {s} (hs : s ∈ uIcc 0 b.2) :
    (atLine p a (b.1, s)).2 ∈ card (base p) 1.3 :=
  ordConnected_Icc.uIcc_subset (h.tiny.card_one (h.hinge_mem b.1)) (h.time' hb)
    ((h.mono _).monotone.mapsTo_uIcc hs)

theorem snag (h1 : 0 < (a.half e v).shine b.1) (h2 : (a.half e v).canvas b < 1) :
    Rim.Wet p.hall ((a.half e v).win.pos b) :=
  (h.time_or_wet (h.season _) (h.reads hb)).resolve_left ((h.glimpse hb).snag h1 h2)

theorem dust :
    (base p).dust (beamOf a e) (a.b.nom v) ((a.half e v).win.pos b) =
    (base p).border (beamOf a e) (b.1 2) :=
  (h.plain e v).depth (a := atLine p a b) h.tiny (h.reads hb) (h.board hb)
    (le_trans (by karith [h.tiny.w_pos]) (h.border_pos (b := b) hb).le)

omit hb in
theorem open_gate
    (hb : 50 * a.b.slip.width.deep ≤ (base p).border (beamOf a e) (b.1 2))
    (ht : (atLine p a b).2 ∈ card (base p) 1)
    (hg : 0 < gate p a (b.1 2)) :
    (a.half e v).shine b.1 = 1 ∧ (a.half e v).canvas b = 1 := by
  rw [h.half]
  exact (h.display v).open_gate hb ht hg

end Guest

/-- A positive depth and a positive gate give light, except
possibly for points covered within the end caps. -/
theorem Guest.cover (h : Guest p c a t) {e : Bool} {v : K} {x : K4}
    (dry : ¬Rim.Wet p.hall x)
    (depth : 50 * a.b.slip.width.deep ≤ (base p).dust (beamOf a e) (a.b.nom v) x)
    (glow : 0 < (base p).post (beamOf a e) (a.b.nom v) (gate p a) x) :
    ∃ b,
      (a.half e v).shine b.1 = 1 ∧ (a.half e v).canvas b = 1 ∧
      (a.half e v).win.pos b = x := by
  have h0 : -(base p).w ≤ (base p).dust (beamOf a e) (a.b.nom v) x := by
    karith [depth, h.deep, h.tiny.w_pos]
  have h1 : -3*(base p).w ≤ (base p).dust (beamOf a e) (a.b.nom v) x := by
    karith [h0, h.tiny.w_pos]
  have k := h.plain e v
  obtain ⟨j, hj, _⟩ := k.off_min h.tiny h1
  rw [k.bill h.tiny hj h0] at glow
  let b : Coord K := (j.1, (j.2 - (who a).hinge) / (brush p a).pace (j.1 2))
  have line : atLine p a b = j := by
    unfold atLine Paint.align b
    rw [mul_div_cancel₀ _ (h.pace_pos _).ne', add_sub_cancel]
  have o := h.open_gate (b := b) (v := v) (e := e)
    (depth.trans (k.no_deeper (a := j) h.tiny hj h1))
    (by rw [line]; exact (h.time_or_wet (h.season _) hj).resolve_right dry) glow
  have r := h.reads (h.visible_canvas (o.2.symm ▸ zero_lt_one))
  rw [line] at r
  exact ⟨b, o.1, o.2, r.2.symm.trans hj.2⟩

/-- To match tips: agree on the nominal metric along the line up to hinge. -/
theorem Guest.tip {b t'} (h : Guest p c a t) (k : Guest p c b t') (hab : a.Same b)
    {v w : K} {e : Bool} {z : Coord K}
    (hz : (a.half e v).Shows z)
    (agree : ∀ s ∈ uIcc 0 z.2,
      a.b.nom v =ᶠ[nhdsZ ((a.half e v).guide.Z (z.1, s))] b.b.nom w) :
    (a.half e v).Tip (b.half e w) z := by
  have echo := h.completed.echo (v := v) (k.season w)
  have dye : Dye (a.half e v) (b.half e w) z z := by
    rw [h.half, k.half, ←brush_eq hab]
    exact echo.dye _ _ _ _ rfl rfl
  refine ⟨dye.light, dye.flag, dye.shine, dye.canvas, dye.hinge, ?_, ?_⟩
  · have tw : (a.half e v).Twin (b.half e w) z.1 := by
      have vp := h.visible_shows hz
      have eq := agree 0 left_mem_uIcc
      rw [h.half] at vp eq
      rw [h.half, k.half, ←brush_eq hab]
      exact echo.twin vp eq
    exact ⟨tw.point, tw.lead, tw.j, tw.tile, tw.base, tw.tilt, tw.focus, tw.bias,
      tw.q, tw.p, tw.knit, tw.fine⟩
  · rw [h.metric, k.metric]
    exact fun {_} => agree _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
