module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion.Turntable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Pressing the palette

Reflecting proof, ADS hcell. The excursion of membrane cells, including
the transverse directions for feeding back torque and stress corrections.
This is obtained by differentiating the tape with respect to the controls
in the torque and stress slots. We use fixed rotation speed in this
operation (so no further normalization is needed).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra WGeo

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [RimTheory]
variable [Through] [Limit] [Hart.Selection] [Hart.Theory] [Stages] [Deck]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]
variable [FitTheory] [HighCellarTheory] [CellarTheory]

-- Uniform parameters on this internal namespace

set_option linter.unusedSectionVars false

/-! ## Data -/

structure Play.Works (k : Play) : Prop extends k.Valid where
  torque (p) : k.f .torque p = p.knob 0
  stress (p) : k.f .stress p = p.stress 0

namespace Pressed

/-- A play at a port. -/
structure Station where
  k : Play
  q : Port

abbrev Knobs := K × K

/-- (clock, mass, azimuth), controls. -/
abbrev Input := (K × K × K) × Knobs

abbrev z (x : Input) := x.1.1
abbrev mass (x : Input) := x.1.2.1
abbrev az (x : Input) := x.1.2.2

def base (z σ α : K) : Input := ((z,σ,α),0)

def dir (i : Fin 2) : Input := (0, if i = 0 then (1,0) else (0,1))

def geo (i : Fin 2) (s : K) : GeoVec :=
  Pi.single 1 (Pi.single 3 (if i = 0 then s else 0))

namespace Station
variable (p : Station)

def roll (x : Input) := tape p.k p.q (z x) (mass x) x.2

def stem (x : Input) := (p.roll x).stem (az x)

def bud (x : Input) := (p.stem x).toBud

def corner (x : Input) (i : Fin 2) : Aux :=
  ⟨difZ p.bud x (dir i), geo i (p.roll x).s,0⟩

def dry (x : Input) : Dye :=
  ⟨(p.roll x).s,(p.roll x).c,p.stem x,(p.roll x).wind,(p.roll x).beta,0⟩

def dye (x : Input) : Dye :=
  {p.dry x with corner := p.corner x}

def plate := (width p.q).plate

structure Good (x : Input) : Prop where
  works : p.k.Works
  frame : Frame p.q (mass x) x.2
  tick : z x ∈ tick

structure Center (x : Input) : Prop extends p.Good x where
  slot : z x ∈ slot
  pond : mass x ∈ pond
  zero : x.2 = 0

namespace Good
variable {p} {x : Input} (g : p.Good x)
include g

theorem knot : Knot p.k (width p.q) (mass x) (p.roll (base x.1.1 (mass x) 0)).w x.2 (p.roll x) :=
  (g.works.toValid.knot g.frame g.tick).1

theorem station : (p.roll x).Station (az x) :=
  Deck.station g.knot.reach _

theorem width_eq : Width.mk (p.roll x).ell (p.roll x).ts = width p.q := by
  rw [g.knot.ell,g.knot.ts]

theorem wind : (p.roll x).wind = p.plate.wind :=
  congrArg (fun b : Width => b.plate.wind) g.width_eq

theorem flag : (p.stem x).can.flag = p.plate.flag :=
  congrArg (fun b : Width => b.plate.flag) g.width_eq

theorem width_r : (p.roll x).r = p.plate.r :=
  congrArg (fun b : Width => b.plate.r) g.width_eq

theorem ready : (p.stem x).Ready false p.plate.r := g.width_r ▸ g.station.ready

theorem knob : (p.roll x).knob 0 = x.2.1 * (p.roll x).s := by
  rw [←g.works.torque,g.knot.balance]
  exact congrArg _ (pow_one _)

theorem stress : (p.roll x).stress 0 = x.2.2 * (p.roll x).s ^ 2 :=
  (g.works.stress _).symm.trans (g.knot.balance .stress)

theorem budget : Price (-(c 24 : ℝ)) (p.bud x) := g.ready.price.1

omit g in
private theorem shape_aux {s c : K} (e : s^2+c^2=1) : Price 0 s := by
  apply Price.one.of_abs_le
  rw [←sq_le_sq]
  rw [one_pow]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg c)) e.le

theorem shape : Price 0 (p.roll x).s ∧ Price 0 (p.roll x).c :=
  ⟨shape_aux g.knot.reach.circle,shape_aux ((add_comm ..).trans g.knot.reach.circle)⟩

theorem price : Price (-(c 24 : ℝ)) (p.dry x) :=
  Dye.price_iff.mpr ⟨g.shape.1.mono (by price []),g.shape.2.mono (by price []),
    g.ready.price,g.station.wind_price.mono (by price []),
    g.knot.beta_price.mono (by price []),Price.zero⟩

end Good

theorem dry_arc {p : Station} {x : K → Input} (h : ∀ t ∈ delta, p.Good (x t)) (a : Arc x)
    (d : ∀ t ∈ delta, Price 500 (az (x t)-az (x 0))) :
    Delay 1111 (fun t => p.dry (x t)) := by
  have l : Film p.q (mass ∘ x) (fun t => (x t).2) :=
    ⟨fun t ht => (h t ht).frame,a.fst.snd.fst,a.snd⟩
  have j : Delay 106 (p.roll ∘ x) :=
    l.tape (h _ zero_mem_delta).works.toValid a.fst.fst (fun _ ht => (h _ ht).tick)
  have j' := Reel.arc_iff.mp (delay_reel j (by norm_num : (106:ℝ) ≤ 1111)).arc
  have s : Delay 1111 (p.stem ∘ x) := by
    let y t := x (mon 106*t)
    have g (t) (ht : t ∈ delta) : p.Good (y t) :=
      h _ (Delay.mem (by norm_num) ht)
    have w : Reel.Sweep 3 (fun t => p.roll (y (mon 5*t))) :=
      ClothCalc.sweep_shrink (fun t ht => (g t ht).knot.reach)
        (fun t ht => (g t ht).knot.ell.trans (g _ zero_mem_delta).knot.ell.symm)
        (fun t ht => (g t ht).knot.ts.trans (g _ zero_mem_delta).knot.ts.symm) j.arc
    have r : Arc (fun t => az (x (mon 1111*t))) :=
      (Delay.of_arc a.fst.snd.snd (by norm_num)).arc
    have k := Deck.micro w r (fun t ht => by
      rw [mul_zero]; exact d _ (Delay.mem (by norm_num) ht))
    have eq (t : K) : y (mon 5*(mon 1000*t)) = x (mon 1111*t) := by
      unfold y; rw [show (1111:ℝ) = 106+(5+1000) by norm_num, mon_add,mon_add,mul_assoc,mul_assoc]
    exact k.congr (fun t _ => by dsimp only; rw [eq]; rfl)
  exact Dye.arc_iff.mpr
    ⟨j'.snd.fst,j'.snd.snd.fst,s.arc,
      (Arc.const p.plate.wind).congr
        (fun _ ht => (h _ (Delay.mem (by norm_num) ht)).wind.symm),
      j'.snd.snd.snd.fst.mul j'.fst.snd.snd.snd,.const 0⟩

abbrev zone (x : Input) := (Wallet.cash _).ball 2001 x

namespace Center
variable {p} {x : Input} (h : p.Center x)
include h

theorem near {y : Input} (d : Price 500 (y-x)) : p.Good y := by
  have z' : z x+(z y-z x) ∈ tick :=
    pad h.slot (tiny (d.fst.fst.high (by norm_num)))
  rw [add_sub_cancel] at z'
  have m : mass x+(mass y-mass x) ∈ Set.Icc 0.79 1.21 :=
    pad h.pond (tiny (d.fst.snd.fst.high (by norm_num)))
  rw [add_sub_cancel] at m
  have u : Price 500 (y.2-x.2) := d.snd
  rw [h.zero,sub_zero] at u
  exact ⟨h.works,⟨h.frame.port,m,u.mono (by norm_num)⟩,z'⟩

theorem good {y : Input} (d : y ∈ zone x) : p.Good y :=
  h.near ((show Price 2001 (y-x) from d).mono (by norm_num))

theorem dry_line {y v} (d : y ∈ disc 2000 x) (dv : Price 2000 v) :
    Arc (fun t => p.dry (y+t • v)) := by
  let w : Input := mon (-1111) • v
  let r (t : K) := y+t • w
  have dw : Price 500 w := ((Price.mon _).smul dv).mono (by norm_num)
  have d' (t : K) (ht : t ∈ delta) : Price 500 (t • w) :=
    ((mem_delta.mp ht).price.smul dw).mono (by norm_num)
  have g (t : K) (ht : t ∈ delta) : p.Good (r t) := by
    apply h.near
    rw [show r t = _ from rfl, add_sub_right_comm]
    exact ((mem_disc.mp d).price.mono (by norm_num)).add (d' t ht)
  have j := dry_arc g (Arc.line _ _) (fun t ht => by
    have e : r t-r 0 = t • w := by unfold r; simp
    exact (show Price 500 (r t-r 0) from e.symm ▸ d' t ht).fst.snd.snd)
  exact j.arc.congr (fun t _ => by
    change p.dry (y+(mon 1111*t) • mon (-1111) • v) = _
    rw [smul_smul,mul_right_comm,mon_neg,mul_inv_cancel₀ (mon_pos _).ne',one_mul])

omit h in
private theorem thread {B : Type} [AddCommGroup B] [Module K B] [Prices B]
    [Arcs B] [Gauze B] {g : Input → B}
    (l : ∀ y ∈ disc 2000 x, ∀ v, Price 2000 v → Arc (fun t => g (y+t • v))) :
    Hol g (zone x) := by
  intro r a d
  refine Gauze.arc (fun e => ?_)
  have f : Hol (fun y => e (g y)) (disc 2000 x) :=
    ArcTheory.hol_of_line (fun _ dy _ dv => e.arc (l _ dy _ dv))
  exact f a (fun t ht => (show Price 2001 (r t-x) from d ht).high (by norm_num))

theorem dry_hol : Hol (fun y => (p.dry y).chart) (zone x) :=
  thread (fun _ dy _ dv => (Dye.arc_chart _).mpr (h.dry_line dy dv))

theorem bud_on : Engine.OnBall (Wallet.cash _) (Wallet.cash _) 2001 (-(c 24 : ℝ)) p.bud x :=
  .of_bound (fun _ a d => (h.dry_hol a d).snd.snd.fst.fst)
    (fun _ hy => (h.good hy).budget)

end Center

theorem self (x : Input) : x ∈ zone x := by
  change Price _ (x-x); rw [sub_self]; exact Price.zero

theorem dir_price (i) : (Wallet.cash Input) 0 (dir i) := by
  change Price _ _
  unfold dir
  split
  · exact ⟨Price.zero,Price.one,Price.zero⟩
  · exact ⟨Price.zero,Price.zero,Price.one⟩

theorem geo_cases (i j k) : (∀ s, geo i s j k = s) ∨ ∀ s, geo i s j k = 0 := by
  by_cases a : j = 1
  · subst j; by_cases b : k = 3
    · subst k; by_cases d : i = 0 <;> simp [geo,d]
    · right; simp [geo,b]
  · right; simp [geo,a]

namespace Center
variable {p} {x : Input} (h : p.Center x)
include h

theorem tangent (i) : HasDifZ p.bud x (dir i) (p.corner x i).y :=
  h.bud_on.hasDifZ (self _) ⟨_,dir_price i⟩

theorem price {y} (d : y ∈ zone x) : Price (-(c 25 : ℝ)) (p.dye y) := by
  have g := h.good d
  obtain ⟨s,b,m,w,v,_⟩ := Dye.price_iff.mp (g.price.mono
    (by price [] : -(c 25 : ℝ) ≤ _))
  refine Dye.price_iff.mpr ⟨s,b,m,w,v,fun i =>
    Aux.price_iff.mpr ⟨?_,fun j k => ?_,Price.zero⟩⟩
  · exact Price.mono (h.bud_on.derivative d (dir_price i)) (by price [])
  · change Price _ (geo i _ j k)
    rcases geo_cases i j k with e|e
    · rw [e]; exact s
    · rw [e]; exact Price.zero

theorem hol : Hol p.dye (zone x) := by
  intro y a d
  have r : Arc (fun t => p.dry (y t)) := h.dry_hol a d
  obtain ⟨s,b,m,w,v,_⟩ := Dye.arc_iff.mp r
  refine Dye.arc_iff.mpr ⟨s,b,m,w,v,fun i =>
    Aux.arc_iff.mpr ⟨h.bud_on.arc_difZ a (.const _) d (fun _ _ => dir_price i),
      fun j k => ?_,.const 0⟩⟩
  change Arc (fun t => geo i (p.roll (y t)).s j k)
  rcases geo_cases i j k with e|e
  · simp only [e]; exact s
  · simp only [e]; exact .const 0

variable {r : ℝ} {y : Input}

omit h in
private theorem lip_aux {B : Type} [AddCommGroup B] [Module K B] [Prices B]
    [Arcs B] [Gauze B] {f : Input → B}
    (a : Hol f (zone x)) (b : ∀ z ∈ zone x, Price (-(c 25 : ℝ)) (f z))
    (m : y ∈ zone x) (d : Price r (y-x)) :
    Price (r - c 26) (f y - f x) := by
  have v : Engine.OnBall (Wallet.cash _) (Wallet.cash _) 2001 (-(c 25 : ℝ)) f x :=
    .of_bound a b
  exact Price.mono (v.lip m (self _) (p := r) d) (by price [])

theorem near_lip (m : y ∈ zone x) (d : Price r (y-x)) :
    Price (r - c 26) ((p.dye y).chart - (p.dye x).chart) :=
  lip_aux (f := fun t => (p.dye t).chart) h.hol (fun _ hz => h.price hz) m d

theorem lip (g : p.Center y) (d : Price r (y-x)) :
    Price (r - c 26) ((p.dye y).chart - (p.dye x).chart) := by
  rcases le_total 2001 r with i|i
  · exact h.near_lip (d.mono i) d
  · exact (((Dye.price_chart _ _).mpr (g.price (self _))).sub
      ((Dye.price_chart _ _).mpr (h.price (self _)))).mono (by price [i])
end Center

/-! ## Two corners as true tangent vectors -/

open Filter

/-- Push the controls one by one, with step size small enough also for
the chart-change calculus. -/
def jab := mon (c 31)
theorem nz : jab ≠ 0 := (mon_pos _).ne'

def hit (x : Input) (i : Fin 2) (t : K) := x+t • jab • dir i
theorem hit_zero (x i) : hit x i 0 = x := by rw [hit,zero_smul,add_zero]
theorem hit_fst (x i t) : (hit x i t).1 = x.1 := by simp [hit,dir]

theorem hit_price (x i) {t} (ht : t ∈ delta) : Price (c 31) (hit x i t-x) := by
  rw [hit,add_sub_cancel_left]
  simpa only [jab,add_zero,zero_add] using (mem_delta.mp ht).price.smul
    ((Price.mon (c 31)).smul (show Price 0 _ from dir_price i))

theorem hit_zone (x i) {t} (ht : t ∈ delta) : hit x i t ∈ zone x :=
  (hit_price x i ht).mono (by price [])

theorem ev : ∀ᶠ (t : K) in nhdsZ 0, t ∈ delta :=
  (eventually_high_nhdsZ 0).mono (fun t ht => by rwa [sub_zero] at ht)

abbrev Tang {B : Type} [AddCommGroup B] [Module K B] [Prices B] (f : K → B) (d : B) :=
  HasDifZ f 0 1 (jab • d)

theorem Tang.uniq {B : Type} [AddCommGroup B] [Module K B] [Prices B] [PriceGroup B]
    {f : K → B} {a b} (h : Tang f a) (g : Tang f b) : a = b :=
  smul_right_injective _ nz (HasDifZ.uniq h g)

theorem Tang.fixed {B : Type} [AddCommGroup B] [Module K B] [Prices B] [PriceGroup B]
    {f : K → B} {a} (h : Tang f a) (b : B) (e : ∀ t ∈ delta, f t = b) : a = 0 := by
  apply Tang.uniq h
  rw [Tang,smul_zero]
  exact (HasDifZ.const _).congr (ev.mono (fun t ht => (e t ht).symm))

namespace Center
variable {p} {x : Input} (h : p.Center x) (i : Fin 2)
include h

theorem tilt {t} (ht : t ∈ delta) : p.Good (hit x i t) :=
  h.good (hit_zone x i ht)

theorem probe : Tang (p.bud ∘ hit x i) (p.corner x i).y :=
  hasDifZ_line_iff.mpr ((h.tangent i).dir_smul jab)

theorem colors : Arc (p.dye ∘ hit x i) :=
  h.hol (Arc.line ..) (fun _ ht => hit_zone x i ht)

theorem stem_arc : Arc (p.stem ∘ hit x i) :=
  (Dye.arc_iff.mp (h.colors i)).2.2.1

theorem bud_arc : Arc (p.bud ∘ hit x i) :=
  ((Stem.arc_chart _).mpr (h.stem_arc i)).fst

theorem close {t} (ht : t ∈ delta) :
    Price (c 30) ((p.stem (hit x i t)).chart - (p.stem x).chart) :=
  (h.near_lip (hit_zone x i ht) (hit_price x i ht)).snd.snd.fst.mono (by price [])

theorem cols :
    Arc (fun t => (p.stem (hit x i t)).geoCol 1 3) := by
  have a := CellarTheory.travels le_rfl (fun _ ht => (h.tilt i ht).ready)
    (h.stem_arc i) (fun _ ht => by rw [hit_zero]; exact h.close i ht)
  exact a.cols.fst 1 3

theorem fits {t} (ht : t ∈ delta) :
    (p.bud (hit x i t)).Fits (p.stem x).can false p.plate.r :=
  let g := (h.tilt i ht).ready
  g.fits.transport (g.deck.buffered le_rfl) (h.ready.deck.buffered le_rfl)
    (g.matched h.ready ((h.close i ht).mono (by price [])))

theorem fit_corner :
    (p.corner x i).Fits (p.stem x).can false p.plate.r := by
  let W : Wallet Bud := ⟨_,(CellarTheory.sky h.ready.deck le_rfl).cash⟩
  have g : Engine.ArcBall W (-(c 24 : ℝ)) (p.bud ∘ hit x i) :=
    ⟨h.bud_arc i,fun _ ht => ⟨h.fits i ht,(h.tilt i ht).budget⟩⟩
  have d := (g.deriv.bound 0 zero_mem_delta).1
  rw [(h.probe i).difZ] at d
  have e := d.smul jab⁻¹
  rw [inv_smul_smul₀ nz] at e
  exact e

theorem chain : Bud.Chain (p.bud ∘ hit x i) (jab • (p.corner x i).y) :=
  HighCellarTheory.chain h.ready.deck le_rfl (fun _ => h.fits i)
    (h.bud_arc i) (fun _ ht => (h.tilt i ht).budget) (h.probe i)

omit h in
private theorem straightAux {C q r} (hc : DeckOK C false q)
    {b y : Bud} (hb : b.Fits C false q) (hy : y.Fits C false q)
    (mb : Price r b) (my : Price r y) :
    Bud.Chain (fun t => b+t • y) y :=
  HighCellarTheory.chain hc le_rfl (fun _ _ => hb.add (hy.smul _)) (.gline ..)
    (fun _ ht => mb.add (by simpa only [zero_add] using (mem_delta.mp ht).price.smul my))
    ((hasDifZ_line_iff (f := fun z => z) (x := b) (v := y)).mpr HasDifZ.id)

theorem straight :
    Bud.Chain (fun t => p.bud x + t • (p.corner x i).y) (p.corner x i).y :=
  straightAux (r := -(c 25 : ℝ)) h.ready.deck h.ready.fits (h.fit_corner i)
    (h.budget.mono (by price []))
    ((Dye.price_iff.mp (h.price (self x))).2.2.2.2.2 i).1

omit h in
private theorem scale {E : Type} [AddCommGroup E] [Module K E] [Prices E]
    [PriceGroup E] [PriceSMul K E] {F : Bud → E} {b y : Bud}
    (c : HasDifZ (fun t : K => F (b+t • y)) 0 1 (difZ F (b+(0:K) • y) y)) :
    difZ F b (jab • y) = jab • difZ F b y := by
  rw [zero_smul,add_zero] at c
  exact ((hasDifZ_line_iff.mp c).dir_smul _).difZ

theorem turn_σ :
    Tang (fun t => (p.bud (hit x i t)).σ)
      (difZ Bud.σ (p.bud x) (p.corner x i).y) := by
  have d := (h.chain i).σ
  rw [Function.comp_apply,hit_zero,scale (h.straight i).σ] at d
  exact d

theorem turn_stress :
    Tang (fun t => (p.bud (hit x i t)).stress)
      (difZ Bud.stress (p.bud x) (p.corner x i).y) := by
  have d := (h.chain i).stress
  rw [Function.comp_apply,hit_zero,scale (h.straight i).stress] at d
  exact d

theorem turn_G :
    Tang (fun t => (p.bud (hit x i t)).G)
      (difZ Bud.G (p.bud x) (p.corner x i).y) := by
  have d := (h.chain i).G
  rw [Function.comp_apply,hit_zero,scale (h.straight i).G] at d
  exact d

/-! ### Fixed quantities and the source terms -/

theorem lam : (p.corner x i).y.lam = 0 := by
  have a := Bud.eye_lam.hasDifZ (h.probe i)
  rw [Eye.smul] at a
  exact Tang.fixed a 0 (fun _ ht => (h.tilt i ht).ready.lam)

theorem field : (p.corner x i).y.W = 0 := by
  have a := Bud.eye_W.hasDifZ (h.probe i)
  rw [Eye.smul] at a
  exact Tang.fixed a Prime.stem.W (fun _ ht => (h.tilt i ht).station.W)

theorem w : (p.corner x i).y.w = 0 := by
  have a := Bud.eye_w.hasDifZ (h.probe i)
  rw [Eye.smul] at a
  refine Tang.fixed a ((p.roll x).beta • axisZ) (fun t ht => ?_)
  have g := h.tilt i ht
  refine g.station.w.trans ?_
  rw [Reel.beta, Reel.beta, g.knot.rotation, h.knot.rotation, g.knot.mass,
    h.knot.mass, mass, mass, hit_fst]

theorem nu {j} (a : ¬(p.stem x).Active j) : (p.corner x i).y.nu j = 0 := by
  have t := ((Eye.eval j).comp Bud.eye_nu).hasDifZ (h.probe i)
  rw [Eye.smul] at t
  refine Tang.fixed t 0 (fun _ ht => ?_)
  have g := h.tilt i ht
  refine g.ready.nu ?_
  unfold Stem.Active at *
  rw [g.flag,← h.flag]
  exact a

theorem no_mass : difZ Bud.σ (p.bud x) (p.corner x i).y = 0 := by
  refine Tang.fixed (h.turn_σ i) (mass x) (fun t ht => ?_)
  have g := h.tilt i ht
  exact g.station.mass.trans (g.knot.mass.trans (congrArg (Prod.fst ∘ Prod.snd) (hit_fst x i t)))

theorem control (t : K) :
    (hit x i t).2 = t • jab • (dir i).2 := by simp [hit, h.zero]

omit h in
private theorem linear {f : K → K} (a : Arc f) (r : K) :
    Tang (fun t => (t*(jab*r))*f t) (r*f 0) := by
  have l : HasDifZ (fun t => t*(jab*r)) (0:K) 1 (jab*r) := by
    simpa using (HasDifZ.id (x := (0:K)) (v := (1:K))).mul (.const (jab*r))
  exact (l.mul (a.hasDifZ zero_mem_delta 1)).congr_value (by simp [mul_assoc])

theorem sine_arc : Arc (fun t => (p.roll (hit x i t)).s) :=
  (Dye.arc_iff.mp (h.colors i)).1

theorem stress_eq :
    difZ Bud.stress (p.bud x) (p.corner x i).y = if i = 0 then 0 else (p.roll x).s^2 := by
  have d := linear ((h.sine_arc i).pow 2) (dir i).2.2
  rw [hit_zero, show (dir i).2.2 * (p.roll x).s^2 = _ from ?_] at d
  refine (h.turn_stress i).uniq (d.congr (ev.mono (fun t ht => ?_)))
  · have g := h.tilt i ht
    symm
    exact g.station.stress.trans (g.stress.trans (by rw [h.control]; rfl))
  · by_cases a : i = 0 <;> simp [a,dir]

omit h in
theorem column :
    (p.stem x).cols (p.corner x i) =
      ((dir i).2.1*(p.roll x).s) • (p.stem x).geoCol 1 3 := by
  unfold Stem.cols
  simp only [corner, geo, Pi.zero_apply, zero_smul, add_zero]
  rw [Finset.sum_eq_single 1]
  · rw [Pi.single_eq_same,Finset.sum_eq_single 3]
    · by_cases a : i = 0 <;> simp [dir,a]
    · intro _ _ b; simp [b]
    · simp
  · intro _ _ b; simp [b]
  · simp

theorem track {t} (ht : t ∈ delta) :
    let y := hit x i t
    (p.bud y).G + ((t*(jab*(dir i).2.1))*(p.roll y).s) •
      (p.stem y).geoCol 1 3 = 0 := by
  have g := h.tilt i ht
  have d := g.station.gap
  rw [g.station.knob,g.knob,h.control] at d
  exact d

theorem gap :
    (p.stem x).dG (p.corner x i).y + (p.stem x).cols (p.corner x i) = 0 := by
  rw [column]
  apply Gauze.ext
  intro e
  rw [Eye.zero]
  have j := linear ((h.sine_arc i).mul (e.arc (h.cols i))) (dir i).2.1
  have d := (e.hasDifZ (h.turn_G i)).add j
  rw [Eye.smul, ← smul_add,hit_zero] at d
  rw [Eye.add, Eye.smul, smul_eq_mul, mul_assoc]
  refine Tang.fixed d 0 (fun t ht => ?_)
  rw [← mul_assoc (t*_)]
  simpa only [Eye.add, Eye.smul, Eye.zero, smul_eq_mul] using
    congrArg e.view (h.track i ht)

end Center

def shearEye (wind : Word) (θ : K) : Eye Sheaf Sheaf where
  view := Sheaf.act (KS3.az θ) (θ • wind)
  add _ _ := Sheaf.act_add ..
  smul _ _ := Sheaf.act_smul ..
  price h := FitKit.Sheaves.Sheaf_price_act h _ _
  arc h := FitKit.Sheaves.Sheaf_arc_act h _ _

theorem Tang.eye {B E : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
    [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
    {f : K → B} {b} (h : Tang f b) (e : Eye B E) : Tang (fun t => e (f t)) (e b) := by
  simpa only [Tang, Eye.smul] using e.hasDifZ h

theorem Tang.same {B : Type} [AddCommGroup B] [Module K B] [Prices B] [PriceGroup B]
    {f g : K → B} {a b} (h : Tang f a) (i : Tang g b) (e : ∀ t ∈ delta, f t = g t) :
    a = b :=
  Tang.uniq (h.congr (ev.mono e)) i

namespace Center
variable {p} {x : Input} (h : p.Center x)
include h

theorem covary {y} (g : p.Center y) (i) (wind : Word) (θ : K)
    (e : ∀ t ∈ delta, p.bud (hit y i t) = Bud.turn wind θ (p.bud (hit x i t))) :
    (p.corner y i).y = Bud.turn wind θ (p.corner x i).y := by
  have c := h.probe i
  have d := g.probe i
  rw [Bud.turn,Bud.act,h.w,h.field,Matrix.mulVec_zero]
  refine Bud.ext ((g.lam i).trans (h.lam i).symm)
    ((d.eye Bud.eye_b).same (c.eye Bud.eye_b) (fun t ht => (congrArg Bud.b (e t ht) :)))
    (g.w i) (g.field i)
    ((d.eye Bud.eye_nu).same (c.eye Bud.eye_nu) (fun t ht => (congrArg Bud.nu (e t ht) :))) ?_
  exact (d.eye Bud.eye_X).same ((c.eye Bud.eye_X).eye (shearEye wind θ))
    (fun t ht => (congrArg Bud.X (e t ht) :))

def rotate (x : Input) (θ : K) : Input := ((z x,mass x,az x+θ),x.2)

theorem spun (θ) : p.Center (rotate x θ) :=
  ⟨⟨h.works,h.frame,h.tick⟩,h.slot,h.pond,h.zero⟩

theorem turned_stem (θ) :
    p.stem (rotate x θ) = (p.stem x).turn (p.roll x).wind θ :=
  h.station.turn θ

theorem turned_corner (θ i) :
    p.corner (rotate x θ) i = (p.corner x i).turn (p.roll x).wind θ := by
  refine Aux.ext (h.covary (h.spun θ) i _ _ (fun t ht => ?_)) rfl rfl
  have g := h.tilt i ht
  have e : hit (rotate x θ) i t = rotate (hit x i t) θ := by
    refine Prod.ext ?_ rfl
    rw [hit_fst,rotate,rotate]
    unfold z mass az
    rw [hit_fst]
  rw [e,h.wind,←g.wind]
  exact congrArg Stem.toBud (g.station.turn θ)

theorem turn (θ) :
    p.dye (rotate x θ) = (p.dye x).turn θ :=
  Dye.ext rfl rfl (h.turned_stem θ) rfl rfl (funext (h.turned_corner θ))

theorem at_pole (e : z x = 0) (θ i) :
    (p.corner (rotate x θ) i).y = (p.corner x i).y := by
  rw [h.turned_corner]
  symm
  refine h.covary h i _ _ (fun t ht => ?_)
  have g := h.tilt i ht
  obtain ⟨_,_,_,s⟩ := (h.works.toValid.knot g.frame g.tick).2
  have f : z (hit x i t) = 0 := by rw [z,hit_fst]; exact e
  rw [h.wind,←g.wind]
  exact ((g.station.pole (s.trans (by rw [f,mul_zero]))).axial θ).symm

/-! ### Tip estimates -/

def bottom (x : Input) : Input := ((0,mass x,az x),x.2)

theorem reset : p.Center (bottom x) :=
  ⟨⟨h.works,h.frame,slot_tick zero_slot⟩,zero_slot,h.pond,h.zero⟩

theorem tip_est {r} (d : Price r (p.roll x).s) :
    Price (r-c 26) ((p.dye x).chart - (p.dye (bottom x)).chart) := by
  obtain ⟨a,t,u,e⟩ := (h.works.toValid.knot h.frame h.tick).2
  have z' : Price r (z x) := by
    have e' : (p.roll x).s = a*z x := e
    rw [e'] at d
    simpa only [inv_mul_cancel_left₀ t.ne',neg_zero,zero_add] using u.priceu.low.inv.mul d
  refine h.reset.lip h ⟨⟨?_,?_,?_⟩,?_⟩
  · simpa only [bottom, Prod.fst_sub,sub_zero] using z'
  all_goals simp [bottom,mass,az,Price.zero]

theorem tip_jab {r} (d : Price r (p.roll x).s) (i) :
    Price (r-c 26) ((p.corner x i).y-(p.corner (bottom x) i).y) :=
  (((h.tip_est d).snd.snd.snd.snd.snd i)).1

omit h in
private theorem of_tip {B : Type} [AddCommGroup B] [Module K B] [Prices B]
    [PriceGroup B] [PriceSMul K B] {s : K} {b : B}
    (g : ∀ r, Price r s → Price (r-c 26) b) :
    PriceTilt (-(c 32 : ℝ)) s b := by
  by_cases e : s = 0
  · subst s
    rw [zero_of_price (a := b) (fun r => by simpa using g (r+c 26) Price.zero)]
    exact PriceTilt.zero
  obtain ⟨r,v⟩ := exists_exact e
  exact ⟨_,(v.low.inv.smul (g r v.price)).mono (by price []), (smul_inv_smul₀ e b).symm⟩

theorem tip :
    PriceTilt (-(c 32 : ℝ)) (p.roll x).s ((p.dye x).chart - (p.dye (bottom x)).chart) :=
  of_tip fun _ => h.tip_est

theorem bud_tilt (i) : (p.corner x i).y.Tilt (-(c 32 : ℝ)) (p.roll x).s (p.roll x).wind := by
  intro θ
  apply of_tip
  intro r d
  change Price _ (((p.corner x i).turn _ θ).y - _)
  rw [←h.turned_corner]
  have g := (h.spun θ).tip_jab d i
  rw [show bottom (rotate x θ) = rotate (bottom x) θ from rfl,
    h.reset.at_pole rfl] at g
  exact g.sub_trans (h.tip_jab d i).sub_symm

omit h in
private theorem geo_tilt (i j k) :
    PriceTilt (-(c 32 : ℝ)) (p.roll x).s ((p.corner x i).geo j k) := by
  change PriceTilt _ _ (geo i (p.roll x).s j k)
  rcases geo_cases i j k with e|e
  · rw [e]; exact ⟨1,Price.one.mono (by price []),(mul_one _).symm⟩
  · rw [e]; exact .zero

theorem corner_law (i) : (p.dye x).Corner i (p.corner x i) where
  lam := h.lam i
  W := h.field i
  w := h.w i
  mass := h.no_mass i
  stress := h.stress_eq i
  geo := rfl
  phase := rfl
  G := h.gap i
  tilt := ⟨h.bud_tilt i,fun _ => geo_tilt ..,fun _ => geo_tilt ..⟩
  nu := h.nu i

theorem solved : (p.roll x).knob 0 = 0 ∧ (p.roll x).stress 0 = 0 := by
  rw [h.knob, h.stress,h.zero]; simp

theorem central :
    p.roll x = tape p.k p.q (z x) (mass x) 0 := by rw [roll,h.zero]

theorem taper : Taper (p.roll x).s (z x) :=
  (h.works.toValid.knot h.frame h.tick).2

theorem low {r} (w : Low r p.q.ell) : (p.roll x).r ≤ r :=
  h.knot.reach.ell_price.low_iff.mp (by rw [h.knot.ell]; exact w)

theorem run :
    (p.dye x).Run Prime.stem.W p.q (mass x) (az x) where
  circle := h.station.reach.circle
  cosine := show mon 5 ≤ (p.roll x).c from h.central.symm ▸
    h.works.toValid.cosine h.frame.port h.tick h.frame.mass
  beta_pos := h.knot.beta_pos
  beta := h.knot.beta_price
  beta_inv := h.knot.beta_low.inv
  offset := h.knot.level_bound _
  w := h.station.w
  field := h.station.W
  mass := h.station.mass.trans h.knot.mass
  stress := h.station.stress.trans h.solved.2
  frm := rfl
  τ := rfl
  b := by
    funext i
    change |(p.roll x).wire 1 Hart.Species.σ i| = 1
    unfold Reel.wire Hart.Species.σ
    split
    · split <;> simp
    · exact abs_one
  flag := h.station.flag
  wind := h.station.wind
  wind_zero := h.station.wind_zero
  wind_price := h.station.wind_price
  sat := h.station.sat.trans (by rw [h.knot.ts]; rfl)
  ears_sat d := h.station.ears_sat (by rw [h.knot.ts]; exact d)
  width := h.station.width.trans (by rw [h.knot.ell,h.knot.ts]; rfl)
  perfect w := (h.station.perfect h.solved.1).up (h.low w)
  corners := h.corner_law
  corner_fit i w _ := Bud.Fits.mono (h.fit_corner i) (h.width_r ▸ h.low w)
  price := (h.price (self _)).mono (by price [])

theorem same_start {b} (w : width p.q = width b) (e : z x = 0)
    (g : (Station.mk p.k b).Center x) :
    p.dye x = (Station.mk p.k b).dye x := by
  let p' := Station.mk p.k b
  have f (y) (d : p.Good y) (d' : p'.Good y) (e : z y = 0) :
      p.roll y = p'.roll y := by
    rw [roll,roll,e,d.works.toValid.start d.frame,d'.works.toValid.start d'.frame]
    unfold loft
    rw [w]
  have r := f x h.toGood g.toGood e
  suffices p.corner x = p'.corner x by
    change Dye.mk (p.roll x).s (p.roll x).c ((p.roll x).stem _) (p.roll x).wind
      (p.roll x).beta (p.corner x) = _
    rw [r, this]; rfl
  funext i
  refine Aux.ext ((h.probe i).same (g.probe i) (fun t ht => ?_)) (by
    change geo i (p.roll x).s = _
    rw [r]; rfl) rfl
  have q := f _ (h.tilt i ht) (g.tilt i ht) (by rw [z,hit_fst]; exact e)
  dsimp only [Function.comp_apply, bud, stem]
  rw [q]

/-- Secant approximation for joint lifts. -/
theorem approx_corner (i) {r : ℝ} (d : 2001 ≤ r) :
    Price (r-c 26) ((mon r)⁻¹ • (p.bud (x+mon r • dir i) - p.bud x) - (p.corner x i).y) := by
  have dx : Price r ((x+mon r • dir i)-x) := by
    rw [add_sub_cancel_left]
    simpa only [add_zero] using (Price.mon r).smul (show Price 0 _ from dir_price i)
  have f := h.bud_on.remainder (dx.mono d) (self x) (p := r) dx
  rw [add_sub_cancel_left,
    h.bud_on.difZ_smul (self x) ⟨_,dir_price i⟩] at f
  have k := (ExactPrice.mon r).low.inv.smul (show Price _ _ from f)
  rw [smul_sub,inv_smul_smul₀ (mon_pos _).ne'] at k
  exact k.mono (by price [])

end Center
end Station

/-! ## Joint -/

section
variable {A R : Type} [Reps A R] {U : Set A}

private theorem joint_limit {b : A → Bud}
    (h : ∀ p, ∃ g, Bud.Joint g U ∧ ∀ t ∈ U, Price p (g t - b t)) :
    Bud.Joint b U := by
  constructor <;> apply LiftsOn.limit <;> intro p <;> obtain ⟨_,j,m⟩ := h p
  · exact ⟨_,j.lam,fun t ht => (m t ht).1⟩
  · exact ⟨_,j.b,fun t ht => (m t ht).2.1⟩
  · exact ⟨_,j.w,fun t ht => (m t ht).2.2.1⟩
  · exact ⟨_,j.W,fun t ht => (m t.1 ht).2.2.2.1 t.2⟩
  · exact ⟨_,j.nu,fun t ht => (m t ht).2.2.2.2.1⟩
  · exact ⟨_,j.X,fun t ht => (m t.1 ht.1).2.2.2.2.2 _ _⟩

abbrev st (k : Play) (q : Port) := Station.mk k q

structure Joint (k : Play) (q : A → Port) (x : A → Input) (U : Set A) : Prop where
  valid : k.Valid
  port : LiftsOn q U
  arg : LiftsOn x U
  good : ∀ t ∈ U, (st k (q t)).Good (x t)

namespace Joint
variable {k : Play} {q : A → Port} {x : A → Input} (l : Joint k q x U)
include l

theorem roll : LiftsOn (fun t => (st k (q t)).roll (x t)) U :=
  let d : Roll q (mass ∘ x) (fun t => (x t).2) U :=
    ⟨fun t ht => (l.good t ht).frame,l.port,l.arg.fst.snd.fst,l.arg.snd⟩
  d.tape l.valid l.arg.fst.fst (fun t ht => (l.good t ht).tick)

theorem deck :
    Reel.Joint (fun t => (st k (q t)).roll (x t)) (az ∘ x) U :=
  Deck.joint (fun t ht => (l.good t ht).knot.reach) l.roll l.arg.fst.snd.snd

variable (c' : ∀ t ∈ U, (st k (q t)).Center (x t))
include c'

theorem corner (i) : Bud.Joint (fun t => ((st k (q t)).corner (x t) i).y) U := by
  apply joint_limit
  intro r
  let s : ℝ := max 2001 (r+c 26)
  have d : Price s (mon s • dir i) := by
    simpa only [add_zero] using (Price.mon s).smul (show Price 0 _ from Station.dir_price i)
  have m : Joint k q (fun t => x t + mon s • dir i) U := by
    refine ⟨l.valid,l.port,l.arg.add (.const _), fun t ht => (c' t ht).near ?_⟩
    rw [add_sub_cancel_left]
    exact d.mono (le_trans (by norm_num) (le_max_left _ _))
  exact ⟨_,(m.deck.stem.bud.sub l.deck.stem.bud).smul (.const (mon s)⁻¹),
    fun t ht => ((c' t ht).approx_corner i (le_max_left ..)).mono
      (le_sub_iff_add_le.mpr (le_max_right ..))⟩

theorem dye : Dye.Joint (fun t => (st k (q t)).dye (x t)) U := by
  have j := Reel.lifts_iff.mp l.roll
  refine ⟨j.snd.fst,j.snd.snd.fst,l.deck.stem,l.deck.wind,
    j.snd.snd.snd.fst.mul j.fst.snd.snd.snd,fun i =>
      ⟨l.corner c' i,.pi (fun a => .pi (fun b => ?_)),.const 0⟩⟩
  change LiftsOn (fun t => geo i ((st k (q t)).roll (x t)).s a b) U
  rcases Station.geo_cases i a b with e|e
  · exact j.snd.fst.congr (fun _ _ => (e _).symm)
  · exact (LiftsOn.const 0).congr (fun _ _ => (e _).symm)

end Joint
end

/-! ## Clock in the final contract -/

def input (q : Port) (t σ α : K) := base (t*stride q) σ α

@[instance_reducible] def palette (k : Play) : Palette where
  go q t σ α := (st k q).dye (input q t σ α)

variable {k : Play} (v : k.Works) {q : Port} (h : q.Admits)
variable {t σ : K} (ht : t ∈ road) (hm : σ ∈ pond)

theorem road_zero : (0:K) ∈ road := by constructor <;> norm_num

theorem lake_pond : pond ⊆ lake.seg :=
  Set.Icc_subset_Icc (by norm_num : (0.79:K) ≤ 0.8) (by norm_num : (1.2:K) ≤ 1.21)

include h in
theorem delta_input {r} {t' σ' α α'}
    (d : Price r (t-t',σ-σ',α-α')) :
    Price r (input q t σ α - input q t' σ' α') := by
  have w : Price 0 (stride q) := (kBox (stride_mem h) (b := Budget.base)).priceu
  refine ⟨⟨?_,d.2⟩,?_⟩
  · change Price r (t * stride q - t'*stride q)
    simpa only [add_zero, sub_mul] using d.1.mul w
  · change Price _ (0-0)
    rw [sub_self]; exact Price.zero

include v h ht hm in
theorem center (α) : (st k q).Center (input q t σ α) :=
  ⟨⟨v,⟨h,lake_pond hm,Price.zero⟩,slot_tick (stride_slot h ht)⟩,
    stride_slot h ht,hm,rfl⟩

theorem bottom (q t σ α) :
    Station.Center.bottom (input q t σ α) = input q 0 σ α := by
  unfold input; rw [zero_mul]; rfl

include v

theorem joint {A R : Type} [Reps A R] {U : Set A} {q : A → Port} {t σ α : A → K}
    (g : ∀ i ∈ U, (q i).Admits ∧ t i ∈ road ∧ σ i ∈ pond)
    (l : LiftsOn q U) (f : LiftsOn t U) (m : LiftsOn σ U) (b : LiftsOn α U) :
    Joint k q (fun i => input (q i) (t i) (σ i) (α i)) U ∧
      ∀ i ∈ U, (st k (q i)).Center (input (q i) (t i) (σ i) (α i)) :=
  let c' i hi := center v (g i hi).1 (g i hi).2.1 (g i hi).2.2 (α i)
  let r : Roll q σ (fun _ => 0) U := ⟨fun i hi => (c' i hi).frame,l,m,.const _⟩
  ⟨⟨v.toValid,l,((f.mul r.stride).pair (m.pair b)).pair (.const _),
    fun i hi => (c' i hi).toGood⟩,c'⟩

theorem ok : letI := palette k; PaletteOK := by
  let := palette k
  exact {
    run h ht hm α := (center v h ht hm α).run
    endpt {q σ} h hm α := by
      change (tape k q (1*stride q) σ 0).c = _
      rw [one_mul]
      exact (v.toValid.endpt h (lake_pond hm)).1
    taper {q t σ} h ht hm α := by
      obtain ⟨a,b,c',e⟩ := (center v h ht hm α).taper.trans (stride_taper h t)
      exact ⟨a,b,c'.priceu,e.trans (mul_assoc ..).symm⟩
    level h ht hm hn α :=
      (center v h ht hm α).knot.level_step (center v h ht hn α).knot
        (v.toValid.step h (slot_tick (stride_slot h ht)) (lake_pond hm) (lake_pond hn)) α
    turn h ht hm α := (center v h ht hm α).turn
    flag h ht hu hm hn α β :=
      (center v h ht hm α).flag.trans (center v h hu hn β).flag.symm
    wind h ht hu hm hn α β :=
      (center v h ht hm α).wind.trans (center v h hu hn β).wind.symm
    start {p q σ} h g ell ts hm α := by
      have a := center v h road_zero hm α
      have b := center v g road_zero hm α
      change (st k p).dye (input p 0 σ α) = (st k q).dye (input q 0 σ α)
      simp only [input,zero_mul] at a b ⊢
      exact a.same_start (show width p = width q by unfold width; rw [ell,ts]) rfl b
    pole {q σ} h hm α := by
      have a := center v h road_zero hm α
      obtain ⟨_,_,_,e⟩ := a.taper
      exact a.station.pole (e.trans (show _ * (0 * stride q) = 0 by rw [zero_mul,mul_zero]))
    tip h ht hm α := by
      have d := (center v h ht hm α).tip
      rw [bottom] at d; exact d
    joint g l f m b :=
      let j := joint v g l f m b
      j.1.dye j.2
    back_joint g l f m b :=
      let j := joint v g l f m b
      j.1.deck.back (fun i hi => (j.2 i hi).solved.1)
    arc {q t σ α} h g f m b d :=
      let a := center v h (g 0 zero_mem_delta).1 (g 0 zero_mem_delta).2 (α 0)
      a.hol (f.mul (.const (stride q)) |>.pair (m.pair b) |>.pair (.const 0))
        (fun i hi => (delta_input h (d i hi)).mono (by price []))
    lip {q t u σ τ α β r} h ht hu hm hn d :=
      ((center v h hu hn β).lip (center v h ht hm α) (delta_input h d)).mono
        (by price [])
  }

theorem developed : letI := palette k; Developed := by
  let := palette k
  refine ⟨fun {q t σ} h ht hm => ?_⟩
  have g := center v h ht hm 0
  exact
    ⟨tape k q (t*stride q) σ 0,
      { reach := g.knot.reach
        ell := g.knot.ell
        ts := g.knot.ts
        mass := g.knot.mass
        stem := fun _ => rfl
        beta := fun _ => rfl
        wind := fun _ => rfl
        s := fun _ => rfl
        c := fun _ => rfl
        knob := g.solved.1
        stress := g.solved.2
        bound := g.knot.bound
        finish := fun e => by
          rw [e, one_mul]
          exact (v.toValid.endpt h (lake_pond hm)).2 }⟩

end Pressed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion
