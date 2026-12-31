module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarRelay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarThrough

/-!
# Families for the estimates on calibration and feedback

We only need to do estimates on the cells of certain tiles.
The geometry is specified by a profile (besides the pilot width,
an optional yaw width and a list of optional time widths).
We record here how to use these estimates with data given just in
terms of prices, regularity in the cabin, paths, etc.

This starts the proof of `RelayTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile StageFloor Set
open scoped Matrix

variable [Request] [Design] [Block]

theorem cycle_pos : 0 < cycle := div_pos K.pi_pos (mon_pos _)

theorem ftn_cycle : ftn * cycle = K.pi := mul_div_cancel₀ _ (mon_pos _).ne'

theorem cycle_price : ExactPrice (-life) cycle := by zprice []

/-! ## Circle tiles -/

def circle (P : K) (q : K → ℝ) : Tile K where
  dom := univ
  path f := Arc f ∧ ∃ T, MapsTo f delta (disc (q T) T)
  sync x y := ∃ j, IntK j ∧ x = y + P*j
  mem _ := mapsTo_univ ..
  src _ := trivial
  dst _ := trivial
  const _ := ⟨.const _, _, fun _ _ => mem_disc_self⟩
  refl _ := ⟨0, IntK.zero, by rw [mul_zero, add_zero]⟩

section
variable {P : K} {q : K → ℝ} {f g : K → K} {w : ℝ}

theorem circle_shift (h : (circle P q).path f)
    (g' : Arc g) (size : ∀ z ∈ delta, High w (g z)) (hw : ∀ T, q T ≤ w) :
    (circle P q).path (fun z => f z + g z) := by
  obtain ⟨a, T, m⟩ := h
  exact ⟨a.add g', T, fun z hz =>
    disc_subset (m hz) (add_mem_disc ((size z hz).mono (hw _)))⟩

theorem circle_sync {x y : K} (h : (circle P q).sync x y) (d : K) :
    (circle P q).sync (x+d) (y+d) := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨_, hj, add_right_comm ..⟩

end

/-! ## Profile, tiles -/

structure Profile (p : Pilot) where
  worthy : p.Worthy
  yaw : ℝ
  pos : 0 ≤ yaw
  q : K → ℝ
  lo : ∀ T, -life ≤ q T
  hi : ∀ T, q T ≤ 0

variable {p : Pilot} (W : Profile p)

def basic (h : p.Worthy) : Profile p :=
  ⟨h, p.width, h.width, fun _ => 0, fun _ => by price [], fun _ => le_rfl⟩

variable {X Y : Type}

namespace Profile

include W in
theorem width : 0 < p.width := by price [W.worthy.width_lo]

include W in
theorem thin : p.width ≤ lumen / 100 := by price [W.worthy.width_hi]

theorem to_w (T) : W.q T ≤ p.width :=
  (W.hi T).trans W.width.le

abbrev hour := circle cycle W.q

abbrev desk (S : Tile X) := S.prod W.hour

def hall (S : Tile X) : Hall X where
  desk := W.desk S
  w := p.width
  p := fun _ => W.yaw
  hw := W.width.le
  hp _ := W.pos
  path_add h ha size := ⟨h.1, circle_shift h.2 ha size W.to_w⟩
  sync_add h _ := ⟨h.1, circle_sync h.2 _⟩

abbrev room [AxK.Theory] (S : Tile X) := (W.hall S).room

end Profile

variable {X' Y' : Type} [Reps X X'] [Reps Y Y'] {S : Tile X} {U : Tile Y}
variable {A A' : Type} [Reps A A'] [Prices A] [Arcs A] {u v : ℝ}

/-! ## Single fields, families -/

structure LitF (f : KV 4 → A) : Prop where
  wide : WideF cycle p.width f
  yaw : YawF W.yaw f
  scan : ∀ T, ScanF T (W.q T) f

structure Lit (c : Pair) : Prop where
  wide : Wide cycle p.width c
  yaw : Yaw W.yaw c
  scan : ∀ T, Scan T (W.q T) c

theorem Lit.bulk {W} {c : Pair} (h : Lit (p := p) W c) : LitF W c.1 :=
  ⟨h.wide.bulk, h.yaw.bulk, fun T => (h.scan T).bulk⟩

variable [AxK.Theory]

abbrev Field (S : Tile X) (v : ℝ) (f : X → KV 4 → A) : Prop :=
  (W.room S).Cell v (fun z => f z.1 z.2)

/-- The whole profile of widths, with parameter regularity. -/
structure Film (S : Tile X) (v : ℝ) (c : X → Pair) : Prop where
  bulk : Field W S v (fun i => (c i).1)
  screen : Field W S v (fun i => display (c i).2)
  sym {i} : i ∈ S.dom → SymF (c i).1

theorem Profile.stage :
    (W.room S).Map S Prod.fst :=
  by
    have h := Map.fst.comp (W.hall S).clock
    exact h

theorem Profile.cast {r : X → Y} (hr : S.Map U r) :
    (W.room S).Map (W.room U) (fun z => (r z.1, z.2)) where
  lifts := (hr.comp W.stage).lifts.pair (.snd .id)
  mem _ h := ⟨⟨hr.mem h.1.1, trivial⟩, h.2⟩
  path h := ⟨⟨hr.path h.1.1, h.1.2⟩, h.2⟩
  sync h := ⟨⟨hr.sync h.1.1, h.1.2⟩, h.2⟩

variable {W} {f : X → KV 4 → A} {c : X → Pair}

theorem Field.reindex (h : Field W S v f) {r} (hr : U.Map S r) :
    Field W U v (fun j => f (r j)) :=
  h.comp (W.cast hr)

theorem Film.reindex (h : Film W S v c) {r} (hr : U.Map S r) :
    Film W U v (fun j => c (r j)) :=
  ⟨h.bulk.reindex hr, h.screen.reindex hr, fun e => h.sym (hr.mem e)⟩

/-! ## Comparison on the closed cabin -/

structure PlaysF (W : Profile p) (S : Tile X) (v : ℝ) (f : X → KV 4 → A) : Prop where
  lit {i} : i ∈ S.dom → LitF W (f i)
  cost {i} : i ∈ S.dom → CostF v (f i)
  joint : JointF S.dom f
  path {a} : S.path a → PathF (fun z => f (a z))
  same {i j} : S.sync i j → EqOn (f i) (f j) cabin

structure Plays (W : Profile p) (S : Tile X) (v : ℝ) (c : X → Pair) : Prop where
  lit {i} : i ∈ S.dom → Lit W (c i)
  cost {i} : i ∈ S.dom → Cost v (c i)
  joint : Joint S.dom c
  path {a} : S.path a → PathPair (fun z => c (a z))
  same {i j} : S.sync i j → Same (c i) (c j)

namespace Profile

def reel (W : Profile p) (S : Tile X) : Reel X where
  w := p.width
  p := fun _ => W.yaw
  era i := { _t | i ∈ S.dom }
  legs := { b | S.path b.1 ∧ W.hour.path b.2 }
  sync i t j s := S.sync i j ∧ W.hour.sync t s
  probe := fun _ _ _ => False
  hw := W.width.le
  hp _ := W.pos
  thick h _ _ := h
  legs_era h _ hz := S.mem h.1 hz
  sync_era h := ⟨S.src h.1, S.dst h.1⟩
  probe_ok h := h.elim

-- To compare room cells.

omit [AxK.Theory] [Reps X X'] in
theorem move {a} (h : (W.reel S).Move .base a) : (W.desk S).path a := by
  induction h with
  | const ht => exact (W.desk S).const ⟨ht, trivial⟩
  | leg g => exact g
  | scan _ g => exact g.elim
  | add _ a g ih => exact (W.hall S).path_add ih a g

omit [AxK.Theory] [Reps X X'] in
theorem link {b d} (h : (W.reel S).Link b d) : (W.desk S).sync b d := by
  induction h with
  | refl g => exact (W.desk S).refl ⟨g, trivial⟩
  | sync g => exact g
  | add _ g ih => exact (W.hall S).sync_add ih g

theorem one_way :
    ((W.reel S).room .base).Map (W.room S) (fun x => x) where
  lifts := .id
  mem _ h := ⟨⟨h.1, trivial⟩, h.2⟩
  path h := ⟨move h.1, h.2⟩
  sync h := ⟨link h.1, h.2⟩

theorem return_map :
    (W.room S).Map ((W.reel S).room .base) (fun x => x) where
  lifts := .id
  mem _ h := ⟨h.1.1, h.2⟩
  path h := ⟨Reel.Move.leg h.1, h.2⟩
  sync h := ⟨Reel.Link.sync h.1, h.2⟩

end Profile

variable [AddCommGroup A] [Module K A] [Cart A] [KGeom]

theorem Field.reel (h : Field W S v f) : (W.reel S).F .base v f :=
  Reel.Full.base (h.comp Profile.one_way)

omit [AxK.Theory] [KGeom] [Reps X X'] [Reps A A'] in
theorem leg_iff [ArcTheory] {a : X → K → A} :
    (∀ i t, (i, t) ∈ (W.reel S).legs → ∀ d, High p.width d →
      Arc (fun z => a (i z) (t z + d))) ↔
    (∀ i, S.path i → ∀ T, Arc (fun z => a (i z) T)) ∧
      ∀ i ∈ S.dom, ∀ T, Hol (a i) (disc (W.q T) T) := by
  constructor
  · intro h
    constructor
    · intro i hi T
      simpa only [add_zero] using h _ _ ⟨hi, W.hour.const (mem_univ T)⟩ 0 .zero
    · intro i hi T _ ht m
      simpa only [add_zero] using h _ _ ⟨S.const hi, ht, T, m⟩ 0 .zero
  · rintro ⟨arc, hol⟩ i t h d hd
    obtain ⟨ht, T, m⟩ := circle_shift h.2 (.const d) (fun _ _ => hd) W.to_w
    exact arc_diag (fun z y => a (i z) (t y + d))
      (fun _ hz => hol _ (S.mem h.1 hz) T ht m)
      (fun _ _ => arc _ h.1 _)

omit [AxK.Theory] [KGeom] [Reps X X'] in
theorem link_iff {B : Type} {a : X → K → B} :
    (∀ i t j s, (W.reel S).sync i t j s → ∀ d, High p.width d →
      a i (t+d) = a j (s+d)) ↔
    (∀ i j, S.sync i j → ∀ t, a i t = a j t) ∧
      ∀ i ∈ S.dom, PerK cycle (a i) := by
  constructor
  · intro h
    constructor
    · intro i j e t
      simpa only [add_zero] using h _ _ _ _ ⟨e, W.hour.refl (mem_univ t)⟩ 0 .zero
    · intro i hi t k hk
      simpa only [add_zero] using h _ _ _ t ⟨S.refl hi, k, hk, rfl⟩ 0 .zero
  · rintro ⟨same, per⟩ i _ j s ⟨e, k, hk, rfl⟩ d _
    rw [same _ _ e, add_right_comm s, per _ (S.dst e) _ _ hk]

variable [ArcTheory]

theorem Field.plays (h : Field W S v f) : PlaysF W S v f := by
  have g := h.reel
  have arc y (hy : y ∈ annulus) := (leg_iff (a := fun i t => f i (ktx t y))).mp
    fun _ _ e _ hd => g.arc _ _ e _ hd y (tx_cabin.mpr hy)
  have eq y (hy : y ∈ annulus) := (link_iff (a := fun i t => f i (ktx t y))).mp
    fun _ _ _ _ e _ hd => g.eq _ _ _ _ e _ hd y (tx_cabin.mpr hy)
  exact {
    lit := fun hi => {
      wide := {
        reg := (g.reg _).mono fun _ hx => ⟨hx, hi⟩
        per := Plain.per_iff.mpr fun y hy => (eq y hy).2 _ hi
        scan := fun T y hy =>
          ((arc y (tx_cabin.mp hy)).2 _ hi T).mono (disc_anti (W.hi T))
      }
      yaw := fun _ hx => g.yaw _ _ ⟨hx, hi⟩
      scan := fun T y hy => (arc y (tx_cabin.mp hy)).2 _ hi T
    }
    cost := fun hi _ hx => g.price _ _ ⟨hx, hi⟩
    joint := g.joint.mono fun _ h => ⟨h.2, h.1⟩
    path := fun ha x hx => by
      simpa only [ktx_ksp] using (arc _ (sp_annulus hx)).1 _ ha (x 0)
    same := fun e x hx => by
      simpa only [ktx_ksp] using (eq _ (sp_annulus hx)).1 _ _ e (x 0)
  }

theorem Film.plays (h : Film W S v c) : Plays W S v c := by
  have b := h.bulk.plays
  have g := Reel.screen_iff_impl.mp h.screen.reel
  have arc n := (leg_iff (a := fun i t => readK (c i).2 (t, n))).mp
    fun _ _ e _ hd => g.arc _ _ e _ hd n
  have eq := link_iff.mp g.eq
  exact {
    lit := fun hi => {
      wide := {
        bulk := (b.lit hi).wide
        screen := {
          reg := (g.reg _).mono fun _ _ => ⟨hi, trivial⟩
          per := eq.2 _ hi
          scan := fun T n => ((arc n).2 _ hi T).mono (disc_anti (W.hi T))
        }
        sym := h.sym hi
      }
      yaw := ⟨(b.lit hi).yaw, fun T => g.yaw _ T hi⟩
      scan := fun T => ⟨(b.lit hi).scan T, fun n => (arc n).2 _ hi T⟩
    }
    cost := fun hi => ⟨b.cost hi, fun _ => g.price _ _ hi _⟩
    joint := ⟨b.joint, g.joint.mono fun _ h => h.1⟩
    path := fun ha => ⟨b.path ha, fun x => (arc x.2).1 _ ha x.1⟩
    same := fun e => ⟨b.same e, funext (eq.1 _ _ e)⟩
  }

section

omit [AxK.Theory] [KGeom] [ArcTheory] [Prices A] [Module K A] [Cart A] in
private theorem vacant [Arcs X] [KClose X] {w : ℝ} {a : X → A} {s}
    (h : ∀ x, x ∉ s) : RegularZ w a s :=
  (RegularZ.const 0).congr fun _ ⟨_, hx, _⟩ => (h _ hx).elim

variable [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable [KShellTheory] [KSeeGeometry] [GenericTheory]

theorem of_reel (g : (W.reel S).F .base v f) : Field W S v f :=
  g.full.comp Profile.return_map

theorem PlaysF.run (h : PlaysF W S v f) : Field W S v f :=
  of_reel {
    reg := fun i => by
      by_cases hi : i ∈ S.dom
      · exact (h.lit hi).wide.reg.mono fun _ hx => hx.1
      · exact vacant fun _ g => hi g.2
    price := fun _ _ hx => h.cost hx.2 _ hx.1
    joint := LiftsOn.mono h.joint fun _ g => ⟨g.2, g.1⟩
    yaw := fun _ _ hx => (h.lit hx.2).yaw _ hx.1
    arc := fun _ _ e _ hd y hy =>
      let m T := (tx_cabin (T := T)).mpr (tx_cabin.mp hy)
      (leg_iff (a := fun i t => f i (ktx t y))).mpr
        ⟨fun _ ha _ => h.path ha _ (m _),
          fun _ hi T => (h.lit hi).scan T _ (m _)⟩ _ _ e _ hd
    eq := fun _ _ _ _ e _ hd y hy =>
      (link_iff (a := fun i t => f i (ktx t y))).mpr
        ⟨fun _ _ g _ => h.same g (tx_cabin.mpr (tx_cabin.mp hy)),
          fun _ hi => Plain.per_iff.mp (h.lit hi).wide.per _ (tx_cabin.mp hy)⟩ _ _ _ _ e _ hd
    probe := fun _ _ _ h => h.elim
  }

theorem Plays.run (h : Plays W S v c) : Film W S v c where
  bulk := PlaysF.run
    ⟨fun hi => (h.lit hi).bulk, fun hi => (h.cost hi).bulk, h.joint.bulk,
      fun ha => (h.path ha).bulk, fun e => (h.same e).1⟩
  screen := of_reel (Reel.screen_iff_impl.mpr {
    reg := fun i => by
      by_cases hi : i ∈ S.dom
      · exact (h.lit hi).wide.screen.reg.mono (subset_univ _)
      · exact vacant fun _ g => hi g.1
    price := fun _ _ hi _ => (h.cost hi).screen _
    joint := LiftsOn.mono h.joint.screen fun _ g => ⟨g, trivial⟩
    yaw := fun _ _ hi => (h.lit hi).yaw.screen _
    arc := fun _ _ e _ hd n =>
      (leg_iff (a := fun i t => readK (c i).2 (t, n))).mpr
        ⟨fun _ ha _ => (h.path ha).screen _,
         fun _ hi T => ((h.lit hi).scan T).screen n⟩ _ _ e _ hd
    eq := link_iff.mpr ⟨fun _ _ e => congrFun (h.same e).2,
      fun _ hi => (h.lit hi).wide.screen.per⟩
    probe := fun _ _ _ h => h.elim
  })
  sym hi := (h.lit hi).wide.sym

/-! ## Useful parameter settings -/

theorem Field.frozen {s} (hl : ∀ i ∈ s, LitF W (f i))
    (hv : ∀ i ∈ s, CostF v (f i)) (hj : JointF s f) :
    Field W (Tile.frozen s) v f :=
  PlaysF.run ⟨fun hi => hl _ hi, fun hi => hv _ hi, hj,
    by rintro _ ⟨i, _, rfl⟩; exact fun _ _ => .const _,
    by rintro _ _ ⟨_, _, rfl⟩; exact fun _ _ => rfl⟩

theorem Film.frozen {s} (hl : ∀ i ∈ s, Lit W (c i))
    (hv : ∀ i ∈ s, Cost v (c i)) (hj : Joint s c) :
    Film W (Tile.frozen s) v c :=
  Plays.run ⟨fun hi => hl _ hi, fun hi => hv _ hi, hj,
    by rintro _ ⟨i, _, rfl⟩; exact ⟨fun _ _ => .const _, fun _ => .const _⟩,
    by rintro _ _ ⟨_, _, rfl⟩; exact ⟨fun _ _ => rfl, rfl⟩⟩

theorem Field.in_slot {g : K → KV 4 → A} (hl : ∀ z ∈ delta, LitF W (g z))
    (hv : ∀ z ∈ delta, CostF v (g z)) (hp : PathF g) :
    Field W Tile.slot v g :=
  PlaysF.run {
    lit := fun hz => hl _ hz
    cost := fun hz => hv _ hz
    joint := liftsOn_delta_prod hp (fun _ hz => ⟨_, hv _ hz⟩)
      (fun _ hz => (hl _ hz).wide.reg.liftsOn)
    path := fun ha x hx => (hp x hx).comp ha.1 ha.2
    same := by rintro _ _ ⟨_, _, rfl⟩; exact fun _ _ => rfl
  }

theorem Film.in_slot {d : K → Pair} (hl : ∀ z ∈ delta, Lit W (d z))
    (hv : ∀ z ∈ delta, Cost v (d z)) (hp : PathPair d) :
    Film W Tile.slot v d :=
  Plays.run {
    lit := fun hz => hl _ hz
    cost := fun hz => hv _ hz
    joint := {
      bulk := liftsOn_delta_prod hp.bulk (fun _ hz => ⟨_, (hv _ hz).bulk⟩)
        (fun _ hz => (hl _ hz).wide.bulk.reg.liftsOn)
      screen := liftsOn_delta_prod (fun x _ => hp.screen x)
        (fun _ hz => ⟨_, fun _ _ => (hv _ hz).screen _⟩)
        (fun _ hz => (hl _ hz).wide.screen.reg.liftsOn)
    }
    path := fun ha => ⟨fun x hx => (hp.bulk x hx).comp ha.1 ha.2,
      fun _ => (hp.screen _).comp ha.1 ha.2⟩
    same := by rintro _ _ ⟨_, _, rfl⟩; exact ⟨fun _ _ => rfl, rfl⟩
  }

theorem LitF.film {g : KV 4 → A} (hl : LitF W g) (hv : CostF v g) :
    Field W S v (fun _ => g) :=
  (Field.in_slot (fun _ _ => hl) (fun _ _ => hv) (fun _ _ => .const _)).reindex
    (.const zero_mem_delta)

theorem Lit.film {d : Pair} (hl : Lit W d) (hv : Cost v d) :
    Film W S v (fun _ => d) :=
  (Film.in_slot (fun _ _ => hl) (fun _ _ => hv)
    ⟨fun _ _ => .const _, fun _ => .const _⟩).reindex (.const zero_mem_delta)

/-! ## Repricing -/

theorem Field.resize (h : Field W S v f) (hv : ∀ i ∈ S.dom, CostF u (f i)) :
    Field W S u f :=
  PlaysF.run { h.plays with cost := fun hi => hv _ hi }

theorem Film.resize (h : Film W S v c) (hv : ∀ i ∈ S.dom, Cost u (c i)) :
    Film W S u c :=
  Plays.run { h.plays with cost := fun hi => hv _ hi }

end

section

omit [AxK.Theory] [KGeom] [ArcTheory]

theorem LitF.cost [GenericTheory] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    {g : KV 4 → A} (hl : LitF W g) : ∃ v, CostF v g :=
  Shelf.cost_room hl.wide.neat cycle_pos

theorem Lit.cost [GenericTheory] {d} (hl : Lit W d) : ∃ v, Cost v d := by
  obtain ⟨u, hu⟩ := hl.bulk.cost
  obtain ⟨v, hv⟩ := Shelf.cost_screen hl.wide.screen.neat cycle_pos
  exact ⟨min u v, fun x hx => (hu x hx).mono (min_le_left ..),
    fun x => (hv x).mono (min_le_right ..)⟩

end

omit [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
theorem litF (h : p.Worthy) {g : KV 4 → A} (hw : WideF cycle p.width g) :
    LitF (basic h) g :=
  ⟨hw, Shelf.yaw_reg hw.reg h.width, hw.scan⟩

theorem lit (h : p.Worthy) {d} (hw : Wide cycle p.width d) :
    Lit (basic h) d :=
  ⟨hw, ⟨(litF h hw.bulk).yaw, Shelf.yaw_screen hw.screen h.width⟩, hw.scan⟩

theorem Field.path {g} (h : Field W Tile.slot v (A := A) g) : PathF g :=
  h.plays.path ⟨.id, fun _ hz => hz⟩

theorem Film.path {d} (h : Film W Tile.slot v d) : PathPair d :=
  h.plays.path ⟨.id, fun _ hz => hz⟩

/-! ## Operations -/

namespace Film

omit [KGeom] [ArcTheory]

variable {d : X → Pair}

theorem mono (h : Film W S v c) (hu : u ≤ v) : Film W S u c :=
  ⟨h.bulk.mono hu, h.screen.mono hu, h.sym⟩

theorem zero : Film W S v (fun _ => 0) :=
  ⟨Cell.zero, Cell.zero, fun _ _ _ => rfl⟩

theorem add (h : Film W S v c) (g : Film W S v d) :
    Film W S v (fun i => c i + d i) :=
  ⟨h.bulk.add g.bulk, h.screen.add g.screen, fun hi _ hx =>
    (h.sym hi _ hx).add (g.sym hi _ hx)⟩

theorem sub (h : Film W S v c) (g : Film W S v d) :
    Film W S v (fun i => c i - d i) :=
  ⟨h.bulk.sub g.bulk, h.screen.sub g.screen, fun hi _ hx =>
    (h.sym hi _ hx).sub (g.sym hi _ hx)⟩

theorem smul (h : Film W S v c) {a : X → K} (ha : S.Cell u a) :
    Film W S (u+v) (fun i => a i • c i) :=
  ⟨(ha.comp W.stage).smul h.bulk, (ha.comp W.stage).smul h.screen,
    fun {i} hi _ hx => (h.sym hi _ hx).smul (a i)⟩

theorem row (h : Film W S v c) :
    (W.desk S).Cell v (fun z => ((c z.1).2 z.2).2) :=
  (h.screen.comp ((W.hall S).at_space (subset_kThick
    (tx_cabin.mp (face_in 0 (KSph.toSph 0)))))).snd

end Film

def stripe (a : K → K × K) : Dials :=
  fun T => (0, a T)

omit [KGeom] [ArcTheory] in
theorem stripe_cell {a} (h : (W.desk S).Cell v a) :
    Field W S v (fun i => display (stripe (fun T => a (i, T)))) :=
  Cell.zero.pair (h.comp (W.hall S).clock)

omit [KGeom] [ArcTheory] [Reps X X'] in
theorem Profile.close {i x} (hi : i ∈ S.dom) (hx : x ∈ cabin) :
    (i, x) ∈ (W.room S).dom :=
  ⟨⟨hi, trivial⟩, subset_kThick (sp_annulus hx)⟩

omit [KGeom] [ArcTheory] in
theorem Film.congr (h : Film W S v c) {d}
    (bulk : ∀ i x, (i, x) ∈ (W.room S).dom → (c i).1 x = (d i).1 x)
    (scr : ∀ i ∈ S.dom, (c i).2 = (d i).2) : Film W S v d where
  bulk := h.bulk.congr fun _ => bulk _ _
  screen := h.screen.congr fun z ha => by dsimp only; rw [scr z.1 ha.1.1]
  sym hi _ hx := bulk _ _ (Profile.close hi hx) ▸ h.sym hi _ hx

/-! ## Differentiation -/

section
omit [AxK.Theory] [KGeom]

omit [ArcTheory] in
theorem delta_near : delta ∈ nhdsZ (0 : K) := by
  rw [delta_eq_disc]; exact disc_mem_nhdsZ _

omit [ArcTheory] in
theorem hd_entry {a : K → KMat 4 4} {d}
    (h : HasDifZ a 0 1 d) (i j) : HasDifZ (fun z => a z i j) 0 1 (d i j) := by
  change HasDifZ (fun z (i j : Fin 4) => a z i j) .. at h
  exact (h.apply i).apply j

theorem diff_sym {a : K → KMat 4 4} (h : Arc a)
    (g : ∀ z ∈ delta, (a z).IsSymm) : (difZ a 0 1).IsSymm := by
  have d := hd_entry (h.hasDifZ zero_mem_delta 1)
  refine .ext fun i j => ?_
  rw [← (d j i).difZ, ← (d i j).difZ]
  exact difZ_congr (Filter.eventually_of_mem delta_near fun _ hz => (g _ hz).apply i j) _

end

namespace Profile

omit [KGeom] [ArcTheory] [Reps X X'] in
theorem strip_path {z x} (h : (z, x) ∈ (W.room slot).dom) :
    (W.room slot).path (fun u => (u, x)) :=
  ⟨⟨⟨.id, fun _ hz => hz⟩, W.hour.const (mem_univ _)⟩, .const h.2⟩

end Profile

omit [KGeom] in
theorem Field.diff [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    {g : K → KV 4 → A} (h : Field W slot v g) :
    Field W slot v (fun _ => varF g) := by
  exact Cell.diff (F := fun z t => g t z.2)
    (fun _ hz => h.arc (Profile.strip_path hz))
    (fun _ ht => h.reindex (.const ht))

namespace Film

omit [KGeom] in
theorem diff {d : K → Pair} (h : Film W Tile.slot v d) :
    Film W Tile.slot v (fun _ => vary d) where
  bulk := h.bulk.diff
  screen := h.screen.diff.congr fun z hz =>
    (Shelf.point_dTime (a := fun t => (d t).2 (z.2 0)) (n := pointer z.2) (T := 0)
      ((h.screen.arc (Profile.strip_path hz)).hasDifZ zero_mem_delta 1)).symm
  sym hz x hx := diff_sym (a := fun t => (d t).1 x) (h.bulk.arc (Profile.strip_path (Profile.close hz hx)))
    (fun _ hu => h.sym hu _ hx)

end Film

omit [KGeom] [AxK.Theory] [ArcTheory] [Reps A A'] in
/-- From a derivative in a scaled parameter. -/
theorem unscale {a : K → A} {s : K} (hs : s ≠ 0) {d}
    (h : HasDifZ (fun t => a (s*t)) 0 1 d) : HasDifZ a 0 1 (s⁻¹ • d) := by
  have g : HasDifZ a 0 s d := by
    apply hasDifZ_line_iff.mp
    simpa only [zero_add, smul_eq_mul, mul_comm s] using h
  simpa only [smul_eq_mul, inv_mul_cancel₀ hs] using g.dir_smul s⁻¹

theorem Film.unscaled {d : K → Pair} {s : K}
    (h : Film W slot v (fun z => d (s*z))) (hs : Low u s) :
    Film W slot (-u+v) (fun _ => vary d) := by
  refine (h.diff.smul (.const hs.inv)).congr ?_ ?_
  · intro z x g
    exact (unscale (a := fun t => (d t).1 x) hs.ne_zero
      ((h.bulk.arc (Profile.strip_path g)).hasDifZ zero_mem_delta 1)).difZ.symm
  · intro z _
    funext T
    apply Shelf.knob_ext
    intro n
    have g := (h.path.screen (T, n)).hasDifZ zero_mem_delta 1
    change s⁻¹ • Knob.point n (dTime (fun t => (d (s*t)).2 T) 0) = _
    rw [Shelf.point_dTime g]
    exact (Shelf.point_dTime (a := fun t => (d t).2 T) (n := n) (T := 0)
      (unscale (a := fun t => readK (d t).2 (T, n)) hs.ne_zero g)).symm

end Paneling
end

/-! ## Circle calculus -/

section

open ZoomCalc Kin Kiosk Tile Set Paneling

variable [Request] [Design] [Block]

variable {X X' : Type} [Reps X X'] {S : Tile X} {P : K} {q : K → ℝ}
variable {A A' : Type} [Reps A A'] [Prices A] [Arcs A] {u v : ℝ}
variable {f : X × K → A}

namespace Tile

theorem Map.discrete {s : Set X} (h : s ⊆ S.dom) :
    (frozen s).Map S (fun x => x) where
  lifts := .id
  mem := h
  path := by rintro _ ⟨x, hx, rfl⟩; exact S.const (h hx)
  sync := by rintro _ _ ⟨hx, _, rfl⟩; exact S.refl (h hx)

omit [Prices A] in
theorem Val.per {a : K → A} (h : (circle P q).Val a) : PerK P a :=
  fun _ j hj => h.eq ⟨j, hj, rfl⟩

omit [Prices A] in
theorem Val.scan {a : K → A} (h : (circle P q).Val a) (T) :
    Hol a (disc (q T) T) :=
  fun _ ha g => h.arc ⟨ha, T, g⟩

omit [Prices A] in
theorem Val.atZ {a : K → A} (h : (circle P q).Val a) (T) : HolAt a T :=
  ⟨_, h.scan T⟩

namespace Cell

theorem at_i {Y Y' : Type} [Reps Y Y'] {U : Tile Y} {g : X × Y → A}
    (h : (S.prod U).Cell v g) {i} (hi : i ∈ S.dom) :
    U.Cell v (fun y => g (i, y)) :=
  h.comp (.pair (.const hi) .id)

theorem at_t (h : (S.prod (circle P q)).Cell v f) (T) :
    S.Cell v (fun i => f (i, T)) :=
  h.comp (.pair .id (.const (mem_univ _)))

end Cell
end Tile

variable [AddCommGroup A] [Module K A] [Cart A]
variable [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

namespace Tile.Cell

theorem speed [ArcTheory] (h : (S.prod (circle P q)).Cell v f)
    (hq : ∀ T, q T ≤ 0) :
    (S.prod (circle P q)).Cell v
      (fun x => difZ (fun t => f (x.1, t)) x.2 1) := by
  have m : ((S.prod (circle P q)).prod slot).Map (S.prod (circle P q))
      (fun z => (z.1.1, z.1.2+z.2)) := {
    lifts := ((LiftsOn.id.fst).fst).pair ((LiftsOn.id.fst.snd).add (.snd .id))
    mem := fun _ e => ⟨e.1.1, trivial⟩
    path := fun e =>
      ⟨e.1.1, circle_shift e.1.2 e.2.1 (fun _ hz => e.2.2 hz) hq⟩
    sync := fun e => ⟨e.1.1, by dsimp; rw [e.2.2.2]; exact circle_sync e.1.2 _⟩
  }
  refine (h.comp m).slot_diff.congr fun x _ => ?_
  simpa only [smul_eq_mul, mul_one] using!
    (difZ_line (f := fun t => f (x.1, t)) (x := x.2) (v := 1))

variable [IntegrationTheory] [GenericTheory]

theorem interval (h : (S.prod (circle P q)).Cell v f) {a b}
    (hab : Price u (b-a)) :
    S.Cell (u+v) (fun i => ∫ᶻ t in a..b, f (i, t)) := by
  exact (h.comp (.pair .fst ((Map.discrete (subset_univ (boxZ a b).set)).comp .snd))).integral
    (by rwa [boxZ_mass_k])

theorem average (h : (S.prod (circle P q)).Cell v f)
    (hP : ExactPrice u P) :
    S.Cell v (fun i => P⁻¹ • ∫ᶻ t in 0..P, f (i, t)) :=
  ((const hP.low.inv).smul
    (h.interval (a := 0) (b := P) (u := u) (by simpa only [sub_zero] using hP.price))).mono
      (by rw [neg_add_cancel_left])

theorem ave {a} (h : (S.prod (circle cycle q)).Cell v a) :
    S.Cell v (fun i => ave (fun t => a (i, t))) :=
  h.average cycle_price

end Tile.Cell

/-! ### Periodic primitives -/

variable [IntegrationTheory]

namespace Paneling

variable {a : K → A}

theorem per_of_step (hl : Lifts a) (h : ∀ t, a (t+P) = a t) :
    PerK P a := by
  intro t j hj
  let F (i : K) := a (t+P*i)
  have lift : Lifts F := ((LiftsOn.const t).add ((LiftsOn.const P).mul .id)).post hl
  have step : (fun i => F (i+1) - F i) = 0 := by
    funext i
    simp only [F, mul_add, mul_one, ← add_assoc, h, sub_self, Pi.zero_apply]
  have jump {i k} (hi : IntK i) (hk : IntK k) (e : i ≤ k) : F k = F i := by
    rw [← sub_eq_zero, ← gridBoxZ_telescope hi hk e
      (LiftsOn.mono lift (subset_univ _)), step]
    exact integralZ_zero _
  have eq : F j = F 0 :=
    (le_total 0 j).elim (jump IntK.zero hj) (fun e => (jump hj IntK.zero e).symm)
  simpa only [F, mul_zero, add_zero] using eq

def prim (a : K → A) (T : K) : A :=
  ∫ᶻ t in 0..T, a t

theorem prim_lifts (h : Lifts a) : Lifts (prim a) :=
  liftsOn_boxZ (.const _) .id ((LiftsOn.id.snd).post h)

theorem prim_hd (h : Lifts a) (T) : HasDifZ (prim a) T 1 (a T) :=
  hasDifZ_primitive h (subset_univ _) ⟨0, subset_univ _⟩

theorem prim_add (h : Lifts a) (T t) :
    prim a T + (∫ᶻ u in T..t, a u) = prim a t :=
  boxZ_add_k (LiftsOn.mono h (subset_univ _))

theorem period_box (h : Lifts a) (per : PerK P a) (T) :
    (∫ᶻ u in T..(T+P), a u) = prim a P := by
  have e := Shelf.cycle_translate per h T
  rwa [boxZ_translate (LiftsOn.mono h (subset_univ _)), zero_add, add_comm P] at e

theorem prim_period (h : Lifts a) (per : PerK P a)
    (zero : prim a P = 0) : PerK P (prim a) := by
  refine per_of_step (prim_lifts h) fun T => ?_
  rw [← prim_add h T, period_box h per, zero, add_zero]

theorem prim_hol (h : Lifts a) {T} (ha : Hol a (disc u T)) :
    Hol (prim a) (disc u T) := by
  intro t ht m
  refine ((Arc.const (prim a T)).add
    (arc_boxZ (f := fun _ => a) (.const T) ht
      (fun _ _ => LiftsOn.mono h (subset_univ _)) ?_)).congr fun _ _ => prim_add h _ _
  intro x hx
  change Arc (fun z => a (T + (t z - T) * x))
  apply ha ((Arc.const T).add ((ht.sub (.const T)).mul (.const x)))
  rw [unitZ_set_k] at hx
  intro z hz
  have px : Price 0 x := by zprice +sign [hx.1, hx.2]
  exact add_mem_disc (by zprice [mem_disc.mp (m hz), px])

end Paneling

namespace Tile.Cell

variable [ArcTheory] [GenericTheory]

theorem primitive (h : (S.prod (circle P q)).Cell v f)
    (hp : 0 < P) (size : Price u P)
    (zero : ∀ i ∈ S.dom, prim (fun t => f (i, t)) P = 0) :
    (S.prod (circle P q)).Cell (u+v) (fun x => prim (fun t => f (x.1, t)) x.2) := by
  have per i (hi : i ∈ S.dom) :=
    prim_period (h.at_i hi).lifts (h.at_i hi).per (zero i hi)
  refine {
    lifts := liftsOn_boxZ (.const _) (.snd .id)
      (h.lifts.comp (.pair (.fst (.fst .id)) (.snd .id)) fun _ e => ⟨e.1.1, trivial⟩)
    eq := ?_
    price := ?_
    arc := ?_
  }
  · rintro x ⟨hi, ht, T, m⟩
    apply arc_diag (fun z y => prim (fun t => f ((x z).1, t)) (x y).2)
    · intro _ hz
      have g := h.at_i (S.mem hi hz)
      exact prim_hol g.lifts (g.scan T) ht m
    · intro y _
      obtain ⟨_, p⟩ := exists_price ((x y).2 - 0)
      exact (h.interval p).arc hi
  · rintro ⟨i, _⟩ ⟨j, t⟩ ⟨e, k, hk, rfl⟩
    dsimp only
    rw [per i (S.src e) t k hk]
    exact integralZ_congr fun _ _ => (h.at_t _).eq e
  · rintro ⟨i, T⟩ hi
    obtain ⟨t, ⟨lo, high⟩, j, hj, rfl⟩ := Shelf.wind hp T
    dsimp only
    rw [per i hi.1 _ j hj]
    exact (h.interval (a := 0) (b := t) (u := u) (by zprice +sign [lo, high, size])).price hi.1

end Tile.Cell

namespace Paneling

/-! ### Means -/

def mean : (K → K) →ₗ[K] K where
  toFun := ave
  map_add' := by
    intro a b
    simp only [ave, Pi.add_apply, integralZ_add, mul_add]
  map_smul' := by
    intro t a
    simp only [ave, Pi.smul_apply, integralZ_smul, RingHom.id_apply]
    exact mul_left_comm cycle⁻¹ t _

omit [IntegrationTheory] in
theorem ave_sub (a b : K → K) : ave (fun t => a t - b t) = ave a - ave b :=
  map_sub mean ..

omit [IntegrationTheory] in
theorem ave_add (a b : K → K) : ave (fun t => a t + b t) = ave a + ave b :=
  map_add mean ..

omit [IntegrationTheory] in
theorem ave_mul (x : K) (a : K → K) :
    ave (fun t => x * a t) = x * ave a :=
  mean.map_smul x a

omit [IntegrationTheory] in
theorem ave_const (x : K) : ave (fun _ => x) = x := by
  rw [ave, integralZ_const, boxZ_mass_k, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ cycle_pos.ne']

omit [IntegrationTheory] in
theorem ave_zero (a : K → K) : ave a = 0 ↔ prim a cycle = 0 := by
  rw [ave, mul_eq_zero, or_iff_right (inv_ne_zero cycle_pos.ne')]
  rfl

omit [IntegrationTheory] in
theorem ave_slit (a : K → K) : ave (slit a) = 0 := by
  change ave (fun t => prim a t - ave (prim a)) = 0
  rw [ave_sub, ave_const, sub_self]

theorem slit_hd {a : K → K} (h : Lifts a) (T) : HasDifZ (slit a) T 1 (a T) := by
  simpa only [sub_zero] using! (prim_hd h T).sub (.const (ave (prim a)))

end Paneling

theorem Tile.Cell.slitting [ArcTheory] [GenericTheory] {a}
    (h : (S.prod (circle cycle q)).Cell v a)
    (zero : ∀ i ∈ S.dom, Kiosk.ave (fun t => a (i, t)) = 0) :
    (S.prod (circle cycle q)).Cell (-life+v) (fun x => slit (fun t => a (x.1, t)) x.2) :=
  let g := h.primitive cycle_pos cycle_price.price fun _ hi => (ave_zero _).mp (zero _ hi)
  g.sub (g.ave.comp .fst)

namespace Paneling

/-! ### Integration by parts, substitution -/

theorem ftc_box {a b : K → A} (ha : Lifts a) (hb : Lifts b)
    (d : ∀ t, HasDifZ a t 1 (b t)) (x y) :
    (∫ᶻ t in x..y, b t) = a y - a x :=
  integralZ_eq_sub (LiftsOn.mono ha (subset_univ _))
    (LiftsOn.mono hb (subset_univ _)) (fun t _ => d t)

theorem ftc_cycle {a b : K → A} (ha : (circle P q).Val a)
    (hb : Lifts b) (d : ∀ t, HasDifZ a t 1 (b t)) :
    (∫ᶻ t in 0..P, b t) = 0 := by
  rw [ftc_box ha.lifts hb d, sub_eq_zero]
  simpa only [mul_one, zero_add] using ha.per 0 1 IntK.one

theorem circle_subst [ArcTheory] {a : K → A} (ha : (circle P q).Val a)
    {r d : K → K} (hr : Lifts r) (hd : Lifts d) (run : ∀ t, HasDifZ r t 1 (d t))
    {R : K} (endp : r R = r 0 + P) :
    (∫ᶻ t in 0..R, d t • a (r t)) = (∫ᶻ t in 0..P, a t) := by
  have run' (t) : HasDifZ (fun t => prim a (r t)) t 1 (d t • a (r t)) := by
    have g : HolAt (prim a) (r t) := ⟨_, prim_hol ha.lifts (ha.scan _)⟩
    have e := (run t).comp g
    rwa [g.difZ_eq_smul, (prim_hd ha.lifts _).difZ] at e
  rw [ftc_box (LiftsOn.post hr (prim_lifts ha.lifts))
      (LiftsOn.smul hd (LiftsOn.post hr ha.lifts)) run',
    endp, ← prim_add ha.lifts (r 0), period_box ha.lifts ha.per, add_sub_cancel_left]
  rfl

end Paneling
end

/-!
# Signals and clocks

The two knobs used in whitening also determine how to align the
frames globally, up to two offsets. We make estimates in cells to
carry width queries through slit primitives and signal sampling.
-/

section
namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile StageFloor Set
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## Tones -/

variable {N : Panel} {M : Marks}

theorem tone_zero (N) : Tone N 0 :=
  ⟨.const _, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => .const _⟩

variable {a b : Signal}

theorem tone_add (ha : Tone N a) (hb : Tone N b) : Tone N (a+b) :=
  ⟨LiftsOn.add ha.lifts hb.lifts,
    fun _ _ h => congrArg₂ (·+·) (ha.per _ _ h) (hb.per _ _ h),
    fun e => by rw [ha.off e, hb.off e, add_zero],
    fun _ h _ => (ha.on _ h _).add (hb.on _ h _)⟩

theorem tone_sub (ha : Tone N a) (hb : Tone N b) : Tone N (a-b) :=
  ⟨LiftsOn.sub ha.lifts hb.lifts,
    fun _ _ h => congrArg₂ (·-·) (ha.per _ _ h) (hb.per _ _ h),
    fun e => by rw [ha.off e, hb.off e, sub_self],
    fun _ h _ => (ha.on _ h _).sub (hb.on _ h _)⟩

theorem tone_smul (ha : Tone N a) (k : K) : Tone N (k • a) :=
  ⟨(LiftsOn.const k).smul ha.lifts,
    fun _ _ h => congrArg (k • ·) (ha.per _ _ h),
    fun e => by rw [ha.off e, smul_zero],
    fun _ h _ => (Hol.const k).smul (ha.on _ h _)⟩

theorem tone_cost [GenericTheory] (ha : Tone N a) : ∃ v, SigCost v a := by
  obtain ⟨v, h⟩ := (KModel.compactZ_Icc 0 K.pi).exists_price_image
    (LiftsOn.mono ha.lifts (subset_univ _))
  refine ⟨v, fun t => ?_⟩
  obtain ⟨s, hs, j, hj, rfl⟩ := Shelf.wind K.pi_pos t
  rw [ha.per _ _ hj]; exact h _ hs

theorem tone_variation [ArcTheory] {f} (h : PathTone N f) :
    Tone N (variation f) := by
  obtain ⟨v, g⟩ := h.cost
  exact {
    lifts := (Cell.diff (S := frozen univ) (fun t _ => h.arc t)
      (fun z hz => (Val.frozen (h.tone z hz).lifts).cell (fun _ _ => g z hz _))).lifts
    per := fun _ _ hj => difZ_congr (Filter.eventually_of_mem delta_near
      fun _ hz => (h.tone _ hz).per _ _ hj) _
    off := fun e => by
      funext t
      exact ((HasDifZ.const (0 : Spectrum)).congr (f := _) (g := fun z => f z t)
        (Filter.eventually_of_mem delta_near fun _ hz =>
          congrFun ((h.tone _ hz).off e).symm t)).difZ
    on := fun _ e t => (Cell.diff (S := analytic _) (fun t _ => h.arc t)
      (fun z hz => {
        lifts := LiftsOn.mono (h.tone z hz).lifts (subset_univ _)
        arc := fun ha => (h.tone z hz).on _ e t ha.1 ha.2
        eq := fun p => congrArg _ p.2.2
        price := fun _ => g z hz _
      })).hol
  }

/-! ## Frequency window -/

structure Permit (N : Panel) (M : Marks) : Prop extends Tested N M where
  marks : N.marks = some M

def resolution (M : Marks) : ℝ :=
  Classical.epsilon fun u => ExactPrice u M.radius

variable {p : Pilot} {W : Profile p}

def window (M : Marks) (W : Profile p) (t : K) : ℝ :=
  min (resolution M - 1) (life + W.q (t/ftn))

abbrev bandTile (M : Marks) (W : Profile p) :=
  circle K.pi (window M W)

theorem window_marker (t : K) : window M W t ≤ resolution M - 1 :=
  min_le_left ..

theorem window_q (T : K) : window M W (ftn*T) ≤ life + W.q T := by
  rw [window, mul_div_cancel_left₀ _ (mon_pos _).ne']
  exact min_le_right ..

namespace Permit

variable (L : Permit N M)
include L

theorem exact_rad : ExactPrice (resolution M) M.radius :=
  Classical.epsilon_spec (exists_exact L.time_pos.ne')

theorem fine : resolution M ≤ markerCost := by zprice [L.exact_rad, L.time_cost]

theorem rad_disc (t) :
    disc (resolution M - 1) t = {y | High (-1) ((y-t) / M.radius)} := by
  ext y
  rw [mem_disc, mem_ofPred]
  constructor <;> intro h <;> zprice [L.exact_rad, h]

theorem band (ha : Tone N a)
    (hs : ∀ T, Hol a (disc (life + W.q T) (ftn*T))) : (bandTile M W).Val a where
  lifts := ha.lifts
  eq := by rintro _ _ ⟨_, hj, rfl⟩; exact ha.per _ _ hj
  arc := by
    rintro _ ⟨h, t, m⟩
    unfold window at m
    rcases min_choice (resolution M - 1) (life + W.q (t/ftn)) with e|e <;> rw [e] at m
    · rw [L.rad_disc] at m
      exact ha.on _ L.marks t h m
    · have g := hs (t/ftn)
      rw [mul_div_cancel₀ _ (mon_pos _).ne'] at g
      exact g h m

theorem band_plain (ha : Tone N a) (w : ∀ T, W.q T = 0) :
    (bandTile M W).Val a := by
  refine L.band ha fun T => (ha.on _ L.marks (ftn*T)).mono ?_
  rw [← L.rad_disc, w]
  exact disc_anti (by price [L.fine])

theorem band_tone (g : (bandTile M W).Val a) : Tone N a where
  lifts := g.lifts
  per := g.per
  off h := by rw [L.marks] at h; contradiction
  on m h t := by
    rw [L.marks, Option.some.injEq] at h
    subst m
    rw [← L.rad_disc]
    exact (g.scan t).mono (disc_anti (window_marker _))

end Permit

variable {X X' Y Y' : Type} [Reps X X'] [Reps Y Y'] {S : Tile X} {U : Tile Y}
variable {u v : ℝ}

/-- Test family, costed. -/
abbrev Music (M : Marks) (W : Profile p) (S : Tile X) (v : ℝ)
    (k : X → Signal) : Prop :=
  (S.prod (bandTile M W)).Cell v (fun z => k z.1 z.2)

namespace Music

theorem reindex {k : X → Signal} (h : Music M W S v k) {r} (hr : U.Map S r) :
    Music M W U v (fun i => k (r i)) :=
  h.comp (.pair (hr.comp .fst) .snd)

theorem single (ha : (bandTile M W).Val a) (hv : SigCost v a) :
    Music M W S v (fun _ => a) :=
  (ha.cell (fun t _ => hv t)).comp .snd

theorem frozen_family {s} {k : X → Signal} (ha : ∀ i ∈ s, (bandTile M W).Val (k i))
    (hv : ∀ i ∈ s, SigCost v (k i))
    (hj : LiftsOn (Function.uncurry k) (s ×ˢ univ)) :
    Music M W (frozen s) v k where
  lifts := hj
  price g := hv _ g.1 _
  eq {i j} g := by rw [g.1.2.2]; exact (ha _ g.1.2.1).eq g.2
  arc {b} g := by
    obtain ⟨i, hi, e⟩ := g.1
    exact ((ha i hi).arc g.2).congr fun z _ => by rw [show (b z).1 = i from congrFun e z]

theorem in_slot [ArcTheory] {k : K → Signal}
    (ha : ∀ z ∈ delta, (bandTile M W).Val (k z))
    (hv : ∀ z ∈ delta, SigCost v (k z))
    (arc : ∀ t, Arc (fun z => k z t)) : Music M W slot v k where
  lifts := liftsOn_delta_prod (fun t _ => arc t)
    (fun _ hz => ⟨_, fun t _ => hv _ hz t⟩) (fun _ hz => (ha _ hz).lifts)
  price g := hv _ g.1 _
  eq g := by rw [g.1.2.2]; exact (ha _ g.1.2.1).eq g.2
  arc {b} g := arc_diag (fun z y => k (b z).1 (b y).2)
    (fun _ hz => (ha _ (g.1.2 hz)).arc g.2)
    (fun _ _ => (arc _).comp g.1.1 g.1.2)

end Music

/-- The ticks have the profile as well. -/
structure Ticket (N₀ : Panel) (M : Marks) (W : Profile N₀.q) : Prop
    extends Permit N₀ M where
  width (i) : (bandTile M W).Val (M.ticks i)

theorem Permit.ticket (L : Permit N M) {W : Profile N.q} (w : ∀ T, W.q T = 0) :
    Ticket N M W where
  toPermit := L
  width i := L.band_plain (L.tone i) w

theorem Ticket.music {W : Profile N.q} (L : Ticket N M W) (i) :
    Music M W S (-markerCost) (fun _ => M.ticks i) :=
  Music.single (L.width i) (L.tick_cost i)

/-! ## Shift scales -/

namespace Permit

variable (L : Permit N M) {x : X → KV 2}
include L

theorem step₀ (h : S.Cell v x) :
    S.Cell (resolution M+v) (fun i => M.step (x i) 0) :=
  (Cell.const L.exact_rad.price).mul (h.apply 0)

theorem step₁ (h : S.Cell v x) :
    S.Cell (5+v) (fun i => M.step (x i) 1) :=
  (Cell.const L.ang_small).mul (h.apply 1)

end Permit

def unstep (M : Marks) (t φ : K) : KV 2 :=
  ![M.radius⁻¹ * t, M.ang⁻¹ * φ]

theorem Permit.unstep_cell (L : Permit N M) {t φ} (h : S.Cell v t) (g : S.Cell v φ) :
    S.Cell (-markerCost+v) (fun i => unstep M (t i) (φ i)) := by
  apply Cell.pi
  intro j
  fin_cases j
  · exact (Cell.const L.time_cost).mul h
  · exact (Cell.const L.ang_cost).mul g

/-! ## Clock offsets -/

def late (d : Dials) : K → K :=
  ftn • slit (tempo d - 1)

theorem clock_late (d T) :
    clock d T = ftn*T + late d T :=
  mul_add ..

def bias (d : Dials) : K → K :=
  dialV d - ave (dialV d) • tempo d

theorem ave_late (d) : ave (late d) = 0 := by
  change ave (fun t => _ * slit _ t) = 0
  rw [ave_mul, ave_slit, mul_zero]

structure Beat (d : Dials) : Prop where
  lapse (T) : Price 1 (dialL d T - 1)
  sync (T) : Price (life/2) (dialL d T - dialL d 0)
  rate (T) : Price life (dialV d T)

theorem beat_of {c} (h : NearPilot p c) : Beat c.2 :=
  ⟨h.lapse, h.sync, h.rate⟩

theorem Beat.exactL {d} (h : Beat d) (T) : ExactPrice 0 (dialL d T) := by zprice [h.lapse T]

variable [AxK.Theory]

structure Bright (W : Profile p) (S : Tile X) (c : X → Pair) : Prop
    extends Film W S 0 c where
  beat {i} : i ∈ S.dom → Beat (c i).2

namespace Bright

variable {c : X → Pair}

theorem reindex (h : Bright W S c) {r} (hr : U.Map S r) :
    Bright W U (fun j => c (r j)) :=
  ⟨h.toFilm.reindex hr, fun g => h.beat (hr.mem g)⟩

variable (B : Bright W S c) {i : X}
include B

theorem L :
    (W.desk S).Cell 0 (fun z => dialL (c z.1).2 z.2) :=
  B.row.fst

theorem V :
    (W.desk S).Cell life (fun z => dialV (c z.1).2 z.2) :=
  B.row.snd.toVal.cell fun _ h => (B.beat h.1).rate _

variable [ArcTheory]

theorem Li :
    (W.desk S).Cell 0 (fun z => (dialL (c z.1).2 z.2)⁻¹) :=
  (B.L.inv fun _ h => ((B.beat h.1).exactL _).low).mono (by simp)

end Bright

variable [IntegrationTheory] [GenericTheory]

section
omit [AxK.Theory]

theorem price_ave {f} (hl : Lifts f) (h : ∀ t, Price v (f t)) :
    Price v (ave f) := by
  have g : Price (-life) (boxZ 0 cycle).mass := by
    simpa only [boxZ_mass_k, sub_zero] using cycle_price.price
  exact (cycle_price.low.inv.mul
    (price_integralZ_finite g (LiftsOn.mono hl (subset_univ _))
      (fun _ _ => h _))).mono (by price [])

theorem price_ave_sub {f} (hl : Lifts f) {d} (h : ∀ t, Price v (f t - d)) :
    Price v (ave f - d) := by
  simpa only [ave_sub, ave_const] using price_ave (LiftsOn.sub hl (.const d)) h

namespace Beat

variable {d} (g : Beat d) (hl : Lifts (dialL d))
include g hl

theorem exact_aveL : ExactPrice 0 (ave (dialL d)) := by zprice [price_ave_sub hl g.lapse]

theorem speed_error (h : ∀ T, Price v (dialL d T - dialL d 0)) (T) :
    Price v (tempo d T - 1) := by
  rw [tempo, div_sub_one (g.exact_aveL hl).ne_zero]
  have e := (h T).sub_trans (price_ave_sub hl h).sub_symm
  zprice [e, g.exact_aveL hl]

theorem exact_speed (T) : ExactPrice 0 (tempo d T) := by zprice [g.speed_error hl g.sync T]

theorem ave_speed : ave (tempo d) = 1 := by
  unfold tempo
  simp only [div_eq_inv_mul]
  rw [ave_mul, inv_mul_cancel₀ (g.exact_aveL hl).ne_zero]

theorem ave_bias : ave (bias d) = 0 := by
  change ave (fun t => dialV d t - _ * tempo d t) = 0
  rw [ave_sub, ave_mul, g.ave_speed hl, mul_one, sub_self]

end Beat
end

variable [ArcTheory]

namespace Bright

variable {c : X → Pair} (B : Bright W S c) {i : X}
include B

omit [ArcTheory] in
theorem exact_av (hi : i ∈ S.dom) : ExactPrice 0 (ave (dialL (c i).2)) :=
  (B.beat hi).exact_aveL (B.L.at_i hi).lifts

theorem pace :
    (W.desk S).Cell 0 (fun z => tempo (c z.1).2 z.2) := by
  simp only [tempo, div_eq_mul_inv]
  exact (B.L.mul ((B.L.ave.inv
    fun _ hi => (B.exact_av hi).low).comp .fst)).mono (by simp)

theorem offset_aux
    (g : ∀ i ∈ S.dom, ∀ T, Price v (dialL (c i).2 T - dialL (c i).2 0)) :
    (W.desk S).Cell v (fun z => late (c z.1).2 z.2) := by
  have e := (B.pace.sub Cell.one).toVal.cell fun z h =>
    (B.beat h.1).speed_error (B.L.at_i h.1).lifts (g _ h.1) z.2
  refine ((Cell.const (Price.mon life)).mul (e.slitting ?_)).mono (by price [])
  intro i hi
  rw [ave_sub, ave_const, (B.beat hi).ave_speed (B.L.at_i hi).lifts, sub_self]

theorem offset :
    (W.desk S).Cell (life/2) (fun z => late (c z.1).2 z.2) :=
  B.offset_aux fun _ hi => (B.beat hi).sync

theorem sway :
    (W.desk S).Cell life (fun z => bias (c z.1).2 z.2) :=
  B.V.sub (((B.V.ave.comp .fst).mul B.pace).mono (by price []))

theorem sway_to_turn
    (g : ∀ i ∈ S.dom, ∀ T, Price v (bias (c i).2 T)) :
    (W.desk S).Cell (-life+v) (fun z => angle (c z.1).2 z.2) :=
  (B.sway.toVal.cell (fun z h => g _ h.1 z.2)).slitting
    fun _ hi => (B.beat hi).ave_bias (B.L.at_i hi).lifts

theorem turn :
    (W.desk S).Cell 0 (fun z => angle (c z.1).2 z.2) :=
  (B.sway_to_turn (fun _ hi T => B.sway.price (x := (_, T)) ⟨hi, trivial⟩)).mono (by price [])

theorem turn_hd (hi : i ∈ S.dom) (T) :
    HasDifZ (angle (c i).2) T 1 (bias (c i).2 T) :=
  slit_hd (B.sway.at_i hi).lifts _

theorem late_hd (hi : i ∈ S.dom) (T) :
    HasDifZ (late (c i).2) T 1 (ftn * (tempo (c i).2 T - 1)) :=
  (slit_hd ((B.pace.sub Cell.one).at_i hi).lifts T).const_smul ftn

/-- Sampling a signal after an offset, using the larger available
disc (from the marker or from the scan). -/
theorem tune (L : Permit N M) {x : X → KV 2} (h : S.Cell 0 x) :
    (W.desk S).Map (bandTile M W)
      (fun z => clock (c z.1).2 z.2 + M.step (x z.1) 0) := by
  simp only [clock_late]
  have o := B.offset
  have e : (W.desk S).Cell (resolution M)
      (fun z => M.step (x z.1) 0) :=
    ((L.step₀ h).mono (by rw [add_zero])).comp .fst
  refine {
    lifts := (((LiftsOn.const ftn).mul (.snd .id)).add o.lifts).add e.lifts
    mem := mapsTo_univ ..
    path := fun {a} ha =>
      ⟨(((Arc.const ftn).mul ha.2.1).add (o.arc ha)).add (e.arc ha), ?_⟩
    sync := fun g => ?_
  }
  · obtain ⟨T, m⟩ := ha.2.2
    refine ⟨ftn*T, fun z hz => ?_⟩
    have g := (W.desk S).mem ha hz
    dsimp only
    rw [mem_disc, add_sub_right_comm, add_sub_right_comm (ftn*_),
      ← mul_sub]
    exact (((Price.mon _).mul_high (mem_disc.mp (m hz))).mono (window_q T)).add
      ((o.price g).high (lt_of_le_of_lt (window_marker _)
        (by price [L.fine]))) |>.add
      ((e.price g).high (lt_of_le_of_lt (window_marker _) (by price [])))
  · obtain ⟨j, hj, r⟩ := g.2
    refine ⟨j, hj, ?_⟩
    rw [o.eq g, e.eq g, r, mul_add, ← mul_assoc, ftn_cycle]
    abel

end Bright
end Paneling
end

/-! ## Angle tile and observation frame -/

open ZoomCalc Kin AxK Kiosk Tile StageFloor Set Paneling
open scoped Matrix

variable [Request] [Design] [Block]

namespace Paneling

abbrev rev : K := 2*K.pi
abbrev spinner : Tile K := circle rev (fun _ => 0)

theorem rev_price : ExactPrice 0 rev := by zprice []

theorem minus_spin : spinner.Map spinner (fun φ => -φ) where
  lifts := .neg .id
  mem := mapsTo_univ ..
  path := by
    rintro _ ⟨a, φ, m⟩
    refine ⟨a.neg, -φ, fun _ hz => ?_⟩
    rw [mem_disc, ← neg_sub_neg, neg_neg, neg_neg]
    exact (mem_disc.mp (m hz)).sub_symm
  sync := by
    rintro _ _ ⟨j, hj, rfl⟩
    exact ⟨_, hj.neg, by rw [mul_neg]; abel⟩

theorem turn_entry (z : K) (i j : Fin 3) : turntable z i j = rotM z i.succ j.succ := by
  fin_cases i <;> fin_cases j <;> rfl

variable [AxK.Theory]

theorem turn_add (φ ψ : K) : turntable (φ+ψ) = turntable φ * turntable ψ := by
  ext i j
  rw [turn_entry, rotM_add, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
  have : rotM φ i.succ 0 = 0 := by fin_cases i <;> rfl
  simp only [this, zero_mul, zero_add, turn_entry]

theorem rot_rev (φ) : rotM (φ+rev) = rotM φ := by
  have e : rotM rev = 1 := by
    rw [← rotM_zero, rev, two_mul]
    simp only [rotM, K.cos_add, K.sin_add, K.sin_pi, K.cos_pi, K.sin_zero, K.cos_zero]
    norm_num
  rw [rotM_add, e, Matrix.mul_one]

variable [IntegrationTheory]

theorem wheel : spinner.Cell 0 rotM where
  lifts := ⟨_, model_rotM⟩
  arc := by rintro _ ⟨a, φ, m⟩; exact hol_rotM φ a m
  eq := by
    rintro _ _ ⟨j, hj, rfl⟩
    exact per_of_step ⟨_, model_rotM⟩ rot_rev _ j hj
  price _ := price_rotM _

theorem platen : spinner.Cell 0 turntable :=
  Cell.matrix fun i j => (wheel.entry i.succ j.succ).congr fun _ _ => (turn_entry ..).symm

end Paneling

variable {X X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}

namespace Tile.Cell

theorem to_spin [ArcTheory] {φ} (h : S.Cell 0 φ) :
    S.Map spinner φ where
  lifts := h.lifts
  mem := mapsTo_univ ..
  path a := ⟨h.arc a, _, fun _ hz => (h.arc a).high_sub
    (fun _ hw => h.price (S.mem a hw)) hz zero_mem_delta⟩
  sync e := by rw [h.eq e]; exact spinner.refl trivial

theorem table [AxK.Theory] [IntegrationTheory] [ArcTheory]
    {φ} (h : S.Cell 0 φ) : S.Cell 0 (fun i => turntable (φ i)) :=
  platen.comp h.to_spin

theorem observe {Q a} (h : S.Cell 0 Q) (g : S.Cell v a) :
    S.Cell v (fun i => Spectrum.observe (Q i) (a i)) where
  lifts := Spectrum.liftsOn_observe h.lifts g.lifts
  arc ha := Spectrum.arc_observe (h.arc ha) (g.arc ha)
  eq e := congrArg₂ Spectrum.observe (h.eq e) (g.eq e)
  price hi := Spectrum.price_observe (h.price hi) (g.price hi)

theorem eePair {n : ℕ} {a b : X → KMat n n}
    (h : S.Cell u a) (g : S.Cell v b) :
    S.Cell (u+v) (fun i => Ext.EE.pair (a i) (b i)) :=
  sum_all fun _ => sum_all fun _ => (h.entry ..).mul (g.entry ..)

theorem contract {a b} (h : S.Cell u a) (g : S.Cell v b) :
    S.Cell (u+v) (fun i => Spectrum.dot (a i) (b i)) :=
  (h.fst.eePair g.fst).add (sum_all fun _ => sum_all fun _ =>
    ((h.snd.apply _).apply _).eePair ((g.snd.apply _).apply _))

end Tile.Cell

namespace Paneling

/-! ## Time-and-angle measurements. The sift transpose -/

variable {p : Pilot} {W : Profile p}

abbrev mirror (W : Profile p) (S : Tile X) :=
  (W.desk S).prod spinner

abbrev Echoes (W : Profile p) (S : Tile X) (v : ℝ)
    (g : X → K → K → K) : Prop :=
  (mirror W S).Cell v (fun z => g z.1.1 z.1.2 z.2)

def tSpeed (f : K → K → K) (T φ : K) : K :=
  difZ (fun t => f t φ) T 1

def phiSpeed (f : K → K → K) (T φ : K) : K :=
  difZ (f T) φ 1

def tour (d : Dials) : (K → K → K) →ₗ[K] K where
  toFun f := ∫ᶻ T in 0..cycle, tempo d T * ∫ᶻ φ in 0..rev, f T φ
  map_add' := by intros; simp only [Pi.add_apply, integralZ_add, mul_add]
  map_smul' := by
    intro t f
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, integralZ_const_mul,
      mul_left_comm _ t]

theorem tour_def (d f) :
    tour d f = ∫ᶻ T in 0..cycle, tempo d T * ∫ᶻ φ in 0..rev, f T φ := rfl

def backSift (d : Dials) (f : K → K → K) :=
  -sift d f

namespace Echoes

variable {g h : X → K → K → K} {i : X}

theorem time (hg : Echoes W S v g) (hi : i ∈ S.dom) (φ) :
    W.hour.Cell v (fun T => g i T φ) :=
  (hg.at_t φ).at_i hi

theorem phi (hg : Echoes W S v g) (hi : i ∈ S.dom) (T) :
    spinner.Cell v (g i T) :=
  hg.at_i (i := (i, T)) ⟨hi, trivial⟩

theorem both (hg : Echoes W S v g) (hi : i ∈ S.dom) :
    (W.hour.prod spinner).Cell v (fun y => g i y.1 y.2) :=
  hg.comp (.pair (.pair (.const hi) .fst) .snd)

theorem holAt (hg : Echoes W S v g) (hi : i ∈ S.dom) (T φ) :
    HolAt (Function.uncurry (g i)) (T, φ) := by
  refine ⟨0, fun _ ha m => (hg.both hi).arc ?_⟩
  exact ⟨⟨ha.fst, T, fun _ hz => disc_anti (W.hi _) ((mem_disc.mp (m hz)).fst)⟩,
    ha.snd, φ, fun _ hz => (mem_disc.mp (m hz)).snd⟩

variable [ArcTheory]

theorem Δt (hg : Echoes W S v g) :
    Echoes W S v (fun i => tSpeed (g i)) := by
  have h : ((S.prod spinner).prod W.hour).Cell v (fun z => g z.1.1 z.2 z.1.2) :=
    hg.comp (.pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst))
  have m : (mirror W S).Map ((S.prod spinner).prod W.hour)
      (fun z => ((z.1.1, z.2), z.1.2)) :=
    .pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst)
  have e := (h.speed W.hi).comp m
  exact e

theorem Δφ (hg : Echoes W S v g) :
    Echoes W S v (fun i => phiSpeed (g i)) :=
  hg.speed (fun _ => le_rfl)

theorem ht (hg : Echoes W S v g) (hi : i ∈ S.dom) (T φ) :
    HasDifZ (fun t => g i t φ) T 1 (tSpeed (g i) T φ) :=
  ((hg.time hi φ).atZ T).hasDifZ _

theorem hφ (hg : Echoes W S v g) (hi : i ∈ S.dom) (T φ) :
    HasDifZ (g i T) φ 1 (phiSpeed (g i) T φ) :=
  ((hg.phi hi T).atZ φ).hasDifZ _

theorem sift_mul (hg : Echoes W S u g) (hh : Echoes W S v h) (hi : i ∈ S.dom) (d) :
    sift d (g i * h i) = sift d (g i) * h i + g i * sift d (h i) := by
  funext T φ
  have e := ((hg.ht hi T φ).mul (hh.ht hi T φ)).difZ
  have e' := ((hg.hφ hi T φ).mul (hh.hφ hi T φ)).difZ
  change difZ (g i T * h i T) φ 1 = _ at e'
  simp only [sift, Pi.mul_apply, Pi.add_apply, e, e', tSpeed, phiSpeed]
  ring

variable [AxK.Theory] {c : X → Pair}

theorem sift_cell (hg : Echoes W S v g) (B : Bright W S c) :
    Echoes W S v (fun i => sift (c i).2 (g i)) := by
  have e := (hg.Δt.sub (((B.V.comp .fst).mul hg.Δφ).mono (show v ≤ _ by price []))).mul
    (B.Li.comp .fst)
  unfold sift; simp only [div_eq_mul_inv]
  exact e.mono (by price [])

theorem sift_iter (hg : Echoes W S v g) (B : Bright W S c) (j) :
    Echoes W S v (fun i => (sift (c i).2)^[j] (g i)) := by
  induction j with
  | zero => exact hg
  | succ j ih => simpa only [Function.iterate_succ_apply'] using ih.sift_cell B

theorem back_iter (hg : Echoes W S v g) (B : Bright W S c) (j) :
    Echoes W S v (fun i => (backSift (c i).2)^[j] (g i)) := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.sift_cell B).neg

variable [IntegrationTheory] [GenericTheory]

theorem sift_zero (hg : Echoes W S v g) (B : Bright W S c) (hi : i ∈ S.dom) :
    tour (c i).2 (sift (c i).2 (g i)) = 0 := by
  let d := (c i).2
  have row (T) :
      tempo d T * (∫ᶻ φ in 0..rev, sift d (g i) T φ) =
      (ave (dialL d))⁻¹ * ∫ᶻ φ in 0..rev, tSpeed (g i) T φ := by
    have e := ftc_cycle (hg.phi hi T).toVal
      (hg.Δφ.phi hi T).lifts (hg.hφ hi T)
    change tempo d T * (∫ᶻ φ in 0..rev,
      (tSpeed (g i) T φ - dialV d T * phiSpeed (g i) T φ) / dialL d T) = _
    simp only [tempo, div_eq_mul_inv, integralZ_mul_const, integralZ_sub, integralZ_const_mul,
      e, mul_zero, sub_zero]
    have hn : dialL d T ≠ 0 := ((B.beat hi).exactL _).ne_zero
    field_simp
  have col (φ) : (∫ᶻ T in 0..cycle, tSpeed (g i) T φ) = 0 :=
    ftc_cycle (hg.time hi φ).toVal (hg.Δt.time hi φ).lifts (fun T => hg.ht hi T φ)
  change tour d (sift d (g i)) = _
  simp only [tour_def, row]
  rw [integralZ_const_mul, integralZ_swap_finite]
  · simp only [col, integralZ_zero, mul_zero]
  · exact (hg.Δt.both hi).lifts.mono fun _ _ => ⟨trivial, trivial⟩

theorem ibp (hg : Echoes W S u g) (hh : Echoes W S v h)
    (B : Bright W S c) (hi : i ∈ S.dom) :
    tour (c i).2 (g i * sift (c i).2 (h i)) =
      tour (c i).2 (backSift (c i).2 (g i) * h i) := by
  have p : Echoes W S (u+v) (fun i => g i * h i) := hg.mul hh
  have e := p.sift_zero B hi
  rw [hg.sift_mul hh hi, map_add, add_eq_zero_iff_neg_eq] at e
  rw [backSift, neg_mul, map_neg, e]

theorem transpose (hg : Echoes W S u g) (hh : Echoes W S v h)
    (B : Bright W S c) (hi : i ∈ S.dom) (j) :
    tour (c i).2 (g i * (sift (c i).2)^[j] (h i)) =
      tour (c i).2 ((backSift (c i).2)^[j] (g i) * h i) := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply' (backSift _)]
    exact (ih (hh.sift_cell B)).trans ((hg.back_iter B j).ibp hh B hi)

end Echoes

end Paneling

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
