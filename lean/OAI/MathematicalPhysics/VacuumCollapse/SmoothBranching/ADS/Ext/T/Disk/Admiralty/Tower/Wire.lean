module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tempest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Core wires and Duhamel transport

* Luminosity and brilliance
* Impact cutoffs and differentiation
* Closure under transport via the core solver
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
## Core wires and luminous fields

We will test fields arising from our disk camera on families of
points "wired" together. On the stage, the wires allow tests

* on the core: sharp curves and phase chords, plus regularity
  under translation (with phase change),
* off-ring anywhere: along azimuth arcs (yaw) and translations
  (ignoring phase).

A field is luminous if it passes all these tests. We have a simple
pointwise calculus, and a correspondence with the core sharp class.
Later we will prove luminosity is preserved in transport, and we will
convert luminosity to and from the required probes on physical points.

-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

structure Spun (b : Tower) (u : K → Here) : Prop where
  arc : Arc (fun t => b.az (u t))
  little (t : K) : t ∈ delta → High 0 (b.az (u t) - b.az (u 0))

/-- Core sharp wire. -/
structure String (b : Tower) (u : K → Here) : Prop extends b.Spun u where
  curve : Curve (fun t => b.Z (u t).2)
  phase : ∃ p, ∀ t ∈ delta, b.ψ (u t) = p - turn b.c.wind (b.Z (u t).2)

/-- Chord wire. -/
structure Chord (b : Tower) (u : KV 2 → Here) : Prop where
  mer (i) : b.Z (u 0).2 = b.Z (u i).2
  az (i) : b.az (u i) = b.az (u 0)
  phase : Luma.Ring (b.Z (u 0).2) → ∀ i, b.ψ (u i) = i

/-- Away from ring: meridian fixed, ignore phases. -/
structure Loose (b : Tower) (S : Scale) (u : S.I → Here) : Prop where
  off : ¬ Luma.Ring (b.Z (u S.o).2)
  mer (i) : i ∈ S.dom → b.Z (u S.o).2 = b.Z (u i).2

/-- Condition on two positions. With `hard`, we want full rigidity:
must even match under change in azimuth. -/
structure Tie (b : Tower) (hard : Bool) (z z' : Here) : Prop extends b.Stitch z z' where
  az : hard = false → b.az z = b.az z'

/-- Valid wires, without stage condition. -/
inductive Wire (b : Tower) (hard : Bool) : (S : Scale) → (S.I → Here) → Prop
| sharp {u} (h : b.String u) : Wire b hard arc u
| chord {u} (h : b.Chord u) : Wire b hard Lamp.chorus u
| eqn {u : Bool → Here} (h : b.Tie hard (u false) (u true)) : Wire b hard Lamp.equalizer u
| yaw {u} (spun : b.Spun u) (l : b.Loose arc u) : Wire b hard arc u

variable {hard : Bool} {S : Scale} {u : S.I → Here}

theorem Wire.root (w : b.Wire hard S u) : S.o ∈ S.dom := by
  cases w
  · exact zero_mem_delta
  · trivial
  · trivial
  · exact zero_mem_delta

theorem Wire.fair [ArcTheory] [IntegrationTheory] [FourierTheory]
    (w : b.Wire hard S u) : Fair S := by
  cases w
  · exact fair_arc
  · exact ⟨Lamp.chorus_legal, rfl⟩
  · exact ⟨Lamp.equalizer_legal, rfl⟩
  · exact fair_arc

theorem Tie.harden (e : b.Tie hard z z') : b.Tie true z z' :=
  ⟨e.toStitch,by simp⟩

theorem Tie.self (b : Tower) (hard z) : b.Tie hard z z :=
  ⟨.self ..,fun _ => rfl⟩

theorem Wire.harden (w : b.Wire hard S u) : b.Wire true S u := by
  cases w with
  | sharp h => exact .sharp h
  | chord h => exact .chord h
  | eqn h => exact .eqn h.harden
  | yaw h k => exact .yaw h k

theorem Wire.close (w : b.Wire hard S u) :
    ∀ i ∈ S.dom, High 0 (b.Z (u i).2 - b.Z (u S.o).2) := by
  cases w with
  | sharp h => exact h.curve.close
  | chord h =>
    intro i _
    rw [← h.mer i]; exact mem_disc.mp mem_disc_self
  | eqn h =>
    rintro (_|_) _
    · exact mem_disc.mp mem_disc_self
    · rw [← h.mer]; exact mem_disc.mp mem_disc_self
  | yaw _ l =>
    intro i k
    rw [← l.mer i k]; exact mem_disc.mp mem_disc_self

theorem Loose.stitch (l : b.Loose S u) {i} (k : i ∈ S.dom) : b.Stitch (u S.o) (u i) :=
  ⟨l.mer _ k,fun r => False.elim (l.off r)⟩

theorem Wire.split (w : b.Wire hard S u) :
    Core (b.Z (u S.o).2) ∨ b.Loose S u := by
  refine or_iff_not_imp_left.mpr (fun n => ⟨fun r => n r.core, ?_⟩)
  cases w with
  | sharp h => exact False.elim (n h.curve.core)
  | chord h => exact fun i _ => h.mer i
  | eqn h => rintro (_|_) _; exact rfl; exact h.mer
  | yaw _ l => exact l.mer

/-- Stage wire. -/
structure Live (b : Tower) (hard : Bool) (S : Scale) (u : S.I → Here) : Prop where
  wire : b.Wire hard S u
  on (i) : i ∈ S.dom → b.On (u i)

theorem Wire.live [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]
    (w : b.Wire hard S u) {i} (k : i ∈ S.dom) (h : b.On (u i)) : b.Live hard S u := by
  refine ⟨w,fun j m => ?_⟩
  rcases w.split with c|l
  · have e : b.Emerald (u i) := ⟨c.move (w.close i k),h⟩
    exact (e.move (by simpa using (w.close j m).sub (w.close i k))).on
  · exact ((l.stitch k).symm.trans (l.stitch m)).next h

theorem Live.origin (l : b.Live hard S u) : b.On (u S.o) :=
  l.on _ l.wire.root

theorem Live.harden (l : b.Live hard S u) : b.Live true S u :=
  ⟨l.wire.harden,l.on⟩

theorem Live.fair [ArcTheory] [IntegrationTheory] [FourierTheory]
    (l : b.Live hard S u) : Fair S := l.wire.fair

theorem Live.emerald (l : b.Live hard S u) (e : b.Emerald (u S.o))
    {i} (k : i ∈ S.dom) : b.Emerald (u i) :=
  ⟨e.core.move (l.wire.close i k),l.on _ k⟩

theorem Live.loose (l : b.Live hard S u) (n : ¬ b.Emerald (u S.o)) : b.Loose S u :=
  l.wire.split.resolve_left (fun c => n ⟨c,l.origin⟩)

def Luminous (b : Tower) (hard : Bool) (f : Fn) : Prop :=
  ∀ ⦃S u⦄, b.Live hard S u → S.ok (fun i => f (u i))

/-- Also temperate on live wires. -/
def Brilliant (b : Tower) (hard : Bool) (f : Fn) : Prop :=
  ∀ ⦃S u⦄, b.Live hard S u → Temper S (fun i => f (u i))

variable {f g : Fn}

theorem Brilliant.luminous (h : b.Brilliant hard f) : b.Luminous hard f :=
  fun _ _ l => (h l).ok

theorem Brilliant.price (h : b.Brilliant hard f) (a : b.On z) : Price 0 (f z) :=
  (h (S := Lamp.equalizer) (u := fun _ => z) ⟨.eqn (.self ..),fun _ _ => a⟩).price

theorem Luminous.tie [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]
    (h : b.Luminous hard f) (a : b.On z) (e : b.Tie hard z z') : f z' = f z :=
  h (S := Lamp.equalizer) (u := fun i => cond i z' z)
    ((Wire.eqn e).live (i := false) trivial a)

theorem Luminous.stitch [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]
    (h : b.Luminous true f) (a : b.On z) (e : b.Stitch z z') : f z' = f z :=
  h.tie a ⟨e,by simp⟩

theorem Luminous.relax (h : b.Luminous true f) (hard) : b.Luminous hard f :=
  fun _ _ l => h l.harden

theorem Brilliant.relax (h : b.Brilliant true f) (hard) : b.Brilliant hard f :=
  fun _ _ l => h l.harden

variable [ArcTheory] [IntegrationTheory] [FourierTheory]

theorem Luminous.congr (h : b.Luminous hard f) (e : ∀ z, b.On z → f z = g z) :
    b.Luminous hard g :=
  fun _ _ l => l.fair.congr (h l) (fun _ k => e _ (l.on _ k))

theorem Brilliant.congr (h : b.Brilliant hard f) (e : ∀ z, b.On z → f z = g z) :
    b.Brilliant hard g :=
  fun _ _ l => (h l).congr l.fair (fun _ k => e _ (l.on _ k))

theorem Luminous.const (k : K) : b.Luminous hard (fun _ => k) :=
  fun _ _ l => l.fair.const _

theorem Brilliant.const {k} (pk : Price 0 k) : b.Brilliant hard (fun _ => k) :=
  fun _ _ l => Temper.const l.fair pk

theorem Brilliant.one : b.Brilliant hard (fun _ => 1) := .const .one
theorem Brilliant.zero : b.Brilliant hard (fun _ => 0) := .const .zero

theorem Luminous.add (x : b.Luminous hard f) (y : b.Luminous hard g) :
    b.Luminous hard (fun z => f z + g z) :=
  fun _ _ l => l.fair.add (x l) (y l)

theorem Brilliant.add (x : b.Brilliant hard f) (y : b.Brilliant hard g) :
    b.Brilliant hard (fun z => f z + g z) :=
  fun _ _ l => (x l).add l.fair (y l)

theorem Luminous.mul (x : b.Luminous hard f) (y : b.Luminous hard g) :
    b.Luminous hard (fun z => f z * g z) :=
  fun _ _ l => l.fair.mul (x l) (y l)

theorem Brilliant.mul (x : b.Brilliant hard f) (y : b.Brilliant hard g) :
    b.Brilliant hard (fun z => f z * g z) :=
  fun _ _ l => (x l).mul l.fair (y l)

theorem Luminous.neg (x : b.Luminous hard f) :
    b.Luminous hard (fun z => -f z) :=
  ((Luminous.const (-1)).mul x).congr (fun _ _ => neg_one_mul _)

theorem Luminous.sub (x : b.Luminous hard f) (y : b.Luminous hard g) :
    b.Luminous hard (fun z => f z - g z) :=
  (x.add y.neg).congr (fun _ _ => (sub_eq_add_neg ..).symm)

theorem Brilliant.neg (x : b.Brilliant hard f) : b.Brilliant hard (fun z => -f z) :=
  fun _ _ l => (x l).neg l.fair

theorem Brilliant.sub (x : b.Brilliant hard f) (y : b.Brilliant hard g) :
    b.Brilliant hard (fun z => f z - g z) :=
  (x.add y.neg).congr (fun _ _ => (sub_eq_add_neg ..).symm)

theorem Luminous.sum {ι : Type*} {s : Finset ι} {p : ι → Fn}
    (h : ∀ i ∈ s, b.Luminous hard (p i)) : b.Luminous hard (fun z => ∑ i ∈ s, p i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun j k => h _ (Finset.mem_insert_of_mem k)))

namespace Brilliant

theorem sq (x : b.Brilliant hard f) : b.Brilliant hard (fun z => f z ^ 2) :=
  fun _ _ l => (x l).sq l.fair

theorem sum {ι : Type} {s : Finset ι} {p : ι → Fn}
    (h : ∀ i ∈ s, b.Brilliant hard (p i)) : b.Brilliant hard (fun z => ∑ i ∈ s, p i z) :=
  fun _ _ l => Temper.sum l.fair (fun i k => h i k l)

theorem dot {ι : Type} [Fintype ι] {p q : Here → ι → K}
    (x : ∀ i, b.Brilliant hard (fun z => p z i))
    (y : ∀ i, b.Brilliant hard (fun z => q z i)) :
    b.Brilliant hard (fun z => p z ⬝ᵥ q z) :=
  sum (fun i _ => (x i).mul (y i))

theorem inv (x : b.Brilliant hard f) (d : ∀ z, b.On z → Low 0 (f z)) :
    b.Brilliant hard (fun z => (f z)⁻¹) :=
  fun _ _ l => (x l).inv l.fair (d _ l.origin)

theorem div (x : b.Brilliant hard f) (y : b.Brilliant hard g)
    (d : ∀ z, b.On z → Low 0 (g z)) : b.Brilliant hard (fun z => f z / g z) :=
  fun _ _ l => (x l).div l.fair (y l) (d _ l.origin)

variable [ElemTheory]

theorem sqrt (x : b.Brilliant hard f) (d : ∀ z, b.On z → Low 0 (f z)) :
    b.Brilliant hard (fun z => K.sqrt (f z)) :=
  fun _ _ l => (x l).sqrt l.fair (d _ l.origin)

theorem sin (x : b.Brilliant hard f) :
    b.Brilliant hard (fun z => K.sin (f z)) :=
  fun _ _ l => (x l).sin l.fair

theorem cos (x : b.Brilliant hard f) :
    b.Brilliant hard (fun z => K.cos (f z)) :=
  fun _ _ l => (x l).cos l.fair

theorem smoothTransition (x : b.Brilliant hard f) :
    b.Brilliant hard (fun z => K.smoothTransition (f z)) :=
  fun _ _ l => (x l).smoothTransition l.fair

end Brilliant

theorem Luminous.brilliant [GenericTheory] [ElemTheory] [Solver]
    (h : b.Luminous hard f) (p : ∀ z, b.On z → Price 0 (f z))
    (small : ∀ z z', b.Emerald z → b.Emerald z' →
      b.Z z.2 = b.Z z'.2 → b.az z' = b.az z → High 0 (f z' - f z)) :
    b.Brilliant hard f := by
  intro S u l
  refine ⟨p _ l.origin,h l,l.fair.little ?_⟩
  have v i k := p _ (l.on i k)
  cases l.wire with
  | sharp | yaw =>
    exact fun _ k => Arc.high_sub (h l) v k l.wire.root
  | @eqn u =>
    rintro (_ | _) _
    · exact mem_disc.mp mem_disc_self
    · have k : f (u true) = f (u false) := h l
      rw [k]; exact mem_disc.mp mem_disc_self
  | @chord u c =>
    intro i k
    by_cases e : b.Emerald (u 0)
    · exact small _ _ e (l.emerald e k) (c.mer i) (c.az i)
    · rw [h.tie l.origin ⟨(l.loose e).stitch k,fun _ => (c.az i).symm⟩,sub_self]
      exact High.zero

/-! ## Turning core regularity into luminosity -/

variable {mem : Bool} {p : ℝ} {r : Point → K} {q : KV 2}

omit [ArcTheory] [IntegrationTheory] [FourierTheory] in
private theorem rich_stitch (hr : b.c.Rich mem p r)
    (rig : hard = true → b.c.Rigid mem r) (e : b.Tie hard z z')
    (m : pt z q ∈ b.c.D mem) : r (pt z' q) = r (pt z q) := by
  let t : Point := (b.ψ z' - b.c.phase z.2,z.2,q)
  have mt : t ∈ b.c.D mem := m
  have m' : pt z' q ∈ b.c.D mem := b.c.D_mirror m e.mer rfl
  have s : (b.c.state t).2 = b.ψ z' := sub_add_cancel ..
  have eq : r t = r (pt z' q) := by
    cases hard
    · rw [hr.still _ mt,hr.still _ m']
      exact congrArg _ (Prod.ext (Prod.ext e.mer (Prod.ext (e.az rfl) rfl)) s)
    · exact rig rfl _ mt _ e.mer s rfl
  rw [← eq,hr.still _ mt,hr.still _ m]
  by_cases w : Luma.Ring (b.Z z.2)
  · exact congrArg _ (Prod.ext rfl (s.trans (e.phase w).symm))
  · have a := hr.soft _ ((b.c.state_region _ _).mpr mt) w
    exact (a _).trans (a _).symm

omit [ArcTheory] [IntegrationTheory] [FourierTheory] in
theorem fixed_curve {Z : K → KV 2} (c : Core (Z 0)) (e : ∀ t ∈ delta, Z 0 = Z t) :
    Curve Z where
  arc := (Arc.const _).congr e
  core := c
  close t k := by rw [← e t k,sub_self]; exact .zero
  radial t k := by rw [← e t k,sub_self,zero_div]; exact .zero

omit [ArcTheory] [IntegrationTheory] [FourierTheory] in
private theorem rich_arc (hr : b.c.Rich mem p r) {g : K → Here} (s : b.Spun g)
    (c : Curve (fun t => b.Z (g t).2)) (ψ : KV 2)
    (e : ∀ t ∈ delta, Luma.Ring (b.Z (g t).2) →
      b.ψ (g t) = ψ - turn b.c.wind (b.Z (g t).2))
    (m : ∀ t ∈ delta, pt (g t) q ∈ b.c.D mem) :
    Arc (fun t => r (pt (g t) q)) := by
  let G := fun t => (b.Z (g t).2,b.az (g t),q)
  have d t k : G t ∈ b.c.Region mem :=
    (b.c.state_region mem (pt (g t) q)).mpr (m t k)
  have x := hr.arc G (c.arc.pair (s.arc.pair (.const q))) (d _ zero_mem_delta)
    (fun t k => (c.close t k).pair ((s.little t k).pair (mem_disc.mp mem_disc_self))) c ψ
  refine x.congr (fun t k => ?_)
  rw [hr.still _ (m t k)]
  by_cases h : Luma.Ring (b.Z (g t).2)
  · exact congrArg _ (Prod.ext rfl (e t k h).symm)
  · exact (hr.soft _ (d t k) h _).trans (hr.soft _ (d t k) h _).symm

omit [ArcTheory] [IntegrationTheory] [FourierTheory] in
theorem Wire.rich (w : b.Wire hard S u) (hr : b.c.Rich mem p r)
    (rig : hard = true → b.c.Rigid mem r)
    (m : ∀ i ∈ S.dom, pt (u i) q ∈ b.c.D mem) :
    S.ok (fun i => r (pt (u i) q)) := by
  cases w with
  | eqn e => exact rich_stitch hr rig e (m _ trivial)
  | sharp c =>
    obtain ⟨ψ,h⟩ := c.phase
    exact rich_arc hr c.toSpun c.curve ψ (fun t k _ => h t k) m
  | yaw s l =>
    refine rich_arc hr s (fixed_curve (m _ zero_mem_delta).1.1 l.mer) 0 (fun t k n => ?_) m
    rw [← l.mer t k] at n
    exact False.elim (l.off n)
  | @chord g c =>
    have e : (fun i => r (pt (g i) q)) =
        (fun i => b.c.profile r ((b.c.state (pt (g 0) q)).1,i)) := by
      funext i
      rw [hr.still _ (m _ trivial)]
      have v : (b.c.state (pt (g 0) q)).1 = (b.c.state (pt (g i) q)).1 :=
        Prod.ext (c.mer i) (Prod.ext (c.az i).symm rfl)
      rw [v]
      by_cases n : Luma.Ring (b.Z (g i).2)
      · exact congrArg _ (Prod.ext rfl (c.phase ((c.mer i).symm ▸ n) i))
      · have x := hr.soft _ ((b.c.state_region _ _).mpr (m i trivial)) n
        exact (x _).trans (x _).symm
    rw [e]
    exact hr.trig _ ((b.c.state_region _ _).mpr (m 0 trivial))

/-- In the rigid case it suffices to check luminosity in the core
and stitching outside the core. -/
theorem luminous_rigid
    (inside : ∀ ⦃S u⦄, b.Live true S u → b.Emerald (u S.o) → S.ok (fun i => f (u i)))
    (outside : ∀ z z', b.On z → ¬ Core (b.Z z.2) → b.Stitch z z' → f z' = f z) :
    b.Luminous true f := by
  intro S u l
  by_cases h : Core (b.Z (u S.o).2)
  · exact inside l ⟨h,l.origin⟩
  · exact l.fair.congr (l.fair.const _) (fun _ k =>
      (outside _ _ l.origin h ((l.loose (fun e => h e.core)).stitch k)).symm)

variable [GenericTheory]

theorem Filmed.luminous (pf : b.Filmed f)
    (outside : ∀ z z', b.On z → ¬ Core (b.Z z.2) → b.Stitch z z' → f z' = f z) :
    b.Luminous true f := by
  refine luminous_rigid (fun _ _ l h => ?_) outside
  obtain ⟨_,r,hr,rig,e⟩ := pf
  exact l.fair.congr (l.wire.rich hr (fun _ => rig) (fun i k => (l.emerald h k).mem 0))
    (fun i k => (e _ (l.emerald h k)).symm)

variable [ElemTheory] [Solver]

theorem time_lum (b : Tower) : b.Luminous true b.time :=
  b.film_time.luminous (fun _ _ h _ e => e.clock h)

theorem drift_lum (b : Tower) (i) : b.Luminous true (fun z => b.drift z i) := by
  refine (b.film_drift i).luminous (fun z z' h _ e => ?_)
  have k : launch (b.astern z') = launch (b.astern z) + (z'.2-z.2) := by
    ext j; fin_cases j
    · exact congrFun (e.back h) 0
    · exact congrFun (e.back h) 1
    · change 0 = 0 + (z'.2-z.2) 2
      rw [row₂ e,add_zero]
    · change b.astern z' 2 = b.astern z 2 + (z'.2-z.2) 3
      rw [row₃ e,e.impact h,add_zero]
  rw [drift,k,drift]
  exact congrFun (by abel) i

omit [GenericTheory] [ElemTheory] [Solver]

theorem Wire.Z (w : b.Wire hard S u) (i : Fin 2) : S.ok (fun s => b.Z (u s).2 i) := by
  have f := w.fair
  cases w with
  | sharp c => exact c.curve.arc.apply i
  | chord c => exact f.congr (f.const _) (fun _ _ => congrFun (c.mer _) i)
  | eqn e => exact congrFun e.mer.symm i
  | yaw _ l => exact f.congr (f.const _) (fun _ k => congrFun (l.mer _ k) i)

theorem Wire.az (w : b.Wire false S u) :
    S.Quiet 0 (fun i => b.az (u i)) := by
  have f := w.fair
  cases w with
  | sharp c => exact ⟨c.arc,f.little c.little⟩
  | yaw s _ => exact ⟨s.arc,f.little s.little⟩
  | chord c =>
    exact ⟨f.congr (f.const _) (fun i _ => (c.az i).symm),
      f.little (fun i _ => by rw [c.az i]; exact mem_disc.mp mem_disc_self)⟩
  | eqn e =>
    refine ⟨(e.az rfl).symm,f.little ?_⟩
    rintro (_|_) _
    · exact mem_disc.mp mem_disc_self
    · rw [← e.az rfl]; exact mem_disc.mp mem_disc_self

theorem Z_lum (b : Tower) (i : Fin 2) : b.Luminous true (fun z => b.Z z.2 i) :=
  fun _ _ l => l.wire.Z i

theorem az_lum (b : Tower) : b.Luminous false b.az :=
  fun _ _ l => l.wire.az.1

theorem X_lum (b : Tower) : b.Luminous true (fun z => b.X z.2) :=
  (Luminous.sum (fun i (_ : i ∈ Finset.univ) =>
    (Luminous.const _).mul (b.Z_lum i))).congr (fun _ _ => b.c.a_mer _)

theorem Y_lum (b : Tower) : b.Luminous true (fun z => b.Y z.2) :=
  (Luminous.sum (fun i (_ : i ∈ Finset.univ) =>
    (Luminous.const _).mul (b.Z_lum i))).congr (fun _ _ => b.c.b_mer _)

theorem Live.Y (l : b.Live hard S u) :
    S.Quiet 0 (fun i => b.Y (u i).2) :=
  ⟨b.Y_lum l.harden,l.fair.little (fun i k => y_close (l.wire.close i k))⟩

end

/-!
## The impact filter

Cut down in normalized impact and pass a luminous field to the core
solver's domain. On that domain we stay in its sharp class; hence also
a differentiation rule.

-/

section

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

/-- Multiplication by a cutoff, given lifting only where used. -/
theorem cutoff_lifts {A R : Type} [Reps A R] {f g : A → K} {D E : Set A}
    (hf : LiftsOn f D) (hg : LiftsOn g E)
    (safe : ∀ x ∈ D, 0 ≤ f x → x ∈ E) :
    LiftsOn (fun x => K.smoothTransition (f x) * g x) D := by
  refine ⟨fun x => Real.smoothTransition (hf.model x) * hg.model x,
    fun x m y r => ?_⟩
  have h := hf.models m r
  rcases lt_or_ge (f x) 0 with k|k
  · dsimp only
    rw [K.smoothTransition.zero_of_nonpos k.le, zero_mul]
    exact Reads.zero.congr ((h.ev_lt .zero k).mono fun n => by
      rw [Real.smoothTransition.zero_of_nonpos n.le,zero_mul])
  · exact h.smoothTransition.mul (hg.models (safe x m k) r)

structure Tint (b : Tower) where
  inner : b.m.inner = true
  a : ℝ
  r : ℝ
  gap : a < r
  safe : r < 0.529^2

namespace Tint

variable (d : b.Tint)

def level (y : K) := (K.real d.r - y^2) / (K.real d.r - K.real d.a)
def ink (y : K) := K.smoothTransition (d.level y)

theorem width : 0 < K.real d.r - K.real d.a :=
  sub_pos.mpr ((Shadows.real _).lt (.real _) d.gap)

theorem inside (k : s^2 ≤ K.real d.a) : d.ink s = 1 :=
  K.smoothTransition.one_of_one_le ((le_div_iff₀ d.width).mpr (by karith [k]))

theorem slim (h : 0 ≤ d.level s) : Slim s := by
  have k : s^2 ≤ K.real d.r := by karith [(le_div_iff₀ d.width).mp h]
  have v := k.trans_lt ((Shadows.real _).lt (.one) (d.safe.trans (by norm_num)))
  have w : |s| ≤ |(1:K)| := sq_le_sq.mp (by simpa using v.le)
  obtain ⟨q,e⟩ := (Shadows.one (A := K)).limited.of_abs_le w
  have y := ((e.pow 2).le (.real _) k).trans_lt d.safe
  refine ⟨q,e,?_⟩
  simpa only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.529)] using sq_lt_sq.mp y

theorem on (h : d.ink s ≠ 0) : Slim s :=
  d.slim (le_of_not_gt fun k => h (K.smoothTransition.zero_of_nonpos k.le))

theorem lift : Lifts d.level := by
  unfold level; simp only [div_eq_mul_inv]
  exact ((LiftsOn.const _).sub (LiftsOn.id.pow _)).mul (.const _)

theorem arc [ElemTheory] {y : K → K} (e : Arc y)
    (py : ∀ t ∈ delta, Price 0 (y t)) : Arc (fun t => d.ink (y t)) := by
  refine Arc.smoothTransition ?_ ?_
  · unfold level; simp only [div_eq_mul_inv]
    exact ((Arc.const _).sub (e.pow _)).mul (.const _)
  · have p := (Shadows.real d.r).price
    have k := ((Shadows.real _).sub (.real _)).low (sub_pos.mpr d.gap).ne'
    have v t (m : t ∈ delta) : Price 0 (d.level (y t)) := by
      unfold level; simpa using (p.sub (show Price 0 (y t ^2) by simpa using (py t m).pow 2)).div k
    exact fun t m => (v t m).sub (v _ zero_mem_delta)

end Tint

theorem Emerald.tint [GenericTheory] (h : b.Emerald z) :
    ∃ d : b.Tint, ∀ s, High 0 (s - b.Y z.2) → d.ink s = 1 := by
  obtain ⟨q,e,t⟩ := h.slim
  have lt : q ^ 2 < 0.529 ^ 2 := sq_lt_sq.mpr (t.trans_le (le_abs_self _))
  obtain ⟨a,k,u⟩ := exists_between lt
  obtain ⟨r,g,p⟩ := exists_between u
  exact ⟨⟨h.inner,a,r,g,p⟩,fun s d => Tint.inside _ (((show Shadows s q by
    simpa using d.shadows.add e).pow 2).lt (.real _) k).le⟩

structure Paint (b : Tower) (hard : Bool) (p : ℝ) (f : Fn) : Prop where
  lum : b.Luminous hard f
  lift : LiftsOn f {z | b.Emerald z}
  price {z : Here} : b.Emerald z → Price p (f z)

/-- Return from PDE to belt point, using zero third spectator. -/
def drop (t : Point) : Here := (Lamp.addSeat 0 t.1,t.2.1)

theorem drop_lift : Lifts drop := by
  -- vector lift
  have u : Lifts (fun t : Point => Lamp.addSeat 0 t.1) := by
    refine LiftsOn.pi ?_
    intro i; fin_cases i
    · exact LiftsOn.id.fst.apply 0
    · exact LiftsOn.id.fst.apply 1
    · exact LiftsOn.const (0:K)
  exact u.pair LiftsOn.id.snd.fst

theorem ψ_drop (b : Tower) (t) : b.ψ (drop t) = (b.c.state t).2 := by
  unfold ψ drop; simp only [Lamp.hue_addSeat]; rfl

def Tint.cut (d : b.Tint) (f : Fn) (t : Point) :=
  d.ink (b.Y t.2.1) * f (drop t)

variable {hard : Bool} {f : Fn} {p : ℝ}
variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

namespace Tint
variable (d : b.Tint)

theorem at_pt (lum : b.Luminous hard f) (h : b.Emerald z) (q) :
    d.cut f (pt z q) = d.ink (b.Y z.2) * f z := by
  have e : b.Tie hard z (drop (pt z q)) :=
    ⟨⟨rfl,fun _ => by rw [ψ_drop]; rfl⟩,fun _ => rfl⟩
  rw [cut,lum.tie h.on e]; rfl

private theorem match_pt (lum : b.Luminous hard f) (x y : Point)
    (m : Core (b.Z x.2.1))
    (e : b.Tie hard (drop x) (drop y)) :
    d.cut f x = d.cut f y := by
  have r : b.Y x.2.1 = b.Y y.2.1 :=
    congrArg (· / b.c.ℓ) e.three
  rw [cut,cut,← r]
  by_cases k : d.ink (b.Y x.2.1) = 0
  · simp only [k, zero_mul]
  have h : b.Emerald (drop x) := emerald_of d.inner m (d.on k)
  rw [lum.tie h.on e]

theorem rigid (lum : b.Luminous true f) : b.c.Rigid false (d.cut f) :=
  fun x m y e ph _ => d.match_pt lum x y m.1.1
    ⟨⟨e,fun _ => by rw [ψ_drop,ψ_drop,ph]⟩,by simp⟩

end Tint

def spot (b : Tower) (s) := drop (b.c.place s)

omit [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] in
section

theorem spot_mer (b : Tower) (s) : b.Z (b.spot s).2 = s.1.1 :=
  b.c.mer_place _

theorem spot_az (b : Tower) (s) : b.az (b.spot s) = s.1.2.1 :=
  congrArg (fun x => x.1.2.1) (b.c.state_place s)

theorem spot_ψ (b : Tower) (s) : b.ψ (b.spot s) = s.2 := by
  rw [spot, ψ_drop, b.c.state_place]

end

namespace Tint
variable (d : b.Tint)

omit [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] in
private theorem profile_eq (s) :
    b.c.profile (d.cut f) s = d.ink (b.c.b ⬝ᵥ s.1.1) * f (b.spot s) := by
  rw [← b.c.y_place s]; rfl

private theorem arc_profile (lum : b.Luminous hard f) (u : K → Duhamel.Base) (a : Arc u)
    (k : ∀ t ∈ delta, High 0 (u t - u 0))
    (c : Curve (fun t => (u t).1)) (ψ) :
    Arc (fun t => b.c.profile (d.cut f) (u t, ψ - turn b.c.wind (u t).1)) := by
  simp_rw [profile_eq]
  let g := fun t => b.spot (u t,ψ - turn b.c.wind (u t).1)
  have w : b.Wire hard Tabs.arc g :=
    .sharp {
      arc := by unfold g; simp_rw [b.spot_az]; exact a.snd.fst
      little := by intro t m; unfold g; simp_rw [b.spot_az]; exact (k t m).snd.fst
      curve := by unfold g; simpa only [b.spot_mer]
      phase := ⟨ψ,by unfold g; intro t _; simp only [b.spot_ψ,b.spot_mer]⟩
    }
  by_cases e : ∀ t ∈ delta, d.ink (b.c.b ⬝ᵥ (u t).1) = 0
  · exact (Arc.const 0).congr (fun t m => by simp only [e t m,zero_mul])
  have m t l := c.core.move (c.close t l)
  push Not at e
  obtain ⟨t,l,n⟩ := e
  have h : b.Emerald (g t) :=
    emerald_of d.inner (by unfold g; rw [spot_mer]; exact m _ l)
      (by rw [Y,← b.c.b_mer]; change Slim (_ ⬝ᵥ b.Z _); unfold g
          rw [spot_mer]; exact d.on n)
  have a0 := d.arc ((Arc.const b.c.b).dotZ a.fst)
    (fun t l => by simpa using b.c.bPrice.dotZ (m t l).price)
  exact a0.mul (lum (w.live l h.on))

theorem rich (paint : b.Paint hard p f) : b.c.Rich false p (d.cut f) where
  price t m := by
    rw [cut]
    by_cases n : d.ink (b.Y t.2.1) = 0
    · rw [n,zero_mul]; exact .zero
    have e : b.Emerald (drop t) := emerald_of d.inner m.1.1 (d.on n)
    simpa only [zero_add] using
      (show Price 0 (d.ink (b.Y t.2.1)) from .smoothTransition _).mul (paint.price e)
  lift := by
    have y : Lifts (fun t : Point => b.Y t.2.1) := by
      unfold Y Chart.y
      simp only [div_eq_mul_inv]
      exact (LiftsOn.id.snd.fst.apply _).mul (.const _)
    refine cutoff_lifts ((d.lift.comp y (fun _ _ => trivial)).mono (Set.subset_univ _))
      (paint.lift.comp (U := {t | b.Emerald (drop t)})
        (drop_lift.mono (Set.subset_univ _)) (fun _ e => e)) ?_
    exact fun _ m l => emerald_of d.inner m.1.1 (d.slim l)
  still t m :=
    d.match_pt paint.lum _ _ m.1.1
      (show b.Tie hard (drop t) (b.spot _) from
       ⟨⟨(b.spot_mer (b.c.state t)).symm,fun _ => by rw [spot_ψ,ψ_drop]⟩, fun _ => (b.spot_az (b.c.state t)).symm⟩)
  soft r m n φ :=
    d.match_pt paint.lum _ _ ((b.c.place_D false _).mpr m).1.1
      (show b.Tie hard (b.spot _) (b.spot _) from
       ⟨⟨by rw [spot_mer,spot_mer],by rw [spot_mer]; exact fun k => False.elim (n k)⟩,
         fun _ => by rw [spot_az,spot_az]⟩)
  trig r m := by
    simp_rw [profile_eq]
    by_cases n : d.ink (b.c.b ⬝ᵥ r.1) = 0
    · simp only [n,zero_mul]; exact Trig.const _
    have e : b.Emerald (b.spot (r,0)) :=
      emerald_of d.inner (by rw [spot_mer]; exact m.1.1)
        (by rw [Y,← b.c.b_mer]; change Slim (_ ⬝ᵥ b.Z _); rw [spot_mer]; exact d.on n)
    have w : b.Wire hard Lamp.chorus (fun i => b.spot (r,i)) :=
      .chord ⟨fun i => by rw [spot_mer,spot_mer], fun i => by rw [spot_az,spot_az],
        fun _ i => b.spot_ψ _⟩
    exact (Trig.const _).mul (paint.lum (w.live trivial e.on))
  arc z a _ := d.arc_profile paint.lum z a

end Tint

/-! ## Spatial differentiation in the rigid case -/

open Filter

def partialU (f : Fn) (i : Fin 4) (z : Here) :=
  Bow.pd i (fun U => f (z.1,U)) z.2

omit [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] in
theorem Z_slide (e : b.Stitch z z') (w : K4) : b.Z (z.2+w) = b.Z (z'.2+w) := by
  unfold Z Chart.mer Chart.x Chart.y
  simp only [Pi.add_apply,e.two,e.three]

theorem Luminous.partial_out (h : b.Luminous true f) (e : b.Stitch z z')
    (a : b.On z) (n : ¬ Luma.Ring (b.Z z.2)) (i) :
    partialU f i z' = partialU f i z := by
  symm
  apply difZ_congr_line
  have k : HolAt (fun t : K => z.2 + t • (Pi.single i 1 : K4)) 0 :=
    (HolAt.const _).add (HolAt.id.smul (.const _))
  have g := k.contAtZ.tendsto
  have p := ((HolAt.const z.1).pair k).contAtZ.tendsto
  rw [zero_smul,add_zero] at g p
  filter_upwards [g.eventually (off_near n), p.eventually a.near] with t n' m
  exact (h.stitch m ⟨Z_slide e _,fun r => False.elim (n' r)⟩).symm

theorem Paint.partial_lum (h : b.Paint true p f) (i) :
    b.Luminous true (partialU f i) := by
  refine luminous_rigid ?_ (fun _ _ a n e =>
    h.lum.partial_out e a (fun r => n r.core) i)
  intro S u l e
  obtain ⟨d,k⟩ := e.tint
  have r := (d.rich h).dif (Chart.part_price i)
  refine l.fair.congr
    (l.wire.rich r (fun _ => (d.rigid h.lum).dif _) (fun _ m => (l.emerald e m).mem 0))
    (fun j m => ?_)
  apply difZ_congr_line
  let g := fun t : K => ((u j).1,(u j).2 + t • (Pi.single i 1 : K4))
  have a : HolAt g 0 := (HolAt.const _).pair ((HolAt.const _).add (HolAt.id.smul (.const _)))
  have p := (((b.Z_at _).comp a.snd).contAtZ.tendsto.eventually (eventually_high_nhdsZ 0))
  have g₀ : g 0 = u j := by simp [g]
  rw [g₀] at p
  filter_upwards [p] with t m'
  have hZ : High 0 (b.Z (g t).2 - b.Z (u S.o).2) := by
    simpa only [sub_add_sub_cancel] using m'.add (l.wire.close j m)
  have pt_eq : pt (u j) 0 + t • Chart.part i = pt (g t) 0 := by
    simp [pt,g,Chart.part,Prod.smul_mk,Prod.mk_add_mk]
  rw [pt_eq,d.at_pt h.lum (e.move hZ),k _ (y_close hZ),one_mul]

end

/-!
## Luminosity through Duhamel transport

A single closure argument handles both free primitive and
two-variable edge integral. In the core these follow by reading
the transport solver on our rays. Outside we resume the integral
at a stop in the overlap; in the outer aperture, we can integrate
directly on the whole interval.

In the memory case, we solve on the forward side of an appropriate
starting section; earlier the solution of interest vanishes by cutoff.

-/

open ZoomCalc Luma Split Bow Duhamel
open scoped Matrix

variable [Request] [Design] [Block]

variable {b : Tower} {U U' a : K4} {z z' : Here} {v v' : Param} {t s : K}

open Silo Silo.Tabs

open Set

theorem l_pos (b : Tower) : 0 < b.l := b.radius ▸ b.cpos

theorem slot_sub {a c} (ha : a ∈ slot) (hc : c ∈ slot) : uIcc a c ⊆ slot :=
  fun y hy => (abs_between y hy).elim (slot_shrink ha) (slot_shrink hc)

theorem at_lifts (b : Tower) (z) : Lifts (b.atTime z) :=
  .pair (.const _) (b.law.path.trail.lifts.comp
    (.pair (.const z.1) (by
      show Lifts (setTime (b.astern z))
      apply LiftsOn.pi
      intro i
      fin_cases i
      · exact .const (b.astern z 0)
      · exact .const (b.astern z 1)
      · exact .const (b.astern z 2)
      · exact .id))
    (fun _ _ => trivial))

theorem box_congr {f g : K → K} (e : ∀ x ∈ uIcc s t, f x = g x) :
    integralZ (boxZ s t) f = integralZ (boxZ s t) g :=
  integralZ_congr (by rw [boxZ_set_k]; exact fun x h => e x h)

variable {mem hard : Bool}

structure Film (b : Tower) (hard mem : Bool) where
  plan : Chart.Plan mem
  f : Fn
  p : ℝ
  lum : b.Luminous hard f
  lift : LiftsOn f b.stage
  price {z : Here} : b.Emerald z → Price p (f z)
  off {z : Here} : mem = true → b.On z → plan.σ * b.time z ≤ -0.2*b.l → f z = 0
  /-- Memory kernel and its minimum price. -/
  χ : KV 2 → K
  r : ℝ
  uniform : UniformZ 0 χ
  cost (q) : Price r (χ q)
  support {q : KV 2} : mem = true → 2 < q 0 → χ q = 0
  /-- Signature; defines motion of the memory along rays. -/
  sig : Here → KV 2
  sharp (i) : b.Luminous true (fun z => sig z i)
  sig_lift : LiftsOn sig b.stage
  advance {z : Here} {t : K} : mem = true → b.On z → t ∈ slot →
    plan.σ * t ≤ plan.σ * b.time z → sig (b.atTime z t) 0 ≤ sig z 0
  /-- Drift in core, with sharp error from planned velocity. -/
  drift : Here → KV 2
  error (i) : b.Paint true (-plan.M + εVal/2) (fun z => drift z i - plan.c i)
  derivative {z : Here} {t : K} : b.Emerald (b.atTime z t) →
    ∃ v, HasDifZ (fun s => sig (b.atTime z s)) t 1 v ∧
      (plan.σ * b.c.scale) • v = drift (b.atTime z t)

namespace Film
open scoped KBnd

variable (A : b.Film hard mem) {q : KV 2}

abbrev σ := A.plan.σ

def start := if mem then A.σ * (-0.3*b.l) else 0

def val (q : KV 2) (z : Here) (s : K) := q + A.sig z - A.sig (b.atTime z s)

def line (q : KV 2) (z : Here) (s : K) :=
  A.f (b.atTime z s) * A.χ (A.val q z s)

def roll (q : KV 2) (z : Here) :=
  integralZ (boxZ A.start (b.time z)) (A.line q z)

def Early (s) := mem = true ∧ A.σ * s ≤ -0.3*b.l

theorem sign : A.σ = 1 ∨ A.σ = -1 := sq_eq_one_iff.mp A.plan.sign

theorem start_size : |A.start| ≤ 1.28*b.l := by
  unfold start
  split
  · rcases A.sign with e|e <;> rw [e] <;> apply abs_le.mpr <;> constructor <;> karith [b.l_pos]
  · rw [abs_zero]; karith [b.l_pos]

theorem start_slot : A.start ∈ slot := short_start A.start_size

theorem start_early (m : mem = true) : A.σ * A.start = -0.3*b.l := by
  unfold start; rw [ite_eq_left m, ← mul_assoc, ← sq]
  rw [show A.σ^2 = 1 from A.plan.sign, one_mul]

theorem sub_time (h : b.On z) : uIcc A.start (b.time z) ⊆ slot :=
  slot_sub A.start_slot h.time

theorem σ_interval {a} (k : s ∈ uIcc a t) :
    A.σ*s ∈ uIcc (A.σ*a) (A.σ*t) := by
  rcases A.sign with e|e
  · simpa only [e, one_mul]
  simp only [e,neg_one_mul,mem_uIcc,neg_le_neg_iff]
  rcases mem_uIcc.mp k with k|k
  · exact .inr ⟨k.2,k.1⟩
  · exact .inl ⟨k.2,k.1⟩

theorem early (h : b.On z) (e : A.Early (b.time z)) : A.roll q z = 0 := by
  unfold roll
  refine Eq.trans ?_ (integralZ_zero (boxZ A.start (b.time z)))
  apply box_congr
  intro s k
  have v := A.σ_interval k
  rw [A.start_early e.1, uIcc_of_ge e.2] at v
  have p : A.σ * b.time (b.atTime z s) ≤ -0.2*b.l := by
    rw [time_at]
    exact v.2.trans (by karith [b.l_pos])
  rw [line,A.off e.1 (h.atTime (A.sub_time h k)) p,zero_mul]

theorem signed (m : mem = true) (e : ¬ A.Early t) (k : s ∈ uIcc A.start t) :
    A.σ * s ≤ A.σ * t := by
  have p := A.σ_interval k
  have w : -0.3*b.l ≤ A.σ*t := le_of_not_gt fun h => e ⟨m,h.le⟩
  rw [A.start_early m, uIcc_of_le w] at p
  exact p.2

theorem memory (h : b.On z) (e : ¬ A.Early (b.time z)) (hq : q ∈ Chart.Q mem)
    (k : s ∈ uIcc A.start (b.time z)) : A.val q z s ∈ Chart.Q mem := by
  intro m
  obtain ⟨r,d,c⟩ := hq m
  refine ⟨r,d,c.trans_le ?_⟩
  change q 0 ≤ q 0 + _ - _
  rw [le_sub_iff_add_le, add_le_add_iff_left]
  exact A.advance m h (A.sub_time h k) (A.signed m e k)

theorem val_lift (h : b.On z) : LiftsOn (A.val q z) slot :=
  .sub (.const _) (A.sig_lift.comp ((b.at_lifts z).restrict _) (fun _ => h.atTime))

theorem line_lift (h : b.On z) : LiftsOn (A.line q z) slot :=
  .mul (A.lift.comp ((b.at_lifts z).restrict _) (fun _ => h.atTime))
    (A.uniform.lifts.comp (A.val_lift h) (fun _ _ => trivial))

/-! ## Core -/

variable (d : b.Tint)

def source (t) := d.cut A.f t * A.χ t.2.2

def motion (t : Point) (i) :=
  d.cut (fun z => A.drift z i - A.plan.c i) t + A.plan.c i

theorem kernel_rich [FourierTheory] :
    b.c.Rich mem A.r (fun t => A.χ t.2.2) where
  price _ _ := A.cost _
  still _ _ := rfl
  lift := A.uniform.lifts.comp LiftsOn.id.snd.snd (fun _ _ => trivial)
  trig z _ := Trig.const (A.χ z.2.2)
  soft _ _ _ _ := rfl
  arc z k _ h _ _ :=
    A.uniform.hol (z 0).2.2 k.snd.snd (fun x e => (h x e).snd.snd)

theorem paint : b.Paint hard A.p A.f :=
  ⟨A.lum,A.lift.mono (fun _ h => Emerald.on h),A.price⟩

variable [GenericTheory]

private theorem approx (h : b.Emerald z) :
    |A.σ * b.X z.2 - b.m.speed * (A.σ * b.time z / b.l)| ≤ 1e-10 := by
  rw [show A.σ * b.X z.2 - b.m.speed * (A.σ * b.time z / b.l) =
    A.σ * (b.X z.2 - b.lead z) by unfold lead; karith []]
  rw [abs_mul, show |A.σ| = 1 by rcases A.sign with e|e <;> simp [e], one_mul]
  exact Boat.dust h.short.x

private theorem off_core (h : b.Emerald z) (m : mem = true)
    (k : A.σ * b.X z.2 < -0.22) : A.f z = 0 := by
  apply A.off m h.on
  rw [← div_le_iff₀ b.l_pos]
  by_contra! q
  have w := mul_le_mul_of_nonneg_left q.le (show 0 ≤ b.m.speed by kbnd [b.speed.1])
  karith [k, w, abs_le.mp (A.approx h), b.speed.2]

private theorem early_core (h : b.Emerald z) (e : A.Early (b.time z)) :
    A.σ * b.X z.2 < -0.22 := by
  have w := mul_le_mul_of_nonneg_left ((div_le_iff₀ b.l_pos).mpr e.2)
    (show 0 ≤ b.m.speed by kbnd [b.speed.1])
  karith [w, abs_le.mp (A.approx h), b.speed.1]

variable [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

private theorem core_source :
    b.c.Source A.plan (A.p + A.r) (A.source d) where
  toRich := ((d.rich A.paint).restrict mem).mul A.kernel_rich
  off m t k h := by
    unfold source
    rcases h with h|h
    · unfold Tint.cut
      by_cases g : d.ink (b.Y t.2.1) = 0
      · rw [g, zero_mul, zero_mul]
      have e : b.Emerald (drop t) := emerald_of d.inner k.1.1 (d.on g)
      rw [A.off_core e m h, mul_zero,zero_mul]
    · rw [A.support m h, mul_zero]

private theorem core_source_rigid (j : hard = true) :
    b.c.Rigid mem (A.source d) := by
  subst hard
  exact ((d.rigid A.lum).restrict mem).mul (fun _ _ _ _ _ e => congrArg _ e)

private theorem core_motion : b.c.Drift A.plan (A.motion d) where
  rich i := by
    simp only [motion, add_sub_cancel_right]
    exact (d.rich (A.error i)).restrict mem

private theorem core_motion_rigid (i) :
    b.c.Rigid mem (fun t => A.motion d t i) :=
  ((d.rigid (A.error i).lum).restrict mem).add (.const _)

def path (q) (z) (s) := pt (b.atTime z s) (A.val q z s)

private theorem char_diff (h : b.Emerald (b.atTime z s))
    (ink : d.ink (b.Y (b.atTime z s).2) = 1) (q) :
    ∃ v, HasDifZ (A.path q z) s 1 v ∧
      (A.σ * b.c.scale) • v = b.c.path b.G b.R A.plan (A.motion d) (A.path q z s) := by
  obtain ⟨v,k,e⟩ := A.derivative h
  refine ⟨_, (HasDifZ.const (Lamp.hue z.1)).pair
    ((b.has_run z s).snd.pair ((HasDifZ.const (q+A.sig z)).sub k)), ?_⟩
  unfold path Chart.path
  rw [zero_sub,h.ray_field]
  refine Prod.ext (smul_zero _) (Prod.ext rfl ?_)
  show _ • -v = -_
  rw [smul_neg,e]
  exact congrArg Neg.neg (funext fun i => by
    rw [motion,d.at_pt (A.error i).lum h,ink,one_mul,sub_add_cancel])

private theorem core_value {g : Point → K}
    (rich : b.c.Source A.plan (A.p+A.r+A.plan.M) g)
    (free : mem = false → ∀ t ∈ b.c.D mem, b.X t.2.1 = 0 → g t = 0)
    (der : ∀ t ∈ b.c.D mem,
      HasDifZ g t (b.c.path b.G b.R A.plan (A.motion d) t) (A.source d t))
    (h : b.Emerald z)
    (ink : ∀ y, High 0 (y - b.Y z.2) → d.ink y = 1) (hq : q ∈ Chart.Q mem) :
    A.roll q z = (A.σ*b.c.scale) * g (pt z q) := by
  by_cases e : A.Early (b.time z)
  · rw [A.early h.on e, rich.off e.1 (pt z q) ⟨h.strip,hq⟩ (.inl (A.early_core h e)), mul_zero]
  let I := uIcc A.start (b.time z)
  have Emerald' (s) (k : s ∈ I) : b.Emerald (b.atTime z s) :=
    h.interval A.start_size k
  have good (s) (k : s ∈ I) : A.path q z s ∈ b.c.D mem :=
    ⟨(Emerald' s k).strip,A.memory h.on e hq k⟩
  have init : g (A.path q z A.start) = 0 := by
    have m := good _ left_mem_uIcc
    rcases (show mem = false ∨ mem = true from by cases mem <;> simp) with em | em
    · exact free em _ m (by
        change b.X (b.atTime z A.start).2 = 0
        rw [show A.start = 0 from ite_eq_right (by simp [em]), h.on.x₀])
    · apply rich.off em _ m
      apply Or.inl
      exact A.early_core (Emerald' _ left_mem_uIcc) (by
        rw [time_at]
        exact ⟨em,(A.start_early em).le⟩)
  have lift : LiftsOn (fun s => (A.σ*b.c.scale) * g (A.path q z s)) I :=
    .mul (.const _) (rich.lift.comp (.pair (.const (Lamp.hue z.1))
      (.pair (((b.at_lifts z).restrict _).snd)
        ((A.val_lift h.on).mono (A.sub_time h.on)))) good)
  unfold roll
  rw [integralZ_eq_sub lift ((A.line_lift h.on).mono (A.sub_time h.on))]
  · rw [init,mul_zero,sub_zero,path,val,b.now,add_sub_cancel_right]
  · intro s ks
    have k := uIoo_subset_uIcc_self ks
    have y := Emerald' s k
    have high : High 0 (b.Y (b.atTime z s).2 - b.Y z.2) := by
      have v := y.short.y
      rw [aim_at] at v
      simpa using v.sub h.short.y
    obtain ⟨v,w,eq⟩ := A.char_diff d y (ink _ high) q
    refine solution_curve (rich.toRich.atPoint (good s k)) ?_ w
    have matchSrc : A.source d (A.path q z s) = A.line q z s := by
      rw [path,source,d.at_pt A.lum y,ink _ high,one_mul]
      rfl
    rw [eq, ← matchSrc]
    exact der _ (good s k)

open Silo

theorem interior {S : Scale} {u} (l : b.Live hard S u) (h : b.Emerald (u S.o))
    (hq : q ∈ Chart.Q mem) : S.ok (fun i => A.roll q (u i)) := by
  obtain ⟨d,ink⟩ := h.tint
  obtain ⟨g,rich,free,der,rig⟩ := Solver.transport b.reel.metric b.optic
    (A.core_motion d) (A.core_source d)
  have ok := l.wire.rich rich.toRich
    (fun j => rig (A.core_source_rigid d j) (A.core_motion_rigid d))
    (q := q) (fun _ k => ⟨(l.emerald h k).strip,hq⟩)
  exact l.fair.congr (l.fair.mul (l.fair.const (A.σ*b.c.scale)) ok)
    (fun i k => (A.core_value d rich free der (l.emerald h k)
      (fun y hy => ink y (by simpa using hy.add (y_close (l.wire.close i k)))) hq).symm)

end Film

/-! ## Restarting in the exterior -/

variable {S : Scale} {u : S.I → Here}

theorem Spun.translate {u v : K → Here} (w : b.Spun u)
    (e : ∀ i ∈ delta, b.az (v i) - b.az (v 0) = b.az (u i) - b.az (u 0)) :
    b.Spun v where
  arc := ((w.arc.sub (Arc.const (b.az (u 0)))).add (Arc.const (b.az (v 0)))).congr
    (fun i k => ((sub_eq_iff_eq_add).mp (e i k)).symm)
  little t k := by rw [e _ k]; exact w.little _ k

theorem Wire.translate {v : S.I → Here} (w : b.Wire hard S u) (l : b.Loose S v)
    (e : ∀ i ∈ S.dom,
      b.az (v i) - b.az (v S.o) = b.az (u i) - b.az (u S.o)) :
    b.Wire hard S v := by
  cases w with
  | sharp h => exact .yaw (h.toSpun.translate e) l
  | yaw h => exact .yaw (h.translate e) l
  | chord h =>
    refine .chord ⟨fun i => l.mer i trivial,fun i => sub_eq_zero.mp ?_,fun k => (l.off k).elim⟩
    exact (e i trivial).trans (sub_eq_zero.mpr (h.az i))
  | eqn h =>
    exact .eqn ⟨l.stitch trivial,fun f =>
      (sub_eq_zero.mp ((e true trivial).trans (sub_eq_zero.mpr (h.az f).symm))).symm⟩

theorem Wire.box [IntegrationTheory] [FourierTheory] {f : S.I → K → K}
    (w : b.Wire hard S u) (l : b.Loose S u)
    (lift : ∀ i ∈ S.dom, LiftsOn (f i) (uIcc s t))
    (ok : ∀ x ∈ uIcc s t, S.ok (fun i => f i x))
    (tie : ∀ i ∈ S.dom, b.Tie hard (u S.o) (u i) → ∀ x ∈ uIcc s t, f i x = f S.o x) :
    S.ok (fun i => integralZ (boxZ s t) (f i)) := by
  cases w with
  | sharp | yaw =>
    exact arc_integralZ_finite (by rw [boxZ_set_k];exact ok)
      (by rw [boxZ_set_k]; exact lift)
  | chord h =>
    have e (i) : integralZ (boxZ s t) (f i) = integralZ (boxZ s t) (f 0) :=
      box_congr (tie i trivial ⟨l.stitch trivial,fun _ => (h.az i).symm⟩)
    rw [funext e]
    exact Trig.const _
  | eqn h => exact box_congr (tie true trivial h)

structure Free (b : Tower) (hard) (S : Scale) (u : S.I → Here) : Prop
    extends b.Live hard S u where
  loose : b.Loose S u

variable [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory]

theorem Free.clock (h : b.Free hard S u) {i} (k : i ∈ S.dom) :
    b.time (u i) = b.time (u S.o) :=
  (h.loose.stitch k).clock h.origin

theorem Free.child (h : b.Free hard S u) (v : t ∈ slot) (out : b.Out t) :
    b.Free hard S (fun i => b.atTime (u i) t) ∧
      (∀ i ∈ S.dom, b.Tie hard (u S.o) (u i) →
        b.Tie hard (b.atTime (u S.o) t) (b.atTime (u i) t)) := by
  have k := h.origin.atTime v
  have n := Out.soft (by rw [time_at]; exact out) k
  have e (i) (d : i ∈ S.dom) := (h.loose.stitch d).child h.origin k n
  have l : b.Loose S (fun i => b.atTime (u i) t) := ⟨n, fun i d => (e i d).1.mer⟩
  have az' (i) (d : i ∈ S.dom) :
      b.az (b.atTime (u i) t) - b.az (b.atTime (u S.o) t) =
        b.az (u i) - b.az (u S.o) := by
    unfold az
    rw [← mul_sub,← mul_sub]
    exact congrArg _ (congrFun (e i d).2 1)
  exact ⟨⟨⟨h.wire.translate l az', fun i d => (h.on i d).atTime v⟩,l⟩, fun i d j =>
    ⟨l.stitch d,fun f =>
      (sub_eq_zero.mp ((az' i d).trans (sub_eq_zero.mpr (j.az f).symm))).symm⟩⟩

namespace Film
variable (A : b.Film hard mem) {q : KV 2}

theorem fixed_sig (h : b.Free hard S u) {i} (k : i ∈ S.dom) :
    A.sig (u i) = A.sig (u S.o) :=
  funext fun j => (A.sharp j).stitch h.origin (h.loose.stitch k)

theorem fixed_val (h : b.Free hard S u) (v : t ∈ slot) (out : b.Out t)
    {i} (k : i ∈ S.dom) :
    A.val q (u i) t = A.val q (u S.o) t := by
  unfold val
  rw [A.fixed_sig h k]
  exact congrArg _ (A.fixed_sig (h.child v out).1 k)

theorem tail (h : b.Free hard S u) (span : uIcc s t ⊆ slot)
    (out : ∀ x ∈ uIcc s t, b.Out x) :
    S.ok (fun i => integralZ (boxZ s t) (A.line q (u i))) := by
  apply h.wire.box h.loose (fun i k => (A.line_lift (h.on i k)).mono span)
  · intro x k
    exact h.fair.mul (A.lum (h.child (span k) (out x k)).1.toLive)
      (h.fair.congr (h.fair.const (A.χ (A.val q (u S.o) x)))
        (fun i d => congrArg _ (A.fixed_val h (span k) (out x k) d).symm))
  · intro i d e x k
    obtain ⟨w,c⟩ := h.child (span k) (out x k)
    unfold line
    rw [A.fixed_val h (span k) (out x k) d, A.lum.tie w.origin (c i d e)]

omit [GenericTheory] [Solver] [ArcTheory] [FourierTheory] [ElemTheory] in
theorem restart (h : b.On z) (k : s ∈ slot) :
    A.roll (A.val q z s) (b.atTime z s) +
      integralZ (boxZ s (b.time z)) (A.line q z) = A.roll q z := by
  have e : A.line (A.val q z s) (b.atTime z s) = A.line q z := by
    funext x
    unfold line val
    rw [at_at, sub_add_cancel]
  unfold roll
  rw [e,time_at]
  exact boxZ_add_k ((A.line_lift h).mono
    (union_subset (slot_sub A.start_slot k) (slot_sub k h.time)))

omit [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] in
theorem stop_interval (i : b.m.inner = true) (out : b.Out t) :
    b.stop t ∈ uIcc A.start t := by
  have k := abs_le.mp A.start_size
  have p := out i
  rw [mem_uIcc,stop,ite_eq_left i]
  split
  · next e =>
      rw [abs_of_neg e] at p
      exact .inr ⟨by karith [p], k.1⟩
  · next e =>
      rw [abs_of_nonneg (le_of_not_gt e)] at p
      exact .inl ⟨k.2,p⟩

theorem exterior (h : b.Free hard S u) (out : b.Out (b.time (u S.o)))
    (hq : q ∈ Chart.Q mem) :
    S.ok (fun i => A.roll q (u i)) := by
  by_cases inner : b.m.inner = true
  swap
  · exact h.fair.congr (A.tail h (A.sub_time h.origin) (fun _ _ e => (inner e).elim) (q := q))
      (fun i d => by rw [roll,h.clock d])
  by_cases e : A.Early (b.time (u S.o))
  · exact h.fair.congr (h.fair.const 0) (fun i d =>
      (A.early (h.on i d) (by rw [h.clock d]; exact e)).symm)
  let s := b.stop (b.time (u S.o))
  have k := A.stop_interval inner out
  have v : s ∈ slot := A.sub_time h.origin k
  have w : b.Out s := out.child left_mem_uIcc
  have left := A.interior (h.child v w).1.toLive
    (h.origin.at_core inner (b.stop_size _)) (A.memory h.origin e hq k)
  have right := A.tail h (slot_sub v h.origin.time) (fun _ => out.child) (q := q)
  apply h.fair.congr (h.fair.add left right)
  intro i d
  have r := A.restart (h.on i d) v (q := q)
  rw [A.fixed_val h v w d,h.clock d] at r
  exact r

theorem luminous (hq : q ∈ Chart.Q mem) : b.Luminous hard (A.roll q) := by
  intro S u h
  by_cases e : b.Emerald (u S.o)
  · exact A.interior h e hq
  · exact A.exterior ⟨h,h.loose e⟩
      (h.origin.outside (fun k => e ⟨k,h.origin⟩)) hq

end Film

/-! ## Free primitives -/

def primitive (b : Tower) (f : Fn) (z) :=
  integralZ (boxZ 0 (b.time z)) (fun s => f (b.atTime z s))

theorem Luminous.primitive {f : Fn} (h : b.Luminous hard f) (l : LiftsOn f b.stage)
    {p} (cost : ∀ z, b.Emerald z → Price p (f z)) : b.Luminous hard (b.primitive f) := by
  let A : b.Film hard false :=
    { plan := Chart.straight false
      f := f, p := p, lum := h, lift := l, price := cost _
      off := by simp
      χ := fun _ => 1
      r := 0
      uniform := ⟨.const _,fun _ => .const _⟩
      cost := fun _ => .one
      support := by simp
      sig := fun _ => 0
      sharp := fun _ => .const 0
      sig_lift := .const _
      advance := by simp
      drift := fun _ => 0
      error := fun _ => by
        show b.Paint _ _ (fun _ => 0 - 0)
        rw [sub_self]
        exact ⟨.const _, .const _, fun _ => .zero⟩
      derivative := fun _ => ⟨_, .const _, smul_zero _⟩ }
  apply (A.luminous (q := 0) (fun e => by cases e)).congr
  intro z _
  exact box_congr (fun s _ => mul_one (f (b.atTime z s)))

omit [Solver] [ArcTheory] [FourierTheory] [ElemTheory] in
theorem primitive_price {f : Fn} {p} (h : b.On z) (k : Price p (b.time z))
    (l : LiftsOn f b.stage) (cost : ∀ u, b.On u → Price 0 (f u)) :
    Price p (b.primitive f z) := by
  rw [← add_zero p]
  exact price_integralZ_finite (by rw [boxZ_mass_k,sub_zero]; exact k)
    (by rw [boxZ_set_k]; exact l.comp ((b.at_lifts z).restrict _) (fun _ => h.before))
    (by rw [boxZ_set_k]; exact fun _ x => cost _ (h.before x))

omit [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory] [Solver] [IntegrationTheory] in
theorem On.time_price (h : b.On z) : Price 0 (b.time z) := by
  exact Price.of_abs_le (show Price 0 1.55 by zprice []) ((slot_bound h.time).le.trans (le_abs_self _))

theorem Luminous.primitive_brilliant {f : Fn} (h : b.Luminous hard f)
    (l : LiftsOn f b.stage) (cost : ∀ z, b.On z → Price 0 (f z)) :
    b.Brilliant hard (b.primitive f) :=
  (h.primitive l (fun _ k => cost _ k.on)).brilliant
    (fun _ k => primitive_price k k.time_price l cost)
    (fun _ _ x y _ _ => ⟨εVal, by zprice [],
      (primitive_price y.on y.time_price l cost).sub (primitive_price x.on x.time_price l cost)⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty.Tower
