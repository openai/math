module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Scene.Cove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Hoisting through the strip

We prove the tilt rules of `Tile.Theory`. Work in affine coordinates,
fixed wing. We denote patch offset by `z`.
Under the leaf substitution `place`, a tile wave becomes
the wave of (signed frequency times) `send`. In this variable:

* It is cheap to compose with an arc: the effective phase is just
  offset plus drift, and the drift is bounded.
* At fixed offset the wave is admitted on the chart.
* For hoisting back to the thermal grammar one can compute a
  Fourier coefficient by substitution through `send`. We get an
  integral with admission, giving an input coefficient for that mode.
  On a footprint, one marker suffices (including to remove
  ambiguity outside the visible set).

See the last section here for the consolidated theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Scene

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped RealArith
open DSL ZoomCalc ZoomCalc.KC

variable [Zoom] {t : Tune} {σ β ρ : Type} {N : ℕ}

local notation "Sheets" => Sheet β t.key ρ

variable {S : Scene β ρ} {p : t.Seat .pen} {r L : ℝ} {A : Ground β ρ → Prop}
variable {g : β → (ρ → K) → K4 → Wing.M4} {V : Sheet β t.key ρ → Prop}

/-! ## Accompanied arcs -/

section
variable {X Y : Type} [AddCommGroup X] [Prices X] [Arcs X]
  [AddCommGroup Y] [Prices Y] [Arcs Y]

/-- Arc with its width. -/
structure Trip (u : ℝ) (a : K → X) : Prop where
  arc : Arc a
  maps : Set.MapsTo a delta (disc u (a 0))

namespace Trip

variable {u : ℝ} {a : K → X}

theorem const [PriceGroup X] (x : X) : Trip u (fun _ => x) := ⟨.const x, fun _ _ => mem_disc_self⟩

theorem pair {b : K → Y} (h : Trip u a) (g : Trip u b) :
    Trip u (fun s => (a s, b s)) :=
  ⟨h.arc.pair g.arc, fun _ m => by rw [disc_prod]; exact ⟨h.maps m, g.maps m⟩⟩

theorem fst {b : K → X × Y} (h : Trip u b) : Trip u (fun s => (b s).1) :=
  ⟨h.arc.fst, fun _ m => High.fst (h.maps m)⟩

theorem snd {b : K → X × Y} (h : Trip u b) : Trip u (fun s => (b s).2) :=
  ⟨h.arc.snd, fun _ m => High.snd (h.maps m)⟩

theorem lose (h : Trip u a) {v} (l : v ≤ u) : Trip v a :=
  ⟨h.arc, fun _ m => disc_anti l (h.maps m)⟩

variable [PriceGroup X]

theorem on {x} (h : Arc a) (m : Set.MapsTo a delta (disc u x)) : Trip u a :=
  ⟨h, (disc_eq (m zero_mem_delta)).symm ▸ m⟩

theorem perturb (h : Trip u a) {b} (g : Arc b) (small : ∀ s, b s ∈ disc u (a s)) :
    Trip u b :=
  on g (fun _ m => disc_eq (h.maps m) ▸ small _)

end Trip
end

theorem sec {u v : ℝ} {f : K → K} {x y}
    (p : Price (v-u) ((f x - f y)/(x - y))) (m : x ∈ disc u y) :
    f x ∈ disc v (f y) := by
  by_cases e : x = y
  · exact e ▸ mem_disc_self
  have h := p.mul_high m
  rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr e), sub_add_cancel] at h

abbrev wing (S : Scene β ρ) (e : Bool) (b) (v) := (S.stave b v).wing e

variable {e : Bool} {b : β} {v : ρ → K} {a : Coord K}
variable {C Y : Sheet β t.key ρ}

open Wing (sign)
open Stave (Bright)

local notation "ε" => (sign e : K)
local notation "W" => S.wing e
local notation "P" => S.palette e 0
local notation "B" => S.gear.b
local notation "O" => S.gear.offset
local notation "D" => (S.gear.pitch - S.gear.b)

theorem both : Price 0 ε := by cases e; exact Price.one; exact Price.one.neg

local macro "fee " c:term:max "[" args:term,* "]" : tactic => do
  let premises := #[← `(($c).lower), ← `(($c).upper), ← `(($c).valid.cap_le),
    ← `(($c).price), ← `(($c).gap), ← `(($c).valid.offset_nonneg),
    ← `(($c).valid.offset_le)] ++ args.getElems
  `(tactic| rarith [$premises,*])

namespace Cove

variable (c : S.Cove p r A g L V)
include c

/-! ## Diagram toolkit -/

theorem rig : (W b v).Legal S.gear (g b v) :=
  ((c.stave b).legal v).wing e

theorem quality : Wing.Quality S.gear (W b) := (c.stave b).wing e

theorem pal : (P).Quality B B S.gear.cost :=
  ⟨le_rfl, by fee c [], by fee c [], c.valid.cost_nonneg,
    fun _ => c.quality.chart, fun _ => c.quality.warp⟩

theorem send_int {z} (i : IntK z) (a) : (W b v).send z a = z := by
  have r := c.rig (e := e) (v := v) (b := b)
  have d := r.periods.drift 0 z (cartInt_k.mpr i)
  have t := r.diagram.send_zero a
  rw [Wing.send, zero_add] at t
  rw [zero_add] at d
  rw [Wing.send, d, t, add_zero]

theorem drift (z a) : Price 0 ((W b v).drift z a) := by
  have mono : Monotone (fun y => (W b v).send y a) := (c.rig.diagram.mono a).monotone
  have l := mono (K.floor_le z)
  have u := mono (K.lt_floor_add_one z).le
  dsimp only at l u
  rw [c.send_int (.floor z)] at l
  rw [c.send_int ((IntK.floor z).add .one)] at u
  unfold Wing.send at l u
  refine Price.one.of_abs_le ?_
  rw [_root_.abs_one, abs_le]
  constructor <;> linarith [K.floor_le z, K.lt_floor_add_one z]

theorem enter {d} (lt : d < D) (z a) : (W b v).enter z a ∈ disc d a := by
  change High d (_ + _ - _)
  rw [add_sub_cancel_left]
  exact (c.rig.diagram.skew z a).high lt

theorem leave {d} (lt : d < D) (z a) : (W b v).leave z a ∈ disc d a := by
  change High d (_ + _ - _)
  rw [add_sub_cancel_left]
  exact (c.rig.diagram.unskew z a).high lt

theorem sendStrip : Wing.Strip S.gear
    (fun x : K × (ρ → K) × Coord K => (W b x.2.1).send x.1 x.2.2) :=
  ⟨LiftsOn.id.fst.add c.quality.drift.lifts, fun _ _ => Hol.id.fst.add (c.quality.drift.hol ..)⟩

variable [Finite ρ] [ArcTheory]

theorem lightClose {v' a'} (m : (v', a') ∈ disc B (v, a)) :
    (W b v').chart.light a' ∈ disc 0 ((W b v).chart.light a) := by
  have l := ((c.quality (e := e) (b := b)).chart.light.hol (v, a)).mapsTo_disc
    (fun _ _ => markSmall (c.rig.chart.light _)) m
  exact l

theorem lit {y} (m : y ∈ disc B a) :
    Bright ((W b v).chart.light y) ↔ Bright ((W b v).chart.light a) :=
  brightClose (c.lightClose (by rw [disc_prod]; exact ⟨mem_disc_self, m⟩))

/-- The send move: secant bound for offset, Schwarz for the rest. -/
theorem sendClose {v' a' z z'} (m : (v', a') ∈ disc (4*B) (v, a))
    (h : z' ∈ disc (L+O) z) :
    (W b v').send z' a' ∈ disc L ((W b v).send z a) := by
  have u : (W b v').send z a' ∈ disc L ((W b v).send z a) := by
    let f := fun x : (ρ → K) × Coord K => (W b x.1).drift z x.2
    have w : Hol f (disc B (v, a)) := by
      intro x g m
      have n := (c.quality (e := e) (b := b)).drift.hol z (v, a)
        ((Arc.const z).pair g) (fun _ u => ⟨mem_disc_self, m u⟩)
      exact n
    have near := disc_anti (show B ≤ 4*B by fee c []) m
    obtain ⟨q, l, p⟩ := m
    change High L (_ + _ - (_ + _))
    rw [add_sub_add_left_eq_sub]
    exact (w.price_sub_disc (fun _ _ => c.drift ..) near mem_disc_self p).high (by fee c [l])
  rw [← disc_eq u]
  refine sec (f := fun y => (W b v').send y a') ?_ h
  exact (c.rig.diagram.send_sec ..).mono (by fee c [])

variable [ElemTheory]

/-- Sheet generators in affine coordinates use `wave (ξ*send)`. -/
theorem sendArc {x : K → (ρ → K) × Coord K} {z} {ξ : K} (s : Price (-L) ξ)
    (h : Trip (4*B) x) (k : Trip (L+O) z) :
    Arc (fun u => wave (ξ * (W b (x u).1).send (z u) (x u).2)) := by
  let f u := (W b (x u).1).send (z u) (x u).2
  have a := (c.sendStrip (e := e) (b := b)).hol (z 0) (x 0) (k.arc.pair h.arc)
    (fun _ m => ⟨(k.lose (by fee c [])).maps m, (h.lose (by fee c [])).maps m⟩)
  refine hol_wave (ξ * f 0) ((Arc.const ξ).mul a) (fun u m => ?_)
  change High 0 (ξ * f u - ξ * f 0)
  rw [← mul_sub]
  exact (s.mul_high (c.sendClose (h.maps m) (k.maps m))).mono (by fee c [])

end Cove

/-! ## Generators seen on a wing -/

/-- A representation of a sheet on one wing as an input times a send wave. -/
structure Foil (S : Scene β ρ) (p : t.Seat .pen) (e : Bool) (L : ℝ)
    (V : Sheets → Prop) (Y C : Sheets) (ξ : K) : Prop where
  price : Price (-L) ξ
  mem : V C
  eq {b : β} {v : ρ → K} {a : Coord K} : Bright ((S.wing e b v).chart.light a) → ∀ z θ,
    let w := S.wing e b v
    Y b (S.place p e b θ v z a) =
      wave (ξ * w.send z (w.enter z a)) * C b (S.place p e b θ v z a)

namespace Cove
variable (c : S.Cove p r A g L V)
include c

set_option backward.isDefEq.respectTransparency.types false in
theorem foil [Finite ρ] [ArcTheory]
    (y : V Y ∨ S.harmonic p L V Y) : ∃ C ξ, S.Foil p e L V Y C ξ := by
  rcases y with h | ⟨k, C, s, h, f, rfl⟩
  · exact ⟨_, 0, .zero, h, fun _ _ _ => by simp⟩
  refine ⟨C, k 0 * ε, ((s.price.apply 0).mul both).mono (by fee c []), h, ?_⟩
  intro b v a l z θ
  simp only [Pi.mul_apply]
  rw [mul_comm]
  by_cases n : C b (S.place p e b θ v z a) = 0
  · rw [n, mul_zero, mul_zero]
  apply congrArg (· * _)
  have m := (c.lit (c.enter (e := e) (v := v) (b := b) (by fee c []) z _)).mpr l
  simp only [carrier, place, Wing.hit, waveDial, Function.update_self]
  rw [((c.mast b).legal v).tile e (c.tiled (f n)) m (c.freq s), ← wave_add,
    Wing.send, c.rig.diagram.drift m, c.rig.diagram.leave_enter]
  congr 1
  ring

/-! ## Lease -/

section
variable {v : K → ρ → K} {a : K → Coord K} {z : K → K} {θ : K → Clocks t.key}

theorem entering {d} (bd : B ≤ d) (lt : d < D)
    (hv : Trip d v) (ha : Trip d a) (hz : Trip (L+O) z) :
    Trip d (fun u => (W b (v u)).enter (z u) (a u)) := by
  have h := (hv.pair ha).lose bd
  refine ha.perturb (ha.arc.add ?_) (fun _ => c.enter lt ..)
  have g := (c.quality (e := e) (b := b)).skew.hol (z 0) (v 0, a 0) (hz.arc.pair h.arc)
    (fun _ m => ⟨(hz.lose (by fee c [])).maps m, h.maps m⟩)
  exact g

variable [Finite ρ] [ArcTheory] [ElemTheory] [HullTheory]

theorem lease (hv : Trip (4*B) v) (ha : Trip (4*B) a)
    (hz : Trip (L+O) z) (ht : Arc θ)
    (l : ∀ u ∈ delta, Bright ((W b (v u)).chart.light (a u))) :
    let site := fun u => S.place p e b (θ u) (v u) (z u) (a u)
    (∀ C, V C → Arc (fun u => C b (site u))) →
    ∀ Y, S.thermal p L V Y → Arc (fun u => Y b (site u)) := by
  intro site g Y y
  have b4 : B ≤ 4*B := by fee c []
  have x := hv.pair (c.entering (b := b) (e := e) b4 (by fee c []) hv ha hz)
  have w := c.quality (b := b) (e := e)
  have h : Arc site := by
    have m := (hv.pair ha.fst).lose b4
    have t := w.theta.hol _ m.arc m.maps
    have l := w.chart.pos.hol _ x.arc (x.lose b4).maps
    exact (arcTile p ht (fun _ => (Arc.const ε).mul (hz.arc.sub t))).pair (hv.arc.pair l)
  refine (Hull.elim y (Hull.stable_arc b h) ?_).2
  intro f gen good
  obtain ⟨C, ξ, foil⟩ := c.foil (e := e) gen
  have w := c.sendArc (e := e) (b := b) foil.price x hz
  exact ⟨good, (w.mul (g C foil.mem)).congr
    (fun u m => (foil.eq (l u m) _ _).symm)⟩

end

/-! ## Descent: regularity -/

variable [Finite ρ] [ChartTheory]

theorem pull {v : K → ρ → K} {a : K → Coord K} {θ}
    (x : Trip (r+B) (fun u => (v u, a u))) (t : Trip r θ)
    (l : Bright ((W b (v 0)).chart.light (a 0))) (m : V C) :
    Arc (fun u => C b (θ u, v u, (W b (v u)).chart.pos (a u))) := by
  have n := visible_iff.mpr l
  have pad := c.rig.chart.pad_at n.pos
  have k := (c.pal (e := e)).vision.chart b
  have j := x.lose (show B ≤ r+B by fee c [])
  have s := k.embark.hol _ j.arc j.maps
  have y : Trip r (fun u => (v u, (W b (v u)).chart.pos (a u))) :=
    ⟨s, fun _ h => k.maps_embark c.price n (x.maps h)⟩
  have z := t.pair y
  exact c.opened m _ _ _ _ (.inr ⟨e, pad.symm ▸ l⟩) z.arc z.maps

variable [ArcTheory] [ElemTheory] [HullTheory]

theorem flare_arc {v : K → ρ → K} {a : K → Coord K} {θ z}
    (y : S.thermal p L V Y) (x : Trip (r+4*B) (fun u => (v u, a u)))
    (hz : Trip (L+O) z) (ht : Trip r θ) (n) :
    Arc (fun u => flare n ((W b (v u)).chart.light (a u)) *
      Y b (S.place p e b (θ u) (v u) (z u) (a u))) := by
  have j := x.lose (show B ≤ r+4*B by fee c [])
  have a' := (c.quality (e := e) (b := b)).chart.light.hol _ j.arc j.maps
  have l : Trip 0 (fun u => (W b (v u)).chart.light (a u)) :=
    ⟨a', fun _ m => c.lightClose (j.maps m)⟩
  by_cases h : Bright ((W b (v 0)).chart.light (a 0))
  · have i := x.lose (show 4*B ≤ r+4*B by fee c [])
    refine ((flare_uniform n).hol _ l.arc l.maps).mul
      (c.lease i.fst i.snd hz ht.arc (fun _ m => (brightClose (l.maps m)).mpr h) ?_ Y y)
    intro C m
    have t := c.entering (b := b) (e := e) (by fee c []) (by fee c []) x.fst x.snd hz
    have w := c.pull ((x.fst.pair t).lose (by fee c [])) ht
      ((c.lit (c.enter (by fee c []) _ _)).mpr h) m
    exact w.congr (fun _ _ => (c.skip m b ..).symm)
  · refine (Arc.const 0).congr (fun u m => ?_)
    refine (mul_eq_zero_of_left (not_ne_iff.mp fun p => ?_) _).symm
    exact h ((brightClose (l.maps m)).mp (visible_iff.mp ⟨_, p⟩))

theorem tilted (y : S.thermal p L V Y) {d u} (f : L+O ≤ u) (m : r+8*B ≤ d) (n x) :
    Hol (S.tilt p e n Y b) (Tent.box d u x) := by
  intro a g h
  have z := Trip.on g.fst.snd.snd.fst (fun _ m => (h m).2)
  have t : Trip d (fun s => Tent.noOffset (a s)) :=
    .on (g.fst.fst.pair (g.fst.snd.fst.pair (g.fst.snd.snd.snd.pair g.snd)))
      (fun _ m => (h m).1)
  have w := (c.pal (e := e)).vision.warp b
  have v := t.snd
  have x := w.unbend.hol _ v.arc (v.lose (by fee c [m])).maps
  have move := w.maps_unbend (show 0 ≤ r+4*B by fee c [])
  exact c.flare_arc y ⟨x, fun _ n => move _ ((v.lose (by fee c [m])).maps n)⟩
    (z.lose f) (t.fst.lose (by fee c [m])) n

end Cove

/-! ## Joint lifting and normality -/

omit [Zoom] in
/-- Lift composition on univ. -/
theorem paste {X R G M Z T : Type} [Reps X R] [Reps G M] [Reps Z T]
    {f : X → G} {g : G → Z} (o : Lifts g) (i : Lifts f) : Lifts (fun x => g (f x)) :=
  o.comp i (Set.mapsTo_univ ..)

def affine (S : Scene β ρ) (e : Bool) (b : β) (ζ : Tent t.key ρ × K) : Coord K :=
  (S.wing e b ζ.1.2.1).warp.unbend (ζ.1.2.2.2, ζ.2)

namespace Cove
variable (c : S.Cove p r A g L V)
include c

variable [Finite ρ] [ChartTheory]

theorem unwarped : Lifts (S.affine (t := t) e b) :=
  (paste (c.pal.vision.warp b).unbend.lifts
    (LiftsOn.id.fst.snd.fst.pair (LiftsOn.id.fst.snd.snd.snd.pair LiftsOn.id.snd))).snd

theorem placement : Lifts (fun ζ : Tent t.key ρ × K =>
    S.place p e b ζ.1.1 ζ.1.2.1 ζ.1.2.2.1 (S.affine e b ζ)) := by
  have w := c.quality (b := b) (e := e)
  have x := c.unwarped (b := b) (e := e)
  have t : Lifts (id (α := Tent t.key ρ × K)) := .id
  have v := t.fst.snd.fst
  have z := t.fst.snd.snd.fst
  have th := paste w.theta.lifts (v.pair x.fst)
  have d := paste w.skew.lifts (z.pair (v.pair x))
  have pos := paste w.chart.pos.lifts (v.pair (x.add d))
  exact (liftsTile p t.fst.fst (.pi (fun _ => .mul (.const _) (z.sub th)))).pair (v.pair pos)

theorem normal [HullTheory] (n) : Hull.IsNormal (S.tilt p e n) := by
  have g : Hull.Good (fun b (ζ : Tent t.key ρ × K) =>
      flare n ((W b ζ.1.2.1).chart.light (S.affine e b ζ))) :=
    fun _ => paste (flare_uniform n).lifts (paste c.quality.chart.light.lifts
      (LiftsOn.id.fst.snd.fst.pair c.unwarped))
  exact (Hull.normal_pull id (fun _ => c.placement)).then (Hull.normal_mul g)

end Cove

/-- Include the offset and bend. -/
def pack (S : Scene β ρ) (e : Bool) (b : β) (θ : Clocks t.key) (v : ρ → K)
    (z : K) (a : Coord K) : Tent t.key ρ × K :=
  ((θ, v, z, a.1), (S.wing e b v).warp.slope a)

namespace Cove
variable (c : S.Cove p r A g L V)
include c

theorem packing {X R : Type} [Reps X R] {θ : X → Clocks t.key} {v z a}
    (ht : Lifts θ) (hv : Lifts v) (hz : Lifts z) (ha : Lifts a) :
    Lifts (fun x => S.pack e b (θ x) (v x) (z x) (a x)) :=
  (ht.pair (hv.pair (hz.pair ha.fst))).pair
    (paste c.quality.warp.slope.lifts (hv.pair ha))

theorem tilt_pack (n θ z) :
    S.tilt p e n Y b (S.pack e b θ v z a) =
      flare n ((W b v).chart.light a) * Y b (S.place p e b θ v z a) := by
  simp only [tilt, pack]
  have h := (c.rig (e := e) (v := v) (b := b)).warp.unbend_bend a
  unfold Warp.bend at h
  rw [h]

theorem normSec [Finite ρ] [HullTheory] (z) :
    Hull.IsNormal ((P).sectionAt (ι := t.key) z) :=
  Hull.normal_pull id (fun _ =>
    c.packing LiftsOn.id.fst LiftsOn.id.snd.fst (.const z) LiftsOn.id.snd.snd)

/-! ## Admission ingredients -/

theorem installed_zero : ∃ w, (P).Installed w A := by
  obtain ⟨_, _, h⟩ := c.installed e
  exact ⟨_, { h with }⟩

theorem in_nudge (z) : (P).Nudge A D (fun b x => (W b x.1).skew z x.2) :=
  ⟨fun _ => c.rig.diagram.skew ..,
    (c.stocked.wing e).skew_fst z, (c.stocked.wing e).skew_snd z⟩

theorem out_nudge (z) : (P).Nudge A D (fun b x => (W b x.1).unskew z x.2) :=
  ⟨fun _ => c.rig.diagram.unskew ..,
    (c.stocked.wing e).unskew_fst z, (c.stocked.wing e).unskew_snd z⟩

variable [Finite ρ] [ChartTheory]

theorem path : (P).Path A V :=
  c.pal.path c.basis c.installed_zero.choose_spec c.crew

theorem access : (P).Access A :=
  c.pal.access c.basis c.installed_zero.choose_spec

theorem allow_send (z) : (P).Allows A (fun b x => ((W b x.1).send z x.2 : KC)) :=
  c.access.shape c.valid.cap_nonneg ((c.stocked.wing e).drift z)
    (χ := fun x => ((z + x : K) : KC))
    ⟨((LiftsOn.const z).add .id).ofK, fun _ _ h _ => ((Arc.const z).add h).ofK⟩

variable [ElemTheory]

theorem allow_wave {ξ : K} (s : Price (-L) ξ) (z) :
    (P).Allows A (fun b x => wave (ξ * (W b x.1).send z x.2)) := by
  refine c.access.shape c.valid.cap_nonneg ((c.stocked.wing e).drift z)
    (χ := fun x => wave (ξ * (z+x))) ⟨.wave (.mul (.const ξ) (.add (.const z) .id)), fun x => ?_⟩
  refine (hol_wave (ξ * (z+x))).comp (.mul (.const ξ) (.add (.const z) .id)) (fun y m => ?_)
  change High 0 (ξ * _ - ξ * _)
  rw [← mul_sub, add_sub_add_left_eq_sub]
  exact (s.mul_high m).mono (by fee c [])

/-! ## Descent: fixed offset -/

variable [ArcTheory]

theorem pierce {ξ} (h : S.Foil p e L V Y C ξ) (z n) :
    (P).Admits V ((P).sectionAt z (S.tilt p e n Y)) := by
  let F : InkOn β t.key ρ := fun b x =>
    let w := W b x.2.1
    wave (ξ * w.send z x.2.2) * C b (x.1, x.2.1, w.chart.pos x.2.2)
  have adm : (P).Admits V F :=
    c.path.mul (c.allow_wave h.price z) (fun _ => ⟨C, h.mem, fun _ _ _ _ _ => rfl⟩)
  have g : Hull.Good F := fun b => by
    have i : Lifts (id (α := Clocks t.key × (ρ → K) × Coord K)) := .id
    have s := paste (c.sendStrip (e := e) (b := b)).lifts ((LiftsOn.const z).pair i.snd)
    exact .mul (.wave (.mul (.const ξ) s))
      (paste (c.crew.good h.mem b) (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
        (paste c.quality.chart.pos.lifts LiftsOn.id.snd))))
  have o b v a (l : Visible ((W b v).chart.light a)) θ :
      Hol (fun y => F b (θ, v, y)) (disc (r+4*B) a) := by
    intro y i m
    have x := (Trip.const v).pair (Trip.on i m)
    exact (c.sendArc h.price (x.lose (by fee c [])) (.const z)).mul
      (c.pull (x.lose (by fee c [])) (.const θ)
        ((c.lit (disc_anti (by fee c []) (m zero_mem_delta))).mpr (visible_iff.mp l)) h.mem)
  intro j
  obtain ⟨d, m, eq⟩ := c.path.shift (by fee c []) (c.in_nudge z) adm g o j
  refine ⟨_, c.crew.mul ((c.access (e := e)).marked n) m, fun b θ v a vis => ?_⟩
  have l : Visible ((W b v).chart.light a) := ⟨_, vis⟩
  change S.tilt p e n Y b (S.pack e b θ v z a) =
    flare n ((W b v).chart.pad ((W b v).chart.pos a)) * d b _
  rw [c.tilt_pack, c.rig.chart.pad_at l.pos, h.eq (visible_iff.mp l), ← eq b θ v a vis]
  rw [place, c.skip h.mem b θ]
  rfl

theorem descend [HullTheory] {u d} (f : L+O ≤ u) (m : r+8*B ≤ d)
    (y : S.thermal p L V Y) (n) : (P).Ret d u V (S.tilt p e n Y) where
  good := (c.normal n).good (Hull.good y)
  hol _ := c.tilted y f m n
  admits z := by
    have t := (c.normal (e := e) n).then (c.normSec (e := e) z)
    refine (Hull.mapElim y c.path.stable t ?_).2
    intro Y gen good
    obtain ⟨C, ξ, h⟩ := c.foil (e := e) gen
    exact ⟨t.good good, c.pierce h z n⟩

end Cove

/-! ## Offset substitution: Jacobian admission

We need a lift also joint in offset. Differentiate by the separate
Taylor test, imposing slice admission and joint liftability in the
stable target. -/

def jac (w : Wing K) (z : K) (a : Coord K) : K :=
  difZ (fun y => w.send y a) z 1

namespace Cove
variable (c : S.Cove p r A g L V)
include c

theorem sendHol (z) : Hol (fun y => (W b v).send y a) (disc O z) := by
  have h := ((c.sendStrip (e := e) (b := b)).hol z (v, a))
  intro y g m
  have t := h (g.pair (.const (v, a))) (fun _ x => ⟨m x, mem_disc_self⟩)
  exact t

variable [ArcTheory]

theorem sendJac (z) : HasDifZ (fun y => (W b v).send y a) z 1 (jac (W b v) z a) :=
  ((c.sendHol z).at_disc mem_disc_self).hasDifZ _

theorem jacCoeff (z) :
    iterZ 1 (fun y => ((W b v).send (z+y) a : KC)) 0 (fun _ => 1) =
      (jac (W b v) z a : KC) := by
  have s := c.sendJac (e := e) (b := b) (v := v) (a := a) (z+0)
  have g := s.comp_k ((HasDifZ.const (x := (0 : K)) (v := 1) z).add HasDifZ.id)
  have d := (g.smul (.const (1 : KC))).difZ
  simpa only [iterZ_succ, iterZ_zero, add_zero, zero_add, one_smul,
    mul_zero, KC.smul_def, mul_one] using d

theorem lawJac [Finite ρ] [ChartTheory] [HullTheory] [Hull.SepTheory] :
    Hull.Good (fun b (x : K × (ρ → K) × Coord K) => (jac (W b x.2.1) x.1 x.2.2 : KC)) ∧
      ∀ z, (P).Allows A (fun b x => (jac (W b x.1) z x.2 : KC)) := by
  let X := (ρ → K) × Coord K
  have norm (z : K) : Hull.IsNormal (fun f : β → K × X → KC => fun b x => f b (z, x)) :=
    Hull.normal_pull id (fun _ => (LiftsOn.const z).pair LiftsOn.id)
  have sp := Hull.stable_good.and_forall
    (fun z => Hull.stable_good.comap (c.access (e := e)).stable (norm z))
  let F (b) (x : K × X) (y) := ((W b x.2.1).send (x.1+y) x.2.2 : KC)
  have g b : Lifts (Function.uncurry (F b)) :=
    (paste c.sendStrip.lifts
      ((LiftsOn.id.fst.fst.add LiftsOn.id.snd).pair LiftsOn.id.fst.snd)).ofK
  have h b x : Hol (F b x) (disc O 0) := by
    intro t a m
    exact (c.sendHol x.1 ((Arc.const x.1).add a) (fun _ n => by simpa [disc] using m n)).ofK
  have v := sp.taylor_coeff g h (fun y _ =>
    let l : Hull.Good (fun b x => F b x y) :=
      fun b => paste (g := Function.uncurry (F b)) (g b) (LiftsOn.id.pair (.const y))
    ⟨l, fun z => ⟨l, (norm z).good l, c.allow_send (z+y)⟩⟩) 1
  simp only [F, c.jacCoeff] at v
  exact ⟨v.1, fun z => (v.2 z).2.2⟩

end Cove

def dial (x : K) : Dial := fun _ => x

theorem reDial : Cart.Reindex dial := by
  let j : Cart.Index Dial ≃ Cart.Index K :=
    ⟨fun i => i.2, fun i => ⟨0, i⟩, by rintro ⟨i, j⟩; fin_cases i; rfl, fun _ => rfl⟩
  exact ⟨j, fun _ _ => rfl⟩

theorem turn [IntegrationTheory] {f : Dial → KC} (g : Lifts f) (h : PeriodicZ f)
    (d : K) : (∫ᶻ y in (0:K)..1, f (dial (ε * (y-d)))) = integralZ unitZ f := by
  let k y := f (dial y)
  have u : Lifts k := paste (g := f) g (.pi (fun _ => .id))
  have v : PeriodicZ k := fun y z m => h _ _ (reDial.cartInt_iff.mpr m)
  rw [← unitZ_reindex reDial (g.mono (Set.subset_univ _))]
  change (∫ᶻ y, k (ε * (y-d)) ∂unitZ) = integralZ unitZ k
  cases e
  · simpa [sign, sub_eq_add_neg] using unitZ_translate (-d) v u
  · rw [← unitZ_neg v u]
    simp only [sign, neg_mul, one_mul, sub_eq_add_neg]
    exact unitZ_translate (f := fun y => k (-y)) (-d)
      (fun x z m => by beta_reduce; rw [neg_add, v _ _ m.neg]) (paste (g := k) u (.neg .id))

theorem Cove.substitute [Finite ρ] [ChartTheory] [ArcTheory] [HullTheory] [Hull.SepTheory]
    [IntegrationTheory] (c : S.Cove p r A g L V)
    {f : Dial → KC} (g : Lifts f) (h : PeriodicZ f) (d : K) :
    (∫ᶻ y in 0..1, jac (W b v) y a • f (dial (ε * ((W b v).send y a - d)))) =
      integralZ unitZ f := by
  let f' y := f (dial (ε * (y-d)))
  have u : Lifts f' := paste g (.pi (fun _ => .mul (.const _) (.sub .id (.const _))))
  have m : Lifts (fun y => (W b v).send y a) := by
    have s := paste ((c.sendStrip (b := b) (e := e)).lifts)
      (LiftsOn.id.pair (.const (v, a)))
    exact s
  have j : Lifts (fun y => jac (W b v) y a) := by
    have s := paste ((c.lawJac (e := e)).1 b) (LiftsOn.id.pair (.const (v, a)))
    simpa using s.re
  have sub := boxZ_subst (a := 0) (b := 1) u
    (m.mono (Set.subset_univ _)) (j.mono (Set.subset_univ _)) (fun _ _ => c.sendJac _)
  rw [c.send_int .zero, c.send_int .one] at sub
  exact sub.trans (turn g h d)

/-! ## Ascent -/

/-- View an offset section in core coordinates. -/
def landed (S : Scene β ρ) (p : t.Seat .pen) (e : Bool) (Y : Sheets) (z : K) :
    InkOn β t.key ρ :=
  fun b x => S.tilt p e 1 Y b
    (S.pack e b x.1 x.2.1 z ((S.wing e b x.2.1).leave z x.2.2))

def haul (S : Scene β ρ) (p : t.Seat .pen) (e : Bool) (Y : Sheets) (ξ : K) :
    InkOn β t.key ρ :=
  fun b x =>
    let w := S.wing e b x.2.1
    ∫ᶻ z in (0:K)..1, (jac w z x.2.2 : KC) *
      (wave (ξ * w.send z x.2.2) * S.landed p e Y z b x)

/-- Ascent context. -/
structure Rise (S : Scene β ρ) (p : t.Seat .pen)
    (r : ℝ) (A : Ground β ρ → Prop)
    (g : β → (ρ → K) → K4 → Wing.M4)
    (L : ℝ) (V : Sheets → Prop)
    (e : Bool) (Y : Sheets) (d u : ℝ) : Prop
    extends S.Cove p r A g L V where
  goodY : Hull.Good Y
  wraps : S.Wrap p Y
  foot : S.Foot e Y
  lo : S.gear.offset ≤ u
  hi : u + S.gear.offset ≤ L
  half : d ≤ S.gear.pitch / 2
  ret : (S.palette e 0).Ret d u V (S.tilt p e 1 Y)

namespace Rise

variable {d u : ℝ}
variable (i : S.Rise p r A g L V e Y d u)
include i

variable [Finite ρ] [ChartTheory]

local notation "halfP" => (S.gear.pitch / 2)
local notation "view" => S.tilt p e 1 Y

/-- Fixed spectator. Vary offset and patch coordinates. -/
theorem travel {a z} (h : Trip (halfP+B) a) (j : Trip u z) (θ) :
    Arc (fun s => view b (S.pack e b θ v (z s) (a s))) := by
  have w := (i.pal (e := e)).vision.warp b
  have x := (Trip.const v).pair h
  have p := x.lose (show B ≤ _ by fee i [])
  have t := w.bend.hol _ p.arc p.maps
  have m := w.maps_bend (show 0 ≤ halfP by fee i [])
  have k : Trip halfP (fun s => (v, (W b v).warp.bend (a s))) :=
    ⟨t, fun _ n => m (v, a 0) (x.maps n)⟩
  have g := i.ret.hol b (S.pack e b θ v (z 0) (a 0))
    (((Arc.const θ).pair ((Arc.const v).pair (j.arc.pair h.arc.fst))).pair k.arc.snd.snd)
    (fun _ m => ⟨((Trip.const θ).pair (k.lose i.half)).maps m, j.maps m⟩)
  exact g

theorem lay [HullTheory] (z) : (P).Admits V (S.landed p e Y z) := by
  refine i.path.shift (show halfP+B < D by fee i []) (i.out_nudge z)
    (i.ret.admits z) ((i.normSec z).good i.ret.good) ?_
  intro b v a _ θ y h m
  exact i.travel (Trip.on h m) (.const z) θ

variable [ArcTheory]

theorem stock [IntegrationTheory] [ElemTheory] [HullTheory] [Hull.SepTheory]
    {ξ : K} (s : Price (-L) ξ) :
    (P).Admits V (S.haul p e Y ξ) := by
  let F (z : K) : InkOn β t.key ρ := fun b x =>
    let w := W b x.2.1
    (jac w z x.2.2 : KC) * (wave (ξ * w.send z x.2.2) * S.landed p e Y z b x)
  have l b : Lifts (fun x : _ × _ => F x.1 b x.2) := by
    have x : Lifts (id (α := K × Clocks t.key × (ρ → K) × Coord K)) := .id
    have h := x.fst.pair x.snd.snd
    have a := x.snd.snd.snd.add (paste (i.quality (e := e) (b := b)).unskew.lifts h)
    have t := paste (i.ret.good b) (i.packing (e := e) (b := b) x.snd.fst x.snd.snd.fst x.fst a)
    have u := paste (i.sendStrip (e := e) (b := b)).lifts h
    have j := paste ((i.lawJac (e := e)).1 b) h
    exact j.mul (((LiftsOn.const ξ).mul u).wave.mul t)
  refine (i.path.stable.integral (μ := boxZ 0 1) (F := F)
    (fun b => (l b).mono (Set.subset_univ _)) (fun z _ => ⟨?_, ?_⟩)).2
  · intro b
    have h := paste (l b) ((LiftsOn.const z).pair LiftsOn.id)
    exact h
  · exact i.path.mul (i.lawJac.2 z) (i.path.mul (i.allow_wave s z) (i.lay z))

/-- On a visible fiber the landed value really is the tile slice. -/
theorem landed_eq (l : Visible ((W b v).chart.light a)) (z θ) :
    S.landed p e Y z b (θ, v, a) =
      focus p Y b (θ, v,(W b v).chart.pos a)
        (dial (ε * ((W b v).send z a - (W b v).theta a.1))) := by
  have d := i.rig (b := b) (e := e) (v := v)
  have q : (W b v).send z a - (W b v).theta a.1 =
      z - (W b v).theta ((W b v).leave z a).1 := by
    rw [Wing.send, d.diagram.drift (visible_iff.mp l)]
    abel
  simp only [q, landed, i.tilt_pack, place, Wing.hit, d.diagram.enter_leave, focus]
  have aux {x y : KC} (h : y ≠ 0 → x = 1) : x * y = y := by
    by_cases n : y = 0
    · simp [n]
    · simp [h n]
  refine aux fun n => ?_
  have k : 3/4 ≤ (W b v).chart.light a := (d.chart.pad_at l.pos) ▸ i.foot n
  have close : (v, (W b v).leave z a) ∈ disc B (v, a) := by
    rw [disc_prod]; exact ⟨mem_disc_self, i.leave (by fee i []) z a⟩
  have t := markClose (c := 3/4) (d := 1/2)
    (i.lightClose (b := b) (e := e) close) (by rw [map_div₀, map_ofNat, map_ofNat]; exact k)
    (by norm_num)
  rw [map_div₀, map_one, map_ofNat] at t
  exact flare_one (by rw [pow_one]; linarith)

/-- Reading on an arc in tile time costs one offset fee. -/
theorem fiber (l : Visible ((W b v).chart.light a)) (θ t) :
    Hol (focus p Y b (θ, v,(W b v).chart.pos a)) (disc L t) := by
  intro f g m
  let w := W b v
  have d := (i.rig (b := b) (v := v) (e := e)).diagram
  let k s := w.theta a.1 + ε * f s 0
  have k' : Trip L k := by
    refine ⟨(Arc.const _).add ((Arc.const ε).mul (g.apply 0)), fun s h => ?_⟩
    have v := High.apply ((Trip.on g m).maps h) 0
    change High L (_ + _ - (_ + _))
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact (both.mul_high v).mono (by fee i [])
  let z s := w.recv (k s) a
  have q := i.quality (e := e) (b := b)
  have zr : Trip u z := by
    have h := q.undrift.hol (k 0) (v, a) (k'.arc.pair (.const (v, a)))
      (fun _ h => ⟨(k'.lose (by fee i [i.lo, i.hi])).maps h, mem_disc_self⟩)
    exact ⟨k'.arc.add h, fun _ m => sec (f := fun y => w.recv y a)
      ((d.recv_sec ..).mono (by fee i [i.hi])) (k'.maps m)⟩
  have h := q.unskew.hol (z 0) (v, a) (zr.arc.pair (.const (v, a)))
    (fun _ h => ⟨(zr.lose i.lo).maps h, mem_disc_self⟩)
  have ar : Trip (halfP+B) (fun s => w.leave (z s) a) :=
    (Trip.const a).perturb ((Arc.const a).add h) (fun _ => i.leave (by fee i []) _ _)
  have u : Arc (fun s => S.landed p e Y (z s) b (θ, v, a)) := i.travel ar zr θ
  refine u.congr (fun s _ => ?_)
  have eq : dial (ε * (w.send (z s) a - w.theta a.1)) = f s := by
    have r : w.send (z s) a = w.theta a.1 + ε * f s 0 := d.send_recv ..
    rw [r, add_sub_cancel_left]
    have e' : ∀ t : K, ε * (ε * t) = t := by cases e <;> simp [sign]
    rw [e']
    exact funext (Fin.forall_fin_one.mpr rfl)
  exact (i.landed_eq l (z s) θ).trans (congrArg _ eq)

/-! ### Physical coefficients -/

end Rise

theorem liftVisible [ChartTheory] {w : Chart K} (l : w.Legal)
    {x} (m : Visible (w.pad x)) : ∃ a, w.pos a = x ∧ Visible (w.light a) := by
  have p := m.pos
  obtain ⟨j, _, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((l.sum_share p).trans_ne one_ne_zero)
  have h := (l.share j x).1.lt_of_ne n.symm
  exact ⟨_, l.pos_back p h, by rw [l.light_back p h]; exact m⟩

namespace Rise
variable {d u : ℝ}
variable (i : S.Rise p r A g L V e Y d u)
include i

variable {k : Dial}
variable [ChartTheory]

theorem marker {θ x} (n : coeff p Y k b (θ, v, x) ≠ 0) :
    flare 1 ((W b v).chart.pad x) = 1 := by
  suffices 3/4 ≤ (W b v).chart.pad x from flare_one (by rw [pow_one]; linarith)
  by_contra h
  have eq : focus p Y b (θ, v, x) = 0 := funext fun _ =>
    not_ne_iff.mp fun y => h (i.foot y)
  apply n
  rw [coeff, eq, fourierCoeffZ_apply]
  simp

variable [Finite ρ] [ArcTheory]

theorem spectrum [FourierTheory] (h : CartInt k) (n : coeff p Y k ≠ 0) :
    Price (-L) k := by
  obtain ⟨b, m⟩ := Function.ne_iff.mp n
  obtain ⟨⟨θ, v, x⟩, g⟩ := Function.ne_iff.mp m
  have l : Visible ((W b v).chart.pad x) := ⟨_, (i.marker g).trans_ne one_ne_zero⟩
  obtain ⟨a, rfl, j⟩ := liftVisible i.rig.chart l
  exact (hol_iff_fourierCoeffZ (liftFocus p i.goodY ..) (i.wraps.cyclic _ _)).mp
    (i.fiber j θ) k h g

variable [IntegrationTheory] [HullTheory] [Hull.SepTheory]

/-- Substitution computes the physical coefficient on every visible lift. -/
theorem lifted (l : Visible ((W b v).chart.light a)) (h : CartInt k) (θ) :
    coeff p Y k b (θ, v,(W b v).chart.pos a) =
      wave (k 0 * ε * (W b v).theta a.1) * S.haul p e Y (-(k 0 * ε)) b (θ, v, a) := by
  let w := W b v
  let x := (θ, v, w.chart.pos a)
  let f t := waveZ (-k) t • focus p Y b x t
  have m : Lifts f :=
    (waveDialLift (.const _) .id).mul (liftFocus p i.goodY b x)
  have h' : PeriodicZ f := fun t z n => by
    dsimp only [f]; rw [periodicZ_waveZ h.neg t z n, i.wraps.cyclic b x t z n]
  rw [coeff, fourierCoeffZ_apply]
  refine (i.substitute (b := b) (e := e) (v := v) (a := a) m h' (w.theta a.1)).symm.trans ?_
  rw [haul, pullScalar]
  refine integralZ_congr' (fun z _ => ?_)
  rw [KC.smul_def, mul_left_comm (wave _) (ofK _), ← mul_assoc (wave _) (wave _),
    ← wave_add, i.landed_eq l]
  simp only [f, waveDial, dial, Pi.neg_apply, smul_eq_mul]
  congr 3
  dsimp only [w]
  ring

variable [ElemTheory]

/-- The admitted haul gives a global input for the coefficient;
`R` abstracts the needed character (constant for zero mode). A single
marker cuts the input back to the visible area. -/
theorem land (h : CartInt k) (s : Price (-L) k) (R : Sheets)
    (char : ∀ b v a, Visible ((W b v).chart.light a) → ∀ θ,
      R b (θ, v,(W b v).chart.pos a) = wave (k 0 * ε * (W b v).theta a.1)) :
    ∃ C, V C ∧ coeff p Y k = C * R ∧
      ∀ b θ v x, C b (θ, v, x) ≠ 0 → Visible ((W b v).chart.pad x) := by
  have pr : Price (-L) (-(k 0 * ε)) :=
    ((s.apply _).mul both).neg.mono (by fee i [])
  obtain ⟨C, m, eq⟩ := i.stock pr 1
  refine ⟨_, i.crew.mul ((i.access (e := e)).marked 1) m, ?_,
    fun _ _ _ _ n => ⟨1, left_ne_zero_of_mul n⟩⟩
  funext b ⟨θ, v, x⟩
  have key : coeff p Y k b (θ, v, x) =
      flare 1 ((W b v).chart.pad x) * coeff p Y k b (θ, v, x) := by
    by_cases n : coeff p Y k b (θ, v, x) = 0
    · rw [n, mul_zero]
    · rw [i.marker n, one_mul]
  simp only [Pi.mul_apply, Ground.inert]
  rw [key, mul_assoc]
  refine mul_eq_mul_left_iff.mpr (or_iff_not_imp_right.mpr fun n => ?_)
  obtain ⟨a, rfl, l⟩ := liftVisible i.rig.chart ⟨_, n⟩
  rw [i.rig.chart.pad_at l.pos] at n
  rw [char _ _ _ l, i.lifted l h, eq _ _ _ _ n]
  exact mul_comm ..

theorem mean_in : V (mean p Y) := by
  obtain ⟨C, m, eq,-⟩ := i.land .zero .zero 1 (by intros; simp)
  rwa [← coeff_zero, eq, mul_one]

theorem ascend [FourierTheory] : S.thermal p L V Y := by
  cases t : S.gear.tiled
  case false =>
    have s := i.wraps.skip t
    have eq : mean p Y = Y := by
      funext b ⟨θ, x⟩
      have f : focus p Y b (θ, x) = fun _ => Y b (θ, x) := funext fun _ => s b ..
      classical
      rw [← coeff_zero, coeff, f, fourierCoeffZ_const _ .zero, ite_eq_left rfl]
    exact i.inert (eq ▸ i.mean_in)
  refine i.decode.mpr ⟨i.goodY, i.wraps.cyclic, i.mean_in, ?_⟩
  intro k h n v
  have s := i.spectrum h v
  obtain ⟨C, m, eq, f⟩ := i.land h s (S.cloak k)
    (fun b v a l _ =>
      ((i.mast b).legal v).tile e t (visible_iff.mp l) (i.freq ⟨h, n, s⟩))
  refine ⟨s, C, m, ?_, by rw [eq]; intros; rfl⟩
  rintro b ⟨θ, v, x⟩ ne c hc
  change K.real c ≤ (S.mast b v).mark x
  rw [((i.mast b).legal v).pad e t (visible_iff.mp (f _ _ _ _ ne))]
  exact (K.real_strictMono hc).le.trans (map_one _).le

end Rise

/-! ## Consolidation -/

variable [Finite ρ] [HullTheory] [Hull.SepTheory] [IntegrationTheory] [FourierTheory]
  [ArcTheory] [ElemTheory]

theorem Cove.frame (c : S.Cove p r A g L V) : S.Frame p r L V where
  decode _ := c.decode
  wrap := c.wrap
  base := c.afloat_uniform
  spill := c.spill
  uniform := c.uniform
  sail h :=
    let ⟨_, ph, _⟩ := c.phase h
    ⟨c.flag h, _, ph⟩
  afloat := c.afloat
  peel y _ l n _ _ _ _ _ d := c.peel y l n d
  peeltime y _ _ _ _ _ d := c.peeltime y d
  lease v t z a l h m :=
    c.lease ⟨v, fun s n => High.fst (m s n)⟩ ⟨a, fun s n => High.snd (m s n)⟩
      ⟨z, fun s => h s⟩ t l
  agree := c.agree

variable [ChartTheory]

theorem Cove.tilts (c : S.Cove p r A g L V) : S.Tilt p r L V where
  descend := by
    intro u d f m Y y e _ n
    exact { (c.descend (e := e) f m y n) with }
  ascend := by
    intro u d f m r e _ Y y w ft rt
    exact Rise.ascend ⟨c, y, w, ft, f, m, r, { rt with }⟩

omit [Zoom] in
theorem provide [PulseTheory] : Tile.Theory := by
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i
  exact {
    normal := fun _ => (i.cove 0 (i.theory.sound 0).down.zero).normal
    frame := fun q _ hd => (i.cove q hd).frame
    tilt := fun q _ hd => (i.cove q hd).tilts
    theory := i.heat
    link := i.link }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Tile.Scene.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tile.Scene
