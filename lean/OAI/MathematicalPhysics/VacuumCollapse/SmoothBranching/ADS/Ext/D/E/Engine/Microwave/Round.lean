module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Mill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice

/-!
# Pole slot by slot: exposing a leading model

Part of the axial jet prescription (ADS dann; cf F D7).

The raw pole calculation at actual slots and its use in computing
a double bill. Slot here refers to fixing clock itself; equivalently
for purpose of hit and exposure conditions, just fixing the pulse θ
(slot reads dial(θ + yaw), with yaw varying in space). At the observation let ξ = θ + yaw; test with ξ in unitZ.

* Round: pole estimate at one slot, including support.
* Streak: after clock averaging.
* Lens: patch geometry for Drizzle's test and for reading in Pen
  coordinates; Fire supported in actual exposures.
* Neon: weather stripping test and reading at hits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

/-! ## Round: The optical raw waves of the coherent moon pack -/

section Round

open Place Aurora Kiln Kiln.Ore Butterfly
open Transport Velocity Chiffon
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket]
  {b : Book} {o : Office b}

namespace Query

variable (q : Query o)

abbrev scene := q.e.showing o.toJar
abbrev stove := o.rig.furnace q.sample.t
abbrev wood : Fuel (Fin (G.dim b.page)) := (o.oracle.venue, 0)
abbrev kindling (i : Part) : Fuel (Fin (G.dim b.page)) :=
  (0, q.sample.seed i)

abbrev seat (θ : K) (x : K4) : SeatPoint := (q.sky, θ, x)
/-- Metric coefficient on the designated seat (before pulling to Pen). -/
abbrev pallet (θ x) (I) :=
  Packet.seats (q.output I).y (q.seat θ x) (q.tag I)

/-- Background Hamiltonian. -/
def base (b : Book) (z : Z) := z.2 ⬝ᵥ (b.ann.gCart z.1)⁻¹ *ᵥ z.2

abbrev raw (w : Spool b.page) := Mill.raw q.output q.sky w
/-- Series for the full metric in Cartesian coordinates. -/
abbrev full (w : Spool b.page) :=
  Butterfly.fullSeries (wood (o := o)) q.kindling q.output q.sky w

abbrev activeSpot (θ x) := q.scene.Active (q.seat θ x) q.c q.job
abbrev target (θ x i) :=
  q.activeSpot θ x ∧ (q.e.program o.a).Hit q.c q.job (o.here q.c (q.seat θ x)) (q.leg i)
/-- All legs have a target in this slot. -/
abbrev exposed (θ x) := ∀ i, q.target θ x i

/-- Ingredients of raw extraction. -/
structure Round : Prop where
  vega : Vega o q.e q.sample q.key
  glass : Butterfly.Glass o.oracle.Λ (wood (o := o)) q.kindling q.output
  dc : (q.output ∅).y = 0
  full : (q.output Finset.univ).y = 0
  label {I} : Proper I → ∀ ⦃d l⦄, CartInt l →
    Packet.seats (q.output I).y d l ≠ 0 → l = q.tag I
  venue {x} : x ∈ q.pad → o.oracle.venue q.sky x = Ruler.cast (b.ann.gCart x)
  stand : Stand b q.u
  tube : q.pad ⊆ b.ann.tube
  port : q.tube.set ⊆ o.oracle.Ω
  unit {z} : z ∈ q.tube.set → (q.stove.dev q.sky).χ z = 1
  clear : ∀ ⦃c⦄, o.ether c → Hol (c q.sky) q.tube.set

namespace Round

variable {q} (h : q.Round)
include h

def run : Run b.page where
  canvas := q.scene.canvas
  ether := o.ether
  Ω := o.oracle.Ω
  a := q.sky
  S := q.tube.set
  wide := q.tube.wide
  sub := h.port
  clear := h.clear

theorem hClear I : h.run.Clear (q.output I).H :=
  h.run.of_tint (fun _ x => x.1) (h.vega.graded I).H

theorem gClear I ℓ : h.run.Clear ((q.output I).G ℓ) :=
  h.run.of_tint (fun _ x => x.1) ((h.vega.graded I).G ℓ)

theorem yHas I : (o.hearth q.e).Has (q.output I).y :=
  (h.vega.graded I).y.has

variable (w : Spool b.page) {x : K4}

theorem empty (hx : x ∈ q.pad) :
    Sandwich.y (q.full w) x ∅ = Ruler.cast (b.ann.gCart x) := by
  rw [Sandwich.y, Query.full, fullSeries, Series.squarefree_mark, slot_empty, h.dc]
  exact (add_zero _).trans (h.venue hx)

omit [Socket] h in
theorem piece {I : Finset Part} (i : I.Nonempty) :
    Sandwich.y (q.full w) x I = (q.output I).y q.sky (w, x) := by
  rw [Sandwich.y, Query.full, fullSeries, Series.squarefree_mark, slot, dite_eq_left i]
  split <;> exact zero_add _

theorem det (hx : x ∈ q.pad) : IsUnit (b.ann.gCart x).det :=
  (h.stand.ready.regular.cart_det (h.tube hx)).ne.isUnit

theorem det' (hx : x ∈ q.pad) : IsUnit (Sandwich.y (q.full w) x ∅).det := by
  rw [h.empty w hx, ← Matrix.isUnit_iff_isUnit_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mpr (h.det hx)).map _

theorem first (hx : x ∈ q.pad) :
    Sandwich.b (q.full w) x ∅ = Ruler.cast (b.ann.gCart x)⁻¹ := by
  rw [Sandwich.b_head, h.empty w hx]
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv _ (h.det hx), map_one]

theorem cart I p :
    (q.raw w).H I (x, p) = Score.form (Sandwich.b (q.full w) x I) p := by
  unfold Query.full
  exact h.glass.H I q.sky w x p

theorem emptyH {z} (hz : z ∈ q.tube.set) :
    (q.raw w).H ∅ z = ↑(base b z) := by
  obtain ⟨x, p⟩ := z
  rw [h.cart, h.first w hz.1, Score.form, base]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (↑((b.ann.gCart x)⁻¹ i j) : KC) * _ * _ = _
  ring

theorem ground : Hol ((q.raw w).H ∅) q.tube.set := by
  have r := h.stand.ready
  have gap : b.w ≤ q.tube.x := by
    change _ ≤ 0.75 * hum b
    rw [r.width]; unfold Book.fare; eprice [b.yr.pos]
  have hol := (r.regular.cart_inv_reg.hol _ h.stand.tube).comp (U := q.tube.set)
    Hol.id.fst (fun z hz => disc_anti gap hz.1)
  have k : Hol (base b) q.tube.set :=
    Hol.sum (s := Finset.univ) fun i _ =>
      (Hol.id.snd.apply i).mul (.sum (s := Finset.univ) fun j _ =>
        ((hol.apply i).apply j).mul (Hol.id.snd.apply j))
  exact (k.linear (Algebra.linearMap K KC)).congr fun _ hz => (h.emptyH w hz).symm

theorem null : (q.output ∅).H q.sky (w, q.center) = 0 := by
  change (q.raw w).H ∅ q.center = _
  rw [h.emptyH w q.tube.mem, show base b q.center = 0 from
    h.stand.null (h.stand.draw q.r₁ q.r₂)]
  simp

variable {I : Finset Part} [Wire]

theorem speck {f} (m : Vega.Speck o q.e q.key I f) (hf : h.run.Clear f) :
    h.run.Mono (q.tag I) f where
  clear := hf
  integer := q.token I
  unique {z} hz θ _ ik ne :=
    (m (d := q.seat θ z.1) (q := z.2) (h.port hz) ik ne).1.trans (q.tags I)

theorem hMono (i : Proper I) : h.run.Mono (q.tag I) (q.output I).H :=
  h.speck (h.vega.optics i.1 i.2).1 (h.hClear I)

theorem gMono (i : Proper I) (ℓ) : h.run.Mono (q.tag I) ((q.output I).G ℓ) :=
  h.speck ((h.vega.optics i.1 i.2).2 ℓ) (h.gClear I ℓ)

theorem turns [FourierTheory] [ArcTheory] [HullTheory] [IntegrationTheory] :
    Mill.Turns q.output q.sky o.oracle.Ω (q.stove.dev q.sky) q.tube.set where
  wide := q.tube.wide
  sub := h.port
  cutoff := h.unit
  gleam I := h.vega.gleam I _
  smoothH I := (h.hClear I).smooth
  smoothG I ℓ := (h.gClear I ℓ).smooth
  calm w {_} hz := (h.emptyH w hz).trans (h.emptyH 0 hz).symm
  silent i _ hz := (h.hMono i).silent (q.tag_ne i) hz
  vanishes i ℓ _ hz := h.vega.vanishes i.1 i.2 ℓ q.sky (h.port hz)

variable (j : Label b.page) {θ : K}
variable [FourierTheory]

theorem metric (i : Proper I) :
    Sandwich.y (q.full (pack (j, θ))) x I =
      waveZ (q.tag I) j • q.pallet θ x I := by
  rw [piece _ i.1]
  have l : Lifts (fun w => (q.output I).y q.sky (w, x)) :=
    LiftsOn.matrix fun u v =>
      ((LiftsOn.const q.sky).pair (LiftsOn.id.pair (.const x))).post
        (h.yHas I u v).1.regular.width.lifts
  exact isolate l (fun w z hz => Matrix.ext fun u v =>
      (h.yHas I u v).1.regular.loop q.sky x w z hz)
    (q.token I) θ (fun _ il ne => h.label i (d := q.seat θ x) il ne) j

/-- Zero metric coefficients given a missing leg target. -/
theorem erased {a} (off : ¬ q.target θ x a) (m : a ∈ I) :
    Sandwich.y (q.full (pack (j, θ))) x I = 0 := by
  have ne : I.Nonempty := ⟨_, m⟩
  by_cases all : I = Finset.univ
  · rw [piece _ ne, all, h.full]; rfl
  have v : q.pallet θ x I = 0 := by
    by_contra n
    exact off (h.vega.metric ne all (q.token _) n a m)
  rw [h.metric j ⟨ne, all⟩, v, smul_zero]

theorem erasedH (hx : x ∈ q.pad) {a} (off : ¬ q.target θ x a) (m : a ∈ I) (p) :
    (q.raw (pack (j, θ))).H I (x, p) = 0 := by
  rw [h.cart, Sandwich.zero _ _ (h.det' _ hx) a (fun _ => h.erased j off) I m]
  simp [Score.form]

variable [HullTheory]

theorem erasedG (i : Proper I) (ℓ) {z} (hz : z ∈ q.tube.set) {a}
    (off : ¬ q.target θ z.1 a) (m : a ∈ I) :
    (q.raw (pack (j, θ))).G I ℓ z = 0 := by
  refine ((h.gMono i ℓ).formula hz θ j).trans ?_
  apply mul_eq_zero_of_right
  by_contra n
  have g := ((h.vega.optics i.1 i.2).2 ℓ)
    (d := q.seat θ z.1) (q := z.2) (h.port hz) (q.token I) n
  exact off (g.2 a m)

end Round

section Support
open Filter OpticK

omit [Socket] in
private theorem dp_zero {f : Row}
    (h : ∀ z ∈ q.tube.set, z.1 = q.X → f z = 0) (i) :
    dp f q.center i = 0 := by
  unfold dp
  rw [difZ_congr_line (g := fun _ : Z => (0 : KC)) (y := 0) (w := 0) ?_, difZ_const]
  let v : Z := (0, Pi.single i 1)
  filter_upwards [(limZ_line q.center v).tendsto (q.tube.wide.near q.tube.mem)]
    with t ht using h _ ht (by simp; rfl)

/-- If any leg hits, Guards protect hit membership on the pad. -/
def Settled (θ) :=
  (∃ i, q.target θ q.X i) →
  ∀ x ∈ q.pad, ∀ i, (q.target θ x i ↔ q.target θ q.X i)

namespace Round

variable {q} (h : q.Round)
variable [Wire] [FourierTheory] [HullTheory] (j : Label b.page) {θ}
include h

local notation "F" => q.raw (pack (j, θ))

/-- If no targets at all, both factors in the bracket vanish even
varying momentum, so don't need spatial persistence to kill the bracket. -/
theorem early {I J} (i : Proper I) (k : Proper J)
    (off : ¬∃ a, q.target θ q.X a) (ℓ) :
    brC ((F).H I) ((F).G J ℓ) q.center = 0 := by
  obtain ⟨a, m⟩ := i.1
  obtain ⟨a', m'⟩ := k.1
  have left z (hz : z ∈ q.tube.set) (hx : z.1 = q.X) : (F).H I z = 0 :=
    h.erasedH _ hz.1 (by rw [hx]; exact fun t => off ⟨_, t⟩) m z.2
  have right z (hz : z ∈ q.tube.set) (hx : z.1 = q.X) : (F).G J ℓ z = 0 :=
    h.erasedG _ k _ hz (by rw [hx]; exact fun t => off ⟨_, t⟩) m'
  simp [brC, q.dp_zero left, q.dp_zero right]

/-- Exact vanishing away from exposures. -/
theorem missed (s : q.Settled θ) (off : ¬ q.exposed θ q.X) :
    (F).load q.center = 0 := by
  obtain ⟨a, n⟩ := not_forall.mp off
  have z {I : Finset Part} (i : I ∈ Child Finset.univ) (ℓ) :
      brC ((F).H I) ((F).G (Finset.univ \ I) ℓ) q.center = 0 := by
    have k := proper_child (diff_child i)
    by_cases v : ∃ u, q.target θ q.X u
    · have n' {x} (hx : x ∈ q.pad) : ¬ q.target θ x a := fun t =>
        n ((s v x hx a).mp t)
      by_cases m : a ∈ I
      · exact Mill.zero_left (mem_of_superset (q.tube.wide.near q.tube.mem)
          fun z hz => h.erasedH _ hz.1 (n' hz.1) m z.2)
      · exact Mill.zero_right (mem_of_superset (q.tube.wide.near q.tube.mem)
          fun z hz => h.erasedG _ k _ hz (n' hz.1)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, m⟩))
    exact h.early _ (proper_child i) k v _
  have mix ℓ : (F).mix Finset.univ q.center ℓ = 0 :=
    Finset.sum_eq_zero fun I i => by cases ℓ <;> simp [back, z i]
  have e : (F).H Finset.univ q.center = 0 :=
    h.erasedH _ q.tube.mem.1 n (Finset.mem_univ _) _
  simp [Transport.Series.load, integrate, e, mix]

end Round
end Support

abbrev glow := q.r.wave q.F q.c q.p q.v q.u' q.x
abbrev pull (θ : K) (x u) I := (q.frame u).hat (q.pallet θ x I)

/-- Inputs to slot pricing in an exposed beam. `rep` selects pocket
representatives near this cell. The filament hypotheses on `pull`
are directly in terms of metric seat coefficients. -/
structure Live (θ ξ : K) (rep : K4 → K4) : Prop where
  here : Here o.a q.c q.u'
  seen {z} : z ∈ q.tube.set → q.Seen (rep z.1) z.2 (q.follow (rep z.1))
  chart {x} : x ∈ q.pad → b.ann.pocketChart (rep x) = x
  twist {I} : Proper I → ∀ ⦃g⦄, q.scene.canvas.Holds g →
    Hol (fun z => q.strip I z * Engine.seat g (q.seat θ z.1) (q.tag I)) q.tube.set
  glow (i) : Price (face q.d q.q i) (q.glow ξ i)
  price {x} : x ∈ q.pad → ∀ {I}, Proper I →
    Price (q.faceSum I - b.i 40) (q.pull θ x (rep x) I)
  slice {x} : x ∈ q.pad → ∀ {I}, Proper I → splitPair.Simple I →
    ∀ i, q.pull θ x (rep x) I 0 i = 0 ∧ q.pull θ x (rep x) I i 0 = 0
  half (i) :
    Price (q.faceSum (half i) + b.i 11) (q.pull θ q.X (rep q.X) (half i) 0 0 +
      ↑(q.fuse i) * ∏ n ∈ half i, q.glow ξ n)

def station (θ ξ : K) (rep : K4 → K4) (j : Label b.page) : q.Station where
  raw := q.raw (pack (j, θ))
  rep := rep
  k x := q.follow (rep x)
  strip := q.strip
  Y x I := (q.frame (rep x)).hat (Sandwich.y (q.full (pack (j, θ))) x I)
  coal i := waveZ (q.key i).word j * q.glow ξ i

omit [Socket] in
theorem wave (j : Label b.page) (I) : Price 0 (waveZ (q.tag I) j) := by
  exact (ExactPrice.wave _).price

namespace Round

variable {q} (h : q.Round) [Wire] [FourierTheory]
variable {θ ξ rep} (v : q.Live θ ξ rep) (j : Label b.page)
variable {x : K4} {I : Finset Part}

local notation "S" => q.station θ ξ rep j

omit [FourierTheory] in
theorem fire :
    (S).fire I = waveZ (q.tag I) j * ∏ i ∈ I, q.glow ξ i := by
  rw [← q.tags]
  induction I using Finset.induction_on with
  | empty => simp [Station.fire, waveZ_zero_left]
  | @insert a I hi ih =>
    rw [Station.fire, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.sum_insert hi, waveZ_add_left]
    change (waveZ (q.key a).word j * q.glow ξ a) * (S).fire I = _
    rw [ih, mul_mul_mul_comm]

include h

theorem profile (i : Proper I) :
    (S).Y x I = waveZ (q.tag I) j • q.pull θ x (rep x) I := by
  dsimp only [station, pull]
  rw [h.metric j i]
  simp [Ruler.hat]

omit [FourierTheory] [Wire] in
theorem blank : (S).Y x Finset.univ = 0 := by
  dsimp only [station]
  rw [piece _ Finset.univ_nonempty, h.full]
  exact map_zero _

variable [ArcTheory] [HullTheory] [IntegrationTheory] [ElemTheory]
include v

/-- Live slot meets the model hypotheses: metric estimates
with the right waves reinserted, and the twist test propagating
through the grammar to the isolated waves. -/
theorem sound : (S).Sound := by
  have kc (I x) (m : x ∈ q.pad) : (S).Kcart I x = q.kick I :=
    q.kick_follow (v.seen (z := (x, q.p₀)) ⟨m, mem_disc_self⟩).toHere I
  have test {I} (i : Proper I) : h.run.Test θ (q.tag I) (q.strip I) :=
    ⟨fun _ => (ExactPrice.phase _).price, fun g => v.twist i g⟩
  have t := h.turns
  refine {
    seen := v.seen
    curve := ?_
    priceY := ?_
    slice := ?_
    coal := fun i => ((ExactPrice.wave _).price.mul (v.glow i)).mono (by simp)
    halfY := ?_
    phase := fun {_} _ => q.phase v.here _ fun _ hz => kc _ _ hz.1
    holK := fun _ => (Hol.const _).congr fun _ hx => (kc _ _ hx).symm
    ground := h.ground _
    twistH := fun i => (test i).stripped (h.hMono i) j
    twistG := fun i ℓ => (test i).stripped (h.gMono i ℓ) j
    bound := ?_
    equation := fun m => t.carries m _
  }
  · intro x hx
    refine ⟨Ruler.curve _ (v.seen (z := (x, q.p₀)) ⟨hx, mem_disc_self⟩).good
      (q.full (pack (j, θ))) x ?_ (fun _ => rfl) (h.cart _)⟩
    rw [h.empty _ hx]
    exact congrArg (fun x => Ruler.cast (b.ann.gCart x)) (v.chart hx).symm
  · intro x hx I i
    rcases eq_or_ne I Finset.univ with rfl | n
    · rw [h.blank]; exact .zero
    rw [h.profile _ ⟨i, n⟩]
    exact ((q.wave j _).smul (v.price hx ⟨i, n⟩)).mono (by simp)
  · intro x hx I i sm a
    rcases eq_or_ne I Finset.univ with rfl | n
    · rw [h.blank]; exact ⟨rfl, rfl⟩
    rw [h.profile _ ⟨i, n⟩]
    obtain ⟨x₁, x₂⟩ := v.slice hx ⟨i, n⟩ sm a
    simp [x₁, x₂]
  · intro i
    rw [h.profile _ (split_half i).proper, fire,
      Matrix.smul_apply, smul_eq_mul, mul_left_comm (↑(q.fuse i) : KC), ← mul_add]
    exact ((q.wave j _).mul (v.half i)).mono (by simp)
  · intro I _ ℓ
    obtain ⟨x, p⟩ := (t.smoothG I ℓ).bound
    exact ⟨x, fun _ hz => p _ hz⟩

/-- Full label zero: extra waves have canceled. -/
theorem slot_model :
    Price (q.q + 0.5 * b.i 10)
      (b.dial.pi ^ 2 • (q.raw (pack (j, θ))).load q.center -
        (q.field q.r₁ q.r₂ / q.r.purse) • q.fire ξ) := by
  have p := (h.sound v j).model
  rw [fire, q.tag_all, waveZ_zero_left, one_mul] at p
  exact p

end Round
end Query

end Round

/-! ## Streak: Mean receipt of a pole -/

section Streak

open Place Aurora
open Transport
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket]
  {b : Book} {o : Office b}

namespace Query
variable (q : Query o)

abbrev readout (w : Spool b.page) :=
  b.dial.pi ^ 2 • (q.raw w).load q.center

namespace Round

variable {q} (h : q.Round)
include h
variable [HullTheory]

theorem repeats : PeriodicZ q.readout := by
  intro w n hn
  have loc := q.tube.wide.near q.tube.mem
  have hs I {z} (hz : z ∈ q.tube.set) :
      (q.raw (w + n)).H I z = (q.raw w).H I z :=
    (h.hClear I).loop hz _ _ hn
  have eq I J ℓ : OpticK.brC ((q.raw (w + n)).H I) ((q.raw (w + n)).G J ℓ) q.center =
      OpticK.brC ((q.raw w).H I) ((q.raw w).G J ℓ) q.center :=
    Mill.br_eq (Filter.mem_of_superset loc (fun _ hz => hs I hz))
      (Filter.mem_of_superset loc (fun _ hz => (h.gClear J ℓ).loop hz _ _ hn))
  simp only [readout, Transport.Series.load, integrate, Transport.Series.mix, eq, hs _ q.tube.mem]

variable [Wire] [ArcTheory] [IntegrationTheory] [FourierTheory]

theorem readable : Lifts q.readout :=
  (LiftsOn.const _).smul (h.turns.lifts_load q.tube.mem)

theorem pool :
    q.pool q.r₁ q.r₂ = integralZ unitZ q.readout := by
  change b.dial.pi ^ 2 • (q.output Finset.univ).J q.sky q.tube.center = _
  rw [h.turns.result q.tube.mem (h.null 0), ← integralZ_smul]

end Round

abbrev atPulse (ξ : K) := ξ - o.yaw q.sky q.X

def streak (z : Label b.page × K) :=
  q.readout (pack (z.1, q.atPulse z.2))

abbrev openCell := b.Shutter q.u ∧ o.a.Close q.c q.u

/-- Hypotheses for payout. Exposure vs live model at unit ξ. -/
structure Drawn : Prop extends q.Round where
  settled (ξ) : ξ ∈ unitZ.set → q.Settled (q.atPulse ξ)
  expose (ξ) : ξ ∈ unitZ.set → q.exposed (q.atPulse ξ) q.X →
    q.openCell ∧ ∃ rep, q.Live (q.atPulse ξ) ξ rep
  fire : q.openCell → ∀ ξ, ξ ∈ unitZ.set → q.fire ξ ≠ 0 → q.exposed (q.atPulse ξ) q.X
  lift : q.openCell → LiftsOn q.fire unitZ.set

namespace Drawn

variable {q} (h : q.Drawn)
include h
variable [HullTheory] [Wire] [ArcTheory] [IntegrationTheory] [FourierTheory]

theorem sl : Lifts q.streak :=
  (LiftsOn.id.fst.pair (LiftsOn.id.snd.sub (.const _))).post
    (lifts_pack.post h.readable)

/-- Shift before averaging: now use the observed pulse ξ. -/
theorem splash :
    q.pool q.r₁ q.r₂ = integralZ unitZ q.streak := by
  let t : Spool b.page := pack (0, -o.yaw q.sky q.X)
  let f w := q.readout (w + t)
  have l : Lifts f := (LiftsOn.id.add (.const _)).post h.readable
  have e := fourierCoeffZ_translate h.readable h.repeats t (k := 0) .zero
  simp only [fourierCoeffZ_apply, neg_zero, waveZ_zero_left, one_smul] at e
  rw [h.pool, ← e, ← unitZ_reindex pack_reindex (l.restrict _)]
  have eq z : f (pack z) = q.streak z := by
    cases z
    simp [f, t, ← LinearEquiv.map_add, streak, atPulse, sub_eq_add_neg]
  rw [funext eq]

omit [ArcTheory] [IntegrationTheory] in
theorem off (j ξ) (x : ξ ∈ unitZ.set) (miss : ¬ q.exposed (q.atPulse ξ) q.X) :
    q.streak (j, ξ) = 0 := by
  simp [streak, readout, h.missed j (h.settled _ x) miss]

theorem zero (n : ¬ q.openCell) : q.pool q.r₁ q.r₂ = 0 := by
  rw [h.splash]
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  rw [unitZ_set_prod]
  exact fun z hz => h.off _ _ hz.2 fun ex => n (h.expose _ hz.2 ex).1

theorem model [ElemTheory] [GenericTheory] (g : q.openCell) :
    Price (q.q + 0.5 * b.i 10) (q.pool q.r₁ q.r₂ -
      (q.field q.r₁ q.r₂ / q.r.purse) • integralZ unitZ q.fire) := by
  let f (z : Label b.page × K) := q.fire z.2
  have l : LiftsOn f unitZ.set := by
    rw [unitZ_set_prod]
    exact (h.lift g).comp LiftsOn.id.snd (fun _ hz => hz.2)
  have e : integralZ unitZ f = integralZ unitZ q.fire :=
    (unitZ_prod l).trans (unitZ_const (A := Label b.page) (integralZ unitZ q.fire))
  rw [h.splash, ← e, ← integralZ_smul, ← integralZ_sub, ← zero_add (q.q + _)]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    ((h.sl.restrict _).sub ((LiftsOn.const _).smul l)) ?_
  rw [unitZ_set_prod]
  rintro ⟨j, ξ⟩ hz
  by_cases m : q.exposed (q.atPulse ξ) q.X
  · obtain ⟨rep, v⟩ := (h.expose ξ hz.2 m).2
    exact h.slot_model v j
  have n : f (j, ξ) = 0 := by_contra fun e => m (h.fire g ξ hz.2 e)
  rw [h.off j ξ hz.2 m, n, smul_zero, sub_zero]
  exact .zero

end Drawn
end Query

theorem paid_drawn [HullTheory] [Wire] [ArcTheory] [IntegrationTheory]
    [FourierTheory] [ElemTheory] [GenericTheory] [Ark.RootTheorem]
    (h : ∀ q : Query o, q.Drawn)
    (s : Shot o) : s.Paid where
  support {i} ne := by
    by_contra miss
    have p := (Ark.grid_valid b.yr).law.price_node
    have eq a c : s.pool ((Ark.grid b.yr).node a) ((Ark.grid b.yr).node c) = 0 :=
      (h ⟨s, _, _, p a, p c⟩).zero miss
    exact ne (by simp [s.bill_eq, Ark.Grid.jet, Ark.Grid.double, Ark.Grid.sample, eq])
  model w c _ _ u v := (h ⟨s, _, _, u, v⟩).model ⟨w, c⟩

end Streak

/-! ## Lens: Exposing a slot on a pad -/

section Lens

open Velocity Place Aurora Geo
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
  {b : Book} {o : Office b}

namespace Query
open scoped ZoomCalc.FPrice
variable (q : Query o)

abbrev lens := o.a.lensAt q.c
abbrev pen := q.lens.back
abbrev win := o.a.window q.c
abbrev seatNow (ξ) := q.seat (q.atPulse ξ) q.X
abbrev patch (u x) := Spring.patch b.ann (u, x - q.X)

theorem orifice : q.u ∈ b.orifice := q.walk.2.high (by eprice [b.yr.pos])

theorem fly u : b.fly q.sky u = u := by
  ext i
  fin_cases i <;> simp [Book.fly, Shot.sky, Sky.rest, T.Glide.slide]

/-- Another chamber representative of a seat, in this window. -/
structure House (x u) : Prop where
  shutter : b.Shutter u
  win : u ∈ q.win
  chart : b.ann.pocketChart u = x

/-- Actual slot and hits in chamber coordinates. -/
structure Lit (ξ u) : Prop where
  slot : q.scene.program.Slot q.c q.job ξ u
  hit (i) : q.scene.program.Hit q.c q.job u (q.leg i)

theorem House.lit {q : Query o} {x u} (w : q.House x u) : b.Lit x :=
  ⟨_, w.shutter, w.chart⟩

variable [FrameTheory]

/-- Standing hypotheses for chamber geometry and slot stability. -/
structure Viewport : Prop where
  credential : ∃ r, ∃ s : Sprite b r, ∃ a tests, o.a.Credential s a tests
  geometry : o.Geometry
  sound : q.scene.Sound
  admission : q.scene.Admission

namespace Viewport
variable {q} (h : q.Viewport)
include h

theorem ready : b.Ready := by
  obtain ⟨_, _, _, _, g⟩ := h.credential
  exact g.ready

theorem venue : o.a.Venue := by
  obtain ⟨_, _, _, _, g⟩ := h.credential
  exact g.toVenue

theorem window {u} (w : u ∈ q.win) :
    q.pen u ∈ Glass.patch ∧ q.lens.port (q.pen u) = u := by
  obtain ⟨_, _, _, _, g⟩ := h.credential
  have w' : u ∈ Glass.window b.d (o.a.lensAt q.c).y := by rw [g.y_eq]; exact w
  exact ⟨(g.lit _).into_back w', (g.lit _).right w'⟩

variable {θ : K} {x u : K4}

theorem point (w : q.House x u) :
    o.Point q.c (q.seat θ x) (q.pen u) where
  stalls := ⟨(h.window w.win).1, (h.window w.win).2.symm ▸ w.shutter⟩
  screen := (congrArg b.ann.pocketChart (h.window w.win).2).trans w.chart

theorem hit_iff (w : q.House x u) (θ r) :
    q.scene.Hit (q.seat θ x) q.c q.job r ↔ q.scene.program.Hit q.c q.job u r := by
  have e := (h.geometry.seating.seated (h.point (θ := θ) w)).intercept r
  constructor
  · rintro ⟨a, b, c⟩
    rw [Program.OnRay, e] at c
    exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, by rw [Program.OnRay, e]; exact c⟩

theorem lit_iff (w : q.House x u) :
    q.exposed θ x ↔ q.Lit (o.beat (q.seat θ x)) u := by
  constructor
  · intro e
    have k := (e dims.mark).1.slot
    exact ⟨⟨k.works, k.booked, w.shutter, w.win, k.pulse⟩, fun i => (h.hit_iff w _ _).mp (e i).2⟩
  · intro e i
    have k := h.geometry.seating.seated (h.point (θ := θ) w)
    exact ⟨⟨w.lit, e.slot.works, e.slot.booked, k.shutter, k.window, e.slot.pulse⟩,
      (h.hit_iff w _ _).mpr (e.hit i)⟩

theorem house (c : q.openCell) : q.House q.X q.u' := by
  obtain ⟨z, e⟩ := h.geometry.atlas.pull q.orifice q.c
  exact ⟨(h.geometry.aperture.lit z).mp ⟨_, c.1, e.symm⟩, c.2, e⟩

/-- Active means an open cell for this query. -/
theorem cell (a : q.activeSpot θ q.X) : q.openCell := by
  obtain ⟨g, e⟩ := h.geometry.atlas.pull
    (h.geometry.aperture.shutter (Classical.epsilon_spec a.lit).1) q.c
  have eq : b.ann.pocketChart (o.here q.c (q.seat θ q.X)) = q.X := by
    dsimp only [Jar.here, seat]; rw [q.fly]
    exact e.trans (Classical.epsilon_spec a.lit).2
  exact ⟨(h.geometry.aperture.lit q.orifice).mp a.lit,
    h.geometry.atlas.pull_window q.orifice a.slot.window eq.symm⟩

theorem settled (θ) : q.Settled θ := by
  rintro ⟨i, a, _⟩ x hx l
  have g : q.scene.Also (q.seat θ q.X) (q.seat θ x) := by
    apply h.admission.sturdy.small a.lit
    simp only [seat, Prod.mk_sub_mk, sub_self]
    change High (0.75 * hum b) (x - q.X) at hx
    exact High.pair .zero (High.pair .zero (hx.mono (by eprice [b.yr.pos])))
  exact (and_congr g.active (g.hit a)).symm

theorem pulse_pos : 0 < q.scene.program.pulse :=
  lt_of_lt_of_le (by eprice [b.yr.pos]) h.sound.program.pulse.1

omit h [FrameTheory] in
theorem beat (ξ) : o.beat (q.seatNow ξ) = dial ξ := by
  simp [Jar.beat, atPulse]

/-- Observed pulse has no endpoint ambiguity in an active slot. -/
theorem beat_eq [IntegrationTheory] {ξ} (w : ξ ∈ unitZ.set)
    (a : q.activeSpot (q.atPulse ξ) q.X) :
    o.beat (q.seatNow ξ) = ξ := by
  have p := a.slot.pulse.high h.pulse_pos
  change High _ (o.beat (q.seatNow ξ) - _) at p
  rw [beat] at p ⊢
  rw [unitZ_set_k] at w
  have z : 0 ≤ ξ.floor := (IntK.le_floor_iff .zero).mpr w.1
  rcases z.eq_or_lt with e | pos
  · exact by rw [dial, ← e, sub_zero]
  exfalso
  have c : Low 0 (0.2 : K) := by rw [show (0.2 : K) = 1 / 5 by norm_num]; fprice; norm_num
  have g := p.abs_lt c
  rw [abs_of_pos (by norm_num : (0 : K) < 0.2), abs_lt, dial] at g
  linarith only [g.1, (h.venue.pulse q.c q.job).1, w.2, IntK.add_one_le .zero (IntK.floor ξ) pos]

section

variable [ArcTheory]
theorem patch {u} (w : u ∈ b.orifice) (e : b.ann.pocketChart u = q.X)
    (hx : x ∈ q.pad) :
    let z := q.patch u x
    z ∈ b.orifice ∧ b.ann.pocketChart z = x ∧ Price (100 * b.d) (z - u) := by
  change High b.d (u 2) at w
  change High (0.75 * hum b) (x - q.X) at hx
  have low : 3 * b.w ≤ b.d := by
    rw [h.ready.width]; unfold Book.fare; eprice [b.yr.pos]
  have up : 101 * b.d ≤ 0.75 * hum b := by eprice [b.yr.pos]
  have pos : 0 < b.d := by eprice [b.yr.pos]
  obtain ⟨-, g, t⟩ := Spring.patch_lifts h.ready.regular
    (w.mono (by linarith only [low, pos])) hx (by linarith only [low, up, pos])
  rw [e, add_sub_cancel] at g
  have k := ((t.apply 2).mono (show b.d ≤ _ by linarith only [low, up, pos])).add w
  rw [Pi.sub_apply, sub_add_cancel] at k
  exact ⟨k, g, t.price.mono (by linarith only [low, up])⟩

end

end Viewport

open scoped Classical in
/-- Representative for reading near a query. Exact at center. -/
def rep (x) := if x = q.X then q.u' else q.patch q.u' x

omit [FrameTheory] in
theorem stop : q.rep q.X = q.u' := ite_eq_left rfl

namespace Viewport
variable {q} (h : q.Viewport)
include h
variable {x : K4} {θ : K}

theorem band {u} (w : u ∈ q.win) : u ∈ b.ann.pocketBand :=
  h.geometry.aperture.wide (h.geometry.atlas.here w)

variable [StaffTheory] [OrthoTheory]

theorem stand : Stand b q.u :=
  Velocity.stand h.ready (h.geometry.aperture.wide q.orifice)

variable [PaneTheory]

theorem here {u} (w : u ∈ q.win) : Here o.a q.c u := by
  obtain ⟨_, _, _, _, g⟩ := h.credential
  exact ⟨Velocity.stand h.ready (h.band w), h.venue, PaneTheory.pane g.toRecord, w, g.tariff⟩

variable [ArcTheory]

theorem follow (c : q.openCell) (m : x ∈ q.pad) :
    q.rep x ∈ q.win ∧ b.ann.pocketChart (q.rep x) = x ∧ Price (100 * b.d) (q.rep x - q.u') := by
  rw [rep]
  split
  · subst x; exact ⟨c.2, (h.house c).chart, by simp⟩
  obtain ⟨-, z, n⟩ := h.patch (h.geometry.atlas.here c.2) (h.house c).chart m
  exact ⟨win_near (h.here c.2) (n.high (by eprice [b.yr.pos])), z, n⟩

theorem lit (e : q.exposed θ q.X) (m : x ∈ q.pad) :
    q.Lit (o.beat (q.seat θ x)) (q.rep x) := by
  have a := e dims.mark
  obtain ⟨w, z, -⟩ := h.follow (h.cell a.1) m
  have ex : q.exposed θ x := fun i => (h.settled θ ⟨_, a⟩ x m i).mpr (e i)
  have house : q.House x (q.rep x) := by
    refine ⟨(h.geometry.aperture.lit (h.geometry.atlas.here w)).mp ?_, w, z⟩
    rw [z]; exact (ex dims.mark).1.lit
  exact (h.lit_iff house).mp ex

/-- Normalized momentum and phase tests even off center. -/
theorem seen [Wire] (c : q.openCell) {z} (hz : z ∈ q.tube.set) :
    q.Seen (q.rep z.1) z.2 (q.follow (q.rep z.1)) := by
  obtain ⟨_, _, _, _, g⟩ := h.credential
  obtain ⟨w, -, n⟩ := h.follow c hz.1
  have here := h.here c.2
  have e : view b q.u' q.p₀ = pattern b q.r₁ q.r₂ :=
    (aims_deck h.stand here.band (h.house c).chart.symm _).trans (h.stand.draw ..)
  have a := aims_near here.toStand (fun _ m => h.band (win_near here m))
    e q.price_r q.price_s (n.mono (by eprice [b.yr.pos])) hz.2.price
  exact ⟨h.here w, (h.here w).focus a q.price_r q.price_s, q.carried g here _ n⟩

end Viewport

abbrev word (i) := q.batch i (q.key i)
abbrev label (ξ i) := Aurora.mark o.a q.c (q.leg i) ξ q.u' q.v
abbrev phaseNote (ξ i) := o.a.note q.c (q.leg i) (q.chit i) ξ q.u'

omit [FrameTheory] in
theorem glows (ξ i) :
    q.glow ξ i = KC.phase (q.phaseNote ξ i) * q.word i (q.label ξ i) 0 := rfl

omit [FrameTheory] in
theorem burns {ξ} (ne : q.fire ξ ≠ 0) (i) :
    q.word i (q.label ξ i) ≠ 0 := by
  intro z; apply ne
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  change q.glow ξ i = 0
  rw [q.glows, z, Pi.zero_apply, mul_zero]

namespace Viewport
variable {q} (h : q.Viewport)
include h

theorem intercept (w : q.openCell) (ξ i) :
    q.label ξ i 0 = o.a.intercept q.c (q.leg i) (q.pen q.u') := by
  let u := -o.a.time q.c q.job ξ q.u'
  obtain ⟨t, z, eSlide⟩ := h.geometry.atlas.translate q.c u 0
  obtain ⟨m, e⟩ := h.window w.2
  have s (v) : (T.Glide.slide t z v) 2 = v 2 ∧ (T.Glide.slide t z v) 3 = v 3 :=
    ⟨add_zero _, add_zero _⟩
  have g := eSlide (q.pen q.u')
  rw [e] at g
  have pm : T.Glide.slide t z (q.pen q.u') ∈ Glass.patch :=
    ⟨by rw [(s _).1]; exact m.1, by rw [(s _).2]; exact m.2⟩
  change o.a.intercept _ _ ((o.a.lensAt q.c).back (T.Glide.slide u 0 q.u')) = _
  rw [← g, (h.venue.lit q.c).left pm,
    Atlas.intercept, (s _).1, (s _).2]; rfl

theorem slope (i) : Price (b.clock + 2 * b.pulse) (Aurora.slope o.a q.c (q.leg i)) := by
  have l := (h.venue.turf q.works).line (r := q.leg i) rfl
  unfold Aurora.slope Line.cost
  fprice +goals [l.z, l.x, h.venue.clear.price]; eprice [b.yr.pos]

theorem pulse (c : q.openCell) (ξ i)
    (u : Price (q.scene.program.pulse + b.clock) (q.label ξ i 1)) :
    Price q.scene.program.pulse (ξ - o.a.pulse q.c q.job) := by
  obtain ⟨_, _, _, _, g⟩ := h.credential
  have m := g.meter.read q.job ξ c.2
  have hi := h.sound.program.pulse.2
  apply (m.pulse (hi.trans (by eprice [b.yr.pos]))).mpr
  rw [add_comm] at u
  let Q := o.a.unroll q.c q.job ξ q.u'
  change Price (b.clock + q.scene.program.pulse)
    (o.a.vert Q - Aurora.slope o.a q.c (q.leg i) * Q 3) at u
  simpa [Q, Shot.u'] using u.add (((h.slope i).mul m.patch.2).mono (by simpa using hi))

end Viewport

variable [Wire] [MosaicLaw] [BlinkLaw]

omit [FrameTheory] in
theorem offers i : q.scene.Offers q.scene.widths (q.batch i) := (q.good i).call

omit [FrameTheory] in
theorem fit (i) : Spark.Fit q.scene.program o.g q.scene.widths q.c (q.leg i) (q.chit i) :=
  (q.offers i).setUp.fit (q.active i)

omit [FrameTheory] in
theorem speaks {θ x} (e : q.exposed θ x) (i) : q.scene.Speaks (q.seat θ x) (q.key i) :=
  ⟨(e i).1, (q.fit i).visible, (q.fit i).ne, (q.fit i).budget, (e i).2⟩

namespace Viewport
variable {q} (h : q.Viewport)
include h

/-- If Fire contributes, we have an actual exposure. Use the
launch support test at each leg. -/
theorem burning (c : q.openCell) (ξ) (ne : q.fire ξ ≠ 0) :
    q.exposed (q.atPulse ξ) q.X := by
  have s (i) := ((q.offers i).setUp.shape q.c (q.leg i) (q.chit i)).support
    (q.label ξ i) (q.burns ne i)
  have p := h.pulse c ξ dims.mark (s dims.mark).2
  apply (h.lit_iff (h.house c)).mpr
  change q.Lit (o.beat (q.seatNow ξ)) q.u'
  rw [beat, h.geometry.atlas.dial (p.high h.pulse_pos)]
  refine ⟨⟨q.works, (q.fit dims.mark).booked, (h.house c).shutter, c.2, p⟩, fun i =>
    ⟨rfl, (q.fit i).allows, ?_⟩⟩
  have l := (s i).1
  rw [h.intercept c] at l
  exact l

theorem lift (c : q.openCell) : Lifts q.fire := by
  obtain ⟨_, _, _, _, v⟩ := h.credential
  have g i : Lifts (fun ξ => q.glow ξ i) := by
    have u : Lifts (fun ξ => q.label ξ i) := by
      have l : Lifts (fun ξ : K => (q.c, q.job, ξ, q.u')) :=
        .pair (.const _) (.pair (.const _) (.pair .id (.const _)))
      have y j := (v.view.unroll.comp l (fun _ _ => c.2)).apply j
      refine .pi fun j => ?_
      fin_cases j
      · exact ((y _).sub ((LiftsOn.const _).mul (y _))).sub (.const _)
      · exact ((y _).sub ((LiftsOn.const _).mul (y _))).sub ((LiftsOn.const _).mul (y _))
      · exact l.post v.view.time
      · exact .const _
    have stamp : Lifts (fun ξ : K => (q.c, q.leg i, q.chit i, ξ, q.u')) :=
      .pair (.const _) (.pair (.const _) (.pair (.const _) (.pair .id (.const _))))
    have note := v.view.note.comp stamp (fun _ _ => c.2)
    exact note.phase.mul (((q.offers i).setUp.lift.comp ((LiftsOn.const (q.key i)).pair u)
      (fun _ _ j => cartInt_k.mp (cartInt_pi.mp (q.chit_int i) j))).apply 0)
  suffices ∀ s : Finset Place.Part, Lifts (fun ξ => ∏ i ∈ s, q.glow ξ i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i _ hi ih => simp only [Finset.prod_insert hi]; exact (g i).mul ih

end Viewport
end Query

end Lens

/-! ## Neon: Pose stripping and film illumination at a slot -/

section Neon

open Place Aurora
open scoped ArrayFast ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
  {b : Book} {o : Office b}

namespace Query
variable (q : Query o)

/-- Use of Drizzle at a single active anchor. -/
structure Rain (θ) : Prop where
  pose {x} : Arc x → Set.MapsTo x delta q.pad →
    q.scene.ZoomPose q.scene.day (fun t => q.seat θ (x t))
  hol I : Hol (fun x => q.strip I (x, q.p₀) * conj (q.scene.dye (q.seat θ x) (q.tag I))) q.pad

variable [Wire] [MosaicLaw] [BlinkLaw] {θ}

theorem entry (e : q.exposed θ q.X) (I) :
    q.scene.Entry (q.seat θ q.X) q.c q.job (q.tag I).1 (q.slate I) := by
  rw [← q.tags, Prod.fst_sum, ← q.pages]
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact .zero (e dims.mark).1
  | insert i _ z h =>
    rw [Finset.sum_insert z, Finset.sum_insert z]
    exact (q.speaks e i).entry.add h

namespace Viewport
variable {q} [FrameTheory]
variable (h : q.Viewport) (e : q.exposed θ q.X)
include h e

theorem admits I : q.scene.Admits (q.seat θ q.X) (q.tag I) := by
  have k := h.house (h.cell (e dims.mark).1)
  have a := h.admission.affordable
  rw [← q.tags]
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact a.zero _
  | insert i _ z ih =>
    rw [Finset.sum_insert z]
    have f := (q.offers i).fare (q.active i)
    have l := f.light k.shutter k.win
    rw [k.chart] at l
    exact a.add (a.pay (q.speaks e i).entry f.budget l f.cellar) ih

omit e [MosaicLaw] [BlinkLaw] in
theorem twist [Socket] (r : q.Rain θ) I {g} (m : q.scene.canvas.Holds g) :
    Hol (fun z => q.strip I z * Engine.seat g (q.seat θ z.1) (q.tag I)) q.tube.set := by
  intro z hz mem
  let d t := q.seat θ (z t).1
  have scan : q.scene.motion d ∈ q.scene.canvas.scans :=
    .inl ⟨d, ⟨_, rfl, r.pose hz.fst (fun _ t => (mem t).1)⟩, rfl⟩
  have p : Arc (fun t => q.scene.dye (d t) (q.tag I) * Engine.seat g (d t) (q.tag I)) :=
    m.tunes scan _ (q.token _)
  refine ((r.hol I hz.fst (fun _ t => (mem t).1)).mul p).congr (fun t _ => ?_)
  by_cases a : Engine.seat g (d t) (q.tag I) = 0
  · simp [d] at a; simp [a, d]
  have u := h.admission.payable.unit (m.carries (q.token _) a)
  dsimp only [d] at u ⊢
  rw [← mul_assoc, mul_assoc _ _ (q.scene.dye _ _), u, mul_one]
  rfl

end Viewport

end Query

namespace Query
open Kiln Velocity Geo

variable [Socket]
variable (q : Query o)

abbrev colour ξ u I :=
  Form.metric.toGlass o.a q.c u
    (Packet.seats (q.output I).y (o.field q.sky ξ u) (q.tag I))

/-- Slot metric estimates required of the kiln. -/
structure Ink : Prop where
  price {ξ u} : q.Lit ξ u → ∀ {I}, Transport.Proper I →
    Price (q.faceSum I - b.i 40) (q.colour ξ u I)
  slice {ξ u} : q.Lit ξ u → ∀ {I}, Transport.Proper I → splitPair.Simple I →
    ∀ i, q.colour ξ u I 0 i = 0 ∧ q.colour ξ u I i 0 = 0
  half {ξ} : q.Lit ξ q.u' → ∀ i,
    Price (q.faceSum (half i) + b.i 11) (q.colour ξ q.u' (half i) 0 0 +
      ↑(q.fuse i) * ∏ n ∈ half i, q.glow ξ n)

/-- All local laws for reading out a pole. -/
structure Print [FrameTheory] : Prop extends q.Viewport, q.Round, q.Ink where
  rain {θ} : q.exposed θ q.X → q.Rain θ

namespace Round

variable {q}
theorem loop (h : q.Round) I x θ y (iy : IntK y) :
    q.pallet (θ + y) x I = q.pallet θ x I := by
  have e j : (q.output I).y q.sky (pack (j, θ + y), x) =
      (q.output I).y q.sky (pack (j, θ), x) := by
    rw [show (j, θ + y) = (j, θ) + (0, y) from Prod.ext (add_zero j).symm rfl,
      LinearEquiv.map_add]
    exact Matrix.ext fun u v => (h.yHas I u v).1.regular.loop _ _ _ _
      (pack_reindex.cartInt_iff.mpr (cartInt_prod.mpr ⟨.zero, cartInt_k.mpr iy⟩))
  exact congrArg (fun f => fourierCoeffZ f (q.tag I)) (funext e)

/-- Read the Pen seat coefficient back from a chamber field. -/
theorem field (h : q.Round) θ {x u} (p : b.ann.pocketChart u = x) I :
    q.pull θ x u I = q.colour (o.beat (q.seat θ x)) u I := by
  let y := (θ + o.yaw q.sky x).floor
  have e : o.field q.sky (o.beat (q.seat θ x)) u = q.seat (θ + -y) x := by
    rw [Jar.field, p]
    simp [Jar.ring, Jar.beat, dial, seat, y]
    abel
  rw [pull, colour, e]
  rw [← h.loop I x θ (-y) ((IntK.floor _).neg)]
  exact ruler_hat ..

end Round

variable [Wire] [MosaicLaw] [BlinkLaw] [IntegrationTheory]

omit [Wire] [Socket] in
theorem word_price i : Price (face q.d q.q i) (q.word i) :=
  q.chest.face_price q.valid q.ready q.price i _

namespace Print

variable [FrameTheory] [StaffTheory] [OrthoTheory] [ArcTheory] [PaneTheory]
variable {q} (h : q.Print)
include h

theorem live {ξ} (z : ξ ∈ unitZ.set) (e : q.exposed (q.atPulse ξ) q.X) :
    q.Live (q.atPulse ξ) ξ q.rep := by
  have a := (e dims.mark).1
  have c := h.cell a
  have p {x} (m : x ∈ q.pad) := (h.follow c m).2.1
  refine ⟨h.here c.2, h.seen c, p, fun _ _ f => h.twist (h.rain e) _ f, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [q.glows]
    exact ((ExactPrice.phase _).price.mul (q.word_price i _ 0)).mono (by simp)
  · intro _ m _ l
    rw [h.field _ (p m)]
    exact h.price (h.lit e m) l
  · intro _ m _ l
    rw [h.field _ (p m)]
    exact h.slice (h.lit e m) l
  · intro i
    have b0 : o.beat (q.seat (q.atPulse ξ) q.X) = ξ := h.beat_eq z a
    have lit := (h.lit_iff (h.house c)).mp e
    rw [b0] at lit
    rw [q.stop, h.field _ (h.house c).chart, b0]
    exact h.half lit i

theorem drawn : q.Drawn where
  toRound := h.toRound
  settled _ _ := h.settled _
  expose _ z e := ⟨h.cell (e dims.mark).1, _, h.live z e⟩
  fire c ξ _ := h.burning c ξ
  lift c := (h.lift c).restrict _

end Print
end Query

end Neon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
