module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse

/-!
# Producing trip plans

Match the geometry of `Trip` with extra timing, background, and count/error
constraints needed to put the envelope results to work.

* `Square.Tuned`: given routes (Config.β) produce plans whose endpoints
  and size estimates are appropriate for `Packet` (Config.c, ...).
* `Pulse.Tuned`: plans to extend a short prefix κa. The Mill extension
  request uses its `w` equal to the duration `d`, chosen sufficiently small
  both for the combined sensor fee and to target a given extension error ε
  via the mass estimate for the archimedean guard.

The `w` parameter to both statements is the unit width (R.b).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4 Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

namespace Square

structure Extra where
  bg : Backdrop
  U : Backdrop
  V : Backdrop
  t' : ℝ
  u : ℝ
  u' : ℝ
  h : ℝ
  j : ℝ
  k : ℝ
  ℓ : ℝ
  r : ℝ
  m : ℝ
  n : ℝ
  e : ℝ
  i₀ : ℝ
  i₁ : ℝ
  i₂ : ℝ
  S : Seam
  P : Seam
  Q : Seam

abbrev pack (r : Config) (q : Route r.β) (e : Extra) : Square :=
  { e with
    x := q.x
    y := q.y
    ne := q.pair
    b := q.b
    bf := q.b.raise r.f q.a
    p := q.p
    t := q.t
    z := q.z
    a := q.a
    a' := r.K * q.a
    γ := G * q.a }

structure Extra.Valid (T : Primary) (w : ℝ) (r : Config) (q : Route r.β) (e : Extra) : Prop where
  proper : Proper T (pack r q e)

  h_pos : 0 < e.h
  width_lo : 2 * q.a ≤ e.bg.mass
  width_hi : e.bg.mass ≤ r.c * q.a
  y_short : e.bg.mass + G * q.a + q.a ≤ e.u
  size : e.bg.size ≤ r.c * q.box
  stop : |e.u'| ≤ r.c * q.box
  bound : (⌈e.h / w⌉₊ : ℝ) * ⌈w / q.a⌉₊ ≤ r.c * (q.a + q.a⁻¹)

def Tuned (T : Primary) (w : ℝ) : Prop :=
  ∃ r : Config, ∀ {I : Type} {u : I → ℝ} {q : I → Route r.β}, Route.Speed u q →
    ∃ e : I → Extra, (∀ i, Extra.Valid T w r (q i) (e i)) ∧
      Moves u (fun i => pack r (q i) (e i))

end Square

namespace Pulse

/-- One short pulse request, with sensors as in `trialObs` (tests v),
error target ε, output reading through z. -/
structure Job extends Couple where
  b : Backdrop
  p : ℝ
  z : ℝ
  a : ℝ
  v : ℝ
  ε : ℝ
  ε_pos : 0 < ε
  pos : 0 < a
  width : a ≤ b.mass - p
  long : p + a ≤ z

structure Job.Speed {I : Type} (u : I → ℝ) (j : I → Job) : Prop where
  b : ExpLin u (fun i => (j i).b.size)
  p : ExpLin u (fun i => (j i).p)
  z : ExpLin u (fun i => (j i).z)
  a : ExpLin u (fun i => (j i).a)
  inv : ExpLin u (fun i => (j i).a⁻¹)
  v : ExpLin u (fun i => exp (j i).v)
  ε : ExpLin u (fun i => (j i).ε⁻¹)

structure Extra where
  bg : Backdrop
  F : Backdrop
  V : Backdrop
  u : ℝ
  h : ℝ
  n : ℝ
  d : ℝ
  L : ℝ
  i₁ : ℝ
  i₂ : ℝ
  S : Seam
  P : Seam
  Z : Pole
  N : ℕ

abbrev pack (κ : ℝ) (j : Job) (e : Extra) : Pulse :=
  { e with
    toCouple := j.toCouple
    b := j.b
    p := j.p
    t := κ * j.a
    z := j.z
    a := j.a }

abbrev request (j : Job) (e : Extra) : Columns.Request where
  x := realAxis j.y
  Z := e.Z
  s := 0
  t := e.d
  w := e.d
  N := e.N

structure Extra.Valid (T : Primary) (w C D κ : ℝ) (j : Job) (e : Extra) : Prop where
  proper : Proper T (pack κ j e)

  mill : (request j e).Valid D
  sensor (p : Nat.Primes) (n : ℕ) (hp : p.val ≤ j.v + 2) (hn : n ≤ ⌈exp j.v⌉₊) :
    p.val ^ n ∣ e.N ∧ e.Z + Columns.fee D e.d p n ≤ e.bg.atDepth 0
  bound :
    (⌈w / e.d⌉₊ : ℝ) * ⌈(κ * j.a) / w⌉₊ * C * ((e.L - e.S.mu) * e.d / w^2) ≤ j.ε

/-- `D` for Mill.d. Fixed constant `C` arbitrary (e.g., to absorb rank factors). -/
def Tuned (T : Primary) (w C D : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ {I : Type} {u : I → ℝ} {j : I → Job}, Job.Speed u j →
    ∃ e : I → Extra, (∀ i, Extra.Valid T w C D κ (j i) (e i)) ∧
      Moves u (fun i => pack κ (j i) (e i)) ∧ ExpLin u (fun i => (e i).d⁻¹)

end Pulse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
