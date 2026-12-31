module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shadow
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cable
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ShieldStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.StationProof
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement


open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set SDK
open scoped FastNormed FastVector ContDiff

/-! ## Heater

Passing prices for jets through the prescribed evolutions. For exposures
we need a polynomial bound at a given order uniformly through *all* the
instructions. Thus it helps that the charges here are linear in input
and weather prices, and the outgoing prices don't even need input
jets.

A separate issue is through estimates on a passenger. Perhaps we could
only afford a very large estimate in sup. That's fine here; we can
pay linearly in that estimate.
-/

namespace Caps

namespace Heater

/-- A successful evolution (active or passenger), given velocity v. -/
structure Kept (c : Caps) (ν : ℝ → ℂ) (v w : ℝ → VF) (I : Set ℝ) (C : ℝ) : Prop
    extends Advects c.L ν v w I where
  size : ∀ t ∈ I, SupLe (w t) C

/-- Gains for a passive evolution in given smooth velocities. -/
structure Lift (k : ℕ) (A B a b : ℝ) (w : ℝ → VF) : Prop where
  endpt : Silky k 0.9 B (w b)
  through : Jets k A (w a) → Pace (Icc a b) k B w

/-- Gains for an active evolution. -/
structure Warms (c : Caps) (k : ℕ) (A B a b : ℝ)
    (ν : ℝ → ℂ) (v w : ℝ → VF) : Prop extends Lift k A B a b w where
  passenger : ∀ {z C}, Kept c ν v z (Icc a b) C → Silky k 0.9 (B * C) (z b)

end Heater

structure Heater (c : Caps) : Prop where
  passive {a b D k ν v w C}
    (hk : k ≤ c.depth) (hd : b - a ∈ Icc (c.V ^ (-1e6 : ℝ)) 1)
    (hν : ContinuousOnR ν univ)
    (hν' : ∀ t, ‖(c.V : ℂ) ^ 2 * ν t - 1‖ ≤ 1 / 2)
    (hv : CxRPer ∞ c.L v (Icc a b))
    (speed : ∀ t ∈ Icc a b, SupLe (v t) (c.V ^ (1e8 : ℝ)))
    (hD : 1 ≤ D) (pace : Pace (Ico a b) k D v)
    (hw : Heater.Kept c ν v w (Icc a b) C) :
    Heater.Lift k (D * C) ((c.tax k) ^ (0.001 : ℝ) * D * C) a b w

  active {S : MotionSchedule} {e F k D}
    (grade : Grade c S)
    (calm : c.Calm S.I e)
    (plays : Plays c.toRoom S e F)
    (rough : ∀ t ∈ S.I, SupLe (run c.toRoom S e F t) (c.V ^ (1e7 : ℝ)))
    (hk : k ≤ c.depth)
    (hD : 1 ≤ D)
    (pace : Pace S.J k D e.w) :
    Heater.Warms c k D ((c.tax k) ^ (0.01 : ℝ) * D) S.a S.b
      e.ν (wind c.toRoom S e F) (run c.toRoom S e F)

  rough {S : MotionSchedule} {e F}
    (grade : Grade c S)
    (calm : c.Calm S.I e)
    (plays : Plays c.toRoom S e F)
    (rough : ∀ t ∈ S.I, SupLe (run c.toRoom S e F t) (c.V ^ (1e7 : ℝ)))
    (gentle : Gentle ∅ c.V c.V S.I e.w) :
    Jets 1 c.high (run c.toRoom S e F S.b) ∧
      ∀ {z C}, Heater.Kept c e.ν (wind c.toRoom S e F) z S.I C →
        Jets 1 (c.high * C) (z S.b)

end Caps

/-!
## Paying for passenger departure

At fixed depth, buy crude passenger bounds via the heater,
then depart sharply via passive theory. For the departure at order
`k` we have a choice of tiny power `Q` depending on `k` but with
a uniform power loss in the final estimate.
-/

namespace Fares

open LocalizedVorticity.Passive

/-- Inflation money for applying the departure law. -/
structure Ticket (k : ℕ) (N K : ℝ) : Prop where
  quote : (k + 1 : ℝ) ^ k ≤ N ^ (0.0001 : ℝ)
  permits : ∃ Q, N ^ (-1e-6 : ℝ) ≤ Q ∧ 2 * Q ≤ (Real.log N)⁻¹ ∧ Q ≤ 1 ∧
    N ^ (-1e-6 : ℝ) ≤ Q ^ (16 * (k + 1)) ∧ DepartureLaw k Q K

abbrev reserve (c : Caps) (k : ℕ) := c.tax (k + 1)

/-- Costs secured at each admissible fixed departure order. -/
structure Fare (c : Caps) : Prop extends c.Heater where
  ticket (k) : k + 1 ≤ c.depth → Ticket k c.N (reserve c k)

end Fares

/-!
## Melt: cable to tile

To validate the tile on its input, play cable passengers with
different markings of its buses. Each such passenger has to make
it to the output (so even disappearing buses are accounted for).
Here we use a cable on the tile boards, with the two inks according
to active and passenger markings.
-/

section

def Caps.canister (c : Caps) : Budget where
  amp := c.V ^ (1e6 : ℝ)
  rough := c.u 30000
  gain := c.u 30000
  err := (c.j 8600)⁻¹

variable {ι κ σ : Type}

namespace Tile

/-- Input to cable when it works on the very same boards. -/
def inquiry (T : Tile ι κ σ) (x : ι → VF) (α χ : σ → ℂ) : Wire ι where
  f := x
  ink b i := (if b then χ else α) (T.src i) * T.A.fee i

abbrev spot (b : σ) := select id b

structure Melted (T : Tile ι κ σ) (c : Caps) (e : Env)
    (x : ι → VF) (α : σ → ℂ) (E : ℝ)
    (M : Cable ι κ) : Prop where
  fires : T.Fires c e x α E
  close (j : κ) :
    SupLe (T.out c e x α j -
      (M.out e (T.inquiry x α (spot (T.dst j)))).f j) (c.j 8400)⁻¹
  near : ∀ t ∈ T.score.I,
    SupLe (T.emit c e x α t - M.record e (T.inquiry x α 0) t) (c.j 8400)⁻¹

end Tile

end

structure Caps.Smelter (c : Caps) : Prop where
  simple {ι κ σ : Type} [Fintype ι] [Fintype κ]
    {E badge} {T : Tile ι κ σ} {M : Cable ι κ}
    {e x} {a : σ → ℂ} {P R B D}
    (hE : c.Allows E) (hT : T.Ready c) (he : c.Spring badge E T.score.I e)
    (hx : T.A.Has x) (hb : ∀ i, SupLe (x i) (c.u 1000))
    (hs : M.score = T.score)
    (hw : M.Works (c.cell E badge) P R B T.A.port T.B.port D) (hB : B ≤ c.canister)
    (valid : ∀ χ : σ → ℂ, (∀ b, ‖χ b‖ ≤ 1) →
      let w := M.out e (T.inquiry x a χ)
      D (T.inquiry x a χ) ∧
        (T.B.grow (1 / 2)).Has w.f ∧
        ∀ j, w.ink true j = χ (T.dst j) * T.B.fee j) :
    T.Melted c e x a E M

/-!
## Tile pricing

This kit supplies a package of estimates from very loose low-norm
conditions on a firing. In particular on ports with appreciable
effective fee we get high derivative estimates from good weather
(also fractional smoothing, for later interpolation), with polynomial
cost at any fixed eligible order. Thus, by
the max principle, we can get these on dark outputs by firing along
holomorphic disks on which the effective fees at the desired ports
meet this threshold on a circle.
-/

namespace Tile

variable {ι κ σ : Type}
variable (T : Tile ι κ σ) (c : Caps) (e : Env) (x : ι → VF) (α : σ → ℂ)

/-- Loose safety limits for pricing. -/
structure Safe : Prop where
  calm : c.Calm T.score.I e
  gentle : Gentle ∅ c.V c.V T.score.I e.w
  has : T.A.Has x
  input : ∀ i, SupLe (x i) (c.Q ^ (4 : ℝ))
  marks : ∀ b, ‖α b‖ ≤ c.Q ^ (4 : ℝ)
  fired : T.Fired c e x α (fun f => SupLe f c.V)

/-- Assembly at outlet. -/
abbrev result := T.B.load c (α ∘ T.dst) (T.out c e x α)

structure Receipt : Prop where
  has : T.B.Has (T.out c e x α)
  residual : SupLe (T.emit c e x α T.score.b - T.result c e x α) (c.j 8200)⁻¹
  pace {k D} :
    k ≤ c.depth → 1 ≤ D → Pace T.score.J k D e.w →
    (∀ i, Jets k D (x i)) →
    (∀ i, ‖α (T.src i)‖ * T.A.fee i ≤ c.V ^ (1e20 : ℝ)) →
    Pace T.score.I k (c.tax k * D) (T.emit c e x α)
  silky {k D} :
    k ≤ c.depth → 1 ≤ D → Pace T.score.J k D e.w →
    ∀ j, c.V ^ (-1e20 : ℝ) ≤ ‖α (T.dst j)‖ * T.B.fee j →
      Silky k 0.75 (c.tax k * D) (T.out c e x α j)

/-- Palette computation attached to a tile. -/
def palette (d : σ → Bool) : Palette ι κ where
  record e x s := T.emit c e x (Palette.mark d s)
  out e x s := T.out c e x (Palette.mark d s)

end Tile

namespace Caps

structure Kiln (c : Caps) : Prop where
  receipt {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]
    {T : Tile ι κ σ} {e x α} :
    T.Ready c → T.Safe c e x α → T.Receipt c e x α
  tests {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]
    {T : Tile ι κ σ} {m e} {x : ℂ → ι → VF} {α : ℂ → σ → ℂ} :
    T.Ready c →
    TestEnv m T.score.I e → (∀ i, TestVF m (fun z => x z i)) →
    (∀ b, Test m (fun z => α z b)) →
    (∀ z ∈ disk, T.Safe c (e z) (x z) (α z)) →
    TestTape m T.score.I (fun z => T.emit c (e z) (x z) (α z)) ∧
      ∀ j, TestVF m (fun z => T.out c (e z) (x z) (α z) j)
  palette {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]
    {T : Tile ι κ σ} {d} {dom : Env → (ι → VF) → ℂ → Prop} :
    T.Ready c →
    (∀ e x s, dom e x s → T.Safe c e x (Palette.mark d s)) →
    Palette.Works c T.score T.A T.B (d ∘ T.src) (d ∘ T.dst) dom (c.u 35000) (T.palette c d)

end Caps

/-!
## The flask

Run a whole operation, given its shadow, alongside dark storage.
The auxiliary proxy can be exactly that from the operation run
solo, as can the stored result at that proxy.

This wrapping method is for the after-cut (compositional) level.
In particular **no** access is needed to the interiors/tiles
of the operation being wrapped.

The price of storage here includes a slight growth of support radii,
as well as a little jump accuracy (handled by the wallet scheme).
-/

abbrev Board.saved {σ : Type} (W : Board σ) (c : Caps) (S : MotionSchedule) (seat : Set R3)
    (e : Env) (q : ℝ → VF) (z : σ → VF) : σ → VF :=
  fun i => Shield.saved c S seat e q (W.port i) (W.rad i) (z i)

namespace Caps

/-- Storage conditions for the flask. -/
structure Shelf (c : Caps) (seat : Set R3) {σ : Type} (W : Board σ) : Prop where
  ok : W.OK c
  clear : ∀ i x, x ∈ seat → 4 ≤ dist (W.port i).center x
  fee : ∀ i, W.fee i ≤ c.u 100 / c.Q

structure Flask (c : Caps) : Prop where
  store {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]
    {S : MotionSchedule} {A : Board ι} {B : Board κ} {W : Board σ}
    {seat e x y J u g z q} :
    Shield.Stage c S seat → c.Length (S.b - S.a) →
    c.Spring univ c.E0 S.I e → Radiant c c.E0 S e J →
    Shadow c S A B e x y J u g → u ≤ c.u 2000 → g ≤ c.u 80000 →
    A.OK c → A.Within seat →
    B.OK c → B.Apart → (∀ i, (c.u 100)⁻¹ ≤ B.fee i) →
    c.Shelf seat W → W.Has z → (∀ i, SupLe (z i) (c.u 500)) →
    c.Proxy S.I q → EqOn q (c.proxyOf J) S.J →
    Shadow c S (A.sum W) ((B.grow 2).sum (W.grow 4))
      e (Sum.elim x z) (Sum.elim y (W.saved c S seat e q z)) J
      (c.u 3000) (c.u 90000) (Dress c S)

end Caps

/-!
## Sleeping berths on a tile

Widen the tile at both ends by a warehouse of stored packets. The
active inlet gets a seat; we keep the warehouse outside its reach.
Give each stored packet a bus. We still have *one tile* (so can
use the general theory if budgets, layouts etc. allow), but the
berth packets will pay only a slight sup inflation on output
rather than generic gain.

The warehouse can be either very dark, or visible (in the terminal
operation releasing vorticity); see `Sleeve.Safe`. Crucially no
darkness condition on the **tile** itself; we only need to be able
to fire it with its stronger price through the enlarged weather
range including the prospective feedback.

Compare Paper IV GM.k3, also the transparent bank discussion
(lines 9371ff in the TeX source). We similarly ask for good
storage for an entire interval despite potentially complicated
motion elsewhere. Here:

* One tile has **no support cuts** inside it. The warehouse
  attaches by finding a self-consistent environment (`Shield`),
  so here we can just re-use the storage analysis for *one* busy
  trajectory. All the passenger probes and the gain transfer
  **exactly** by equality of winds; the new *emission* estimates
  use the slack in our solo rate to pay additionally for the
  storage contribution.
* `saved` gives the comparison with storage using only a separated
  velocity of that busy trajectory (kernel proxy) together with
  prescribed motion / biased weather. In particular when all
  warehouse marks are zero (transparent case) there's no weather
  change and this can be done using the specified solo emission.
  In the visible case it is the emission from the biased weather.
* At exit we grow radii and certify tiny reassembly defects so
  the general Tile machinery can take over. This does not license
  arbitrarily many intermediate cuts at the same radius, or by
  itself describe propagation through other tiles. Nor does this
  treat storage across a concatenation of tiles; cf. Flask for a
  separate wrapper.

See SleeveProof for the reduction, Shield for
definitions of storage and attachment.
-/

section

variable {ι κ σ τ : Type}

def Tile.sleeve (T : Tile ι κ σ) (C : Board τ) :
    Tile (ι ⊕ τ) (κ ⊕ τ) (σ ⊕ τ) where
  A := T.A.sum C
  B := T.B.sum (C.grow 4)
  src := Sum.map T.src id
  dst := Sum.map T.dst id
  score := T.score

namespace Sleeve
open Shield

/-- Storage options: a uniform low cap, or a larger cap when providing
a storage badge to cover stronger gradient requirements. -/
def Safe (c : Caps) (B : Set R3) (C : Board τ) (u : τ → VF) : Prop :=
  (∀ j, SupLe (u j) (c.V ^ (-103 : ℝ))) ∨
  (C.Apart ∧ Band c B C ∧ ∀ j, SupLe (u j) (c.V ^ (-0.7556 : ℝ)))

structure Aboard (c : Caps) (E : ℝ) (T : Tile ι κ σ) (A : Set R3)
    (C : Board τ) : Prop where
  allows : c.Allows E
  ready : T.Ready c
  stage : Stage c T.score A
  within : T.A.Within A
  ok : C.OK c
  clear (j) : ∀ x ∈ A, 4 ≤ dist (C.port j).center x

/-- Requirements under a badge B (possibly empty) for a given
payload and marks. -/
structure Ticket (c : Caps) (E : ℝ) (T : Tile ι κ σ) (C : Board τ)
    (B : Set R3) (e : Env) (x : ι ⊕ τ → VF) (α : σ ⊕ τ → ℂ) : Prop where
  cool : c.Cool E T.score.I e
  has : (T.sleeve C).A.Has x
  cap : ∀ j, SupLe (x (.inr j)) c.Q
  safe : Safe c B C (fun j => (α (.inr j) * (C.fee j : ℂ)) • x (.inr j))
  fires {e'} : c.Spring B E T.score.I e' →
    T.Fires c e' (x ∘ Sum.inl) (α ∘ Sum.inl) E

/-- The sleeve fires; moreover **all** the active outputs are exact
as were the berths empty, at a common ambient e'. The storage outputs
are also close to what we could predict using just this solo emission,
even *without* the near-field velocity. -/
structure Travel (c : Caps) (E : ℝ) (T : Tile ι κ σ) (A : Set R3)
    (C : Board τ) (e e' : Env)
    (x : ι ⊕ τ → VF) (α : σ ⊕ τ → ℂ) : Prop where
  fired : (T.sleeve C).Fired c e x α (c.Light E)
  active (i) :
    (T.sleeve C).out c e x α (.inl i) = T.out c e' (x ∘ Sum.inl) (α ∘ Sum.inl) i
  breeze : Breeze c T.score.I e'
  proxy : Wide c T.score.I (c.proxyOf (T.emit c e' (x ∘ Sum.inl) (α ∘ Sum.inl)))
  bound {j M} : SupLe (x (.inr j)) M →
    SupLe ((T.sleeve C).out c e x α (.inr j)) (inflation c * M)
  near {j M} : SupLe (x (.inr j)) M →
    let q := c.proxyOf (T.emit c e' (x ∘ Sum.inl) (α ∘ Sum.inl))
    SupLe ((T.sleeve C).out c e x α (.inr j) -
      saved c T.score A e' q (C.port j) (C.rad j) (x (.inr j))) (tiny c * M)
  unchanged : (∀ j, α (.inr j) = 0) →
    e' = e ∧
    (T.sleeve C).emit c e x α = T.emit c e (x ∘ Sum.inl) (α ∘ Sum.inl)

structure Kit (c : Caps) : Prop where
  travel {ι κ σ τ : Type} [Finite ι] [Finite κ] [Finite τ]
      {E} {T : Tile ι κ σ} {A} {C : Board τ} {B e x α} :
    Aboard c E T A C → Ticket c E T C B e x α →
    ∃ e', c.Spring B E T.score.I e' ∧ Travel c E T A C e e' x α

end Sleeve

end

/-! ## Moving tiles around

Translation preserves tile semantics provided one translates the
environment too (`Tile.Fires.move` in `TileShiftProof`). In particular
we can use packet theory local to a *centered* pocket for placements
anywhere, supplying the pulled-back environment.
-/

variable {ι κ σ : Type}

def Env.shifted (e : Env) (z : R3) : Env :=
  { e with w := fun t => shift z (e.w t) }

def Tile.shifted (T : Tile ι κ σ) (z : R3) : Tile ι κ σ :=
  { T with score := T.score.shifted z, A := T.A.shifted z, B := T.B.shifted z }

structure Tile.Moved (T : Tile ι κ σ) (c : Caps) (e : Env) (z : R3)
    (x : ι → VF) (α : σ → ℂ) (E : ℝ) : Prop where
  fires : (T.shifted z).Fires c e x α E
  out_eq : (T.shifted z).out c e x α = T.out c (e.shifted (-z)) x α
  emit_eq : ∀ t ∈ T.score.I,
    (T.shifted z).emit c e x α t = shift z (T.emit c (e.shifted (-z)) x α t)
  probe_eq (f) :
    probe c.toRoom (T.shifted z).score e ((T.shifted z).inp c x α) (shift z f) T.score.b =
      shift z (probe c.toRoom T.score (e.shifted (-z)) (T.inp c x α) f T.score.b)

/-! ## Backend library -/

/-- Backend kits for a given set of caps. -/
structure Caps.Library (c : Caps) : Prop
  extends c.Recovery, c.Smelter, c.Flask, c.Kiln, Fares.Fare c, Shield.Kit c where
  sleeve : Sleeve.Kit c

class BackendTheory : Prop where
  library : ForCaps Caps.Library

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
