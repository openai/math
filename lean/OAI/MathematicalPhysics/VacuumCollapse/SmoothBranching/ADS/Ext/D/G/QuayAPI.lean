module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayWharf

/-!
# Weather and raw certificates in both regimes

For the transition packets of ADS dann, F.C1–4. There are two regimes:

* the original one (with `Issue.back` here; we can also change skins);
* the larger one (with `Wharf.yard`).

Relates the yard poses (used for the raw invariant) to the choice
of weather scopes. In the larger regime we will also use a Cartesian way
of removing phases (`dyeG`) that interfaces with a larger engine.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre T.Glide
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

variable [Zoom]

namespace Wharf
open scoped ComplexConjugate

def dyeG {i : Issue} [Flute] (_g : Wharf i) (A : KV 3) (X : K4)
    (s : Head.Score i.menu K) : KC :=
  let x := AxK.shiftT (A 0) (AxK.rot (A 1) X)
  conj ((∏ h ∈ Finset.univ.filter (fun h => s.hard h ≠ 0), i.roll.loop s h x) *
    i.roll.tone s false x)

end Wharf

namespace Issue

variable (i : Issue) [Flute]

abbrev sky (ρ : Type) : Set (K → ρ → K) :=
  { A | ∃ σ, ∀ t ∈ delta, A t = σ }

abbrev julyVenue (ρ : Type) :=
  Wx.baseVenue i.y i.ann (i.y.x * i.menu.v 237) (i.y.f / i.menu.v 241.1) (sky ρ)

def harbor (ρ : Type) (o : Option EChi) (v : (ρ → K) → K × K) : Yard i.menu ρ where
  skin := i.skin o
  poses := i.julyVenue ρ
  wind A := i.drift (v A).1 (v A).2
  limit := i.roll.limit
  mask := 257

abbrev back (ρ : Type) := i.harbor ρ none

structure Backyard : Prop where
  pose (ρ : Type) [Finite ρ] {z} : z ∈ i.julyVenue ρ →
    Arc z ∧ (z 0).2 ∈ i.area ∧ ∀ t ∈ delta, (z t).1 = (z 0).1 ∧
      (z t).2 ∈ disc (i.y.x * i.menu.v 220) (z 0).2
  proper (ρ : Type) [Finite ρ] (o v) : i.Usage o →
    UniformZ (i.y.x * i.menu.v 215) v →
    (let p := i.y.f * (db i.menu * c 11.9)
     ∀ A B, B ∈ disc p A → v B ∈ disc (0.1 * p) (v A)) →
    (i.harbor ρ o v).Proper

end Issue

/-- Raw clock tuple: extend a Score by zero at the extra clocks. -/
def Head.Score.rawClock [E.Size] (s : Head.Score m K) : Mode m K :=
  fun j => ((dial m).symm j).elim s.write (fun _ => 0)

namespace Wharf
variable [Camera] [Flute] [E.Size]
variable {i : Issue} (g : Wharf i)

def Allowed (x : K4) (k : Mode i.menu K) : Prop :=
  (∀ j, k (dial _ (.inr j)) = 0) ∧ ∀ h, score k h ≠ 0 → x ∈ g.yard.patch h

/-- Weather criterion along one pose. -/
def Weather : Prop :=
  ∀ {z}, z ∈ g.yard.poses → ∀ f : Surface i.menu (Fin 3), Lifts f → Clock.Periodic f →
    (∀ k, CartInt k → ∀ t ∈ delta, Clock.mode f k (z t) ≠ 0 → g.Allowed (z t).2 k) →
    ((∀ q, g.yard.Outfit z q → ∀ θ, Arc (fun t => f (θ - q t, z t))) ↔
      ∀ k, CartInt k → Arc (fun t =>
        g.dyeG (z t).1 (z t).2 (score k) * Clock.mode f k (z t)))

structure Scene : Prop where
  proper : g.yard.Proper
  shelter : Wx.Shelter i.y i.concert g.yard.skin
  climate : Wx.Climate i.y i.ann
  plan (s) : s ∈ g.cold → Wx.Plan i.y i.ann s
  covers : Wx.Covers g.cold (Wx.day i.y g.T g.B)
  inherits : Wx.Covers (Wx.warm i.y) g.cold
  send {e I} : g.idle = true → g.Send e I → g.yard.Launches i.post e I
  dye (A x k q) : CartInt k → g.Allowed x k →
    (∀ h, score k h ≠ 0 → ∃ a, g.yard.Witness h x a ∧
      ∀ j, q (Yard.clock h j) = g.yard.shift h A a j) →
    g.dyeG A x (score k) = waveZ k (-q)
  mask (A x k h a j) : CartInt k → IntK j → x ∈ g.yard.patch h →
    g.yard.Witness h x a →
    g.dyeG A x (score (k + Yard.spot h j)) =
      KC.wave (-(j * g.yard.psi h A a.1)) * g.dyeG A x (score k)
  weather : g.Weather
  dyeGLiftsOn : LiftsOn
    (fun z : KV 3 × K4 × Head.Score i.menu K => g.dyeG z.1 z.2.1 z.2.2)
    {z | ∀ q, IntK (z.2.2.write q)}
  unit (A x s) : (∀ q, IntK (s.write q)) → (∀ h, s h ≠ 0 → x ∈ g.yard.patch h) →
    g.dyeG A x s ≠ 0
  unit_star (A x s) : (∀ q, IntK (s.write q)) → (∀ h, s h ≠ 0 → x ∈ g.yard.patch h) →
    g.dyeG A x s * star (g.dyeG A x s) = 1
  deck (A A' x s t z) : (∀ q, IntK (s.write q)) → (∀ h, s h ≠ 0 → x ∈ g.yard.patch h) →
    Turn (t + A' 0 - A 0) → Turn ((z + A' 1 - A 1) * i.h.mz) →
    g.dyeG A x s = g.dyeG A' ((Rotate.Iso.az t z).pos x) s
  tiny (A x) (s : Head.Score i.menu K) : (∀ h, i.roll.Tight h (s.hard h)) →
    (∀ h, Roll.Harmonic i.y.f h (s.mask h)) →
    (∀ h, s h ≠ 0 → x ∈ g.yard.patch h) →
    Hol (fun z => g.dyeG z.1 z.2 s) (disc (i.y.f * Spice.ceiling i.menu) (A, x))
  ratio {z z'} : z ∈ g.yard.poses → z' ∈ g.yard.poses →
    (∀ t ∈ delta, z' t ∈ disc g.yard.skin.cost (z t)) →
    ∃ Q : K → Mode i.menu K, Arc Q ∧ ∀ t ∈ delta,
      Price (i.y.f * (db i.menu * c 10)) (Q t) ∧
      (∀ h, ((z t).2 ∈ g.yard.patch h ↔ (z' t).2 ∈ g.yard.patch h)) ∧
      ∀ s : Head.Score i.menu K, (∀ q, IntK (s.write q)) →
        (∀ h, s h ≠ 0 → (z t).2 ∈ g.yard.patch h) →
        g.dyeG (z t).1 (z t).2 s * star (g.dyeG (z' t).1 (z' t).2 s) =
          waveZ s.rawClock (Q t)

end Wharf

class Quay [Request] [Design] [Forecast] [Flute] [E.Size] [Camera] : Prop where
  backyard [Zoom] {i : Issue} : i.Credible → i.Backyard
  festival [Zoom] {i : Issue} : i.Credible → ∃ a : i.Exhibit, Wx.Festival i.y i.concert a
  scene [Zoom] {i : Issue} {g : Wharf i} : g.Valid → g.Scene

namespace Issue.Credible
alias backyard := Quay.backyard
alias festival := Quay.festival
end Issue.Credible

namespace Wharf.Valid
alias scene := Quay.scene
end Wharf.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
