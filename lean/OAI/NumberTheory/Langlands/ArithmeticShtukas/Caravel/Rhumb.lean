module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan.Burn.Locker.Sextant
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Swing

/-! # Rhumb lines on the late year -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Filter Topology Confluence Bench
open scoped Ac

variable {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}

variable {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C} {ac : Active H}
  [Brew] {r : s.Repeat} {D : Stored S ac} {b : s.Floor H}

variable {h : x.Helm} {c : Plan.Burn q j P B} {lock : c.Locker} {w : j.Lights}

namespace Plan.Cargo
variable (p : x.Cargo)
abbrev upright (i : x.tide.Slow) := p.X i.1
abbrev lookout (k : x.tide.Late) := p.X k.1
end Plan.Cargo

namespace Chart.Alarm

variable {z : Chart x} {a : x.Flag} {u : z.slow.Rate} {g : z.Gust h} {l : z.Live a}

abbrev repeatLine (A : Alarm q g l u P B)
    (t : Thread.Arr P.slow P.slow) :
    Thread.Arr P.slow B.slow :=
  fun i => t i ≫ₐ A.n i ≫ₐ A.f i

omit [Abel C] [Measured C] in
theorem Lit.port {A : Alarm q g l u P B} (lit : A.Lit r c)
    (e : h.Engine r D b) :
    ∃ t : Thread.Arr P.slow P.slow,
      (∀ i, (t i).IsIso) ∧ Thread.Supported x.slow.portside t ∧
      (h.replayScope z.m).WireRel P.upright B.upright (A.repeatLine t) c.portLine := by
  obtain ⟨t, iso, supp, a⟩ := lit
  refine ⟨t, iso, supp, swing (h.replayScope z.m) P.upright B.upright (A.repeatLine t)
    (fun i k => c.leading i (x.tide.angle k)) ?_⟩
  filter_upwards [a, e.replay z.m] with i hi k p
  exact k p (P.upright i) (B.upright i) (A.repeatLine t i) (c.leading i) hi

end Chart.Alarm

namespace Plan.Burn.Locker.Flight

theorem starboard (g : lock.Flight w b) (F : Fuel q j r D b) (e : h.Engine r D b)
    (m : x.Records) :
    ∃ f : Thread.Arr P.horizon B.horizon, Thread.Supported x.horizon.portside f ∧
      (h.internScope m).WireRel P.X B.X f (c.starboard w) := by
  let line (i : x.Y) (k : x.tide.Late) := c.starboard w ⟨i, k.2⟩
  have pick : ∀ᶠ i in x.y.f, ∃ f, x.east.bench.s.Supports x.east.regionSeed f ∧
      ∀ p, ((h.internScope m).foot i p).WireRel (P.X i) (B.X i) f (line i) := by
    filter_upwards [e.intern m] with i hh
    by_cases ok : (h.internScope m).good i
    · choose u eq held using fun t => g.row F ⟨i, t⟩
      obtain ⟨f, s, a⟩ := hh ok (P.X i) (B.X i) u held
      refine ⟨f, s, fun _ => ?_⟩
      have l : (fun k : x.tide.Late => b.hmat _ _ (u k.2)) = line i :=
        funext fun k => eq k.2
      exact l ▸ a
    · exact ⟨0, x.east.bench.s.supports_zero .., fun p => (ok p).elim⟩
  obtain ⟨f, a⟩ := x.y.eventually_exists.mp pick
  exact ⟨f, a.mono (fun _ h => h.1),
    swing (h.internScope m) P.X B.X f line (a.mono fun _ h => h.2)⟩

theorem daily (g : lock.Flight w b) (F : Fuel q j r D b) (z : Chart x) :
    Projector.Daily (x.late.lot x.tide.late z.p.F z.m.late)
      (Battery.radiant w) (fun _ => berth s x.seed)
      P.lookout B.lookout c.portLine (c.starboard w) where
  pair := .of_forall fun k =>
    ⟨_, _, (c.atLate k).sun (F.laws k.2.1), rfl⟩
  supports_f := lock.reserve.inlet.support lock.port
  supports_g := lock.reserve.inlet.support (lock.starboard g.loaded)

end Plan.Burn.Locker.Flight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
