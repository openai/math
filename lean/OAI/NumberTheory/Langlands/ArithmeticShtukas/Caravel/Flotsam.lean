module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan.Burn.Locker.Sextant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Sounding
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Fender

/-! # Vanishing chamber costs. Choose lights to protect a cast. -/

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

variable {z : Chart x} {a : x.Flag} {f : z.Fees}


namespace Plan.Burn

variable (c : Plan.Burn q j P B)

def flotsam (i : x.tide.Rows) : ℝ :=
  q.k / (x.slot i).1 * (c.row i).flaw

omit [Serre.Available] [Brew] in
theorem vanish : Tendsto c.flotsam x.tide.rows.f (𝓝 0) := by
  intro s hs
  change ∀ᶠ y in x.y.f, ∀ᶠ m in x.m.f, ∀ᶠ a in x.tide.a.f, ∀ᶠ n in x.n.f,
    c.flotsam ⟨y, m, a, n⟩ ∈ s
  refine .of_forall fun y => .of_forall fun m => ?_
  have h := (c.small ⟨y, m⟩).const_mul (q.k / (x.width m).1)
  rw [mul_zero] at h
  exact (h.eventually hs).mono fun _ p => .of_forall fun _ => p

end Plan.Burn

namespace Chart

theorem protect (L : z.Licensed h f a)
    (dock : Dock L.live f q.k)
    (vq : q.Valid)
    (F : Fuel q j r D b)
    {c : Plan.Burn q j P B} (lock : c.Locker)
    (bound : ∀ᶠ i in x.y.f, q.k * P.rank i ≤ q.M)
    (test : Cast L.live B) :
    ∃ w, lock.Flight w b ∧
      Protected q f test P c.portLine (c.starboard w) c.flotsam := by
  choose tiny ht fend using fun i =>
    fender (l := L.live) (c.row i) (lock.pocket i) (test.test i) vq
      (F.laws _) L.priced dock (L.wind.port _) (test.narrow i)
  obtain ⟨w, fly, fresh⟩ := lock.fly F
    (fun k => tiny (x.tide.fold k).1 (x.tide.fold k).2) (fun _ => ht _ _)
  refine ⟨w, fly, ?_⟩
  have event : ∀ᶠ (i : x.tide.Rows) in x.tide.rows.f, q.k * P.rank i.1 ≤ q.M := by
    change ∀ᶠ i in x.y.f, ∀ᶠ _ in x.m.f, ∀ᶠ _ in x.tide.a.f, ∀ᶠ _ in x.n.f, q.k * P.rank i ≤ q.M
    exact bound.mono fun _ p => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => p
  filter_upwards [event] with i price hl hr
  exact fend i (fun y => w (x.tide.scan i y)) (fun y => fresh (x.tide.scan i y)) price hl hr

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
