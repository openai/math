module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Stage
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.SmoothDef

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace Play
variable {E : Curve} {g : ℕ}

/-- Estimates on prices of bins of small simplices. -/
structure BinPrices (s : Play E g) : Prop where
  bin {c} (hc : s.Legal c) (b : Fin s.n) (z : ℝ) :
    len (⨆ t : Fin (grids g s.n), s.hit z (s.card c b t)) = s.price z
  price_pos : 0 < s.price 0
  price_low : s.q * T g s.n ^ 2 / s.n ^ 10 ≤ s.price 0
  ratio {z} (hz : Window s.n z) :
    |s.price z / s.price 0 - Real.exp (-z)| ≤ 1 / N s.n
  lower {z} (hz : Window s.n z) :
    Real.exp (-(T g s.n ^ 2) / 2) / T g s.n ^ 2 ≤ s.price z

/-- Test estimates at restriction to peak. -/
structure HitOrders (s : Play E g) (todo : Finset (Axis g))
    (deck : Finset (Cluster E g)) (z : ℝ) : Prop where
  tail (f : s.A.X) {x : ℝ} (hx : -(s.n:ℝ) ≤ x) (hf : InCap x s.n f) :
    gap (anchor x) (restr (s.peak deck z) (s.H f)) ≤ s.weight todo / N s.n
  order (f h : s.A.X)
      (hf : InCap (-(s.n:ℝ)) s.n f) (hh : InCap (-(s.n:ℝ)) s.n h)
      (split : Split f) (le : f ≤ h) :
    gap (restr (s.peak deck z) (s.H f)) (restr (s.peak deck z) (s.H h)) ≤
      s.weight todo / N s.n

end Play

class Bins : Prop where
  bounds {E : Curve} {g} (s : Play E g) (ready : s.Ready) : s.BinPrices

class Orders : Prop where
  hits {E : Curve} {g} (s : Play E g) (ready : s.Ready) {todo deck z}
    (use : s.Usable todo deck) (hz : Window s.n z) : s.HitOrders todo deck z

/-- Step discount factor; absorbs errors from coefficient and shifted threshold. -/
def discount (n : ℕ) : ℝ := 1 - 1 / Real.sqrt n

/-- Smoothed bound via advancing panels. -/
class Advance : Prop where
  bound {E : Curve} {g} (s : Play E g) (ready : s.Ready)
      (β : Axis g → ℝ) (hβ : ∀ i, β i ∈ Set.Icc (1 / (s.n:ℝ)) (2 * s.n))
      (p : s.Panel) (route : s.Route β p)
      (b : ℕ) (hb : 0 < b) (hb' : (b:ℝ) ≤ Real.log s.n)
      (z : ℝ) (hz : |z| ≤ Real.log s.n) (u : ℝ) (hu : 0 ≤ u) :
    discount s.n ^ p.todo.card * smooth b p.todo.card (fun t => s.watch p t u) z ≤
      Real.exp (-z) * (1 - Cube.moment 1 p.todo β u) + 1 / s.n

end OAI.NumberTheory.BSD.RADCOM.Find
