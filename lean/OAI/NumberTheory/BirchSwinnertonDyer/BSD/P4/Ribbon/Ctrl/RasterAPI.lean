module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Tile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Raster


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Rays

lemma approx_grid {C : Context} {I : Type} {b : Budget I} {X : I → Ribbon} {j : I → ℝ}
    (hx : Ribbon.Ctrl C b.u X) (pair : ∀ i, (X i).leaves = {j i})
    (solo : ∀ i, (X i).axes C ⊆ (X i).star.face)
    (scalar : ∀ i, (X i).coeff = 1)
    {p : I → Nat.Primes} (hp : ∀ i, (X i).ShortAt (p i))
    (small : ExpLin b.u (fun i => ((p i).val : ℝ)))
    {k l} (hk : ExpLin b.u k) (hl : ExpLin b.u l)
    {g : I → Time.Ticks} (loss : ExpLin b.u (fun i => (g i).loss))
    {s : I → Times} (hs : ∀ i, IsSector (X i).star.face (s i))
    (eq : ∀ i, ∃ z : Set ℤ, ∀ t ∈ (X i).times, t ∈ s i ↔ (g i).bin (t (j i) - t (X i).star.root) ∈ z)
    {R} (pr : ExpLin b.u R) :
    ∃ c f, C.R.plot.Good b (VP.matrices f) ∧
      ∀ i, dist (f i) (((hx.valid i).bandPrism (hp i) (k i) (l i)).cut (s i)) ≤
        Real.exp (c * b.u i - 2 * |R i| / 3) := by
  exact raster hx pair solo scalar hp small hk hl loss hs eq pr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl
