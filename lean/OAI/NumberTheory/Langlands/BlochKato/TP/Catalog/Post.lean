module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Panels.Input
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PoleChart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.MapPad
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Aspect

/-!
# Plate bounds on ribbons from the posted promise
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad ED
variable {Q R : Type} [AddCommGroup Q] [Lattice Q] [Module ℝ Q] [Poles Q]
  [IsOrderedAddMonoid Q] [PosSMulMono ℝ Q]
  [CommRing R]
  {w : Widths} {B : Budget R (Cost Q)}
  {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]

local notation "A'" => Chart.ofPoles Q

theorem plate_of_ribbon (hx : Excellent A' w B E)
    (i : Bool ↪ ℕ) {I : Band} {s d : Cost Q} (hi : I.Pos)
    (hf : (A').Flat w (row i) s) (hz : ∀ j, (A').gw (.inl (i j)) d = 0) :
    Plate E (fun p => B.ribbon I s (d + seat i p)) ((A').rate w I (row i) s d) where
  nonneg := (A').rate_nonneg w hi ..
  meet p q := by rw [seat_inf, add_inf, B.ribbon_inf hx.radial.closed]
  compact p := (B.ribbon_tidy E hi ..).compact
  size p := by
    have hz' : (Aspect.ribbon A' w I s).Zeroed (row i) d := by
      intro t ht
      obtain ⟨j,rfl⟩ := (mem_row i).mp ht
      exact hz j
    have hl := (Aspect.ribbon_valid A' w hi s).vol_row hf hz' p
    rw [Aspect.ribbon_vol, ← hx.mass hi] at hl
    rw [Poles.vol, finprod_eq_prod_of_fintype, mul_comm]
    change _ = ENNReal.ofReal ((Aspect.ribbon A' w I s).rest (row i) d *
      ∏ j, max ((A').width (p j)) 0)
    rw [← hl]
    exact (ENNReal.ofReal_toReal (B.ribbon_tidy E hi ..).finite).symm

variable {P D V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
  [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
  [Algebra K0 R] [Division] [TorsionData]

theorem panels_of_post {A : Chart P} {g : P →ₗ[ℝ] Q} {c : Catalog D P}
    {h : V → ℝ} {m : ℕ → V → Mark R} {μ : MixedRate D V}
    (hx : Excellent A' w B E) (hg : A.Respects g A')
    (hp : ∀ i : Bool ↪ ℕ, c.Post μ g E A.H h (m ∘ i)
      (fun p => {x | x ∈ B.box (seat i p) ∧ B.Static x})) :
    c.Panels A w (restrictPole B hg) E h m μ := by
  intro i I s d hi hf hz
  rw [← hg.rate]
  simp only [restrictPole, B.along_ribbon _ _ hx.radial.closed, map_add, mapCost_seat]
  apply hp i (plate_of_ribbon hx i hi
    (fun t ht => (hg.wide w t s).trans (hf t ht))
    (fun j => (hg.gw _ d).trans (hz j)))
  rintro p q x ⟨hf',hs⟩ y hy
  rw [map_add, add_left_comm]
  exact B.static_mul_mem_ribbon hs hf' hy

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
