module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Load
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Plot and comparison of packet actions

For the flight estimates: on a slice, lift bounds, plots and comparisons
to the packet action. Here we assume only hypotheses on values
(in the box for the input; on modes for the symbol). Use the definition
of `cpOp`: hear the coefficients, apply the symbol and sum over the band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance
open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise
open scoped Accelerate FastAdditive

variable [Epoch] [Ladder]
variable {A E F : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Join A E F] [Join.OK A E F]

variable {b b' : ℋ Birth} {t t' : ℋ ℝ} {x : ℋ (X 3)}

open Packet.Net Scale Gauge

-- begin internal

omit [Epoch] [Ladder] in
private theorem dom_join {x : ℋ A} {y : ℋ E} {a b : ℋ ℝ}
    (hx : K.g.Dom x a) (hy : K.g.Dom y b) : K.g.Dom (Join.m x y) (a * b) := by
  simp only [← Join.map_apply]
  exact hx.bilinear hy (Join.map.bilinearRestrictScalars ℝ)

private theorem band_modt {p : ℋ Parcel} (hp : Shape p) :
    K.Modt (p.band.card : ℋ ℝ) := by
  have hr : K.Modt rad := (K.pow_mag _).bd.modt
  dominance only [hr, hp.band_size]

-- end internal

/-- Like `Packed.cp_bound`, needing just a box bound rather than packing.
Important for the a priori estimates. -/
theorem cp_box {a : ℋ (Z3 → A)} {f : ℋ (X 3 → E)} {M N : ℋ ℝ}
    (hp : Shape b.parcel)
    (ha : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      K.g.Dom (a (b.pos t x, b.freq t (Net.eta k))) N)
    (hf : ∀ y : ℋ (X 3), Ev (y ∈ b.parcel.box) → K.g.Dom (f y) M) :
    K.g.Dom (cpOp b t a f x) (N * (M * H.val ^ 18)) := /-impl-/ by
  unfold cpOp
  refine (Dom.hsum_card (w := 1 * (N * (M / rad^3))) ?_).trans ?_
  · intro k hk
    exact (PO.dom_plane k x).smul (dom_join (ha k hk) (hp.hear_bound hf k))
  · dominance only [hp.band_size]

theorem hear_plot {p : ℋ Parcel} (hp : Shape p)
    {f : ℋ (ℝ → X 3 → E)}
    (hf : ∀ y : ℋ (X 3), Ev (y ∈ p.box) → K.Plot .arc (fun s => f s y)) (k : ℋ Key) :
    K.Plot .arc (fun s => p.hear (f s) k) := /-impl-/ by
  -- By linearity: control combinations by the box estimate.
  apply PowerBall.Plot.normed
  apply PowerBall.plot_of_control (.ev fun y => y ∈ p.box) (fun y s => f s y) hf
  intro b
  refine ⟨b, fun n t r _ _ h => ?_⟩
  let L : ℋ ((X 3 → E) →ₗ[ℝ] E) := (PO.ear p k).restrictScalars ℝ
  change K.Bd b (∑ i, r i • L (f (t i)))
  simp only [← map_smul, ← map_sum]
  exact Bd.of_dom (hp.hear_dom (fun y hy => by
    simpa only [Finset.sum_apply, Pi.smul_apply] using (h y hy).dom) k)

theorem cp_plot {a : ℋ (ℝ → Z3 → A)} {f : ℋ (ℝ → X 3 → E)}
    (hp : Shape b.parcel)
    (ha : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      K.Plot .arc (fun s => a s (b.pos t x, b.freq t (Net.eta k))))
    (hf : ∀ y : ℋ (X 3), Ev (y ∈ b.parcel.box) →
      K.Plot .arc (fun s => f s y)) :
    K.Plot .arc (fun s => cpOp b t (a s) (f s) x) := /-impl-/ by
  simp only [cpOp, ← Join.map_apply]
  obtain ⟨_, hc⟩ := band_modt hp
  apply Plot.hsum hc
  intro k hk
  exact (Plot.const_bd (Bd.zero_iff.mpr (PO.dom_plane k x))).smul
    ((ha k hk).bilin (hear_plot hp hf k) (Join.map.bilinearRestrictScalars ℝ))

-- begin internal

omit [Epoch] [Ladder] in
private theorem glue_null {c : ℋ ℂ} {x x' : ℋ A} {y y' : ℋ E}
    (hc : K.Modt c) (hx : K.Modt x ∧ K.Negl (x - x'))
    (hy : K.Modt y) (hy' : K.Negl (y - y')) :
    K.Negl (c • (Join.m x y - Join.m x' y')) := by
  have d (u : ℋ A) (v : ℋ E) : K.g.Dom (Join.m u v) (‖u‖ * ‖v‖) :=
    dom_join .self_norm .self_norm
  have hx' : K.Modt x' := by simpa only [sub_sub_cancel] using hx.1.sub hx.2.modt
  have h₁ : K.Negl (Join.m (x - x') y) := by dominance only [d (x - x') y, hx.2, hy]
  have h₂ : K.Negl (Join.m x' (y - y')) := by dominance only [d x' (y - y'), hx', hy']
  have h : K.Negl (Join.m x y - Join.m x' y') := by
    simpa only [Join.m_sub_left, Join.m_sub_right, sub_add_sub_cancel] using h₁.add h₂
  dominance only [hc, h]

-- end internal

/-- Agreeing symbol at corresponding modes and agreeing data in box. -/
theorem cp_cmp {a a' : ℋ (Z3 → A)} {f f' : ℋ (X 3 → E)}
    (hp : Shape b.parcel) (he : Ev (b.parcel = b'.parcel))
    (ha : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      let z : ℋ Z3 := (b.pos t x, b.freq t (Net.eta k))
      K.Modt (a z) ∧ K.Negl (a z - a' (b'.pos t' x, b'.freq t' (Net.eta k))))
    (hf : ∀ y : ℋ (X 3), Ev (y ∈ b.parcel.box) → K.Modt (f y) ∧ K.Negl (f y - f' y)) :
    K.Modt (cpOp b t a f x) ∧ K.Negl (cpOp b t a f x - cpOp b' t' a' f' x) := /-impl-/ by
  -- We'll read off moderateness from the plot results (on constant arcs).
  have hz : K.PlotDom .arc 0 := Bd.zero
  constructor
  · exact (cp_plot (a := fun _ => a) (f := fun _ => f) hp
      (fun k hk => .const (ha k hk).1)
      (fun y hy => .const (hf y hy).1)).modt hz
  let q : ℋ (Key → F) := fun k =>
    Net.plane k x •
      (Join.m (a (b.pos t x, b.freq t (eta k))) (b.parcel.hear f k) -
       Join.m (a' (b'.pos t' x, b'.freq t' (eta k))) (b.parcel.hear f' k))
  refine (Negl.hsum (f := q) (band_modt hp) ?_).congr ?_
  · intro k hk
    apply glue_null (Bd.zero_iff.mpr (PO.dom_plane k x)).modt (ha k hk)
    · exact (hear_plot (f := fun _ => f) hp (fun y hy => .const (hf y hy).1) k).modt hz
    · exact fun r => Bd.of_dom (hp.hear_sub (fun y hy => ((hf y hy).2 r).dom) k)
  · evt [he]
    simp only [q, smul_sub, Finset.sum_sub_distrib, cpOp, he]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
