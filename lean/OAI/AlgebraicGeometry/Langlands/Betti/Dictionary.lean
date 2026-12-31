module

public import OAI.AlgebraicGeometry.Langlands.Betti.Window
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Weight
import OAI.AlgebraicGeometry.Langlands.Betti.Glue
import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Bands

/-!
# Coordinate characterization of Betti forms

Auxiliary, for verifying statement fidelity.

On a complex manifold (in the sense: space with patches as used here),
forms correspond bijectively to compatible smooth coordinate data on
an atlas; and bidegree constraints can be tested in these coordinates.
-/

public section
namespace OAI.AlgebraicGeometry.Langlands.Betti.Dictionary

open Filter
open scoped Topology ContDiff

variable {X : Type} [TopologicalSpace X] [PlotSpace X]
  {ι : Type} {n : ι → ℕ}
  (e : (i : ι) → Patch X (n i)) (hc : ∀ x, ∃ i, x ∈ (e i).target)

include hc

/-- Injectivity. -/
theorem ext (a b : Form X)
    (h : ∀ i z, z ∈ (e i).source → a.ev (e i) z = b.ev (e i) z) :
    a = b := by
  apply Form.eq_of_agree
  intro x
  obtain ⟨i, hx⟩ := hc x
  exact (Form.agree_patch hx).mpr (h i _ ((e i).map_target hx))

/-- Coordinate data (ignoring values off patch domains) induce a form
iff they are smooth and transform correctly on overlaps. -/
theorem coord (a : (i : ι) → V (n i) → Blade (n i)) :
    (∃ b : Form X, ∀ i z, z ∈ (e i).source → b.ev (e i) z = a i z) ↔
    (∀ i z, z ∈ (e i).source → ContDiffAt ℝ ∞ (a i) z) ∧
    (∀ i j z, z ∈ (e i).source → e i z ∈ (e j).target →
      a i z = Blade.pull (fderiv ℝ ((e j).symm ∘ e i) z) (a j ((e j).symm (e i z)))) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun i z hz => ?_, fun i j z hz hx => ?_⟩
    · apply (b.cd ((e i).plot hz)).congr_of_eventuallyEq
      filter_upwards [(e i).open_source.mem_nhds hz] with _ hy
      exact (hb i _ hy).symm
    · rw [← hb _ _ hz, ← hb _ _ ((e j).map_target hx)]
      exact b.patch ((e i).plot hz) hx
  rintro ⟨ha, hw⟩
  let c (i) : Raw X := Raw.pull (e i).symm (Raw.chart (a i))
  have cr (i x) (hx : x ∈ (e i).target) : (c i).Regular x :=
    (Raw.regular_chart (ha i _ ((e i).map_target hx))).pull ((e i).holoAt_symm hx)
  have ce (i j z) (hz : z ∈ (e i).source) (hx : e i z ∈ (e j).target) :
      c j _ (e i) z = a i z :=
    (hw i j z hz hx).symm
  have ca (i j x) (hi : x ∈ (e i).target) (hj : x ∈ (e j).target) :
      (c i).Agree (c j) x := by
    rw [Raw.agree_patch (cr i x hi) (cr j x hj) hi]
    have hz := (e i).map_target hi
    rw [ce i i _ hz ((e i).map_source hz), ce i j _ hz (by rwa [(e i).right_inv hi])]
  obtain ⟨b, hb⟩ := Raw.glue c (fun i => (e i).open_target) hc cr ca
  refine ⟨b, fun i z hz => ?_⟩
  have hx := (e i).map_source hz
  exact (hb i _ hx rfl ((e i).plot hz)).trans (ce i i z hz hx)

/-- Test arbitrary bidegree constraints in coordinates. -/
theorem band (a : Form X) (P : ℕ → ℕ → Prop) :
    a ∈ Form.band X P ↔
      ∀ i z, z ∈ (e i).source → a.ev (e i) z ∈ Blade.band _ P := by
  refine ⟨fun h i _ hz => h ((e i).plot hz), fun h m p z hp => ?_⟩
  obtain ⟨i, hi⟩ := hc (p z)
  have hd := (((e i).holoAt_symm hi).plot hp).analyticAt.differentiableAt
  rw [a.patch hp hi, hd.fderiv_restrictScalars ℝ]
  exact Blade.pull_mem_band (h i _ ((e i).map_target hi)) _

end OAI.AlgebraicGeometry.Langlands.Betti.Dictionary
