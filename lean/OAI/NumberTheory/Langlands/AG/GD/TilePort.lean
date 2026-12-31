module

public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.Cup.Port
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tiled actions have full port
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open LinearAlgebra.Langlands

open Set Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable [ChartedAPI k]

/-- A tile line has a stroke (after scaling) on any port test:
factor through the stable closed hull of the generic point. -/
lemma Tile.shade_test {r : G.lineR} (h : G.Tile r) (b : G.TileBase)
    {f : Y ⟶ X} (F : H.Map G f) (hy : Charted Y) {y : Y.Pt}
    (d : Dense ({y} : Set Y.Pt)) :
    ∃ U, y ∈ U ∧ EPicR.Shade (linePull F r) U := by
  let S := G.hull {ptMap f y}
  have cs : IsClosed S := G.isClosed_hull _
  have cart := b.cart_red (G.stable_hull _) cs.isLocallyClosed
  have closed := b.obj.red_closed cs
  have range : Set.range (ptMap f) ⊆ S := by
    rintro _ ⟨x, rfl⟩
    have hy : {y} ⊆ ptMap f ⁻¹' S := singleton_subset_iff.mpr (G.mem_hull_singleton _)
    exact closure_minimal hy (cs.preimage (continuous_ptMap f)) (d x)
  obtain ⟨g, e⟩ := hy.reduced.exists_red_lift f range
  obtain ⟨V, ve⟩ := cart.factor F g e
  have prin : (G.red S).PrincipalPoint (ptMap g y) := by
    apply cart.principal_closed closed
    rw [← ptMap_comp, e, range_red]

  obtain ⟨U, hu, patch⟩ :=
    h.test _ cart (b.obj.red cs.isLocallyClosed) closed _ prin
  refine ⟨ptMap g ⁻¹' U, hu, ?_⟩
  have eq : linePull (V.trans (G.redMap S)) = linePull F := pull_eq _ _ e ve
  rw [← eq, linePull_trans]
  exact patch.shade.pull V

lemma Tile.mem_port {r : G.lineR} (h : G.Tile r) (b : G.TileBase) :
    r ∈ Cup.port G := by
  apply Cup.mem_port_of_stroke
  intro Y H f F hy y d
  obtain ⟨_, hy, n, hn, _, he, L, rfl, s, hs, rfl⟩ := h.shade_test b F hy d
  let D : Cup.Stroke H := ⟨L, s, hs⟩
  refine ⟨D, n, D.notMem_zeros.mpr hy, Nat.cast_ne_zero.mpr hn.ne', ?_⟩
  have e : n • linePull F r = D.cl := he
  rw [Nat.cast_smul_eq_nsmul, e, sub_self]
  exact Submodule.zero_mem _

variable [TileAPI k]

lemma Tiled.mem_port (t : G.Tiled) (b : G.TileBase) (x : G.lineR) :
    x ∈ Cup.port G := by
  induction x using RealCoeff.inductionOn with
  | add => exact Submodule.add_mem _ ‹_› ‹_›
  | smul => exact Submodule.smul_mem _ _ ‹_›
  | of' a =>
    obtain ⟨r, hr⟩ := t
    have hp := TileAPI.positive hr b
    obtain ⟨c, _, hc⟩ := hp (RealCoeff.of a)
    obtain ⟨q, hq⟩ := exists_rat_gt c
    have ht : G.Tile ((q : ℝ) • r + RealCoeff.of a) := by
      apply TileAPI.of_positive hr.tiled b _ (PointedCone.absorb_strict hp hc hq)
      rw [Rat.cast_smul_eq_qsmul]
      exact (hr.rational.smul q).add (RealCoeff.rational_of _)
    simpa using (Cup.port G).sub_mem (ht.mem_port b)
      ((Cup.port G).smul_mem (q : ℝ) (hr.mem_port b))

lemma Tiled.port_eq_top (t : G.Tiled) (b : G.TileBase) : Cup.port G = ⊤ :=
  top_unique (fun x _ => t.mem_port b x)

end OAI.NumberTheory.Langlands.AG.GD
