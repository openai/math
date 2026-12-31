module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Sword
public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Edge.Helm
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Edge.ColumnKit
import OAI.NumberTheory.Langlands.MassBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open _root_.CategoryTheory DG
open scoped Ac


open Edge

-- Conversion of post-functors
set_option backward.isDefEq.lazyProjDelta false in
theorem swordAPI [_root_.OAI.NumberTheory.Langlands.LatticeModifications.MintLaw] [Probe.ComparisonAPI] [Probe.SubLine.PatchAPI.{0}] :
    SwordAPI where
  equalizes _ _ {A B} _ _ {Λ I J U V Ω X Y} _ _ _ {g core P ι} _ {d} s := by
    intro x y hx hy hs
    obtain ⟨E, _, _, _, p, u, _, px, py⟩ := hs
    obtain ⟨a⟩ := etch u

    let W := charge (Probe.cat ℚ d (Db E)).triCat (fun l =>
      (glint _ (a.mark l)).app s.W ≫ (beam _ a.t).map (s.u l))
    obtain ⟨r, h⟩ := labor_const s.upper W s.complete
    have one v (fix : Fixed core v) (proj : g.Projects p u v) :
        s.scale * P.price.mass (P.cone v) = r := by
      obtain ⟨q, b, i, hq, edge⟩ := match_line a s.dilute proj
      have sq : Nonempty ((beam _ b.t).obj W ≅ s.test.obj (P.cone v)) :=
        cast_column (D := (Probe.cat ℚ d (Db X.C)).triCat)
          (b.t.post _).exact s.exact (spiral _ i)
          s.u (fun l => (P.u l).untri)
          (fun l => (glint _ (a.mark l)).app s.W) (fun l => (P.play (v l)).untri)
          s.fromW s.fromSink s.square
          (fun l => Edge.read _ _ s.tag _ edge (s.spells v fix l))
      rw [← s.mass, ← Price.mass_iso _ sq.some]
      exact h q hq b
    exact mul_left_cancel₀ s.pos.ne' ((one x hx px).trans (one y hy py).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
