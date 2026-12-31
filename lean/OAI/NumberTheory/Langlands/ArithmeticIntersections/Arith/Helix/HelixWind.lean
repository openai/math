module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Helix.HelixCoil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ESquare.ESquareBack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFExact

/-!
# Returning via family of hull witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Helix

open scoped Swing
open Stalks Token Filter Function Set

variable {I : Type} {l : Filter I} {T : I → Arith}
  {R S : Arith} {m : Map R S}

private theorem bundleReflect {f : Map R S}
    {X : R.C} {Y : S.C} [IsBundle Y] (e : IsoA (f.c X) Y) : IsBundle X := by
  have h := IsBundle.of_iso e
  exact f.isBundle_of_c X

private theorem tiltPoint {W : Arith} {f : Map R S} {g : Map R W}
    (hf : f.Strong) (hg : g.Strong) (A : S.Bundle)
    {X} (e : IsoA (f.c X) A.obj) (x : ℝ) [IsBundle (g.c X)] :
    (Bundle.of (g.c X)).tiltSup [] x = A.tiltSup [] x := by
  have := bundleReflect e
  let B := Bundle.of X
  calc
    _ = (g.bundle B).tiltSup [] x :=
      (g.bundle B).tiltSup_iso (Bundle.of (g.c X)) (.refl _) [] x
    _ = (f.bundle B).tiltSup [] x := (hg B [] x).trans (hf B [] x).symm
    _ = _ := A.tiltSup_iso _ e.symm [] x

theorem Coil.wind [CountableInterFilter l] [IsDense R] [Trimmed R]
    (c : Coil l T S) (n : ∀ i, Map R (T i)) (h : ∀ i, (n i).seq (c.rise i) = m)
    (f : ∀ i, Map (T i) R) (hf : ∀ i, (f i).Strong)
    (back : point (fun i => (n i).cT) ⋙ₜ push .c f ≋ₜ constant l R.C) :
    Nonempty (ERet l m) := by
  obtain ⟨r⟩ := c.rooted .c
  obtain ⟨g⟩ := c.rooted .g
  have cell : (r.lift ⋙ₜ push .c f) ⋙ₜ eFiber l R ≋ₜ S.ηT ⋙ₜ g.lift ⋙ₜ push .g f := by
    have h : push .c f ⋙ₜ eFiber l R ≋ₜ axis l T ⋙ₜ push .g f := ⟨pushFiber f⟩
    exact (Swing.assoc ..).trans <| (h.pre r.lift).trans <| (Swing.assoc ..).symm.trans <|
      ((r.link g).post _).trans (Swing.assoc ..)
  obtain ⟨t⟩ := cell
  let q : ESquare l S R := {
    c := r.lift ⋙ₜ push .c f
    g := g.lift ⋙ₜ push .g f
    fiber := t
    exactC := r.exact.seq (exact_map fun i => (f i).exactC)
    exactG := g.exact.seq (exact_map fun i => (f i).exactG)
    rank P := by
      filter_upwards [iso_ae (g.via.app P)] with i ⟨e⟩
      exact ((f i).rank_eq _).trans (((c.rise i).rank_eq _).symm.trans (S.rank_iso e))
    deg X := by
      filter_upwards [iso_ae (r.via.app X)] with i ⟨e⟩
      exact ((f i).deg_eq _).trans (((c.rise i).deg_eq _).symm.trans (S.deg_iso e))
    bundle X _ := by
      filter_upwards [iso_ae (r.via.app X)] with i ⟨e⟩
      have : IsBundle (r.lift X i) := bundleReflect (f := c.rise i) (Y := X) e
      exact (f i).isBundle (X := r.lift X i)
    tilt A x := by
      filter_upwards [iso_ae (r.via.app A.obj)] with i ⟨e⟩
      intro _
      exact tiltPoint (c.strong i) (hf i) A e x
  }
  have j : m.cT ⋙ₜ r.lift ⋙ₜ push .c f ≋ₜ constant l R.C :=
    (Swing.assoc ..).symm.trans (((r.pre n h).symm.post _).trans back)
  obtain ⟨u⟩ := j
  exact q.returned u

end Helix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
