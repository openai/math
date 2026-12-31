module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.AmpleDefs
public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.GD.Discrete
public import OAI.NumberTheory.Langlands.AG.GD.Roof
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Factorization through a proper perfect-QP
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.GD
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

structure Refuge {f : X ⟶ Y} (a : Map G H f) where
  B : Space k
  pqp : PerfectQP B
  proper : UniversallyClosed (toPt B)
  r : Roof (discrete B) H
  zar : ZarSurj r.src
  via : X ⟶ r.U
  map : Map G r.gd via
  agrees : Nonempty (Transform (map.trans r.map) a)

namespace Refuge
variable {f : X ⟶ Y} {a : Map G H f}

def Polar (s : Refuge a) (L : ELine H) :=
  ∃ M : ELine (discrete s.B), Ample M.val ∧
    Nonempty ((M.pull s.r.forget).sheaf ≅ (L.pull s.r.map).sheaf)

end Refuge
end OAI.NumberTheory.Langlands.AG.GD
