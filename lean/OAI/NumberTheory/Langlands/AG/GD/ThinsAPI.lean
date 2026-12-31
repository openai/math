module

public import OAI.NumberTheory.Langlands.AG.GD.Thins
public import OAI.NumberTheory.Langlands.AG.GD.Floor

/-! # Extension of generation (interface) -/

public section
namespace OAI.NumberTheory.Langlands.AG.GD

class ThinsAPI (k : Type) [Field k] : Prop where
  thins {X : Space k} {G : GD X} (h : G.Floor)
    {s} (hc : IsClosed s) (hs : G.Stable s) : G.Thins s

alias Floor.thins := ThinsAPI.thins

end OAI.NumberTheory.Langlands.AG.GD
