module

public import OAI.NumberTheory.EllipticRank.LEX.Roster

/-! Specifications of cash outputs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

/-- Read-only price of cold taps on a reel, in arena units. -/
def tariff (E : Env) {Ω α} [Finite Ω] [Nonempty Ω] (x : Reel E.C Ω α)
    (T : Exact α) : ℝ :=
  x.price .cold (manifest _ _ (T.dil E.D)) / E.Z

namespace Trace

variable {α : Type}

/-- A port onto an ordinary station, priced out of the arena.
Rate fully preserved and no cold tariff increases, including with spectators.
Spent height includes earnings at any selected places. -/
structure Coin (τ : E.Trace) (X : Exact E.Ω)
    (f : E.Ω → α) (d : Station E.C α) : Prop where
  frame : τ.Good X
  live : τ.Live X f
  rate : E.rate d = τ.H X f
  bound (T : Exact α) :
    E.tariff d.reel T ≤ τ.p (X.stamp 0 + T.pull f)
  joint (z : Ctx E.flow) (r : E.Roster z) (dis : Disjoint τ.roots r.roots)
      (T : Exact (α × z.Ω)) :
    E.tariff (d.reel.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).p (X.stamp 0 + tap r.vec + T.pull (fun u => (f u, r.vec u)))
  height (s : Finset E.Place) :
    E.ht d + wt E.K * (∑ v ∈ s, τ.earned v) ≤ ∑ r ∈ τ.roots, r.ht

end Trace

/-- Cold-price descent from a specified raw product
(as a result, carries sector types). -/
structure Chart.Colors (c : E.Chart) {α : Type} (f : E.Ω → α) (d : Station E.C α) : Prop where
  uses : Uses c f
  cold {T : Config E.S E.K α} (g : T.Good) :
    d.reel.price .cold T ≤
      (Kit.rig c.ctx 0).price .cold (Config.pull (f ∘ c.emb) T)

/-- Restrict signal to its range. -/
abbrev wrap {α : Type} (f : E.Ω → α) (ω : E.Ω) : Set.range f :=
  ⟨f ω, ω, rfl⟩

lemma wrap_onto {α : Type} (f : E.Ω → α) : Function.Surjective (wrap f) :=
  by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩

end Env
end OAI.NumberTheory.EllipticRank.LEX
