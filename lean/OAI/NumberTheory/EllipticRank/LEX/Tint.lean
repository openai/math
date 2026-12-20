module

public import OAI.NumberTheory.EllipticRank.LEX.Coin

/-! Spectrum-carrying option on cash outputs. -/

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

/-- Raw spectral source. -/
abbrev Chart.gallery (c : E.Chart) : Desk E.P c.ctx.Ω :=
  E.kit.box (Kit.rig_ready c.ctx).box

/-- Datum visible in the raw spectral source is carried to this station. -/
def Chart.Casts (c : E.Chart) {α : Type} (f : E.Ω → α) (d : Station E.C α) : Prop :=
  c.gallery.Carries (f ∘ c.emb) (E.kit.box d) id

namespace Chart
variable {α β : Type}

/-- Optional: also carry a second datum to an intermediate station,
where it vanishes spectrally. -/
def Tints (c : E.Chart) (f : E.Ω → α) (ghost : E.Ω → β)
    (d : Station E.C α) : Prop :=
  let pair := fun x => (f x, ghost x)
  ∃ j : Station E.C (Set.range pair), c.Casts (wrap pair) j ∧
    (E.kit.box j).Vanish (fun b => b.val.2) ∧
    (E.kit.box j).Carries (fun b => b.val.1) (E.kit.box d) id

end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
