module

public import OAI.NumberTheory.EllipticRank.LEX.Cash
public import OAI.NumberTheory.EllipticRank.LEX.Tint
public import OAI.NumberTheory.EllipticRank.LEX.Glance
public import OAI.NumberTheory.RankCircuits.DeskTheory.Estate

/-! Cash spectral descent. -/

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

namespace Trace
open Config
variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {α : Type} {f : E.Ω → α}

open Spectrum

variable [WAPI]

lemma Mount.casts (h : τ.Mount c d X f) (e : Estate E.kit) : d.Casts f h.medal := by
  intro v
  have wx := e.watch h.echo.left v
  have wy := h.stock.watches (e.arena v)
  have wz := e.watch h.stock.promote v
  refine World.Carries.trans ?_
    ((h.book.carries wx wy).trans (wy.flight h.stock.promote.toStock wz))
  refine Sees.carries (e.watch d.reel_ready v) wx (g := id) (m := 0) ?_ ?_
  · refine .of_forall fun s => Reel.bare_grows Function.surjective_id ?_
    rw [pull_id,shift_zero]
    exact ⟨0,(add_zero _).symm⟩
  · exact funext fun z => h.uses.emb (d.emb (d.reel.port z))

theorem Good.mint_cast (g : τ.Good X) (e : Estate E.kit)
    (l : τ.Live X f) (o : Function.Surjective f) :
    ∀ᶠ d in E.charts, ∃ y, τ.Coin X f y ∧ d.Colors f y ∧ d.Casts f y :=
  (g.mount l o).mono fun _ ⟨_,h⟩ => ⟨_,h.coin,h.colors,h.casts e⟩

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
