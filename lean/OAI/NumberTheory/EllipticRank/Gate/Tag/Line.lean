module
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Link

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Stage
variable (t : Stage)

abbrev Page (r) := t.RowLabel r × t.stock.slot

abbrev block (i : t.RowLabel r) (l : t.stock.slot) :
    (t.Pair r).Label →+ (t.Lane → t.R) where
  toFun x a := t.pitch r (a := t.Pair r) i (t.line r l a) x
  map_zero' := by funext a; cases a <;> rfl
  map_add' _ _ := by funext a; cases a <;> rfl

/-- View register pair as blocks of lanes. -/
abbrev pages (r) : (t.Pair r).Label ≃ (t.Page r → t.Lane → t.R) where
  toFun x p := t.block p.1 p.2 x
  invFun f i := (fun z => ⟨f (i,z.1) (.inl z.2)⟩,fun z => ⟨f (i,z.1) (.inr z.2)⟩)
  left_inv _ := rfl
  right_inv _ := by funext _ a; cases a <;> rfl

lemma line_cell (l a) : (t.Pair r).cell (t.line r l a) = t.stock.color l :=
  by cases a <;> rfl

lemma line_cover (z : (t.Pair r).slot) : ∃ l a, t.line r l a = z := by
  rcases z with (⟨l,a⟩|⟨l,a⟩)
  · exact ⟨l,.inl a,rfl⟩
  · exact ⟨l,.inr a,rfl⟩

abbrev area (i : t.RowLabel r) (l : t.stock.slot) := t.site i.2 (t.stock.color l)

end Stage
