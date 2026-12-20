module
public import OAI.NumberTheory.EllipticRank.Low.Curtain
public import OAI.NumberTheory.RankCircuits.Rectangle.Solvent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Booth

variable (b : Booth) {a c : b.W}

theorem warm : b.H.Wealth := inferInstance

variable {I : NSA.Obj.{3}} {A : I → b.W} {u : ∀ i, b.C.Zone (A i)}

theorem penalty_ht' (h : Petit A) (k : Richly u) :
    Penalty (fun i => b.ht (u i)) := by
  obtain ⟨_,g,A',hA,rfl⟩ := h.factor
  exact b.penalty_ht _ _ (rich_zone_iff.mp k).2 (by is_internal) hA

theorem rich_red' {p : I → b.P} (h : Petit A) (k : Richly u) (hp : Petit p) :
    Richly (fun i => b.red (p i) (u i)) := by
  refine rich_zone_iff.mpr ⟨h,?_⟩
  have : ∃ P : Probe, ∃ g : I ⟶ᵢ P, ∃ A' : P → b.W, ∃ p' : P → b.P,
      Legal A' ∧ Legal p' ∧ (A = fun i => A' (g i)) ∧ p = fun i => p' (g i) :=
    let ⟨_,f,g,e⟩ := (h.small.and hp.small).factor
    ⟨_,g,_,_,(h.pull f).legal,(hp.pull f).legal,
      funext fun i => (eq_of_heq (e i).1).symm, funext fun i => (eq_of_heq (e i).2).symm⟩
  obtain ⟨_,_,_,_,hA,lp,rfl,rfl⟩ := this
  exact b.rich_red _ _ _ (by is_internal) hA lp (rich_zone_iff.mp k).2

end Booth

open OAI.NumberTheory.RankCircuits.Square

/-- Low station existence, with portals and preservation laws. -/
theorem solve {z : Plates false} {r : Scope z.toParams} (a : Ask z r) :
    ∃ o : Outcome a, o.b.out.Solvent :=
  ⟨a.win, {
    stock := inferInstanceAs a.b.C.FullStock
    warm := a.b.warm
    height := a.b.penalty_ht'
    red₂ := a.b.rich_red'
  }⟩
