module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.PGKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cache.Flight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.License

/-!
# PG kit for the Era patron
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure

open Filter LatticeModifications Icarus Icarus.Atlas Icarus.Atlas.Cache

set_option backward.isDefEq.lazyProjDelta false

theorem pgKit [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [JacketKit] [Horizon] : PGKit := by
  constructor
  intro F _ _ B _ I J U V x k n T z f
  let sponsor : z.Patron f := {
    grown := z.guest_grown
    accepts := fun {a b} {c} g p =>
      ∃ m : MailD n T c a b, issueD m = p ∧ z.Sold (edge g) m ∧
        ∀ᶠ j in V.f, (m j).Sound (z.caps c j) (x.dye c j) ∧ (m j).Money
    sells := by
      intro c a b g
      obtain ⟨m,s,p⟩ := z.sell (edge g) (paid_index g) c
      exact ⟨_,m,rfl,s,p⟩
    written := by
      rintro c a b g _ ⟨m,rfl,s,p⟩
      have l := z.issueD_legal g m p
      exact ⟨l.1,l.2,m,⟨paid_index g,s,p.mono fun _ h => h.1⟩,
        Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩ }
  refine ⟨sponsor,?_⟩
  rintro c d ρ hc e a b g _ ⟨m,rfl,s,p⟩
  have h : ∃ q : MailD n T d a b, ∀ j, z.Flight ρ hc j (congrFun e j)
      (g := a.val.grade (x.b.base j)) (h := b.val.grade (x.b.base j)) (m j) (q j) := by
    apply Classical.axiomOfChoice
    exact fun j => z.forward ρ hc j (congrFun e j) _
  obtain ⟨q,h⟩ := h
  refine ⟨q,?_,z.move _ ρ s ?_,?_⟩
  · symm
    exact congrArg₂ Postmark.mk (funext fun j => (h j).peg) (funext fun j => (h j).num)
  · exact .of_forall fun j => ⟨(h j).roof,(h j).mail⟩
  · exact p.mono fun j hs => ⟨(h j).sound hs.1,(h j).money hs.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure
