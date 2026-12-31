module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Medal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Journey
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.AcReassociation

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Polished medals
-/

namespace Gate

open scoped Ac
variable {A B C D : Ac.{0}} [Tensor A] [Tensor B] [Tensor C] [Tensor D]
  {S T U V : Store.{0}}
  {W : Stock A S} {X : Stock B T} {Y : Stock C U} {Z : Stock D V}

theorem ext {g g' : Gate W X} (hj : g.j = g'.j) (h : HEq (@Gate.map _ _ _ _ _ _ _ _ g)
    (@Gate.map _ _ _ _ _ _ _ _ g')) : g = g' := by
  obtain ⟨j,e⟩ := g
  obtain ⟨j',e'⟩ := g'
  change j = j' at hj
  subst j'
  congr 1
  apply Stock.Fuse.ext
  exact eq_of_heq h

theorem seq_assoc (a : Gate W X) (b : Gate X Y) (c : Gate Y Z) :
    (a.seq b).seq c = a.seq (b.seq c) :=
  ext (TFun.seq_assoc _ _ _) (by rfl)

variable (g : Gate W X)

theorem send_seq (f e : Shelf W) :
    g.send (f ≫ₐ e) = g.send f ≫ₐ g.send e := by
  apply (X.F.map_isIso g.j.unit.hom_isIso).cancel_right.mp
  rw [send_unit,map_seq,Mor.seq_assoc,send_unit,raₐ% send_unit]

theorem send_aid : g.send (aid _) = aid _ := by
  apply (X.F.map_isIso g.j.unit.hom_isIso).cancel_right.mp
  rw [send_unit,map_aid,Mor.seq_aid,Mor.aid_seq]

theorem same {Λ : Type} {f e : Λ → Shelf W} (h : (wrap f).Same (wrap e)) :
    (wrap (g.send ∘ f)).Same (wrap (g.send ∘ e)) := by
  obtain ⟨i,h⟩ := h
  have h₁ : g.send i.hom ≫ₐ g.send i.inv = aid _ :=
    (g.send_seq ..).symm.trans ((congrArg g.send i.hom_inv).trans g.send_aid)
  have h₂ : g.send i.inv ≫ₐ g.send i.hom = aid _ :=
    (g.send_seq ..).symm.trans ((congrArg g.send i.inv_hom).trans g.send_aid)
  refine ⟨⟨_,_,h₁,h₂⟩,fun l => ?_⟩
  exact (g.send_seq ..).symm.trans ((congrArg g.send (h l)).trans (g.send_seq ..))

end Gate

namespace Race
open Filter
open scoped Ac

variable {E : RaceFrames} {Δ : Type} {D : UFrame Δ}
  {B : Ac.{0}} [Abel B] [Measured B] [Tensor B] [TensorMeasured B]
  [Serre.Available.{0}]
  {Ω : Store.{0}} {V : Stock B Ω} {v : V.F.Scales 1}

variable {Λ : Type} {A : Ac.{0}} [Tensor A] {U : Stock A Ω}

variable {q : Session E.fieldF V v}
    (p : Session D q.stock q.scales)

def fill (a : Δ → Λ → Shelf q.stock) (l : Λ) : Shelf p.stock :=
  entry p (fun d => a d l)

def order (x : Δ → Λ → E.Field → Shelf V) : Λ → Shelf p.stock :=
  fill p (fun d l => entry q (x d l))

/-- End-before-epoch. -/
def Polished (r : Race Λ E V) (core : Ω.Region) (g : Gate U p.stock) : Prop :=
  ∃ m : Medal Λ g (Journey.boxMove E D) core,
  ∃ x y, r.Loud x ∧ r.Still D y ∧
    ∀ σ, ∃ a b : Δ → Λ → Shelf q.stock,
      fill p b = m.color σ ∧
      (∀ᶠ d in D.f, (wrap (a d)).Filtered (wrap (b d))) ∧
      (wrap (fill p a)).Same
        (wrap (order p (if σ 0 = 0 then fun _ => x else y))) ∧
      (∀ n : Ω.Move, Ω.Agree core n 1 → ∀ l,
        p.stock.stored.move (Journey.boxMove E D n) (fill p a l) = fill p a l) ∧
      g.Paired (fill p a) (m.color σ)

theorem Polished.pre {r : Race Λ E V} {core} {g : Gate U p.stock}
    (h : r.Polished p core g) {C : Ac} [Tensor C] {W : Stock C Ω} [W.Sound]
    (a : Gate W U) (ha : ∀ n, a.Moves n n) :
    r.Polished p core (a.seq g) := by
  obtain ⟨m,x,y,hx,hy,h⟩ := h
  refine ⟨m.pre a ha,x,y,hx,hy,fun σ => ?_⟩
  have e : (m.pre a ha).color σ = m.color σ := funext (m.color_pre a ha σ)
  obtain ⟨b,c,e',h₁,h₂,h₃,h₄⟩ := h σ
  exact ⟨b,c,e'.trans e.symm,h₁,h₂,h₃,by rw [e]; exact h₄.pre a⟩

end Race
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
