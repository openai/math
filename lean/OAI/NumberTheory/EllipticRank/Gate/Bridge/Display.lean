module
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Roster
public import OAI.NumberTheory.RankCircuits.Flow.Pack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

variable {A B : Type}

/-- Display an ordinary deck among given fresh roots. -/
def Display (s : Finset E.Root) (f : E.Ω → A) (a : Deck E.flow A) : Prop :=
  ∃ (c : Ctx E.flow) (x : E.Roster c) (p : c.Ω → A),
    s = x.roots ∧ f = p ∘ x.vec ∧ a = Deck.mk c 0 p

attribute [local instance] Kit.flow_laws
namespace Display
variable {s t : Finset E.Root} {f : E.Ω → A} {g : E.Ω → B}
  {a : Deck E.flow A} {b : Deck E.flow B}

lemma live (h : Display s f a) : L₀ s f := by
  rcases h with ⟨_,x,p,rfl,rfl,rfl⟩
  exact (L₀_vec x).map p

lemma H (h : Display s f a) : H₀ s f = a.ent * (E.D / E.Z) := by
  have l := h.live
  rcases h with ⟨_,x,p,rfl,rfl,rfl⟩
  rw [Deck.ent_mk]
  exact (H₀_vec x l).trans (x.H_start p)

lemma pair (h : Display s f a) (i : Display t g b) (d : Disjoint s t) :
    Display (s ∪ t) (fun u => (f u,g u)) (a.prod b) := by
  rcases h with ⟨_,x,p,rfl,rfl,rfl⟩
  rcases i with ⟨_,y,q,rfl,rfl,rfl⟩
  refine ⟨_,pairRoster x y d,Prod.map p q,(pairRoster_roots ..).symm,rfl,?_⟩
  simp [Deck.prod_mk]
  rfl

lemma push (h : Display s f a) (p : A → B) :
    Display s (p ∘ f) (a.push p) := by
  rcases h with ⟨_,x,q,rfl,rfl,rfl⟩
  exact ⟨_,x,p ∘ q,rfl,rfl,rfl⟩

lemma packet (p : Packet E.flow A) (x : E.Seat (Kit.st p.desk.2)) :
    Display {x.root} (p.signal ∘ x.sym) p.deck :=
  ⟨_,x.roster,p.signal,x.roots_roster.symm,rfl,rfl⟩
