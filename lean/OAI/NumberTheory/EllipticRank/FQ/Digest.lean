module
public import OAI.NumberTheory.EllipticRank.FQ.Countable
public import OAI.NumberTheory.EllipticRank.FQ.Narrow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Reader
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv Palette
set_option synthInstance.maxSize 4096

variable {P : Palette} {b : Book P.K} {E : P.Extra}

/-- A valid state. -/
structure State (P : Palette) where
  table : P.Table
  fee : P.C.Tok → ℝ
  blanket : Blanket table
  cap : Cap fee

def wins (E : P.Extra) (x : State P) := Holds E x.table x.fee

/-- Digests include table on qualified queries, fee prices,
and success bits for menu tickets (which may mention non-qualified queries). -/
abbrev Data (s : Spines b) : Type :=
  (s.Code P.C.tokens.Sym → ℝ) × (P.C.Tok → ℝ) × Set P.Menu

def digest (E : P.Extra) (s : Spines b) (x : State P) : Data s :=
  (x.table ∘ s.render _, x.fee, { m | wins E x (.menu m) })

theorem space [Countable P.C.Key] (s : Spines b) (a : Space 6 P.C.Aux) : Space 8 (Data s) := by
  have w : Space 6 P.C.tokens.Slot := by
    apply Space.surj (Sum.elim Catalog.Slot.key Catalog.Slot.aux)
    · exact .sum .countable a
    · rintro (t|u)
      · exact ⟨.inl t,rfl⟩
      · exact ⟨.inr u,rfl⟩
  have : Countable P.Menu := by
    apply Function.Injective.countable (f := Menu.keys)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl
  exact .prod (.arrow (s.space _ w) .real) (.prod (.arrow .countable .real) (.set .countable))

variable {s : Spines b} {x y : State P}

def Same (E : P.Extra) (s : Spines b) (x y : State P) := digest E s x = digest E s y

namespace Same

variable (h : Same E s x y)
include h

theorem query (q : Query P.C.tokens.Sym P.K) (u : Qualified (admits b q.v) q.t) :
    x.table q = y.table q := by
  obtain ⟨c,hc⟩ := s.covers q u
  rw [hc _ x.blanket.toInvariant,hc _ y.blanket.toInvariant]
  exact congrFun (congrArg Prod.fst h) c

theorem ent (c) {A : Type} (f : _ → A) :
    x.table.ent c f = y.table.ent c f := h.query _ Qualified.exact

theorem cost (v) (b' : Block P.C.tokens.Sym (P.K.ports v))
    (u : Qualified (admits b v) b'.t) :
    x.table.cost v b' = y.table.cost v b' := h.query _ u

theorem rkey : x.table.rkey = y.table.rkey :=
  funext fun _ => h.ent _ _

theorem proj {K I} (X : Bundle P.C.tokens (.prod K I)) (v) (a d : ℝ) :
    x.table.cost v (X.proj a d) = y.table.cost v (X.proj a d) :=
  h.cost _ _ Qualified.exact

theorem payoff (t : P.Trade) : t.payoff x.table = t.payoff y.table := by
  cases t with
  | reset => simp only [Trade.payoff,Db.diff,h.rkey,h.ent]
  | split f _ earn =>
    cases earn
    · rfl
    · simp only [Trade.payoff,Db.rebate,h.proj]
  | cash => simp only [Trade.payoff,Coupon.ask,h.rkey,h.ent]

theorem cut (f : P.C.Fork) : Cut x.table f → Cut y.table f := by
  rintro ⟨a,b',c,d⟩
  simp only [Db.proj,h.proj,h.rkey,Db.minusK,Db.minusI,h.ent] at a b' c d
  exact ⟨a,b',c,d⟩

theorem joint (j : P.Joint) (u : Requested b (.add j)) :
    j.Adds x.table → j.Adds y.table := by
  have h1 (i) := h.cost _ _ (u i)
  have h2 := h.cost j.v (.pi j.list.slot) (Qualified.sum fun i _ => (u i).pull)
  simp only [Joint.Adds, SlotList.total, h1,h2, imp_self]

/-- Digest determines success/failure for every requested ticket. -/
theorem winning (t : P.Ticket) (u : Requested b t) : wins E x t → wins E y t := by
  cases t with
  | menu m =>
    change m ∈ (digest E s x).2.2 → m ∈ (digest E s y).2.2
    rw [h]
    exact id
  | cut => exact h.cut _
  | add => exact h.joint _ u
  | trade =>
    have g : x.fee = y.fee := congrArg (fun d => d.2.1) h
    simp only [wins,Holds,Trade.Honest,g,h.payoff, imp_self]

end Same
