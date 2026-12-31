module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col
public import OAI.NumberTheory.Langlands.Sq.Sq
public import Mathlib.Data.EReal.Basic
public import OAI.NumberTheory.Langlands.ProtoAdd.ProtoDefs

/-! Interfaces for a regular column cover. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac
open Spindle

variable {C D : Ac} {X : C} {Y : D} {F : AF C D}

/-- Compare columns of two objects via viewing lens. -/
def Lens.col (x : Lens F X Y) : ∀ c : Col, Lens F (c.eval X) (c.eval Y)
  | .zero => .zero F
  | .one => x
  | .plus c d => (x.col c).plus (x.col d)

variable [Abel C] [Abel D]

/-- Fee axioms on columns. Fee -∞ means irregular. -/
structure Schedule (a : (c : Col) → Sb (c.eval X) → EReal) : Prop where
  finite (c U) : a c U ≠ ⊤
  bot (c) : a c ⊥ = 0
  top (c) : a c ⊤ ≠ ⊥
  super (c U V) : a c U + a c V ≤ a c (U ⊔ V) + a c (U ⊓ V)
  prod (c d : Col) (U : Sb (c.eval X)) (V : Sb (d.eval X)) :
    a (.plus c d) (U.prod V) = a c U + a d V
  swap (c d U) :
    a (.plus d c) ((bip.swap _ _).hom.push U) = a (.plus c d) U
  assoc (c d e U) :
    a (.plus c (.plus d e)) ((bip.assoc _ _ _).hom.push U) = a (.plus (.plus c d) e) U
  diag (c) :
    a c ⊤ ≤ a (.plus c c) (aid (c.eval X)).graph

variable [Measured C] [Measured D]

/-- Exact isometric functor. -/
structure TightAF (F : AF C D) : Prop where
  exact : F.Exact
  len_eq (X : C) : len _ (F X) = len _ X

/-- A regular cover at Y; every object above is a subquotient of a column at X,
and cuts above on such columns identify with specified regular cuts below. -/
structure Shell (x : Lens F X Y)
    (reg : (c : Col) → Sb (c.eval Y) → Prop) : Prop extends TightAF F where
  iff_range (c U) : reg c U ↔ ∃ V, (x.col c).cut V = U
  dense (Z : C) : ∃ c : Col, Nonempty (Sq (c.eval X) Z)

theorem TightAF.cut_rk (p : TightAF F) (x : Lens F X Y) (U) :
    rk (x.cut U) = rk U := by
  rw [Lens.cut, Sb.rk_eq, Sb.rk_eq, (len D).sb_push_monic x.i.hom_monic]
  change (len D).rk (F.map U.incl) = _
  rw [(len D).rk_monic (p.exact.map_monic U.incl_monic), p.len_eq]; rfl

theorem TightAF.faithful (p : TightAF F) : F.Faithful :=
  p.exact.faithful_iff.mpr fun X h =>
    len_faithful C X (by rw [← p.len_eq]; exact (len D).isZero h)

variable {E : Ac} [Abel E] [Measured E] {H : AF D E} {Z : E}
  (x : Lens F X Y) (y : Lens H Y Z)

theorem TightAF.seq (p : TightAF F) (q : TightAF H) : TightAF (F.seq H) :=
  ⟨p.exact.seq q.exact,fun X => (q.len_eq _).trans (p.len_eq X)⟩

omit [Abel C] [Measured C] [Abel D] [Measured D] [Abel E] [Measured E] in
theorem Lens.seq_col (c : Col) :
    (x.seq y).col c = (x.col c).seq (y.col c) := by
  induction c with
  | zero => exact (Lens.seq_zero F H).symm
  | one => rfl
  | plus c d l r => simp only [col, seq_plus,l,r]

omit [Measured C] [Measured D] in
theorem Schedule.lift (p : F.Exact)
    {a : (c : Col) → Sb (c.eval Y) → EReal} (ha : Schedule a) :
    Schedule (fun c U => a c ((x.col c).cut U)) where
  finite _ _ := ha.finite _ _
  bot _ := by rw [Lens.cut_bot]; exact ha.bot _
  top _ := by rw [Lens.cut_top]; exact ha.top _
  super c U V := by rw [Lens.cut_sup _ p, Lens.cut_inf _ p]; exact ha.super ..
  prod c d U V := by rw [Lens.col,Lens.cut_prod _ _ p]; exact ha.prod ..
  swap c d U := by
    simp only [Lens.col]
    rw [Lens.cut_push ((x.col c).plus (x.col d)) _ p, Lens.send_swap]
    exact ha.swap ..
  assoc c d e U := by
    simp only [Lens.col]
    rw [Lens.cut_push (((x.col c).plus (x.col d)).plus (x.col e)) _ p, Lens.send_assoc]
    exact ha.assoc ..
  diag c := by rw [Lens.cut_top,Lens.col,Lens.cut_graph _ _ p,Lens.send_aid]; exact ha.diag c

variable {x}

theorem Shell.seq {r : (c : Col) → Sb (c.eval Z) → Prop}
    (h : Shell x (fun c U => r c ((y.col c).cut U))) (q : TightAF H)
    (has : ∀ c U, r c U → ∃ V, (y.col c).cut V = U) : Shell (x.seq y) r where
  toTightAF := h.toTightAF.seq q
  dense := h.dense
  iff_range c U := by
    simp only [Lens.seq_col,Lens.cut_seq _ _ q.exact]
    constructor
    · intro rU
      obtain ⟨V,rfl⟩ := has c U rU
      obtain ⟨P,rfl⟩ := (h.iff_range c V).mp rU
      exact ⟨P,rfl⟩
    · rintro ⟨P,rfl⟩
      exact (h.iff_range c _).mpr ⟨P,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Proto-system on columns. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac
open Spindle

universe u
variable {C D : Ac.{u}} [Abel C] [Abel D] {X : C} {Y : D} {F : AF C D}

/-- A column of copies. -/
inductive Batch (X : C) : C → Type u
  | here (c : Col) : Batch X (c.eval X)

/-- Concatenate. -/
def Batch.plus : {U V : C} → Batch X U → Batch X V → Batch X (bip U V)
  | _,_,.here c,.here d => .here (.plus c d)

/-- Uncurry schedule. -/
def Batch.fee {α : Type*} (a : (c : Col) → Sb (c.eval X) → α) :
    {U : C} → Batch X U → Sb U → α
  | _,.here c => a c

def Schedule.proto {a : (c : Col) → Sb (c.eval X) → EReal} (h : Schedule a) :
    ProtoAdd C where
  Sym := Batch X
  nil := .here .zero
  plus := Batch.plus
  d := Batch.fee a
  d_ne_top x := by cases x; exact h.finite _
  d_bot x := by cases x; exact h.bot _
  d_top_ne_bot x := by cases x; exact h.top _
  d_super x := by cases x; exact h.super _
  d_plus x y := by cases x; cases y; exact h.prod _ _
  d_swap x y := by cases x; cases y; exact h.swap _ _
  d_assoc x y z := by cases x; cases y; cases z; exact h.assoc _ _ _
  d_diag x := by cases x; exact h.diag _

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
