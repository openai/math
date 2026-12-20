module
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

structure Sheet where
  Ob : Type 1
  El : Type 1
  [grp : AddCommGroup El]
  /-- Admissibility predicate on (external) subgroups. -/
  adm : AddSubgroup El → Prop
  fiber : Ob → AddSubgroup El
  pr : Ob → (El →+ El)
  /-- Morphisms represented as ambient endomorphisms concentrated on a block. -/
  arrows : Ob → Ob → AddSubgroup (El →+ El)
  zero : Ob
  plus : Ob → Ob → Ob
  fst : Ob → Ob → (El →+ El)
  snd : Ob → Ob → (El →+ El)
  inl : Ob → Ob → (El →+ El)
  inr : Ob → Ob → (El →+ El)
  adm_bot : adm ⊥
  adm_inf {U V} : adm U → adm V → adm (U ⊓ V)
  adm_sup {U V} : adm U → adm V → adm (U ⊔ V)
  adm_fiber (X) : adm (fiber X)
  pr_mem (X x) : pr X x ∈ fiber X
  pr_self (X) {x} : x ∈ fiber X → pr X x = x
  pr_ne {X Y x} : X ≠ Y → x ∈ fiber Y → pr X x = 0
  adm_closed {U} : adm U → ∀ X, ∀ x ∈ U, pr X x ∈ U
  adm_finite {U} : adm U → ∃ s : Finset Ob, ∀ x ∈ U, ∑ X ∈ s, pr X x = x
  src_rule {X Y f} : f ∈ arrows X Y → ∀ x, f (pr X x) = f x
  tgt_rule {X Y f} : f ∈ arrows X Y → ∀ x, f x ∈ fiber Y
  adm_map {X Y f U} : f ∈ arrows X Y → adm U → adm (U.map f)
  adm_comap {X Y f V} :
    f ∈ arrows X Y → adm V → adm (fiber X ⊓ V.comap f)
  id_rule (X) : pr X ∈ arrows X X
  comp_rule {X Y Z f g} :
    f ∈ arrows X Y → g ∈ arrows Y Z → g.comp f ∈ arrows X Z
  fiber_zero : fiber zero = ⊥
  fst_rule (X Y) : fst X Y ∈ arrows (plus X Y) X
  snd_rule (X Y) : snd X Y ∈ arrows (plus X Y) Y
  inl_rule (X Y) : inl X Y ∈ arrows X (plus X Y)
  inr_rule (X Y) : inr X Y ∈ arrows Y (plus X Y)
  fst_pair (X Y x y) : fst X Y (inl X Y x + inr X Y y) = pr X x
  snd_pair (X Y x y) : snd X Y (inl X Y x + inr X Y y) = pr Y y
  pair_fst_snd (X Y z) :
    inl X Y (fst X Y z) + inr X Y (snd X Y z) = pr (plus X Y) z
  graph_rule (X Y) (f : El →+ El) :
    (∀ x, f (pr X x) = f x) →
    (∀ x, f x ∈ fiber Y) →
    adm ((fiber X).map (inl X Y + (inr X Y).comp f)) →
    f ∈ arrows X Y

attribute [instance] Sheet.grp

namespace Sheet
variable {C : Sheet}

def Ob.plus (X Y : C.Ob) : C.Ob := C.plus X Y

instance : Zero C.Ob := ⟨C.zero⟩

structure Cut (C : Sheet) where
  sg : AddSubgroup C.El
  adm : C.adm sg


class HasPlus (α : Type 1) where
  plus : α → α → α

scoped infixr:65 " ⊞ " => OAI.NumberTheory.BSD.RADCOM.Sheet.HasPlus.plus

instance : HasPlus C.Ob := ⟨Ob.plus⟩

def Ob.full (X : C.Ob) : C.Cut := ⟨_, C.adm_fiber X⟩

theorem Cut.sg_injective : Function.Injective (sg : C.Cut → _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

instance : Membership C.El C.Cut := ⟨fun U x => x ∈ U.sg⟩

instance : Lattice C.Cut where
  __ := PartialOrder.lift Cut.sg Cut.sg_injective
  le U V := ∀ ⦃x : C.El⦄, x ∈ U → x ∈ V
  inf U V := ⟨_, C.adm_inf U.adm V.adm⟩
  sup U V := ⟨_, C.adm_sup U.adm V.adm⟩
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf U V W := @le_inf _ _ U.sg V.sg W.sg
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le U V W := @sup_le _ _ U.sg V.sg W.sg

instance : OrderBot C.Cut where
  bot := ⟨_, C.adm_bot⟩
  bot_le U := bot_le (a := U.sg)

structure Arr (C : Sheet) where
  src : C.Ob
  tgt : C.Ob
  run : C.El →+ C.El
  good : run ∈ C.arrows src tgt

instance : CoeFun C.Arr (fun _ => C.El → C.El) := ⟨fun f => f.run⟩

structure Arr.On (f : C.Arr) (X Y : C.Ob) : Prop where
  src : f.src = X
  tgt : f.tgt = Y

scoped notation:50 f:51 " :ₒ " X:51 " ⟶ " Y:51 => OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.On f X Y

/-- Parallel arrows. -/
def Arr.Par (f g : C.Arr) : Prop := f :ₒ g.src ⟶ g.tgt

namespace Ob

def id (X : C.Ob) : C.Arr := ⟨X, X, _, C.id_rule X⟩
def zero (X Y : C.Ob) : C.Arr := ⟨X, Y, 0, AddSubgroup.zero_mem _⟩
def fst (X Y : C.Ob) : C.Arr := ⟨X ⊞ Y, X, _, C.fst_rule X Y⟩
def snd (X Y : C.Ob) : C.Arr := ⟨X ⊞ Y, Y, _, C.snd_rule X Y⟩
def inl (X Y : C.Ob) : C.Arr := ⟨X, X ⊞ Y, _, C.inl_rule X Y⟩
def inr (X Y : C.Ob) : C.Arr := ⟨Y, X ⊞ Y, _, C.inr_rule X Y⟩

end Ob

def Arr.comp (g f : C.Arr) : C.Arr where
  src := f.src
  tgt := g.tgt
  run := g.run.comp f.run
  good := by
    by_cases e : g.src = f.tgt
    · exact C.comp_rule f.good (Y := f.tgt) (by rw [← e]; exact g.good)
    suffices g.run.comp f.run = 0 by rw [this]; exact AddSubgroup.zero_mem _
    ext x
    change g.run (f.run x) = 0
    rw [← C.src_rule g.good (f.run x), C.pr_ne e (C.tgt_rule f.good x), map_zero]

scoped infixr:67 " ⊚ " => OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.comp

instance : Neg C.Arr := ⟨fun f =>
  ⟨f.src, f.tgt, -f.run, AddSubgroup.neg_mem _ f.good⟩⟩

instance : Add C.Arr := ⟨fun f g =>
  ⟨f.src, f.tgt, _, (C.arrows _ _).add_mem f.good
    (f.tgt.id ⊚ g ⊚ f.src.id).good⟩⟩

instance : Sub C.Arr := ⟨fun f g => f + -g⟩

/-- Image of a cut. -/
def Arr.map (f : C.Arr) (U : C.Cut) : C.Cut :=
  ⟨_, C.adm_map f.good U.adm⟩

/-- Preimage of a cut (inside the source). -/
def Arr.comap (f : C.Arr) (U : C.Cut) : C.Cut :=
  ⟨_, C.adm_comap f.good U.adm⟩

def Arr.ker (f : C.Arr) : C.Cut := f.comap ⊥
def Arr.im (f : C.Arr) : C.Cut := f.map f.src.full

def Arr.Mono (f : C.Arr) : Prop := f.ker = ⊥
def Arr.Epi (f : C.Arr) : Prop := f.im = f.tgt.full
def Arr.Iso (f : C.Arr) : Prop := f.Mono ∧ f.Epi

/-- Exactness *at a matching middle object*. -/
structure Exact (f g : C.Arr) : Prop where
  mid : f.tgt = g.src
  eq : f.im = g.ker

structure ShortExact (f g : C.Arr) : Prop extends Exact f g where
  mono : f.Mono
  epi : g.Epi

def Arr.pair (f g : C.Arr) : C.Arr :=
  f.tgt.inl g.tgt ⊚ f + f.tgt.inr g.tgt ⊚ g

def Arr.copair (f g : C.Arr) : C.Arr :=
  f ⊚ f.src.fst g.src + g ⊚ f.src.snd g.src

instance : HasPlus C.Arr :=
  ⟨fun f g => (f ⊚ f.src.fst g.src).pair (g ⊚ f.src.snd g.src)⟩

def Arr.graph (f : C.Arr) : C.Cut :=
  (f.src.id.pair f).im

/-- External direct sum *realized on the biproduct fiber*. -/
def Ob.box (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.inl Y).map U ⊔ (X.inr Y).map V

/-- Objects realizing all cuts as subobjects. -/
class Reg (C : Sheet) where
  incl (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : C.Arr
  incl_tgt (X U h) : (incl X U h).tgt = X
  incl_mono (X U h) : (incl X U h).Mono
  incl_im (X U h) : (incl X U h).im = U

class Coker (C : Sheet) where
  proj (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : C.Arr
  proj_src (X U h) : (proj X U h).src = X
  proj_epi (X U h) : (proj X U h).Epi
  proj_ker (X U h) : (proj X U h).ker = U

class Ab (C : Sheet) extends C.Reg, C.Coker

def Ob.incl [C.Reg] (X : C.Ob) (U : C.Cut) : C.Arr :=
  Reg.incl X (U ⊓ X.full) inf_le_right

def Ob.sub [C.Reg] (X : C.Ob) (U : C.Cut) : C.Ob :=
  (X.incl U).src

def Ob.proj [C.Coker] (X : C.Ob) (U : C.Cut) : C.Arr :=
  Coker.proj X (U ⊓ X.full) inf_le_right

def Ob.quot [C.Coker] (X : C.Ob) (U : C.Cut) : C.Ob :=
  (X.proj U).tgt

/-- Subquotient interval from lo to hi. -/
def Ob.cell [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Ob :=
  (X.sub hi).quot ((X.incl hi).comap lo)

/-- Canonical arrow from the upper endpoint to the cell. -/
def Ob.cls [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Arr :=
  (X.sub hi).proj ((X.incl hi).comap lo)

end Sheet
end OAI.NumberTheory.BSD.RADCOM
