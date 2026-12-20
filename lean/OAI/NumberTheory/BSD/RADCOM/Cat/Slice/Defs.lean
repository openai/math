module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- Data for a slice (subquotient presentation):
`host ↩ mid ↠ obj`, via `i` and `p`. Does not include validity. -/
@[ext] structure Slice (C : Sheet) where
  host : C.Ob
  mid : C.Ob
  obj : C.Ob
  i : C.Arr
  p : C.Arr

variable {C : Sheet}

namespace Slice

structure Valid (s : C.Slice) : Prop where
  i : s.i :ₒ s.mid ⟶ s.host
  p : s.p :ₒ s.mid ⟶ s.obj
  mono : s.i.Mono
  epi : s.p.Epi

/-- Preimage of a cut of `obj` in `host`. -/
def pull (s : C.Slice) (V : C.Cut) : C.Cut := s.i.map (s.p.comap V)

/-- Image in `obj` of the part of a cut of `host` in the upper endpoint. -/
def push (s : C.Slice) (U : C.Cut) : C.Cut := s.p.map (s.i.comap U)

def lo (s : C.Slice) : C.Cut := s.pull ⊥
def hi (s : C.Slice) : C.Cut := s.i.im

/-- Element of host represents element of obj. -/
def Rel (s : C.Slice) (x y : C.El) : Prop :=
  ∃ z ∈ s.mid.full, s.i z = x ∧ s.p z = y

/-- `f` carries the interval of `s` to that of `t`. -/
structure Span (s t : C.Slice) (f : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : f :ₒ s.host ⟶ t.host
  lo : f.map s.lo ≤ t.lo
  hi : f.map s.hi ≤ t.hi

/-- Action of a host arrow on intervals agrees with the given object arrow. -/
structure Over (s t : C.Slice) (f g : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : f :ₒ s.host ⟶ t.host
  obj : g :ₒ s.obj ⟶ t.obj
  sq : ∃ h : C.Arr, (h :ₒ s.mid ⟶ t.mid) ∧
    f ⊚ s.i = t.i ⊚ h ∧ g ⊚ s.p = t.p ⊚ h

opaque actChoice (s t : C.Slice) (f : C.Arr) : {g // (∃ g, Over s t f g) → Over s t f g} := by
  classical
  exact if h : ∃ g, Over s t f g then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s.obj.zero t.obj, fun hyp => (h hyp).elim⟩

/-- Induced arrow on the intervals (when Span). -/
def act (s t : C.Slice) (f : C.Arr) : C.Arr := (actChoice s t f).1

/-- Same interval and same identification with obj, possibly
different mid presentations. -/
structure Same (s t : C.Slice) : Prop where
  src : s.Valid
  tgt : t.Valid
  host : s.host = t.host
  obj : s.obj = t.obj
  rel : s.Rel = t.Rel

/-- Flattening `u` presents first slicing by `s`, then by `t`. -/
structure Flatten (s t u : C.Slice) : Prop where
  fst : s.Valid
  snd : t.Valid
  tot : u.Valid
  host : u.host = s.host
  mid : s.obj = t.host
  obj : u.obj = t.obj
  rel (x z) : u.Rel x z ↔ ∃ y, s.Rel x y ∧ t.Rel y z

opaque compositeChoice (s t : C.Slice) : {u // (∃ u, Flatten s t u) → Flatten s t u} := by
  classical
  exact if h : ∃ u, Flatten s t u then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s, fun hyp => (h hyp).elim⟩

def compositeCore (s t : C.Slice) : C.Slice := (compositeChoice s t).1

/-- Chosen flattening; valid when input composable valid slices and `C.Reg`. -/
def thenDo (s t : C.Slice) : C.Slice :=
  { compositeCore s t with host := s.host, obj := t.obj }

theorem flatten_thenDo_of_exists {s t : C.Slice} (h : ∃ u, Flatten s t u) :
    Flatten s t (s.thenDo t) := by
  have hc : Flatten s t (compositeCore s t) := by
    exact (compositeChoice s t).2 h
  have e : s.thenDo t = compositeCore s t := by
    unfold thenDo
    generalize compositeCore s t = c at *
    rw [←hc.host, ←hc.obj]
  exact e.symm ▸ hc

instance : HasPlus C.Slice where
  plus s t := ⟨s.host ⊞ t.host, s.mid ⊞ t.mid, s.obj ⊞ t.obj, s.i ⊞ t.i, s.p ⊞ t.p⟩

end Slice

def Ob.whole (X : C.Ob) : C.Slice := ⟨X, X, X, X.id, X.id⟩

def Ob.slice [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Slice :=
  ⟨X, X.sub hi, X.cell lo hi, X.incl hi, X.cls lo hi⟩

def Ob.subSlice [C.Reg] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X.sub U, X.sub U, X.incl U, (X.sub U).id⟩

def Ob.quotSlice [C.Coker] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X, X.quot U, X.id, X.proj U⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
