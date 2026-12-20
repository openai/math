module

public import OAI.NumberTheory.BSD.C06.Frame.Widths
public import OAI.NumberTheory.BSD.C06.Frame.Reading
public import OAI.NumberTheory.BSD.C06.Orient.RankStage
public import OAI.NumberTheory.BSD.C06.Poly.Euler
public import OAI.NumberTheory.BSD.AG.Marks.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C06.Frame
open Copy

variable {ι : Type} {E : Geo} {s t : Scope}

/-- Sections of common width. -/
@[ext] structure Row (ι : Type) where
  D : Width
  a : ι → MarkVal

namespace Row

structure Ok (r : Row ι) (E : Geo) (s : Scope) : Prop where
  inc : Inc s r.D
  mem (i) : r.a i ∈ marks E r.D

lemma Ok.mono {r : Row ι} (h : r.Ok E s) (k : s ⊆ t) : r.Ok E t :=
  ⟨h.inc.mono k, h.mem⟩

def rename (r : Row ι) (s : Scope) (f : Axis → Axis) : Row ι where
  D := renameW s f r.D
  a i := pullM (graphW s f) (r.a i)

variable {C : Stage} [Finite ι]

def arrow (r : Row ι) (L : LexMod (widthChart E s) C) (U V : Width) :
    C.copies ι (L.eval U) ⟶ₒ L.eval V :=
  Hom.descPi fun i => L.act U V (r.a i)

def ker (r : Row ι) (L : LexMod (widthChart E s) C) (U : Width) :
    Cuts ι (L.eval U) := (r.arrow L U (U + r.D)).ker

end Row

/-- A pointed module, with default object identified with A. -/
structure Model (E : Geo) (R : RankStage) (s : Scope) (A : R.C.Obj) where
  lex : LexMod (widthChart E s) R.C
  ad : AllDiv s
  pd : lex.GoodPD
  lin : lex.IsLinear R.k.toScalars
  point : A ≅ₒ lex.eval (dflt s)

/-- Profile: table of relations recording all row kernels of a model
on an edge (with tests on any edge of that color, using renaming). -/
structure Profile {C : Stage} (A : C.Obj) where
  cut {ι : Type} [Finite ι] (e : Edge) (r : Row ι) : Cuts ι A

namespace Profile

variable {C : Stage} {A B Z : C.Obj}

@[ext] lemma ext {p q : Profile A}
    (h : ∀ {ι} [Finite ι] e (r : Row ι), p.cut e r = q.cut e r) :
    p = q := by
  cases p; cases q
  congr
  funext
  exact h _ _

instance : Inhabited (Profile A) := ⟨⟨fun _ _ => ⊤⟩⟩

def pull (p : Profile B) (f : A ⟶ₒ B) : Profile A where
  cut e r := (arrow _ f).comap (p.cut e r)

lemma pull_comp (p : Profile Z) (f : A ⟶ₒ B) (g : B ⟶ₒ Z) :
    p.pull (g.comp f) = (p.pull g).pull f := rfl

lemma pull_id (p : Profile A) : p.pull A.id = p := rfl

def Maps (p : Profile A) (f : A ⟶ₒ B) (q : Profile B) : Prop :=
  ∀ {ι} [Finite ι] e (r : Row ι), p.cut e r ≤ (arrow ι f).comap (q.cut e r)

/-- Exact pullback (esp. for isomorphisms). -/
def Matches (p : Profile A) (f : A ⟶ₒ B) (q : Profile B) : Prop :=
  p = q.pull f

variable {p : Profile A} {q : Profile B} {z : Profile Z}
  {f : A ⟶ₒ B} {g : B ⟶ₒ Z}

lemma Matches.cut (h : p.Matches f q) [Finite ι] (e) (r : Row ι) :
    p.cut e r = (arrow ι f).comap (q.cut e r) := by
  unfold Matches at h; rw [h]; rfl

lemma matches_of_cut (h : ∀ {ι} [Finite ι] e (r : Row ι),
    p.cut e r = (arrow ι f).comap (q.cut e r)) : p.Matches f q := ext h

lemma Matches.maps (h : p.Matches f q) : p.Maps f q := fun e r => (h.cut e r).le

lemma Maps.trans (h : p.Maps f q) (k : q.Maps g z) : p.Maps (g.comp f) z :=
  fun e r _ hx => k e r (h e r hx)

lemma Matches.trans (h : p.Matches f q) (k : q.Matches g z) : p.Matches (g.comp f) z := by
  unfold Matches at *
  rw [h, k, pull_comp]

lemma Matches.symm {a : A ≅ₒ B} (h : p.Matches a.hom q) :
    q.Matches a.symm.hom p := by
  unfold Matches at *
  rw [h, ← pull_comp]
  simp [pull_id]

end Profile

/-- Coordinate map from one edge to another, not intended outside the source. -/
def loc (e e' : Edge) (i : Axis) : Axis := if i = e.a then e'.a else e'.b

lemma loc_eq {e : Edge} {f : Axis → Axis} (h : Renames e.scope f) :
    Set.EqOn (loc e (e.rename f)) f e.scope := by
  intro i hi
  rcases e.mem_scope.mp hi with rfl | rfl
  · simp [loc, Edge.rename_a h]
  · simp [loc, e.ne.symm, Edge.rename_b h]

lemma loc_rename {e e' : Edge} (hc : e.a.color = e'.a.color) :
    Renames e.scope (loc e e') ∧ e.rename (loc e e') = e' := by
  obtain ⟨f, hf, he⟩ := e.exists_map e' hc
  rw [← Edge.rename_eq_map hf] at he
  subst e'
  exact ⟨hf.congr (fun _ hi => (loc_eq hf hi).symm), Edge.rename_congr (loc_eq hf)⟩

namespace Model

variable {R : RankStage} {A B : R.C.Obj} (m : Model E R s A)

def euler : EP.Poly := m.lex.volEuler

def kernel [Finite ι] (r : Row ι) : Cuts ι A :=
  (arrow ι m.point.hom).comap (r.ker m.lex (dflt s))

open Classical in
def profile (b : Edge) : Profile A where
  cut e r := if e.a.color = b.a.color ∧ r.Ok E e.scope then
    m.kernel (r.rename e.scope (loc e b)) else ⊤

lemma profile_cut [Finite ι] {b e : Edge} (hc : e.a.color = b.a.color)
    {r : Row ι} (hr : r.Ok E e.scope) :
    (m.profile b).cut e r = m.kernel (r.rename e.scope (loc e b)) :=
  ite_eq_left ⟨hc, hr⟩

lemma profile_cut_bad [Finite ι] {b e : Edge} {r : Row ι}
    (h : ¬ (e.a.color = b.a.color ∧ r.Ok E e.scope)) :
    (m.profile b).cut e r = ⊤ := ite_eq_right h

def rebase (a : B ≅ₒ A) : Model E R s B where
  lex := m.lex
  ad := m.ad
  pd := m.pd
  lin := m.lin
  point := a.trans m.point

@[simp] lemma rebase_euler (a : B ≅ₒ A) : (m.rebase a).euler = m.euler := rfl

lemma rebase_kernel (a : B ≅ₒ A) [Finite ι] (r : Row ι) :
    (m.rebase a).kernel r = (arrow ι a.hom).comap (m.kernel r) := rfl

lemma rebase_profile (a : B ≅ₒ A) (b : Edge) :
    (m.rebase a).profile b = (m.profile b).pull a.hom := by
  apply Profile.matches_of_cut
  intro j _ e r
  by_cases h : e.a.color = b.a.color ∧ r.Ok E e.scope
  · rw [profile_cut _ h.1 h.2, profile_cut _ h.1 h.2, rebase_kernel]
  · rw [profile_cut_bad _ h, profile_cut_bad _ h]
    rfl

def cast (h : s = t) : Model E R t A := h ▸ m

@[simp] lemma cast_euler (h : s = t) : (m.cast h).euler = m.euler := by cases h; rfl

@[simp] lemma cast_kernel [Finite ι] (h : s = t) (r : Row ι) :
    (m.cast h).kernel r = m.kernel r := by cases h; rfl

@[simp] lemma cast_profile (h : s = t) (b : Edge) :
    (m.cast h).profile b = m.profile b := by cases h; rfl

end Model

/-- Infinite frame specification by profiles. -/
@[ext] structure Tape (E : Geo) (R : RankStage) (σ : Type) (A : R.C.Obj) where
  profile (i : σ) (e : Edge) : Profile A

namespace Tape

variable {σ : Type} {R : RankStage} {A B : R.C.Obj} {u : Pattern σ}

def pull (T : Tape E R σ A) (f : B ⟶ₒ A) : Tape E R σ B where
  profile i e := (T.profile i e).pull f

/-- Matches all local profiles on a pattern. -/
def Fits (T : Tape E R σ A) (u : Pattern σ) (m : Model E R s A) : Prop :=
  ∀ ⦃e i⦄, (e,i) ∈ u → m.profile e = T.profile i e

/-- Isotropy for partial renames, relative to profiles away from
some finite scope. -/
def Symmetric (T : Tape E R σ A) : Prop :=
  ∀ (u : Pattern σ) (f : Axis → Axis), Renames u.scope f →
    ∃ a : A ≅ₒ A,
      (∀ ⦃e i⦄, (e,i) ∈ u → (T.profile i e).Matches a.hom (T.profile i (e.rename f))) ∧
      ∃ s : Scope, ∀ i e, Disjoint e.scope s → (T.profile i e).Matches a.hom (T.profile i e)

/-- Realizability. -/
def Realizes (T : Tape E R σ A) : Prop :=
  ∀ u : Pattern σ, ∃ m : Model E R u.scope A, T.Fits u m

/-- Diagonal constraint on a realization. -/
def Diagonal (u : Pattern σ) (m : Model E R s A) : Prop :=
  ∀ x, m.euler (diagW s x) = A.vol * diagVal u x

/-- Exchangeable frame with diagonal constraint. -/
structure Strong (T : Tape E R σ A) : Prop where
  symmetric : T.Symmetric
  diag (u : Pattern σ) : ∃ m : Model E R u.scope A, T.Fits u m ∧ Diagonal u m

lemma Strong.realizes {T : Tape E R σ A} (h : T.Strong) : T.Realizes := by
  intro u
  obtain ⟨m, hm, _⟩ := h.diag u
  exact ⟨m, hm⟩

variable {T : Tape E R σ A}

lemma Fits.mono {v : Pattern σ} {m : Model E R s A}
    (h : T.Fits u m) (k : v ≤ u) : T.Fits v m := fun _ _ hi => h (k hi)

lemma Fits.cast {m : Model E R s A} (h : T.Fits u m) (k : s = t) : T.Fits u (m.cast k) := by
  cases k; exact h

lemma Fits.rebase {m : Model E R s A} (h : T.Fits u m) (a : B ≅ₒ A) :
    (T.pull a.hom).Fits u (m.rebase a) := by
  intro e i hi
  rw [Model.rebase_profile, h hi]
  rfl

def Realizes.model (h : T.Realizes) (u : Pattern σ) : Model E R u.scope A := (h u).choose

lemma Realizes.fits (h : T.Realizes) (u) : T.Fits u (h.model u) := (h u).choose_spec

open Classical in
def state (T : Tape E R σ A) : World σ :=
  if h : T.Realizes then fun u => (h.model u).euler else 0

lemma Realizes.model_euler (h : T.Realizes) (u : Pattern σ) :
    (h.model u).euler = T.state u := by
  rw [state, dite_eq_left h]

end Tape

end OAI.NumberTheory.BSD.C06.Frame
