module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

/-- The underlying system, with no laws presumed. -/
structure Pen (T : Tower) (C : Sheet) where
  /-- Axes. -/
  supp : Finset ℕ
  /-- Domain of widths. -/
  dom : Set (HMat ℕ)
  obj : HMat ℕ → C.Ob
  map : HMat ℕ → HMat ℕ → T.A → C.Arr
  map_on (u v s) : map u v s :ₒ obj u ⟶ obj v

namespace Pen

/-- A set of allowed widths supported on S. -/
structure Widths (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop where
  width {u} : u ∈ D → u.Width S

/-- An open upper domain. It can be empty. In particular it is always
open along negative scalar diagonal steps. -/
structure Domain (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop
    extends Widths S D where
  upper {u v} : u ∈ D → v.Width S → u ≤ v → v ∈ D
  lower {u} : u ∈ D → ∃ q : ℚ, 0 < q ∧ u - q • HMat.diagId S ∈ D

/-- Open width set closed under adding positive coordinate lengths.
Unlike Domain, need not be fully upward. -/
structure Grid (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop
    extends Widths S D where
  lower {u} : u ∈ D → ∃ q : ℚ, 0 < q ∧ u - q • HMat.diagId S ∈ D
  step {u i} : u ∈ D → i ∈ S → ∀ {q : ℚ}, 0 ≤ q →
    u + q • HMat.diagId {i} ∈ D

/-- Cofinality: many arbitrarily large widths in a set. -/
def Cofinal (S : Finset ℕ) (D : Set (HMat ℕ)) : Prop :=
  ∀ u : HMat ℕ, u.Width S → ∃ v ∈ D, v.Width S ∧ u ≤ v

/-- Upper closure among widths supported on S. -/
def hull (S : Finset ℕ) (D : Set (HMat ℕ)) : Set (HMat ℕ) :=
  {v | v.Width S ∧ ∃ u ∈ D, u ≤ v}

/-- Domain of all widths on S. -/
def all (S : Finset ℕ) : Set (HMat ℕ) :=
  {u | u.Width S}

variable {T : Tower} {C : Sheet} (F G : Pen T C)

@[simp] lemma src_map (u v s) : (F.map u v s).src = F.obj u := (F.map_on ..).src
@[simp] lemma tgt_map (u v s) : (F.map u v s).tgt = F.obj v := (F.map_on ..).tgt

/-- Koszul column at a pencil step. -/
def col (u d : HMat ℕ) (s t : T.A) : C.Arr :=
  (F.map u (u + d) s).pair (F.map u (u + d) t)

/-- Koszul row after the column (so source is at u+d). -/
def row (u d : HMat ℕ) (s t : T.A) : C.Arr :=
  (-F.map (u + d) (u + d + d) t).copair (F.map (u + d) (u + d + d) s)

structure LexAt (u d : HMat ℕ) (s t : T.A) : Prop where
  mono : (F.col u d s t).Mono
  exact : Exact (F.col u d s t) (F.row u d s t)

abbrev ExAt (u d : HMat ℕ) (s t : T.A) : Prop :=
  ShortExact (F.col u d s t) (F.row u d s t)

/-- Section action laws. No linearity presumed. -/
structure Act : Prop extends Widths F.supp F.dom where
  map_one {u} : u ∈ F.dom → F.map u u 1 = (F.obj u).id
  map_add {u v s t} : u ∈ F.dom → v ∈ F.dom → s ∈ T.H (v-u) → t ∈ T.H (v-u) →
    F.map u v (s+t) = F.map u v s + F.map u v t
  map_comp {u v w s t} : u ∈ F.dom → v ∈ F.dom → w ∈ F.dom →
    s ∈ T.H (v-u) → t ∈ T.H (w-v) →
    F.map v w t ⊚ F.map u v s = F.map u w (t*s)

/-- Linearity condition (stated on scalars). -/
structure Linear [C.Linear KB] : Prop where
  map_sca {u} : u ∈ F.dom → ∀ a : KB, F.map u u (algebraMap KB T.A a) = (F.obj u).sca a

structure Lex : Prop extends Domain F.supp F.dom, F.Act where
  lexAt {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → F.LexAt u d s t

/-- A pencil module with full exactness. -/
structure Ex : Prop extends F.Lex where
  epi {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t → (F.row u d s t).Epi

/-- On-grid input sufficient to complete to Lex on all widths. -/
structure RawLex : Prop extends Grid F.supp F.dom, F.Act where
  exists_lex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → F.LexAt u (q • HMat.diagId {i}) s t

/-- On-grid input sufficient to complete to Ex on upper closure. -/
structure RawEx : Prop extends Grid F.supp F.dom, F.Act where
  exists_ex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → F.ExAt u (q • HMat.diagId {i}) s t

/-- Transformation on D (typically used with `D ⊆ F.dom ∩ G.dom`). -/
structure HomOn (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) : Prop where
  on {u} : u ∈ D → a u :ₒ F.obj u ⟶ G.obj u
  natural {u v s} : u ∈ D → v ∈ D → s ∈ T.H (v-u) →
    G.map u v s ⊚ a u = a v ⊚ F.map u v s

structure IsoOn (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) : Prop extends F.HomOn G a D where
  isIso {u} : u ∈ D → (a u).Iso

abbrev Hom (a : HMat ℕ → C.Arr) : Prop := F.HomOn G a (F.dom ∩ G.dom)
abbrev Iso (a : HMat ℕ → C.Arr) : Prop := F.IsoOn G a (F.dom ∩ G.dom)

structure EqOn (D : Set (HMat ℕ)) : Prop where
  obj {u} : u ∈ D → F.obj u = G.obj u
  map {u v s} : u ∈ D → v ∈ D → s ∈ T.H (v-u) → F.map u v s = G.map u v s

def id (u : HMat ℕ) : C.Arr := (F.obj u).id

/-- Restrict the domain. -/
def over (D : Set (HMat ℕ)) : Pen T C :=
  { F with dom := D }

/-- Width substitution with an optional offset in original coordinates. -/
def pull (S : Finset ℕ) (P : QMat ℕ ℕ) (b : HMat ℕ) : Pen T C where
  supp := S
  dom := {u | u.Width S ∧ u.pull P + b ∈ F.dom}
  obj u := F.obj (u.pull P + b)
  map u v s := F.map (u.pull P + b) (v.pull P + b) (T.pull P s)
  map_on _ _ _ := F.map_on ..

/-- Restrict to a slice on smaller support and translate. -/
def slice (S : Finset ℕ) (b : HMat ℕ) : Pen T C where
  supp := S
  dom := {u | u.Width S ∧ u + b ∈ F.dom}
  obj u := F.obj (u + b)
  map u v s := F.map (u + b) (v + b) s
  map_on _ _ _ := F.map_on ..

abbrev shift (b : HMat ℕ) : Pen T C := F.slice F.supp b

/-- Apply a functor on all values. -/
def push {C' : Sheet} (L : C.Map C') : Pen T C' where
  supp := F.supp
  dom := F.dom
  obj u := L.ob (F.obj u)
  map u v s := L.arr (F.map u v s)
  map_on _ _ _ := ⟨by rw [L.src_arr, src_map], by rw [L.tgt_arr, tgt_map]⟩

/-- Object-values satisfy P. -/
def All (P : C.Ob → Prop) : Prop := ∀ ⦃u⦄, u ∈ F.dom → P (F.obj u)

open scoped Classical in
/-- Constructor allowing junk on ill-typed maps. -/
def of (S : Finset ℕ) (D : Set (HMat ℕ)) (X : HMat ℕ → C.Ob)
    (f : HMat ℕ → HMat ℕ → T.A → C.Arr) : Pen T C where
  supp := S
  dom := D
  obj := X
  map u v s :=
    if f u v s :ₒ X u ⟶ X v then f u v s else (X u).zero (X v)
  map_on u v s := by
    split
    · assumption
    · exact ⟨rfl, rfl⟩

lemma of_map {S : Finset ℕ} {D : Set (HMat ℕ)} {X : HMat ℕ → C.Ob}
    {f : HMat ℕ → HMat ℕ → T.A → C.Arr} {u v s}
    (h : f u v s :ₒ X u ⟶ X v) : (of S D X f).map u v s = f u v s := by
  unfold of; dsimp; rw [ite_eq_left h]

instance : Inhabited (Pen T C) :=
  ⟨.of ∅ ∅ (fun _ => 0) (fun _ _ _ => (0 : C.Ob).id)⟩

end Pen
end OAI.NumberTheory.BSD.RADCOM
