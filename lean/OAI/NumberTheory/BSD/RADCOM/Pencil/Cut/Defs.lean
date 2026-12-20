module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} (F : Pen T C)

def full (u : HMat ℕ) : C.Cut := (F.obj u).full

/-- A family of cuts on the pencil module, stable under all section maps. -/
structure Stable (X : HMat ℕ → C.Cut) : Prop where
  le {u} : u ∈ F.dom → X u ≤ (F.obj u).full
  action {u v s} : u ∈ F.dom → v ∈ F.dom → s ∈ T.H (v-u) →
    (F.map u v s).map (X u) ≤ X v

/-- Two sections jointly detect membership in a cut. -/
def Detect (X : HMat ℕ → C.Cut) (u v : HMat ℕ) (s t : T.A) : Prop :=
  (F.map u v s).comap (X v) ⊓ (F.map u v t).comap (X v) ≤ X u

/-- Two sections jointly generate a cut. -/
def Generate (X : HMat ℕ → C.Cut) (u v : HMat ℕ) (s t : T.A) : Prop :=
  X v ≤ (F.map u v s).map (X u) ⊔ (F.map u v t).map (X u)

/-- Stable cut satisfying the pencil column membership rule. On a Lex
module this corresponds to a Lex pencil submodule. -/
structure LexCut (X : HMat ℕ → C.Cut) : Prop extends F.Stable X where
  detect {u d : HMat ℕ} {s t} : u ∈ F.dom → u+d ∈ F.dom → d.Step →
    T.Pencil d s t → F.Detect X u (u+d) s t

/-- Also satisfying the pencil row generation rule. On a Lex module
this corresponds to an Ex pencil submodule. -/
structure FlatCut (X : HMat ℕ → C.Cut) : Prop extends F.LexCut X where
  generate {u d : HMat ℕ} {s t} : u ∈ F.dom → u+d ∈ F.dom → u+d+d ∈ F.dom → d.Step →
    T.Pencil d s t → F.Generate X (u+d) (u+d+d) s t

/-- Weaker raw lex condition used for extension: some pencil on
each axis suffices. Intended for `Grid` domains. -/
structure RawLexCut (X : HMat ℕ → C.Cut) : Prop extends F.Stable X where
  axes {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • HMat.diagId {i}) s t ∧
    ∀ u ∈ F.dom, F.Detect X u (u + q • HMat.diagId {i}) s t

/-- Weaker raw flat condition used for extension: some pencil on
each axis suffices. Intended for `Grid` domains. -/
structure RawFlatCut (X : HMat ℕ → C.Cut) : Prop extends F.Stable X where
  axes {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • HMat.diagId {i}) s t ∧
    ∀ u ∈ F.dom, F.Detect X u (u + q • HMat.diagId {i}) s t ∧
      F.Generate X (u + q • HMat.diagId {i}) (u + q • HMat.diagId {i} + q • HMat.diagId {i}) s t

/-- Pencil action with mono columns. Weaker than `Lex`;
occurs on quotient by a lex cut. -/
structure Separated : Prop extends Domain F.supp F.dom, F.Act where
  mono {u d s t} : u ∈ F.dom → d.On F.supp → d.Step → T.Pencil d s t →
    (F.col u d s t).Mono

/-- Submodule on a stable cut. -/
def sub [C.Reg] (X : HMat ℕ → C.Cut) : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := (F.obj u).sub (X u)
  map u v s := (F.map u v s).subMap (X u) (X v)
  map_on u v s := ⟨by rw [Arr.src_subMap, src_map], by rw [Arr.tgt_subMap, tgt_map]⟩

def incl [C.Reg] (X : HMat ℕ → C.Cut) (u : HMat ℕ) : C.Arr :=
  (F.obj u).incl (X u)

/-- Quotient module on a stable cut. -/
def quot [C.Coker] (X : HMat ℕ → C.Cut) : Pen T C where
  supp := F.supp
  dom := F.dom
  obj u := (F.obj u).quot (X u)
  map u v s := (F.map u v s).quotMap (X u) (X v)
  map_on u v s := ⟨by rw [Arr.src_quotMap, src_map], by rw [Arr.tgt_quotMap, tgt_map]⟩

def proj [C.Coker] (X : HMat ℕ → C.Cut) (u : HMat ℕ) : C.Arr :=
  (F.obj u).proj (X u)

/-- Cell between stable cuts. -/
def cell [C.Ab] (X Y : HMat ℕ → C.Cut) : Pen T C :=
  (F.sub Y).quot (fun u => (F.incl Y u).comap (X u))

def cls [C.Ab] (X Y : HMat ℕ → C.Cut) (u : HMat ℕ) : C.Arr :=
  (F.obj u).cls (X u) (Y u)

/-- Closure from a set of widths. Defined, when possible, by
membership tests under *all* sections into that set. This will be
used to extend lex or flat cuts from grids. -/
def closeCut (D : Set (HMat ℕ)) (X : HMat ℕ → C.Cut) (u : HMat ℕ) : C.Cut :=
  Classical.epsilon (fun Y : C.Cut =>
    ∀ x, x ∈ Y ↔ x ∈ (F.obj u).full ∧
      ∀ v ∈ D, ∀ s ∈ T.H (v-u), F.map u v s x ∈ X v)

end OAI.NumberTheory.BSD.RADCOM.Pen
