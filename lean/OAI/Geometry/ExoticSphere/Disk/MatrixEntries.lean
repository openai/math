import OAI.RepresentationTheory.Graded.ScalarDiagram

/-!
We give conditions for extending matrix evaluations from one disk to arbitrary contexts, using
transport and factorization across cuts.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Disk.MatrixEntries

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG MonoidalCategory
open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.Truncation.SupportCone
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}
    {G : Type} [Group G] {O : CoordinateRing G}
    {P : MatrixLabels (SlotSystem.slots J) O}
    {X : SplitDiagram J DGCat}

structure Indices (P : MatrixLabels (SlotSystem.slots J) O) (X : SplitDiagram J DGCat) where
  key {x : J} : (X.obj x).Obj → P.Label x
  map_key {x y : J} {f : x ⟶ y} (hf : Active f) (s : (X.obj x).Obj) :
    P.tag f (key s) = key ((X.map hf).obj s)
  left_key {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : (X.obj x).Obj) :
    P.tag p (key s) = key ((X.split c).obj s).1
  right_key {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (s : (X.obj x).Obj) :
    P.tag q (key s) = key ((X.split c).obj s).2

variable {K : MatrixEntries.Indices P X}

abbrev Indices.idx (K : MatrixEntries.Indices P X) (s : (X.obj x).Obj) := P.idx (K.key s)

namespace Indices
variable (K : MatrixEntries.Indices P X)

def col {f : x ⟶ y} (hf : Active f) {s : (X.obj x).Obj} (i : K.idx s) :
    K.idx ((X.map hf).obj s) :=
  P.transportIndex (K.map_key hf s) (P.col f i)

def left {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {s : (X.obj x).Obj} (i : K.idx s) :
    K.idx ((X.split c).obj s).1 :=
  P.transportIndex (K.left_key c s) (P.col p i)

def right {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    {s : (X.obj x).Obj} (i : K.idx s) :
    K.idx ((X.split c).obj s).2 :=
  P.transportIndex (K.right_key c s) (P.col q i)

theorem bij {f : x ⟶ y} (hf : Active f) (s : (X.obj x).Obj) :
    Function.Bijective (K.col hf (s := s)) :=
  (P.transportIndex (K.map_key hf s)).bijective.comp (P.col_active hf _)

def equiv {f : x ⟶ y} (hf : Active f) (s : (X.obj x).Obj) :
    K.idx s ≃ K.idx ((X.map hf).obj s) :=
  Equiv.ofBijective _ (K.bij hf s)

end Indices

structure MatrixEvaluation (K : MatrixEntries.Indices P X) (x : J) where
  evaluate {s t : (X.obj x).Obj} :
    Morita.Cohomology ((X.obj x).homComplex s t) →ₗ[ℂ] Matrix (K.idx t) (K.idx s) ℂ
  mem_block {s t : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex s t)) :
    evaluate u ∈ P.scalarHom (K.key s) (K.key t)
  zero_of_degree_ne {s t : (X.obj x).Obj} {u : Morita.Cohomology ((X.obj x).homComplex s t)} {d : Degree} :
    d ≠ 0 → Morita.Homogeneous d u → evaluate u = 0
  unit (s : (X.obj x).Obj) : evaluate ((X.obj x).bundled.underlying.one s) = 1
  mul {r s t : (X.obj x).Obj}
      (a : (X.obj x).bundled.cohomology s t) (b : (X.obj x).bundled.cohomology r s) :
    evaluate (a ⋄ b) = evaluate a * evaluate b

namespace MatrixEvaluation
variable (E : MatrixEvaluation K x)

def along {f : y ⟶ x} (hf : Active f)
    {s t : (X.obj y).Obj} :
    Morita.Cohomology ((X.obj y).homComplex s t) →ₗ[ℂ] Matrix (K.idx t) (K.idx s) ℂ where
  toFun u := (E.evaluate (chainMap (mapH ((X.map hf).map s t)) u)).submatrix
    (K.col hf) (K.col hf)
  map_add' u v := by rw [map_add,map_add]; rfl
  map_smul' r u := by rw [map_smul,map_smul]; rfl

theorem along_entry {f : y ⟶ x} (hf : Active f) {s t : (X.obj y).Obj}
    (u : Morita.Cohomology ((X.obj y).homComplex s t)) (i : K.idx s) (j : K.idx t) :
    E.along hf u j i =
      E.evaluate (mapH ((X.map hf).map s t) u) (K.col hf j) (K.col hf i) :=
  rfl

def IndependentOfMap {f g : y ⟶ x} (hf : Active f) (hg : Active g) : Prop :=
  ∀ {s t : (X.obj y).Obj} (u : Morita.Cohomology ((X.obj y).homComplex s t)), E.along hf u =
    E.along hg u

def Fixes {f : x ⟶ x} (hf : Active f) : Prop :=
  ∀ {s t : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex s t)), E.along hf u =
    E.evaluate u

def PreservesProduct {p q m : y ⟶ x} (c : Cuts p q) (hm : Active m) : Prop :=
  ∀ {s t : (X.obj y).Obj} (u : Morita.Cohomology ((X.obj y).homComplex s t))
    (w : Morita.Cohomology ((X.obj x).homComplex ((X.split c).obj s).1 ((X.split c).obj t).1))
    (v : Morita.Cohomology ((X.obj x).homComplex ((X.split c).obj s).2 ((X.split c).obj t).2)),
    mapH ((X.split c).map s t) u = Morita.crossProduct w v →
    ∀ (i : K.idx s) (j : K.idx t),
      E.along hm u j i =
        E.evaluate w (K.left c j) (K.left c i) * E.evaluate v (K.right c j) (K.right c i)

end MatrixEvaluation
end Disk.MatrixEntries

end

end OAI.Geometry.ExoticSphere

/-! Transporting entries, including through a cut square. An entry to read is a cohomology class
and a column on each side. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Disk.MatrixEntries

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG MonoidalCategory
open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.Truncation.SupportCone
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}
    {G : Type} [Group G] {O : CoordinateRing G}
    {P : MatrixLabels (SlotSystem.slots J) O}
    {X : SplitDiagram J DGCat}

structure Entry (A : DGCat) where
  src : A.Obj
  tgt : A.Obj
  val : Morita.Cohomology (A.homComplex src tgt)

namespace Entry
variable {A B C D : DGCat}

def map (f : A ⟶ B) (g : MatrixEntries.Entry A) : MatrixEntries.Entry B :=
  ⟨_, _, mapH (f.map _ _) g.val⟩

def pair (g : MatrixEntries.Entry A) (k : MatrixEntries.Entry B) : MatrixEntries.Entry (A ⊗ B) :=
  ⟨(g.src, k.src), (g.tgt, k.tgt), Morita.crossProduct g.val k.val⟩

lemma map_id (g : MatrixEntries.Entry A) : g.map (𝟙 A) = g := by
  refine congrArg (mk g.src g.tgt) ?_
  change mapH (A.homComplex _ _).id g.val = g.val
  rw [mapH_id]; rfl

lemma map_comp (g : MatrixEntries.Entry A) (f : A ⟶ B) (h : B ⟶ C) :
    g.map (f ≫ h) = (g.map f).map h := by
  refine congrArg (mk (h.obj _) (h.obj _)) ?_
  exact congrArg (fun u => chainMap u g.val) (mapH_comp (h.map _ _) (f.map _ _))

lemma map_pair (g : MatrixEntries.Entry A) (h : MatrixEntries.Entry C) (f : A ⟶ B) (k : C ⟶ D) :
    (g.pair h).map (f ⊗ₘ k) = (g.map f).pair (h.map k) := by
  rcases g with ⟨s, t, u⟩
  rcases h with ⟨s', t', v⟩
  obtain ⟨_, _, rfl⟩ := (A.homComplex s t).surj u
  obtain ⟨_, _, rfl⟩ := (C.homComplex s' t').surj v
  rfl

end Entry

variable {K : MatrixEntries.Indices P X}

structure IndexedEntry (K : MatrixEntries.Indices P X) (x : J) where
  g : MatrixEntries.Entry (X.obj x)
  i : K.idx g.src
  j : K.idx g.tgt

namespace IndexedEntry

def of {s t : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex s t)) (i : K.idx s)
    (j : K.idx t) :
    IndexedEntry K x :=
  ⟨⟨_, _, u⟩, i, j⟩

def indices (u : IndexedEntry K x) : P.Index x × P.Index x :=
  (P.index u.i, P.index u.j)

def shift (P : MatrixLabels (SlotSystem.slots J) O) (f : x ⟶ y) :=
  Prod.map (P.indexMap f) (P.indexMap f)

theorem shift_id (s) : shift P (𝟙 x) s = s :=
  Prod.ext (P.index_id _) (P.index_id _)

theorem shift_comp (f : x ⟶ y) (h : y ⟶ z) (s) :
    shift P (f ≫ h) s = shift P h (shift P f s) :=
  Prod.ext (P.index_comp ..) (P.index_comp ..)

theorem ext {u v : IndexedEntry K x} (a : u.g = v.g) (b : u.indices = v.indices) : u = v := by
  rcases u with ⟨_, i, j⟩
  rcases v with ⟨_, k, l⟩
  cases a
  have h : i = k := P.index_injective _ (congrArg Prod.fst b)
  have k : j = l := P.index_injective _ (congrArg Prod.snd b)
  cases h; cases k; rfl

def map {f : x ⟶ y} (hf : Active f) (u : IndexedEntry K x) : IndexedEntry K y :=
  ⟨u.g.map (X.map hf), K.col hf u.i, K.col hf u.j⟩

theorem indices_map {f : x ⟶ y} (hf : Active f) (u : IndexedEntry K x) :
    (u.map hf).indices = shift P f u.indices :=
  Prod.ext (P.index_cast ..) (P.index_cast ..)

theorem map_id (u : IndexedEntry K x) : u.map (.id x) = u := by
  refine ext ?_ ?_
  · change u.g.map _ = _
    rw [X.map_id, Entry.map_id]
  rw [indices_map, shift_id]

theorem map_comp {f : x ⟶ y} {h : y ⟶ z} (hf : Active f) (hh : Active h)
    (u : IndexedEntry K x) :
    u.map (hf.comp hh) = (u.map hf).map hh := by
  refine ext ?_ ?_
  · change u.g.map _ = _
    rw [X.map_comp, MatrixEntries.Entry.map_comp]; rfl
  rw [indices_map, indices_map, indices_map, shift_comp]

variable {p : x ⟶ a} {q : x ⟶ b}

structure Factorization (c : Cuts p q) (u : IndexedEntry K x) (v : IndexedEntry K a)
    (w : IndexedEntry K b) :
    Prop where
  split : u.g.map (X.split c) = v.g.pair w.g
  l : v.indices = shift P p u.indices
  r : w.indices = shift P q u.indices

theorem factorization (c : Cuts p q)
    {s t : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex s t))
    (v : Morita.Cohomology ((X.obj a).homComplex ((X.split c).obj s).1 ((X.split c).obj t).1))
    (w : Morita.Cohomology ((X.obj b).homComplex ((X.split c).obj s).2 ((X.split c).obj t).2))
    (e : mapH ((X.split c).map s t) u = Morita.crossProduct v w)
    (i : K.idx s) (j : K.idx t) :
    Factorization c (of u i j)
      (of v (K.left c i) (K.left c j))
      (of w (K.right c i) (K.right c j)) where
  split := congrArg (Entry.mk _ _) e
  l := Prod.ext (P.index_cast ..) (P.index_cast ..)
  r := Prod.ext (P.index_cast ..) (P.index_cast ..)

theorem Factorization.cases
    {c : Cuts p q} {u : IndexedEntry K x} {v : IndexedEntry K a} {w : IndexedEntry K b}
    (h : Factorization c u v w) :
    ∃ (g : Morita.Cohomology ((X.obj a).homComplex ((X.split c).obj u.g.src).1
          ((X.split c).obj u.g.tgt).1))
      (k : Morita.Cohomology ((X.obj b).homComplex ((X.split c).obj u.g.src).2
            ((X.split c).obj u.g.tgt).2)),
      mapH ((X.split c).map _ _) u.g.val = Morita.crossProduct g k ∧
      v = of g (K.left c u.i) (K.left c u.j) ∧
      w = of k (K.right c u.i) (K.right c u.j) := by
  have e₁ : ((X.split c).obj u.g.src).1 = v.g.src :=
    congrArg Prod.fst (congrArg Entry.src h.split)
  have e₂ : ((X.split c).obj u.g.tgt).1 = v.g.tgt :=
    congrArg Prod.fst (congrArg Entry.tgt h.split)
  have e₃ : ((X.split c).obj u.g.src).2 = w.g.src :=
    congrArg Prod.snd (congrArg Entry.src h.split)
  have e₄ : ((X.split c).obj u.g.tgt).2 = w.g.tgt :=
    congrArg Prod.snd (congrArg Entry.tgt h.split)
  rcases v with ⟨⟨_, _, g⟩, _, _⟩
  rcases w with ⟨⟨_, _, k⟩, _, _⟩
  cases e₁; cases e₂; cases e₃; cases e₄
  have helper {A : DGCat} {s t : A.Obj} {r s' : Morita.Cohomology (A.homComplex s t)}
      (e : Entry.mk s t r = Entry.mk s t s') : r = s' := by cases e; rfl
  have i : mapH ((X.split c).map _ _) u.g.val = Morita.crossProduct g k :=
    helper (s := (X.split c).obj _) (t := (X.split c).obj _) h.split
  have j := factorization c _ _ _ i u.i u.j
  exact ⟨_, _, i, ext rfl (h.l.trans j.l.symm), ext rfl (h.r.trans j.r.symm)⟩

theorem Factorization.map {a' b' : J} {p' : y ⟶ a'} {q' : y ⟶ b'}
    {c : Cuts p q} (d : Cuts p' q')
    {u : IndexedEntry K x} {v : IndexedEntry K a} {w : IndexedEntry K b}
    (h : Factorization c u v w)
    {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) :
    Factorization d (u.map hf) (v.map hl) (w.map hr) where
  split := by
    change (u.g.map _).map _ = _
    rw [← MatrixEntries.Entry.map_comp, X.natural c d hf hl hr el er, MatrixEntries.Entry.map_comp,
        h.split,
      Entry.map_pair]
    rfl
  l := by rw [indices_map,indices_map,h.l,← shift_comp,← shift_comp,el]
  r := by rw [indices_map,indices_map,h.r,← shift_comp,← shift_comp,er]

end IndexedEntry

namespace MatrixEvaluation

variable (E : MatrixEvaluation K x)

def value (u : IndexedEntry K x) : ℂ :=
  E.evaluate u.g.val u.j u.i

theorem value_map {f : y ⟶ x} (hf : Active f) (u : IndexedEntry K y) :
    E.value (u.map hf) = E.along hf u.g.val u.j u.i := rfl

theorem independentOfMap_iff {f g : y ⟶ x} (hf : Active f) (hg : Active g) :
    E.IndependentOfMap hf hg ↔ ∀ u : IndexedEntry K y, E.value (u.map hf) = E.value (u.map hg) :=
  ⟨fun h u => congrArg (fun m => m u.j u.i) (h u.g.val),
   fun h _ _ u => Matrix.ext fun j i => h (.of u i j)⟩

theorem fixes_iff {f : x ⟶ x} (hf : Active f) :
    E.Fixes hf ↔ ∀ u : IndexedEntry K x, E.value (u.map hf) = E.value u :=
  ⟨fun h u => congrArg (fun m => m u.j u.i) (h u.g.val),
   fun h _ _ u => Matrix.ext fun j i => h (.of u i j)⟩

theorem preservesProduct_iff {p q m : y ⟶ x} (c : Cuts p q) (hm : Active m) :
    E.PreservesProduct c hm ↔
      ∀ (u : IndexedEntry K y) (v w : IndexedEntry K x), IndexedEntry.Factorization c u v w →
        E.value (u.map hm) = E.value v * E.value w := by
  constructor
  · intro h u v w e
    obtain ⟨v', w', a, rfl, rfl⟩ := e.cases
    rw [E.value_map]
    exact h u.g.val v' w' a u.i u.j
  · intro h s t u v w e i j
    specialize h _ _ _ (IndexedEntry.factorization c u v w e i j)
    rw [E.value_map] at h
    exact h

end MatrixEvaluation

end Disk.MatrixEntries

end

end OAI.Geometry.ExoticSphere

/-! The algebraic criterion to extend an `MatrixEvaluation`. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Disk.MatrixEntries

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG MonoidalCategory
open OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.Truncation.SupportCone
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}
    {G : Type} [Group G] {O : CoordinateRing G}
    {P : MatrixLabels (SlotSystem.slots J) O}
    {X : SplitDiagram J DGCat}

def Collects (x : J) : Prop :=
  ∀ y, ∃ f : y ⟶ x, Active f

def CoversCuts (r s : y ⟶ x) : Prop :=
  ∀ {z a b : J} {p : z ⟶ a} {q : z ⟶ b}, Cuts p q →
    ∃ (f : z ⟶ y) (l : a ⟶ x) (k : b ⟶ x),
      Active f ∧ Active l ∧ Active k ∧ f ≫ r = p ≫ l ∧ f ≫ s = q ≫ k

variable {K : MatrixEntries.Indices P X}

structure Generators (E : MatrixEvaluation K x) : Prop where
  segal : X.Segal
  terminalArity : Collects x
  independent : ∀ {z : J} {f g : z ⟶ x} (hf : Active f) (hg : Active g), E.IndependentOfMap hf hg
  binaryGenerator : ∃ (y : J) (r s m : y ⟶ x) (c : Cuts r s) (hm : Active m),
    CoversCuts r s ∧ E.PreservesProduct c hm

namespace Generators
variable {E : MatrixEvaluation K x} (h : Generators E)

def evaluation {s t : (X.obj z).Obj} :
    Morita.Cohomology ((X.obj z).homComplex s t) →ₗ[ℂ] Matrix (K.idx t) (K.idx s) ℂ :=
  E.along (h.terminalArity z).choose_spec

theorem evaluation_eq {s t : (X.obj z).Obj} {f : z ⟶ x} (hf : Active f)
    (u : Morita.Cohomology ((X.obj z).homComplex s t)) : h.evaluation u = E.along hf u :=
  h.independent _ hf u

def coefficient (u : IndexedEntry K z) : ℂ :=
  h.evaluation u.g.val u.j u.i

theorem via {f : z ⟶ x} (hf : Active f) (u : IndexedEntry K z) :
    h.coefficient u = E.value (u.map hf) := by
  rw [coefficient, h.evaluation_eq hf, E.value_map]

theorem agrees {s t : (X.obj x).Obj} (u : Morita.Cohomology ((X.obj x).homComplex s t)) :
    h.evaluation u = E.evaluate u := by
  ext j i
  change h.coefficient (.of u i j) = _
  rw [h.via (.id x), IndexedEntry.map_id]
  rfl

theorem natural {f : z ⟶ y} (hf : Active f) (u : IndexedEntry K z) :
    h.coefficient (u.map hf) = h.coefficient u := by
  obtain ⟨g, hg⟩ := h.terminalArity y
  rw [h.via hg, h.via (hf.comp hg), IndexedEntry.map_comp]

variable {p : z ⟶ a} {q : z ⟶ b}

theorem cuts {u : IndexedEntry K z} {v : IndexedEntry K a} {w : IndexedEntry K b}
    (c : Cuts p q) (e : IndexedEntry.Factorization c u v w) :
    h.coefficient u = h.coefficient v * h.coefficient w := by
  obtain ⟨y, r, s, m, d, hm, runs, pair⟩ := h.binaryGenerator
  obtain ⟨f, l, k, hf, hl, hk, el, ek⟩ := runs c
  rw [h.via (hf.comp hm), h.via hl, h.via hk, IndexedEntry.map_comp hf hm]
  exact (E.preservesProduct_iff d hm).mp pair _ _ _ (e.map d hf hl hk el ek)

theorem splits (c : Cuts p q) {s t : (X.obj z).Obj}
    (u : Morita.Cohomology ((X.obj z).homComplex s t))
    (v : Morita.Cohomology ((X.obj a).homComplex ((X.split c).obj s).1 ((X.split c).obj t).1))
    (w : Morita.Cohomology ((X.obj b).homComplex ((X.split c).obj s).2 ((X.split c).obj t).2))
    (e : mapH ((X.split c).map s t) u = Morita.crossProduct v w)
    (i : K.idx s) (j : K.idx t) :
    h.evaluation u j i =
      h.evaluation v (K.left c j) (K.left c i) * h.evaluation w (K.right c j) (K.right c i) := by
  have h := h.cuts c (IndexedEntry.factorization c u v w e i j)
  unfold coefficient at h
  exact h

theorem unit (s : (X.obj z).Obj) :
    h.evaluation ((X.obj z).bundled.underlying.one s) = 1 := by
  obtain ⟨f, hf⟩ := h.terminalArity z
  rw [h.evaluation_eq hf]
  have e :
      mapH ((X.map hf).map s s) ((X.obj z).bundled.underlying.one s) =
        (X.obj x).bundled.underlying.one ((X.map hf).obj s) :=
    (Truncation.totalCohomology.map (X.map hf)).map_unit s
  ext j i
  rw [E.along_entry, e, E.unit]
  exact congrArg (fun A => A j i) (Matrix.submatrix_one (α := ℂ) _ (K.bij hf s).1)

theorem mul {r s t : (X.obj z).Obj}
    (a : (X.obj z).bundled.cohomology s t) (b : (X.obj z).bundled.cohomology r s) :
    h.evaluation (a ⋄ b) = h.evaluation a * h.evaluation b := by
  obtain ⟨f, hf⟩ := h.terminalArity z
  rw [h.evaluation_eq hf, h.evaluation_eq hf, h.evaluation_eq hf]
  have e :
      mapH ((X.map hf).map r t) (a ⋄ b) =
        (X.obj x).bundled.underlying.mul (mapH ((X.map hf).map s t) a) (mapH ((X.map hf).map r s) b) :=
    (Truncation.totalCohomology.map (X.map hf)).map_comp a b
  have d {s t : (X.obj z).Obj} (v : Morita.Cohomology ((X.obj z).homComplex s t)) :
      E.along hf v = (E.evaluate (mapH ((X.map hf).map s t) v)).submatrix
        (K.equiv hf t) (K.equiv hf s) := rfl
  rw [d, d, d, e, E.mul, Matrix.submatrix_mul_equiv]

theorem zero_of_degree_ne {s t : (X.obj z).Obj} {u : Morita.Cohomology ((X.obj z).homComplex s t)}
    {d : Degree}
    (hd : d ≠ 0) (hu : Morita.Homogeneous d u) :
    h.evaluation u = 0 := by
  obtain ⟨f, hf⟩ := h.terminalArity z
  ext j i
  rw [h.evaluation_eq hf, E.along_entry, E.zero_of_degree_ne (u := (mapH ((X.map hf).map s t)) u) hd
      ((mapH ((X.map hf).map s t)).preservesDegree hu)]
  rfl

end Generators

private theorem arity_lt {p : z ⟶ a} (hp : Projects p)
    (i : Slot z) (hi : i ∉ live p) :
    Nat.card (Slot a) < Nat.card (Slot z) := by
  let := Fintype.ofFinite (Slot a)
  let := Fintype.ofFinite (Slot z)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective
    ((SlotSystem.slots J).sourceSlot hp) ((SlotSystem.slots J).sourceSlot_injective hp) ?_
  intro h
  obtain ⟨j, e⟩ := h i
  exact hi ⟨j, ((SlotSystem.slots J).loc_projects hp _ _).mpr e.symm⟩

private theorem induction_on_arity
    (motive : J → Prop)
    (base : ∀ (z : J), Subsingleton (Slot z) → motive z)
    (step : ∀ {z a b : J} {p : z ⟶ a} {q : z ⟶ b}, Cuts p q →
      motive a → motive b → motive z)
    (z : J) : motive z := by
  induction z using (measure fun z : J => Nat.card (Slot z)).wf.induction with
  | h z ih =>
    cases subsingleton_or_nontrivial (Slot z)
    · exact base z ‹_›
    obtain ⟨i, j, ne⟩ := exists_pair_ne (Slot z)
    obtain ⟨a, p, hp, lp⟩ := HasProjections.proj_exists z {i}
    obtain ⟨b, q, hq, lq⟩ := HasProjections.proj_exists z ({i}ᶜ)
    have c : Cuts p q := ⟨hp, hq, by rw [lp, lq]⟩
    exact step c (ih a (arity_lt hp j (by simpa [lp] using ne.symm)))
      (ih b (arity_lt hq i (by simp [lq])))

private theorem tensor_mem {p : z ⟶ a} {q : z ⟶ b} (c : Cuts p q)
    {s t : P.Label z} {sa ta : P.Label a} {sb tb : P.Label b}
    (esa : P.tag p s = sa) (eta : P.tag p t = ta)
    (esb : P.tag q s = sb) (etb : P.tag q t = tb)
    (u : Matrix (P.idx t) (P.idx s) ℂ)
    {v : Matrix (P.idx ta) (P.idx sa) ℂ} {w : Matrix (P.idx tb) (P.idx sb) ℂ}
    (hv : v ∈ P.scalarHom sa ta) (hw : w ∈ P.scalarHom sb tb)
    (e : ∀ (i : P.idx s) (j : P.idx t),
      u j i = v (P.transportIndex eta (P.col p j)) (P.transportIndex esa (P.col p i)) *
        w (P.transportIndex etb (P.col q j)) (P.transportIndex esb (P.col q i))) :
    u ∈ P.scalarHom s t := by
  cases esa; cases eta; cases esb; cases etb
  let A := (P.scalarCategory a).homComplex (P.tag p s) (P.tag p t)
  let B := (P.scalarCategory b).homComplex (P.tag q s) (P.tag q t)
  let vv : A := ⟨v, hv⟩
  let ww : B := ⟨w, hw⟩
  obtain ⟨u', hu⟩ := (P.scalarDiagram_split_bij c s t).2 ((product A B).e vv ww)
  have hu' := (P.scalarDiagram_split_iff c u' vv ww).mp hu
  have eq : u = P.matrix u' := Matrix.ext fun j i => (e i j).trans (hu' i j).symm
  rw [eq]
  exact u'.property

namespace MatrixEvaluation

theorem mem_small (E : MatrixEvaluation K x) (h : Subsingleton (Slot z))
    {f : z ⟶ x} (hf : Active f)
    {s t : (X.obj z).Obj} (u : Morita.Cohomology ((X.obj z).homComplex s t)) :
    E.along hf u ∈ P.scalarHom (K.key s) (K.key t) := by
  refine (MatrixModule.mem_scalar ..).mpr fun g => ?_
  have exists_pull : ∃ k, (SlotSystem.slots J).pull hf k = g := by
    cases isEmpty_or_nonempty (Slot z)
    · exact ⟨fun _ => 1, funext fun i => isEmptyElim (α := Slot z) i⟩
    · obtain ⟨i⟩ := ‹Nonempty (Slot z)›
      exact ⟨fun _ => g i, funext fun j => congrArg g (h.elim i j)⟩
  obtain ⟨k, rfl⟩ := exists_pull
  have move (s : (X.obj z).Obj) :
      (P.matrixModule (K.key s)).m ((SlotSystem.slots J).pull hf k) =
        ((P.matrixModule (K.key ((X.map hf).obj s))).m k).submatrix (K.equiv hf s) (K.equiv hf s) := by
    ext j i
    exact ((P.m_cast k (K.map_key hf s) (P.col f j) (P.col f i)).trans
      (P.m_active hf k j i)).symm

  have al : E.along hf u =
      (E.evaluate (mapH ((X.map hf).map s t) u)).submatrix (K.equiv hf t) (K.equiv hf s) := rfl
  rw [al, move, move, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    (MatrixModule.mem_scalar ..).mp (E.mem_block _) k]

end MatrixEvaluation

namespace Generators
variable {E : MatrixEvaluation K x} (h : Generators E)

private theorem via_pair {A B C : DGCat} (f : C ⟶ A ⊗ B) (hf : DGCat.QuasiFullyFaithful f)
    (s t : C.Obj)
    (p : Morita.Cohomology (C.homComplex s t) → Prop)
    (zero : p 0) (add : ∀ u v, p u → p v → p (u + v))
    (pair : ∀ (u : Morita.Cohomology (C.homComplex s t))
      (v : Morita.Cohomology (A.homComplex (f.obj s).1 (f.obj t).1))
      (w : Morita.Cohomology (B.homComplex (f.obj s).2 (f.obj t).2)),
      mapH (f.map s t) u = Morita.crossProduct v w → p u)
    (u : Morita.Cohomology (C.homComplex s t)) : p u := by
  let e := LinearEquiv.ofBijective _ (Truncation.TotalCohomology.ff_chain hf s t)
  obtain ⟨u, rfl⟩ := e.symm.surjective u
  induction u using Morita.Kunneth.induction with
  | zero => rw [map_zero]; exact zero
  | add a b h k => rw [map_add]; exact add _ _ h k
  | outer v w => exact pair _ _ _ (e.apply_symm_apply _)

theorem mem_block {s t : (X.obj z).Obj} (u : Morita.Cohomology ((X.obj z).homComplex s t)) :
    h.evaluation u ∈ P.scalarHom (K.key s) (K.key t) := by

  refine induction_on_arity (fun z => ∀ (s t : (X.obj z).Obj) (u : Morita.Cohomology
        ((X.obj z).homComplex s t)),
    h.evaluation u ∈ P.scalarHom (K.key s) (K.key t)) ?_ ?_ z s t u
  · intro z d s t u
    obtain ⟨f, hf⟩ := h.terminalArity z
    rw [h.evaluation_eq hf]
    exact E.mem_small d hf u
  intro z a b p q c ha hb s t u
  refine via_pair (X.split c) (h.segal c).1 s t
    (fun u => h.evaluation u ∈ P.scalarHom (K.key s) (K.key t)) ?_ ?_ ?_ u
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add]; exact Submodule.add_mem _ hu hv
  intro u v w e
  exact tensor_mem c (K.left_key c s) (K.left_key c t)
    (K.right_key c s) (K.right_key c t) _
    (ha _ _ v) (hb _ _ w)
    (fun i j => h.splits c u v w e i j)

def matrixRepresentation : P.ScalarRealization X where
  label := K.key
  map_label := K.map_key
  left_label := K.left_key
  right_label := K.right_key
  read := h.evaluation
  mem := h.mem_block
  gr := h.zero_of_degree_ne
  unit := h.unit
  mul := h.mul
  map hf s t u i j := by
    have v := h.natural hf (.of u i j)
    unfold coefficient at v
    exact v
  split := h.splits

end Generators

theorem scalarDiagram_ext {L : SlotSystem J} {P : MatrixLabels L O}
    (h : Collects x) {u v : X ⟶ P.scalarDiagram}
    (obj : ∀ (z : J) s, (u.app z).obj s = (v.app z).obj s)
    (hub : u.app x = v.app x) : u = v := by
  refine SplitDiagram.Hom.ext (funext fun z => ?_)
  obtain ⟨f, hf⟩ := h z
  have e : u.app z ≫ P.scalarDiagram.map hf = v.app z ≫ P.scalarDiagram.map hf := by
    rw [← u.natural, ← v.natural, hub]
  refine DGCat.hom_ext (obj z) ?_
  intro s t
  set l := DGCat.on _ _ _
  set r := DGCat.on _ _ _
  let k := DGCat.on (P.scalarDiagram.map hf) (a := (v.app z).obj s) (b := (v.app z).obj t) rfl rfl
  have ee : l ≫ k = r ≫ k :=
    (DGCat.on_comp _ _ (obj z s) (obj z t) rfl rfl).trans
      ((DGCat.on_congr e _ _ _ _).trans (DGCat.on_comp _ _ rfl rfl rfl rfl).symm)
  refine CochainMap.eq_of_apply_eq fun a => P.matrix_inj (Matrix.ext fun j i => ?_)
  have ee' : chainMap (((P.scalarDiagram.map hf).map _ _)) (chainMap l a) =
      chainMap (((P.scalarDiagram.map hf).map _ _)) (chainMap r a) :=
    congrArg (fun w => chainMap w a) ee

  change P.matrix (chainMap l a) j i = P.matrix (chainMap r a) j i
  rw [← P.scalarDiagram_map hf _ i j, ee', P.scalarDiagram_map]

end Disk.MatrixEntries

end

end OAI.Geometry.ExoticSphere
