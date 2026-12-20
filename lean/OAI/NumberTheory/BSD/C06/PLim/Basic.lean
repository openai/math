module

public import OAI.NumberTheory.BSD.C06.Lex.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Transport of left exact modules

For a family `F` of left exact modules and transport `P`, an
`LLink` from `F` to one module `f` is an objectwise family of `P.Link`,
natural in the indexing object of the chart.

* Constructor `lnk` if `P` exact and admits the family everywhere.
* Naturality transfers natural transformations between modules.
* Isomorphisms and changes of links.
* Transfer of acyclicity (also at limits from eventual acyclicity).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

open BSD BSD.AG

variable {ι : Type*} {C : ι → Stage} {D : Stage} (P : Transport C D)
variable {S : LexChart}

def LAdm (F : ∀ i, LexMod S (C i)) : Prop :=
  ∀ U : S.Obj, P.adm (fun i => (F i).obj U)

@[ext] structure LLink (F : ∀ i, LexMod S (C i)) (f : LexMod S D) where
  app (U : S.Obj) : P.Link (fun i => (F i).obj U) (f.obj U)
  rel_map (U V : S.Obj) (a : U.vb ⟶ᵥ V.vb) :
    (app U).relHom (app V) (fun i => (F i).map U V a) (f.map U V a)

variable {P} {F G H : ∀ i, LexMod S (C i)} {f g h : LexMod S D}

section build
variable (P) [P.Exact]

/-- A chosen target. -/
@[implicit_reducible] def lexMod (hadm : P.LAdm F) : LexMod S D where
  obj U := P.obj (hadm U)
  map U V a := P.map (hadm U) (hadm V) (fun i => (F i).map U V a)
  map_id U := by simp [P.map_id]
  map_comp U V W b a := by
    rw [← P.map_comp]
    exact congrArg _ (funext fun i => (F i).map_comp U V W b a)
  map_add U V a b := by
    rw [← P.map_add]
    exact congrArg _ (funext fun i => (F i).map_add ..)
  map_ses U V W a b ses := ⟨(P.root_rel_map ..).injective
    (fun i => ((F i).map_ses U V W ses).1),
    P.map_exact _ _ _ _ _ (fun i => ((F i).map_ses U V W ses).2)⟩

def lnk (hadm : P.LAdm F) : P.LLink F (P.lexMod hadm) where
  app U := P.root (hadm U)
  rel_map _ _ _ := P.root_rel_map ..

theorem has_llink (hadm : P.LAdm F) : ∃ f, Nonempty (P.LLink F f) := ⟨_, ⟨P.lnk hadm⟩⟩

end build

namespace LLink

variable (l : P.LLink F f) (m : P.LLink G g) (n : P.LLink H h)

include l in
theorem adm : P.LAdm F := fun U => (l.app U).adm

abbrev «on» (A : VB S.X) : P.Link (fun i => (F i).on A) (f.on A) := l.app _

theorem rel_hom {A B : VB S.X} (a : A ⟶ᵥ B) :
    (l.on A).relHom (l.on B) (fun i => (F i).hom a) (f.hom a) :=
  l.rel_map _ _ _

def relHom (a : ∀ i, (F i).Hom (G i)) (b : f.Hom g) : Prop :=
  ∀ U, (l.app U).relHom (m.app U) (fun i => (a i).app U) (b.app U)

def relIso (a : ∀ i, (F i).Iso (G i)) (b : f.Iso g) : Prop :=
  ∀ U, (l.app U).relIso (m.app U) (fun i => (a i).app U) (b.app U)

def map (a : ∀ i, (F i).Hom (G i)) : f.Hom g where
  app U := (l.app U).map (m.app U) fun i => (a i).app U
  naturality U V _ :=
    (((l.app V).rel_map ..).comp (l.rel_map ..)).congr_eq
      ((m.rel_map ..).comp ((l.app U).rel_map ..)) (fun i => (a i).naturality ..)

def mapIso (a : ∀ i, (F i).Iso (G i)) : f.Iso g where
  app U := (l.app U).mapIso (m.app U) fun i => (a i).app U
  naturality := (l.map m fun i => (a i).hom).naturality

theorem relMap (a : ∀ i, (F i).Hom (G i)) : l.relHom m a (l.map m a) := fun _ => rfl
theorem relMapIso (a : ∀ i, (F i).Iso (G i)) : l.relIso m a (l.mapIso m a) := fun _ => rfl

theorem rel_id : l.relHom l (fun i => (F i).id) f.id := fun U => (l.app U).rel_id

theorem rel_refl : l.relIso l (fun i => .refl (F i)) (.refl f) := fun U => (l.app U).rel_refl

namespace relHom

variable {l m n}
variable {a : ∀ i, (F i).Hom (G i)} {b b' : f.Hom g}

theorem app (ha : l.relHom m a b) (U : S.Obj) :
    (l.app U).relHom (m.app U) (fun i => (a i).app U) (b.app U) := ha U

theorem unique (ha : l.relHom m a b) (hb : l.relHom m a b') : b = b' :=
  LexMod.Hom.ext fun U => (ha U).unique (hb U)

theorem comp {c : ∀ i, (G i).Hom (H i)} {d : g.Hom h}
    (hc : m.relHom n c d) (ha : l.relHom m a b) :
    l.relHom n (fun i => (c i).comp (a i)) (d.comp b) :=
  fun U => (hc U).comp (ha U)

end relHom

namespace relIso

variable {l m n}
variable {a : ∀ i, (F i).Iso (G i)} {b b' : f.Iso g}

theorem hom (ha : l.relIso m a b) : l.relHom m (fun i => (a i).hom) b.hom := ha

theorem unique (ha : l.relIso m a b) (hb : l.relIso m a b') : b = b' :=
  LexMod.Iso.ext fun U => (ha U).unique (hb U)

theorem symm (ha : l.relIso m a b) : m.relIso l (fun i => (a i).symm) b.symm :=
  fun U => (ha U).symm

theorem trans {c : ∀ i, (G i).Iso (H i)} {d : g.Iso h}
    (ha : l.relIso m a b) (hc : m.relIso n c d) :
    l.relIso n (fun i => (a i).trans (c i)) (b.trans d) :=
  fun U => (ha U).trans (hc U)

end relIso

def change (p : P.LLink F g) : f.Iso g :=
  l.mapIso p fun _ => .refl _

theorem rel_change (p : P.LLink F g) : l.relIso p (fun _ => .refl _) (l.change p) :=
  l.relMapIso _ _

theorem eq_of_rel_id {l p : P.LLink F f}
    (e : l.relHom p (fun i => (F i).id) f.id) : l = p := by
  apply LLink.ext; funext U
  exact Link.eq_of_rel_id (e U)

def move (a : ∀ i, (F i).Iso (G i)) (b : f.Iso g) : P.LLink G g where
  app U := (l.app U).move (fun i => (a i).app U) (b.app U)
  rel_map U V t := by
    have h (A : S.Obj) := ((l.app A).rel_move (fun i => (a i).app A) (b.app A)).hom
    apply (h U).of_comp_surjective (b.app U).surjective
    rw [← b.naturality]
    exact ((h V).comp (l.rel_map U V t)).congr (fun i => (a i).naturality ..)

theorem rel_move (a : ∀ i, (F i).Iso (G i)) (b : f.Iso g) :
    l.relIso (l.move a b) a b := fun _ => Link.rel_move ..

def relink (b : f.Iso g) : P.LLink F g :=
  l.move (fun _ => .refl _) b

theorem rel_relink (b : f.Iso g) :
    l.relIso (l.relink b) (fun _ => .refl _) b := l.rel_move _ _

section exact

variable [P.Exact]
include l

theorem acyclic {A : VB S.X} (e : ∀ i, (F i).Acyclic A) : f.Acyclic A :=
  ⟨fun {_ _ a b} ses => (l.rel_hom a).short (l.rel_hom b) (fun i => (e i).short ses)⟩

theorem exact (e : ∀ i, (F i).Exact) : f.Exact :=
  fun _ => l.acyclic (fun i => e i _)

open Filter
variable [D.Strict] {u : Ultrafilter ι} {s : ι → ℝ} (lim : P.Limit u s)
include lim

theorem acyclic_of_eventually {A : VB S.X}
    (e : ∀ᶠ i in (u : Filter ι), (F i).Acyclic A) : f.Acyclic A := by
  constructor
  intro B C a b ses
  have z := f.hom_ses ses
  exact ⟨z.1, z.2, lim.surjective (l.rel_hom b) (e.mono fun _ k => (k.short ses).2.2)⟩

theorem exact_of_eventually (e : ∀ᶠ i in (u : Filter ι), (F i).Exact) : f.Exact :=
  fun _ => l.acyclic_of_eventually lim (e.mono fun _ k => k _)

include m in
theorem iso_of_eventually (e : ∀ᶠ i in (u : Filter ι), Nonempty ((F i).Iso (G i))) :
    Nonempty (f.Iso g) := by
  classical
  let a (i : ι) : (F i).Hom (G i) :=
    if t : Nonempty ((F i).Iso (G i)) then t.some.hom else 0
  refine ⟨(l.map m a).iso (fun U => lim.bijective (l.relMap m a U) (e.mono ?_))⟩
  intro i t
  rw [show a i = t.some.hom by exact dite_eq_left t]
  exact (t.some.app U).bijective

end exact

end LLink

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
