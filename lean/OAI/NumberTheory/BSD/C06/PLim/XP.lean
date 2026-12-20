module

public import OAI.NumberTheory.BSD.C06.PLim.Basic
public import OAI.NumberTheory.BSD.C06.XP.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Transport of left exact modules, linear and tensor

Extends Basic:

* transfer of linearity and of external product structures.
* push compatibility with `Accompanies`.

Comparison yielding links between external products is postponed (requires
density hypotheses on geometry).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

open BSD BSD.AG

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}

section accompanies

variable {E : Stage} {G : ∀ i, AddFun E (C i)} {H : AddFun E D}
variable [∀ i, (G i).LExact] [H.LExact]
variable {S : LexChart}

def Accompanies.llink (A : P.Accompanies H G) (F : LexMod S E) :
    P.LLink (fun i => F.push (G i)) (F.push H) where
  app U := A.app (F.obj U)
  rel_map _ _ _ := A.rel_map _

end accompanies

namespace LLink

section linear

variable {K : Type} [CommRing K] {S : LexChart} [Over K S.X]
variable {σ : ∀ i, (C i).Scalars K} {τ : D.Scalars K}
variable {F : ∀ i, LexMod S (C i)} {f : LexMod S D} (l : P.LLink F f)
include l

theorem isLinear (h : P.Linear σ τ) (e : ∀ i, (F i).IsLinear (σ i)) :
    f.IsLinear τ where
  map_smul U V a φ :=
    (l.rel_map U V _).congr_eq (h.rel_act a (l.rel_map U V φ)) fun i => (e i).map_smul ..

open Filter
theorem isLinear_of_eventually [P.Exact] [D.Strict] {u : Ultrafilter ι} {s : ι → ℝ}
    (lim : P.Limit u s) (h : P.Linear σ τ)
    (e : ∀ᶠ i in (u : Filter ι), (F i).IsLinear (σ i)) : f.IsLinear τ where
  map_smul U V a φ :=
    lim.hom_eq (l.rel_map U V _) (h.rel_act a (l.rel_map U V φ)) (e.mono fun _ k => k.map_smul ..)

end linear

variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal] {T : LexChart}

section nary

variable {κ : Type} [Finite κ] {S : κ → LexChart} {p : ∀ j, AG.Hom T.X (S j).X}
variable {F F' : ∀ j i, LexMod (S j) (C i)} {f f' : ∀ j, LexMod (S j) D}
variable {G G' : ∀ i, LexMod T (C i)} {g g' : LexMod T D}
variable (l : ∀ j, P.LLink (F j) (f j)) (l' : ∀ j, P.LLink (F' j) (f' j))
variable (m : P.LLink G g) (m' : P.LLink G' g')
variable (X : ∀ i, LexMod.XP p (fun j => F j i) (G i)) (x : LexMod.XP p f g)

def relXP : Prop :=
  ∀ U, (m.on _).relIso (.tensor fun j => (l j).app (U j)) (fun i => (X i).iso U) (x.iso U)

def mapXP : LexMod.XP p f g where
  iso U := (m.on _).mapIso (.tensor fun j => (l j).app (U j)) fun i => (X i).iso U
  naturality U V a := by
    have r W := ((m.on _).rel_mapIso (.tensor fun j => (l j).app (W j))
      fun i => (X i).iso W).hom
    have s := Link.rel_tensor fun j => (l j).rel_map (U j) (V j) (a j)
    exact ((r V).comp (m.rel_hom _)).congr_eq (s.comp (r U)) fun i => (X i).naturality ..

theorem relMapXP : relXP l m X (mapXP l m X) := fun _ => rfl

variable {l m l' m' X x}

theorem relXP.unique {y} (h : relXP l m X x) (k : relXP l m X y) : x = y :=
  LexMod.XP.ext fun U => (h U).unique (k U)

theorem relXP.isMap {X' x'} (h : relXP l m X x) (h' : relXP l' m' X' x')
    {A : ∀ j i, (F j i).Hom (F' j i)} {a : ∀ j, (f j).Hom (f' j)}
    (ha : ∀ j, (l j).relHom (l' j) (A j) (a j))
    {B b} (hb : m.relHom m' B b)
    (e : ∀ i, (X i).IsMap (X' i) (fun j => A j i) (B i)) : x.IsMap x' a b :=
  fun U => ((h' U).hom.comp (hb _)).congr_eq
    ((Link.rel_tensor fun j => ha j (U j)).comp (h U).hom) fun i => e i U

theorem relXP.relink (h : relXP l m X x) (x' : LexMod.XP p f g') (e : g.Iso g')
    (k : ∀ U, (x'.iso U).hom.comp (e.on _).hom = (x.iso U).hom) :
    relXP l (m.relink e) X x' := by
  intro U
  apply (m.rel_relink e _).hom.of_comp_surjective (e.on _).surjective
  rw [k]
  exact (h U).hom

end nary

section binary

variable {S₁ S₂ : LexChart} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
variable {F F' : ∀ i, LexMod S₁ (C i)} {f f' : LexMod S₁ D}
variable {G G' : ∀ i, LexMod S₂ (C i)} {g g' : LexMod S₂ D}
variable {H H' : ∀ i, LexMod T (C i)} {h h' : LexMod T D}
variable (l : P.LLink F f) (l' : P.LLink F' f')
variable (m : P.LLink G g) (m' : P.LLink G' g')
variable (n : P.LLink H h) (n' : P.LLink H' h')
variable (X : ∀ i, LexMod.XP₂ p q (F i) (G i) (H i)) (x : LexMod.XP₂ p q f g h)

def relXP₂ : Prop :=
  ∀ U V, (n.on _).relIso ((l.app U).tens (m.app V)) (fun i => (X i).iso U V) (x.iso U V)

def mapXP₂ : LexMod.XP₂ p q f g h where
  iso U V := (n.on _).mapIso ((l.app U).tens (m.app V)) fun i => (X i).iso U V
  naturality U U' V V' a b := by
    have r W Z := ((n.on _).rel_mapIso ((l.app W).tens (m.app Z)) fun i => (X i).iso W Z).hom
    have s := (l.rel_map U U' a).tens (m.rel_map V V' b)
    exact ((r U' V').comp (n.rel_hom _)).congr_eq (s.comp (r U V)) fun i => (X i).naturality ..

theorem relMapXP₂ : relXP₂ l m n X (mapXP₂ l m n X) := fun _ _ => rfl

variable {l m n l' m' n' X x}

theorem relXP₂.unique {y} (r : relXP₂ l m n X x) (r' : relXP₂ l m n X y) : x = y :=
  LexMod.XP₂.ext fun U V => (r U V).unique (r' U V)

theorem relXP₂.isMap {X' x'} (r : relXP₂ l m n X x) (r' : relXP₂ l' m' n' X' x')
    {A a} (ha : l.relHom l' A a)
    {B b} (hb : m.relHom m' B b)
    {C c} (hc : n.relHom n' C c)
    (e : ∀ i, (X i).IsMap (X' i) (A i) (B i) (C i)) : x.IsMap x' a b c :=
  fun U V => ((r' U V).hom.comp (hc _)).congr_eq
    (((ha U).tens (hb V)).comp (r U V).hom) fun i => e i U V

theorem relXP₂.relink (r : relXP₂ l m n X x) (x' : LexMod.XP₂ p q f g h') (e : h.Iso h')
    (k : ∀ U V, (x'.iso U V).hom.comp (e.on _).hom = (x.iso U V).hom) :
    relXP₂ l m (n.relink e) X x' := by
  intro U V
  apply (n.rel_relink e _).hom.of_comp_surjective (e.on _).surjective
  rw [k]
  exact (r U V).hom

end binary
end LLink
end OAI.NumberTheory.ShaFiniteness.Stage.Transport
