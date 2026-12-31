module

public import OAI.NumberTheory.Langlands.DG.Track
public import OAI.NumberTheory.Langlands.DG.Enh
public import OAI.NumberTheory.Langlands.DG.Shape.TensorUnitDiag
public import OAI.NumberTheory.Langlands.DG.CurryNat
import OAI.NumberTheory.Langlands.DG.CurryEquiv

/-!
# Parameter diagrams valued in a diagram category

`a : Anchor M K C` identifies `M` with diagrams on `K` in `C`.
Thus diagrams on any `P` in `M` identify with diagrams on
`P.tensor K` in `C`, naturally in `P`.

These abstractions enable external products on diagrams to treat,
uniformly, the case of no axes (`K` unit and `M = C`) and general `K`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace StrictIso

@[instance_reducible]
def post {C D : DGCat.{0}} (e : StrictIso C D) (K : Shape) :
    StrictIso (K ⤇ C) (K ⤇ D) where
  hom := e.hom.post K
  inv := e.inv.post K
  left := by rw [← Strict.comp_post, e.left, Strict.id_post]
  right := by rw [← Strict.comp_post, e.right, Strict.id_post]

@[instance_reducible]
def uncur (P K : Shape) (C : DGCat.{0}) :
    StrictIso (P ⤇ K ⤇ C) (P.tensor K ⤇ C) where
  hom := uncurry ..
  inv := curry ..
  left := by exact curry_uncurry ..
  right := by exact uncurry_curry ..

end StrictIso

/-- Choice of diagram category. -/
abbrev Anchor (M : DGCat.{0}) (K : Shape) (C : DGCat.{0}) :=
  StrictIso M (K ⤇ C)

namespace Anchor

@[instance_reducible]
def std (K : Shape) (C : DGCat.{0}) : Anchor (K ⤇ C) K C :=
  StrictIso.refl _

@[instance_reducible]
def one (C : DGCat.{0}) : Anchor C Shape.one C :=
  ⟨Shape.one.constant C, Shape.one.projection C,
    Shape.one.projection_constant C, Shape.one.constant_projection C⟩

variable {M C : DGCat.{0}} {K P Q : Shape} (a : Anchor M K C)

/-- Expansion at parameter shape `P`. -/
@[instance_reducible]
def expand (P : Shape) : StrictIso (P ⤇ M) (P.tensor K ⤇ C) :=
  (a.post P).trans (.uncur ..)

theorem expand_hom (P : Shape) :
    (a.expand P).hom = (uncurry ..).comp (a.hom.post P) := rfl

theorem expand_pull (r : Q.Hom P) :
    (a.expand Q).hom.comp (r.pull M) =
    ((r.tensor (.id K)).pull C).comp (a.expand P).hom := by
  rw [expand_hom, Strict.comp_assoc, Strict.post_pull,
    ← Strict.comp_assoc, uncurry_pull_left, expand_hom a P, Strict.comp_assoc]

theorem inr_expand (i : P.Obj) :
    ((K.inr i).pull C).comp (a.expand P).hom = a.hom.comp (vert M i) := by
  rw [expand_hom, ← Strict.comp_assoc, inr_uncurry, Strict.vert_post]

theorem inl_expand (P : Shape) (k : K.Obj) :
    ((P.inl k).pull C).comp (a.expand P).hom = ((vert C k).comp a.hom).post P := by
  rw [expand_hom, ← Strict.comp_assoc, inl_uncurry, Strict.comp_post]

/-- Object and parameter-diagram expansion. -/
@[instance_reducible]
def atObj (X : M.Obj) : Diag K C := a.hom.obj X

@[instance_reducible]
def out (X : Diag P M) : Diag (P.tensor K) C := (a.expand P).hom.obj X

theorem out_ob (X : Diag P M) (i : P.Obj) (k : K.Obj) :
    (a.out X).ob (i,k) = (a.atObj (X.ob i)).ob k := rfl

theorem out_pull (r : Q.Hom P) (X : Diag P M) :
    a.out ((r.pull M).obj X) = ((r.tensor (.id K)).pull C).obj (a.out X) :=
  Strict.objCongr (a.expand_pull r) X

theorem inr_out (i : P.Obj) (X : Diag P M) :
    ((K.inr i).pull C).obj (a.out X) = a.atObj (X.ob i) :=
  Strict.objCongr (a.inr_expand i) X

/-- Universal shape map. -/
@[instance_reducible]
def eval : (M.bar.tensor K).Hom C.bar := (a.out M.eta).barMap

theorem out_barMap (X : Diag P M) :
    (a.out X).barMap = a.eval.comp (X.barMap.tensor (.id K)) := by
  have e := a.out_pull X.barMap M.eta
  rw [DGCat.Obj.pull_eta] at e
  rw [e, Shape.Hom.pull_barMap]
  rfl

theorem atObj_barMap (X : M.Obj) :
    (a.atObj X).barMap = a.eval.comp (K.inr (K := M.bar) X) := by
  have e := a.inr_out (P := M.bar) X M.eta
  rw [← show M.eta.ob X = X from rfl, ← e, Shape.Hom.pull_barMap]
  rfl

/-- Inverse expansion on objects. -/
@[instance_reducible]
def pack (Y : Diag (P.tensor K) C) : Diag P M := (a.expand P).inv.obj Y

theorem out_pack (Y : Diag (P.tensor K) C) : a.out (a.pack Y) = Y :=
  (a.expand P).right_obj _

theorem out_injective : Function.Injective (a.out (P := P)) :=
  (a.expand P).injective

end Anchor
end OAI.NumberTheory.Langlands.DG
