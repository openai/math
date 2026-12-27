module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change

/-!
# Batch totals through coefficient change, spectators, and abelian envelopes

Reduce preservation of both batch adjunctions to testing after a
faithful pointwise observation (`Hom.reflect`); compare the raw
batch sums by the pointwise functoriality already used in P4.

Take both adjunctions through the additive abelian envelope.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.BatchAdj

open _root_.CategoryTheory CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {P Q : Type*} [Category* P] [Category* Q]
    {p : P ⥤ Q} {t : Q ⥤ P} {a : BatchAdj p t}
    {P' Q' : Type*} [Category* P'] [Category* Q']
    {p' : P' ⥤ Q'} {t' : Q' ⥤ P'} {a' : BatchAdj p' t'}
    {P'' Q'' : Type*} [Category* P''] [Category* Q'']
    {p'' : P'' ⥤ Q''} {t'' : Q'' ⥤ P''} {a'' : BatchAdj p'' t''}
    {F : P ⥤ P'} {G : Q ⥤ Q'} {H : P' ⥤ P''} {K : Q' ⥤ Q''}

section Mates
variable (a a') (sq : p ⋙ G ≅ F ⋙ p')

def inclMate (X : Q) : t'.obj (G.obj X) ⟶ F.obj (t.obj X) :=
  a'.desc (G.map (a.incl X) ≫ sq.hom.app _)

def projMate (X : Q) : F.obj (t.obj X) ⟶ t'.obj (G.obj X) :=
  a'.lift (sq.inv.app _ ≫ G.map (a.proj X))

lemma projMate_nat {X Y : Q} (f : X ⟶ Y) :
    F.map (t.map f) ≫ a.projMate a' sq Y =
    a.projMate a' sq X ≫ t'.map (G.map f) := by
  have nat : p'.map (F.map (t.map f)) ≫ sq.inv.app _ =
      sq.inv.app _ ≫ G.map (p.map (t.map f)) := sq.inv.naturality _
  rw [projMate, projMate, comp_lift, lift_total, ← Category.assoc,
    nat, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, proj_nat]

def ofMates (hi : ∀ X, a.projMate a' sq X ≫ a.inclMate a' sq X = 𝟙 _)
    (hj : ∀ X, a.inclMate a' sq X ≫ a.projMate a' sq X = 𝟙 _) :
    a.Hom a' F G where
  pull X := sq.app X
  total X := ⟨_, _, hi X, hj X⟩
  pull_nat f := sq.hom.naturality f
  total_nat f := projMate_nat _ _ _ f
  incl X := by
    change G.map (a.incl X) ≫ sq.hom.app _ ≫ p'.map (a.projMate a' sq X) = _
    rw [← Category.assoc, ← a'.incl_desc (G.map (a.incl X) ≫ sq.hom.app _),
      Category.assoc]
    change a'.incl _ ≫ p'.map (a.inclMate a' sq X) ≫ p'.map _ = _
    rw [← p'.map_comp, hj, p'.map_id, Category.comp_id]
  proj X := by
    change (sq.app _).hom ≫ p'.map (a.projMate a' sq X) ≫ _ = _
    rw [projMate, lift_proj]
    exact (sq.app _).hom_inv_id_assoc _

end Mates

variable (sq : p ⋙ G ≅ F ⋙ p') (L : a'.Hom a'' H K)
    (M : a.Hom a'' (F ⋙ H) (G ⋙ K))
    (h : ∀ X, M.pull X = K.mapIso (sq.app X) ≪≫ L.pull _)

include h

lemma map_inclMate (X : Q) :
    H.map (a.inclMate a' sq X) = (L.total _).hom ≫ (M.total X).inv := by
  rw [inclMate, L.map_desc, M.total_inv, h, K.map_comp]
  simp

lemma map_projMate (X : Q) :
    H.map (a.projMate a' sq X) = (M.total X).hom ≫ (L.total _).inv := by
  rw [projMate, L.map_lift, M.total_hom, h, K.map_comp]
  simp

omit h in
def Hom.reflect [H.Faithful] (h : ∀ X, M.pull X = K.mapIso (sq.app X) ≪≫ L.pull _) :
    a.Hom a' F G :=
  ofMates _ _ sq (fun X => H.map_injective (by
      rw [H.map_comp, map_projMate sq L M h, map_inclMate sq L M h, H.map_id]
      simp))
    (fun X => H.map_injective (by
      rw [H.map_comp, map_projMate sq L M h, map_inclMate sq L M h, H.map_id]
      simp))

end BSD.BatchAdj

namespace BSD.Log

open _root_.CategoryTheory CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {R : Type*} [Ring R] {S : α → Subring R}

abbrev BundlePi.cabinet (S : α → Subring R) (z : α × Unit) := RawOver (S z.1)

local instance BundlePi.cabinetFaithful (L : Plot R) (b : Budget α) :
    (BundlePi.watch (L := L) (b := b) (S := S)
      (fun z => 𝟭 (BundlePi.cabinet S z))).Faithful where
  map_injective he := VP.Hom.ext fun i =>
    congrArg Proj.Hom.raw (congrFun he (i, ()))

variable {L : Plot R} {b : Budget α} {β : α → Type}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {R' : Type*} [Ring R'] {L' : Plot R'} {S' : α → Subring R'}

/-- Both adjunctions preserved by coefficient change. -/
def PlotHom.vpAdj (F : PlotHom L L') (s : ∀ i x, x ∈ S i → F.f x ∈ S' i)
    (h : b.Batch β) :
    (VP.adj h).Hom (VP.adj h) (F.vp s) (F.vp (fun ij => s ij.1)) :=
  BatchAdj.Hom.reflect
    (Iso.refl _)
    (BundlePi.watchAdj (S := S') (fun z => 𝟭 (BundlePi.cabinet S' z)) h)
    (BundlePi.watchAdj (S := S) (C := BundlePi.cabinet S')
      (fun z => RawOver.baseChange F.f (s _)) h)
    (by
      intro X
      apply Iso.ext
      exact (Category.id_comp (𝟙 _)).symm)

/-- Both adjunctions preserved by carrying along a fixed spectator on disjoint support. -/
def VP.freezeAdj {U V : α → Subring R} (hf : ∀ i, Cross (S i) (U i) (V i))
    (Y : VP L b U) (h : b.Batch β) :
    (VP.adj h).Hom (VP.adj h)
      ((VP.tensor hf).right Y)
      ((VP.tensor (fun ij : Σ i, β i => hf ij.1)).right ((VP.fan β).obj Y)) :=
  BatchAdj.Hom.reflect
    (Iso.refl _)
    (BundlePi.watchAdj (S := V) (fun z => 𝟭 (BundlePi.cabinet V z)) h)
    (BundlePi.watchAdj (S := S) (C := BundlePi.cabinet V)
      (fun z => (hf z.1).kron.biAdd.right (Y.overObj z.1)) h)
    (by
      intro X
      apply Iso.ext
      exact (Category.id_comp (𝟙 _)).symm)

end BSD.Log

namespace BSD.BatchAdj

open _root_.CategoryTheory CategoryTheory P2 Functor

universe h

variable {P Q : Type*} [Category.{h} P] [Category.{h} Q]
    [Preadditive P] [Preadditive Q]

set_option backward.isDefEq.respectTransparency false

section
variable {F G T : P ⥤ Q} [F.Additive] [G.Additive] [T.Additive]

private abbrev cn (e : F ⟶ G) (X : Obj P) := (Obj.changeNat e).app X

private lemma cn_comp (e : F ⟶ G) (f : G ⟶ T) (X : Obj P) :
    cn e X ≫ cn f X = cn (e ≫ f) X := by
  unfold cn
  rw [Obj.changeNat_comp]
  rfl

private lemma cn_id {e : F ⟶ F} (he : e = 𝟙 F) (X : Obj P) :
    cn e X = 𝟙 _ := by
  rw [he, cn, Obj.changeNat_id]
  rfl

private lemma cn_comp_id (e : F ⟶ G) (f : G ⟶ F)
    (k : ∀ x, e.app x ≫ f.app x = 𝟙 _) (X : Obj P) :
    cn e X ≫ cn f X = 𝟙 _ := (cn_comp ..).trans (cn_id (by ext x; exact k x) _)

private lemma cn_eq {e f : F ⟶ G} (he : e = f) (X : Obj P) :
    cn e X = cn f X := by rw [he]

end

variable {p : P ⥤ Q} {t : Q ⥤ P} [p.Additive] [t.Additive]

def changeAd (ad : p ⊣ t) : Obj.change p ⊣ Obj.change t where
  unit := {
    app X := (Obj.changeNat ad.unit).app X
    naturality _ _ f := (Obj.changeNat ad.unit).naturality f }
  counit := {
    app X := (Obj.changeNat ad.counit).app X
    naturality _ _ f := (Obj.changeNat ad.counit).naturality f }
  left_triangle_components X := by
    exact cn_comp_id (whiskerRight ad.unit p) (whiskerLeft p ad.counit)
      ad.left_triangle_components X
  right_triangle_components X := by
    exact cn_comp_id (whiskerLeft t ad.unit) (whiskerRight ad.counit t)
      ad.right_triangle_components X

def change (a : BatchAdj p t) : BatchAdj (Obj.change p) (Obj.change t) where
  left := changeAd a.left
  right := changeAd a.right
  split X := by
    change cn a.left.unit X ≫ cn a.right.counit X = _
    rw [cn_comp]
    apply cn_id
    ext x
    exact a.split x

def repsHom (a : BatchAdj p t) :
    a.Hom a.change (reps _) (reps _) where
  pull _ := Iso.refl _
  total _ := Iso.refl _
  pull_nat f := by simp; rfl
  total_nat f := by simp; rfl
  incl x := by simp; rfl
  proj x := by simp; rfl

variable {P' Q' : Type*} [Category.{h} P'] [Category.{h} Q']
    [Preadditive P'] [Preadditive Q']
    {p' : P' ⥤ Q'} {t' : Q' ⥤ P'} [p'.Additive] [t'.Additive]
    {F : P ⥤ P'} {G : Q ⥤ Q'} [F.Additive] [G.Additive]
    {a : BatchAdj p t} {a' : BatchAdj p' t'} (L : a.Hom a' F G)

def Hom.change : a.change.Hom a'.change (Obj.change F) (Obj.change G) where
  pull X := (Obj.changeIso L.pullIso).app X
  total X := (Obj.changeIso L.totalIso).app X
  pull_nat f := (Obj.changeIso L.pullIso).hom.naturality f
  total_nat f := (Obj.changeIso L.totalIso).hom.naturality f
  incl X := by
    change cn (whiskerRight a.left.unit G) X ≫ cn (whiskerLeft t L.pullIso.hom) X ≫
        cn (whiskerRight L.totalIso.hom p') X =
        cn (whiskerLeft G a'.left.unit) X
    rw [cn_comp, cn_comp]
    apply cn_eq
    ext x
    exact L.incl x
  proj X := by
    change cn (whiskerLeft t L.pullIso.hom) X ≫ cn (whiskerRight L.totalIso.hom p') X ≫
        cn (whiskerLeft G a'.right.counit) X = cn (whiskerRight a.right.counit G) X
    rw [cn_comp, cn_comp]
    apply cn_eq
    ext x
    exact L.proj x

end BSD.BatchAdj

end OAI.NumberTheory.BirchSwinnertonDyer
