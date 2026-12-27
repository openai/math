module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TTb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log SharedCat

namespace LegTwist

section Join

variable {I J K P S L : Type*}
  [AddCommGroup P] [PartialOrder P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup L] [PartialOrder L]

variable (r : P) (e : I ↪ K) (f : J ↪ K)

@[instance_reducible]
def joinMap : TMap₂ (LegTwist I P S L) (LegTwist J P S L) (LegTwist K P S L) where
  toFun D E := (D.inflate r e).boxplus r (E.inflate r f)
  lin₁ := extendHom e
  lin₂ := extendHom f
  add₁ _ _ _ := by rw [inflate_add, extendHom_apply, boxplus_eq, boxplus_eq]; abel
  add₂ _ _ _ := by rw [inflate_add, extendHom_apply, boxplus_eq, boxplus_eq]; abel

@[simp] theorem joinMap_apply (D : LegTwist I P S L) (E : LegTwist J P S L) :
    joinMap r e f D E = (D.inflate r e).boxplus r (E.inflate r f) := rfl

@[simp] theorem joinMap_lin₁ :
    (joinMap (S := S) (L := L) r e f).lin₁ = extendHom e := rfl

@[simp] theorem joinMap_lin₂ :
    (joinMap (S := S) (L := L) r e f).lin₂ = extendHom f := rfl

theorem joinMap_flip :
    (joinMap (S := S) (L := L) r e f).flip = joinMap r f e :=
  TMap₂.ext (fun _ _ => boxplus_comm ..)

theorem joinMap_left_base :
    (joinMap (S := S) (L := L) r e f).left (base r) = inflateTMap r f :=
  TMap.ext (fun _ => by simp)

theorem joinMap_right_base :
    (joinMap (S := S) (L := L) r e f).right (base r) = inflateTMap r e :=
  TMap.ext (fun _ => by simp)

theorem inflateTMap_trans (g : K ↪ J) :
    (inflateTMap (S := S) (L := L) r e).trans (inflateTMap r g) = inflateTMap r (e.trans g) :=
  TMap.ext (fun _ => inflate_inflate ..)

theorem inflateTMap_refl :
    inflateTMap (S := S) (L := L) r (.refl I) = .id _ :=
  TMap.ext (fun _ => inflate_refl ..)

variable {W : Type} [AddCommGroup W] [PartialOrder W] [Mass P W] [Apart P]
  [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid L]
  (A : Atlas P)

theorem joinMap_left_rays (D : LegTwist I P S L) :
    ((joinMap r e f).left D).Rays (rays (A.rays J S) L) (rays (A.rays K S) L) :=
  inflateTMap_rays A r f


theorem joinMap_right_rays (E : LegTwist J P S L) :
    ((joinMap r e f).right E).Rays (rays (A.rays I S) L) (rays (A.rays K S) L) :=
  inflateTMap_rays A r e

end Join

section Family

variable {ι κ : Type} {I P S : Type*}
  [AddCommGroup P] [PartialOrder P] [Controls P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Controls S] [ControlsFlip S]
  {b : Budget ι} {c : Budget κ}

/-- Evaluation at an index. -/
@[instance_reducible]
def evalMap (b : Budget ι) (a : ι) :
    TMap (Family b I P S) (LegTwist I P S Leg) :=
  TMap.ofHom (evalHom b a)

@[simp] theorem evalMap_apply (b : Budget ι) (a : ι) (D : Family b I P S) :
    evalMap b a D = D.eval a := rfl

@[simp] theorem evalMap_lin (b : Budget ι) (a : ι) :
    (evalMap (I := I) (P := P) (S := S) b a).lin = evalHom b a := rfl

/-- Constant family. -/
@[instance_reducible]
def constMap (hb : b.Light) :
    TMap (LegTwist I P S Leg) (Family b I P S) :=
  TMap.ofHom (constHom hb)

@[simp] theorem constMap_apply (hb : b.Light) (D : LegTwist I P S Leg) :
    constMap hb D = D.const hb := rfl

@[simp] theorem constMap_lin (hb : b.Light) :
    (constMap (I := I) (P := P) (S := S) hb).lin = constHom hb := rfl

/-- Change of family index. -/
@[instance_reducible]
def reindexMap (r : κ → ι) (h : (b.comp r).LinLe c) :
    TMap (Family b I P S) (Family c I P S) :=
  TMap.ofHom (reindexHom r h)

@[simp] theorem reindexMap_apply (r : κ → ι) (h : (b.comp r).LinLe c) (D : Family b I P S) :
    reindexMap r h D = D.reindex r h := rfl

@[simp] theorem reindexMap_lin (r : κ → ι) (h : (b.comp r).LinLe c) :
    (reindexMap (I := I) (P := P) (S := S) r h).lin = reindexHom r h := rfl


variable [Apart P] [Mass P ℝ] [ControlsMass P]
variable [AtlasOf P] [ControlsAtlas P]
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

theorem evalMap_rays (b : Budget ι) (a : ι) :
    (evalMap b a).Rays (rays ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)) _)
      (rays ((atlas P).rays I S) _) :=
  mkTMap_rays _ (.ofHom (piComp (ClosedLeg.eval b a))) (Twist.evalMap_rays b.u a)

theorem constMap_rays (hb : b.Light) :
    (constMap hb).Rays (rays ((atlas P).rays I S) _)
      (rays ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)) _) :=
  mkTMap_rays _ (.ofHom (piComp (ClosedLeg.const hb))) (Twist.constMap_rays b.u)

theorem reindexMap_rays (r : κ → ι) (h : (b.comp r).LinLe c) :
    (reindexMap r h).Rays (rays ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)) _)
      (rays ((atlas (Ctrl c.u P)).rays I (Ctrl c.u S)) _) :=
  mkTMap_rays _ (.ofHom (piComp (ClosedLeg.reindex r h))) (Twist.reindexMap_rays r h.lin)

end Family
end LegTwist

abbrev TTb.rays {ι : Type} (b : Budget ι) (I : Type) :
    RayData I (Ctrl b.u ℝ) (TTb b I) :=
  LegTwist.rays ((atlas (Ctrl b.u Pole)).rays I (Ctrl b.u Seam)) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
