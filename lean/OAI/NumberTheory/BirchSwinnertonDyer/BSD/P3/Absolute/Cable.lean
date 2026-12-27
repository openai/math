module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mic.Mic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Local

/-!
# Specifying the comparison cable

Formal category-theoretic linkage between the integral and refined studio. This
uses the transaction, and that evaluating at torsion coefficients factors through
the change of palette, compatibly with coefficient operations. Everything lives at
the level of chart sheaves, so that all induced slot comparisons come for free.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 Log SharedCat
open scoped Cut

variable {I : Type} [Finite I] [LinearOrder I]

section

variable {T U : Type*} [AddCommGroup T] [AddCommGroup U] [Preorder T] [Preorder U]
  [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]
  {τ : TMap T U} {r : RayData I ℝ T} {s : RayData I ℝ U}
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  {X : Sh I T A} {Y : Sh I U B} {G : A ⥤ B}

lemma cable_of_txn [Abelian A] [Abelian B]
    [HasColimitsOfShape (Cut ℝ) A] [HasColimitsOfShape (Cut ℝ) B]
    [HasExactColimitsOfShape (Cut ℝ) B]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesColimitsOfShape (Cut ℝ) G]
    (a : r.IsSheaf X) (b : s.IsSheaf Y) (h : r.Along s τ) (t : Txn G τ X Y) :
    Nonempty ((Sh.push G).obj X ≅ τ.functor ⋙ Y) := by
  refine ⟨(a.push G).liftIso (b.precomp h) ?_⟩
  exact (Txn.push G X).iso.symm ≪≫ t.iso

variable {F : A ⥤ C} {H : B ⥤ C}

def cable (e : (Sh.push G).obj X ≅ τ.functor ⋙ Y)
    (k : F ≅ G ⋙ H) :
    (Sh.push F).obj X ≅ τ.functor ⋙ (Sh.push H).obj Y :=
  (Sh.pushBy X).mapIso k ≪≫ (Sh.push H).mapIso e

omit [Finite I] [LinearOrder I] in
lemma cable_comm (e : (Sh.push G).obj X ≅ τ.functor ⋙ Y)
    (k : F ≅ G ⋙ H) (f : F ⟶ F) (g : H ⟶ H)
    (w : ∀ a, k.hom.app a ≫ g.app (G.obj a) = f.app a ≫ k.hom.app a) :
    (cable e k).hom ≫ Functor.whiskerLeft τ.functor ((Sh.pushBy Y).map g) =
      (Sh.pushBy X).map f ≫ (cable e k).hom := by
  refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun i => ?_))
  let a := (X.obj d).obj i
  let b := (Y.obj (τ d)).obj i
  let t : G.obj a ⟶ b := (e.hom.app d).app i
  suffices (k.hom.app a ≫ H.map t) ≫ g.app b =
      f.app a ≫ k.hom.app a ≫ H.map t by exact this
  erw [Category.assoc,g.naturality, ← Category.assoc,w,Category.assoc]

end

namespace Mic

variable {R : Realization} {M : ModuleCat.{0} ℤ} {m : ℕ} (k : m • 𝟙 M = 0)
    (S : Subring (End (R.Wmod m)))

abbrev onRaw := RawOver.forget S ⋙ signal k R

abbrev receive := R.sat.apply (onRaw k S)

abbrev sendRaw (f : M ⟶ M) : onRaw k S ⟶ onRaw k S :=
  Functor.whiskerLeft _ (trans k R f)

def send (f : M ⟶ M) : receive k S ⟶ receive k S :=
  R.sat.applyMap (sendRaw k S f)

lemma send_id : send k S (𝟙 M) = 𝟙 _ := by
  unfold send receive
  rw [← R.sat.applyMap_id]
  exact congrArg _ (by unfold sendRaw; rw [trans_id]; rfl)

lemma send_add (f g : M ⟶ M) : send k S (f+g) = send k S f + send k S g := by
  unfold send; rw [← R.sat.applyMap_add]
  exact congrArg _ (by unfold sendRaw; rw [trans_add]; rfl)

lemma send_comp (f g : M ⟶ M) : send k S (f ≫ g) = send k S f ≫ send k S g := by
  unfold send; rw [← R.sat.applyMap_comp]
  exact congrArg _ (by unfold sendRaw; rw [trans_comp]; rfl)

variable {S} {s : Set ℝ} (h : ∀ x ∈ R.palette s, R.reduce m x ∈ S)

abbrev base := RawOver.baseChange (R.reduce m) h

def low :
    RawOver.forget (R.palette s) ⋙ R.eval.obj M ≅ base h ⋙ onRaw k S :=
  Functor.isoWhiskerLeft _ (line k R)

def lineObj :
    R.sample M s ≅ Obj.change (base h) ⋙ receive k S :=
  R.sat.applyIso (low k h) ≪≫ (R.sat.applyChange (base h) (onRaw k S)).symm

private lemma square {C : Type*} [Category* C] {X Y Z : C} {f : X ⟶ X}
    {g : Y ⟶ Y} {h : Z ⟶ Z} (e : Z ≅ Y) (t : X ⟶ Y)
    (a : t ≫ g = f ≫ t) (b : e.hom ≫ g = h ≫ e.hom) :
    (t ≫ e.inv) ≫ h = f ≫ t ≫ e.inv := by
  rw [← cancel_mono e.hom]
  simp only [Category.assoc, ← b, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, a]

lemma lineObj_comm (f : M ⟶ M) (a : Obj (RawOver (R.palette s))) :
    (lineObj k h).hom.app a ≫ (send k S f).app ((Obj.change (base h)).obj a)
      = (R.sampleMap s f).app a ≫ (lineObj k h).hom.app a := by
  have w :
      (low k h).hom ≫ Functor.whiskerLeft (base h) (sendRaw k S f) =
      Functor.whiskerLeft _ (R.eval.map f) ≫ (low k h).hom :=
    NatTrans.ext (funext fun x => line_trans k R f x.raw)
  have t := congrArg R.sat.applyMap w
  rw [R.sat.applyMap_comp,R.sat.applyMap_comp] at t
  simp only [lineObj,Iso.trans_hom,Iso.symm_hom,R.sat.applyIso_hom,NatTrans.comp_app]
  exact square ((R.sat.applyChange _ _).app a) _ (NatTrans.congr_app t a)
    (R.sat.applyChange_applyMap _ _ _)

variable {U : Type*} [Preorder U] (Y : Sh I U (Obj (RawOver S)))

abbrev studio : Sh I U R.sat.RAb :=
  (Sh.pushBy Y).obj (receive k S)

def turn (f : M ⟶ M) : studio k Y ⟶ studio k Y :=
  (Sh.pushBy Y).map (send k S f)

omit [Finite I] [LinearOrder I] in
lemma turn_id : turn k Y (𝟙 M) = 𝟙 _ := by
  rw [turn, send_id]
  exact (Sh.pushBy Y).map_id _

omit [Finite I] [LinearOrder I] in
lemma turn_add (f g : M ⟶ M) :
    turn k Y (f + g) = turn k Y f + turn k Y g := by
  unfold turn; rw [send_add]
  exact (Sh.pushBy Y).map_add

omit [Finite I] [LinearOrder I] in
lemma turn_comp (f g : M ⟶ M) :
    turn k Y (f ≫ g) = turn k Y f ≫ turn k Y g := by
  unfold turn; rw [send_comp]
  exact (Sh.pushBy Y).map_comp ..

variable [R.World] [AddCommGroup U] [IsOrderedAddMonoid U]
    {τ : TMap (Twist I Pole Seam) U}

omit [LinearOrder I] in
lemma hookup (B : AxBlock ℝ I) (h : ∀ x ∈ R.palette B.s, R.reduce m x ∈ S)
    (e : (Sh.push (Obj.change (base h))).obj (R.frame.mat B) ≅ τ.functor ⋙ Y) :
    ∃ u : R.studio M B ≅ τ.functor ⋙ studio k Y,
      ∀ f : M ⟶ M, u.hom ≫ Functor.whiskerLeft τ.functor (turn k Y f) =
        R.studioMap B f ≫ u.hom := by
  unfold Realization.studio Realization.studioMap
  rw [R.recording_def]
  exact ⟨cable e (lineObj k h),fun f => cable_comm e _ _ _ (lineObj_comm k h f)⟩

end Mic
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
