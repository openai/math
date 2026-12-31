module

public import OAI.NumberTheory.Langlands.Probe.Spoke
public import OAI.NumberTheory.Langlands.DG.VertexLin
public import OAI.NumberTheory.Langlands.DG.KillSpec.KillCpx
public import OAI.NumberTheory.Langlands.DG.Hull
public import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.Morita
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.DG.Quasi

/-!
# Generator skeletons in marked shapes of complexes

Tools for using the restriction along `A → cpx A` and along additive functors.
For a proper `A`, to find left/right adjoints to evaluation, it suffices to produce
diagrams free on skeletons (a pointwise condition). One source of these
is to pull from a proper category B killing the relations.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory

universe u

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
  {B : Type} [Category.{0} B] [Preadditive B] [Linear ℚ B]
  {D : DGCat.{u}}

namespace lin

/-- Pullback along an additive functor. -/
abbrev restrict (F : A ⥤ B) [F.Additive] (D : DGCat) :
    Strict (lin B ⇉ D) (lin A ⇉ D) :=
  (map F).bar.pull D

section

variable (F : A ⥤ B) [F.Additive]

/-- Evaluation functor after restriction. -/
lemma lines_restrict (X : Enh (lin B) D) :
    ι A ⋙ ((restrict F D).obj X).h = F ⋙ ι B ⋙ X.h := by
  change ι _ ⋙ (X.comp (map F).enh).h = _
  rw [X.comp_h, Strict.enh_h, ← Functor.assoc, ι_map, Functor.assoc]

lemma arrow_restrict (X : Enh (lin B) D) {i j} (f : i ⟶ j) :
    ((restrict F D).obj X).h.map ((ι A).map f) =
      X.h.map ((ι B).map (F.map f)) :=
  eq_of_heq (by
    change ((ι A ⋙ ((restrict F D).obj X).h).map f) ≍ (F ⋙ ι B ⋙ X.h).map f
    rw [lines_restrict])


private lemma bijExt {S T α : Type} {f g : S → α → T} (k : Function.Bijective g)
    (h : ∀ x a, f x a = g x a) : Function.Bijective f := by
  rwa [show f = g from funext fun x => funext (h x)]

variable {F}

/-- Restriction preserves freeness if Hom from this point is preserved. -/
lemma Free.restrict {X : Enh (lin B) D} {i : A} {T η}
    (h : Free X (F.obj i) T η) (b : ∀ j, Function.Bijective (F.map (X := i) (Y := j))) :
    Free ((lin.restrict F D).obj X) i T η := by
  intro j α basis Z
  have v := h (F.obj j) (basis.map (LinearEquiv.ofBijective (F.mapLinearMap ℚ) (b j))) Z
  simp only [Module.Basis.map_apply] at v
  refine bijExt v ?_
  intro x a
  erw [arrow_restrict]; rfl

lemma Cofree.restrict {X : Enh (lin B) D} {i : A} {T ε}
    (h : Cofree X (F.obj i) T ε) (b : ∀ j, Function.Bijective (F.map (X := j) (Y := i))) :
    Cofree ((lin.restrict F D).obj X) i T ε := by
  intro j α basis Z
  have v := h (F.obj j) (basis.map (LinearEquiv.ofBijective (F.mapLinearMap ℚ) (b j))) Z
  simp only [Module.Basis.map_apply] at v
  refine bijExt v ?_
  intro x a
  erw [arrow_restrict]; rfl

end

variable [VertexLaw.{u}] [Stable D] {F : A ⥤ B} [F.Additive]



lemma Free.res_bijective (ha : Proper A) (hb : Proper B) {X : Enh (lin B) D}
    {i : A} {T η} (h : Free X (F.obj i) T η)
    (b : ∀ j, Function.Bijective (F.map (X := i) (Y := j))) (Y : Enh (lin B) D) :
    Function.Bijective ((lin.restrict F D).h.map (X := X) (Y := Y)) := by
  apply ((VertexLaw.bijective ha (h.restrict b) ((lin.restrict F D).obj Y)).of_comp_iff' _).mp
  have v := VertexLaw.bijective hb h Y
  refine (show ∀ f g, Function.Bijective g → f = g → Function.Bijective f from
    fun _ _ v e => e ▸ v) _ _ v ?_
  funext f
  dsimp only [Function.comp_apply]
  unfold lin.restrict
  erw [atV_pull]
  rfl

lemma Cofree.res_bijective (ha : Proper A) (hb : Proper B) {Y : Enh (lin B) D}
    {i : A} {T ε} (h : Cofree Y (F.obj i) T ε)
    (b : ∀ j, Function.Bijective (F.map (X := j) (Y := i))) (X : Enh (lin B) D) :
    Function.Bijective ((lin.restrict F D).h.map (X := X) (Y := Y)) := by
  apply ((VertexLaw.bijective_cofree ha (h.restrict b) ((lin.restrict F D).obj X)).of_comp_iff' _).mp
  have v := VertexLaw.bijective_cofree hb h X
  refine (show ∀ f g, Function.Bijective g → f = g → Function.Bijective f from
    fun _ _ v e => e ▸ v) _ _ v ?_
  funext f
  dsimp only [Function.comp_apply]
  unfold lin.restrict
  erw [atV_pull]
  rfl

end lin

namespace KillSpec

variable (P : KillSpec (cpx A)) (Q : KillSpec (cpx B))

/-- Map on generators. -/
abbrev rim : (lin A).bar.Hom P.shape := P.incl.comp (tw.ι _).bar

/-- Skeleton of generators. -/
abbrev skeleton (D : DGCat) : Strict (P.shape ⤇ D) (lin A ⇉ D) :=
  P.rim.pull D

variable {P Q} {F : A ⥤ B} [F.Additive]

lemma Admits.map_rim (h : P.Admits Q F) :
    h.map.comp P.rim = Q.rim.comp (lin.map F).bar := by
  rw [rim, ← Shape.Hom.comp_assoc, Allows.map_incl, Shape.Hom.comp_assoc, rim,
    Shape.Hom.comp_assoc]
  change Q.incl.comp ((cpx.map F).bar.comp _) = _
  rw [← Strict.comp_bar, ← Strict.comp_bar, cpx.map_def, tw.ι_tw]

lemma Admits.skeleton_pull (h : P.Admits Q F) (D : DGCat) :
    (P.skeleton D).comp (h.map.pull D) =
      (lin.restrict F D).comp (Q.skeleton D) := by
  rw [skeleton, ← Shape.Hom.comp_pull, h.map_rim, Shape.Hom.comp_pull]

variable (P)

lemma qff_skeleton [MoritaLaw] (D : DGCat) [Stable D] : (P.skeleton D).QFF := by
  rw [skeleton, rim, Shape.Hom.comp_pull]
  refine (tw.pre_ι _ D).2.1.comp ?_
  intro X Y
  exact Chain.quasiIso_of_bijective _
    (((cpx A).bar.zeros P.rel).bijective X Y)

variable (F)



variable [MoritaLaw] [Stable D]

open CategoryTheory.Limits

/-- Any skeleton restricted from a category killing the relations lifts *exactly*. -/
lemma exists_lift_of_kills (kill : ∀ c, P.rel c → IsZero ((cpx.map F).obj c))
    (X : Enh (lin B) D) :
    ∃ Y, (P.skeleton D).obj Y = (lin.restrict F D).obj X := by
  obtain ⟨X',h⟩ := (tw.pre_ι (lin B) D).obj_surjective X
  let Y' := ((cpx.map F).bar.pull D).obj X'
  have y : ∀ c, P.rel c → IsZero (Y'.ob c) :=
    fun c hc => X'.h.map_isZero (kill c hc)
  refine ⟨P.lift Y' y, ?_⟩
  rw [skeleton, rim, Shape.Hom.comp_pull]
  change ((tw.ι _).bar.pull D).obj (P.under _) = _
  rw [under_lift, ← h]
  suffices ((tw.ι _).bar.pull D).comp ((cpx.map F).bar.pull D) =
      (lin.restrict F D).comp ((tw.ι _).bar.pull D) from
    congrArg (fun S => Strict.obj S X') this
  rw [lin.restrict, ← Shape.Hom.comp_pull, ← Shape.Hom.comp_pull,
    ← Strict.comp_bar, ← Strict.comp_bar, cpx.map_def, tw.ι_tw]

/-- Free extension at a generator. -/
def FreeAt (D : DGCat) (i : A) : Prop :=
  ∀ T : D.Obj, ∃ X : Diag P.shape D, ∃ η, lin.Free ((P.skeleton D).obj X) i T η

/-- Cofree extension at a generator. -/
def CofreeAt (D : DGCat) (i : A) : Prop :=
  ∀ T : D.Obj, ∃ X : Diag P.shape D, ∃ ε, lin.Cofree ((P.skeleton D).obj X) i T ε


variable [VertexLaw.{u}]

lemma freeAt_of_kills (kill : ∀ c, P.rel c → IsZero ((cpx.map F).obj c))
    (proper : lin.Proper B) (i : A) (h : ∀ j, Function.Bijective (F.map (X := i) (Y := j))) :
    P.FreeAt D i := by
  intro T
  obtain ⟨X,η,p⟩ := VertexLaw.exists_free proper (F.obj i) T
  obtain ⟨Y,e⟩ := P.exists_lift_of_kills F kill X
  use Y
  rw [e]
  exact ⟨η,p.restrict h⟩

lemma cofreeAt_of_kills (kill : ∀ c, P.rel c → IsZero ((cpx.map F).obj c))
    (proper : lin.Proper B) (i : A) (h : ∀ j, Function.Bijective (F.map (X := j) (Y := i))) :
    P.CofreeAt D i := by
  intro T
  obtain ⟨X,ε,p⟩ := VertexLaw.exists_cofree proper (F.obj i) T
  obtain ⟨Y,e⟩ := P.exists_lift_of_kills F kill X
  use Y
  rw [e]
  exact ⟨ε,p.restrict h⟩

omit [MoritaLaw] [VertexLaw.{u}] in
private lemma of_chain {R S T : Type} {f : R → S} {g : S → T} {w : R → T}
    (a : Function.Bijective f) (b : Function.Bijective g) (h : ∀ x, w x = g (f x)) :
    Function.Bijective w := by
  rw [show w = g ∘ f from funext h]
  exact b.comp a

lemma bijective (proper : lin.Proper A) {X : Diag P.shape D} {i T η}
    (h : lin.Free ((P.skeleton D).obj X) i T η)
    (Y : Diag P.shape D) : Function.Bijective (fun f : X ⟶ Y => η ≫ atV f (P.corner i)) := by
  refine of_chain ((P.qff_skeleton D).bijective X Y) (VertexLaw.bijective proper h _) ?_
  intro f
  exact congrArg (η ≫ ·) (atV_pull P.rim f i).symm

lemma bijective_cofree (proper : lin.Proper A) {Y : Diag P.shape D} {i T ε}
    (h : lin.Cofree ((P.skeleton D).obj Y) i T ε)
    (X : Diag P.shape D) : Function.Bijective (fun f : X ⟶ Y => atV f (P.corner i) ≫ ε) := by
  refine of_chain ((P.qff_skeleton D).bijective X Y) (VertexLaw.bijective_cofree proper h _) ?_
  intro f
  exact congrArg (· ≫ ε) (atV_pull P.rim f i).symm


omit [VertexLaw.{u}] in
lemma equiv_skeleton (kill : ∀ c, P.rel c → IsZero c) :
    (P.skeleton D).h.IsEquivalence where
  faithful := (P.qff_skeleton D).faithful
  full := (P.qff_skeleton D).full
  essSurj := ⟨fun X => by
    obtain ⟨Y,e⟩ := P.exists_lift_of_kills (𝟭 A)
      (by rw [cpx.map_id]; exact kill) X
    have : lin.restrict (𝟭 A) D = Strict.id (lin A ⇉ D) := by
      rw [lin.restrict, show lin.map (𝟭 A) = Strict.id _ from rfl,
        Strict.id_bar, Shape.Hom.id_pull]
    rw [this] at e
    exact ⟨Y, ⟨eqToIso e⟩⟩⟩

section

open Probe Shadow
attribute [local instance] linearOp

/-- Relations are split cubes after a given functor. -/
def SplitCube {B : Type*} [Category* B] [Preadditive B] (H : A ⥤ B) : Prop :=
  ∀ c, P.rel c →
    ∃ (n : ℕ) (q : Cube.Vtx (n+1) ⥤ A) (b : Bool),
      c = Cube.tot q ∧ Split (Reset.functor b) (q ⋙ H)

omit [MoritaLaw] [VertexLaw.{u}] in
private lemma kills_cast {B : Type*} [Category.{0} B] [Preadditive B] [Linear ℚ B]
    (H : A ⥤ B) [H.Additive] (k : P.SplitCube H) (c) (hc : P.rel c) :
    IsZero ((cpx.map (Shadow.cast H)).obj c) := by
  obtain ⟨n,q,b,rfl,s⟩ := k c hc
  rw [Cube.map_tot]

  exact Split.tot_zero (b := b) (Split.reflect (inc H.obj) s)

lemma freeAt_of_split (proper : lin.Proper A) (i : A)
    (h : Function.Bijective (fun q : ℚ => q • 𝟙 i))
    (split : P.SplitCube (outward i)) : P.FreeAt D i :=
  P.freeAt_of_kills _ (P.kills_cast (outward i) split)
    (proper_outward i proper) i (bijective_outward i h)

lemma cofreeAt_of_split (proper : lin.Proper A) (i : A)
    (h : Function.Bijective (fun q : ℚ => q • 𝟙 i))
    (split : P.SplitCube (inward i)) : P.CofreeAt D i :=
  P.cofreeAt_of_kills _ (P.kills_cast (inward i) split)
    (proper_inward i proper) i (bijective_inward i h)

end

end KillSpec
end OAI.NumberTheory.Langlands.DG
