module
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import Mathlib.Algebra.Homology.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.Additive
import OAI.NumberTheory.BirchSwinnertonDyer.MapExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Bichain.Quasi

/-!
# Vertical matches of diagram bicomplexes

Main recovery relation `VMatch a X Y`: vertical cospan of quasi-isomorphisms,
with all three objects supported on $[a,∞)×[0,∞)$, where $a$ can depend on vertex.
This implies a natural zigzag of quasi-isomorphisms on diagrams of totals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay


/-- Bicomplex of diagrams. -/
abbrev Grid (J D : Type*) [Category* J] [Category* D] [Preadditive D] :=
  Bichain (J ⥤ D)

/-- Evaluation functor on diagrams. -/
abbrev ev {J : Type*} [Category* J] (D : Type*) [Category* D] (j : J) := (evaluation J D).obj j


section

variable (J D : Type*) [Category* J] [Category* D] [Preadditive D]

/-- Exchange diagrams and complexes. -/
abbrev send : CochainComplex (J ⥤ D) ℤ ⥤ ChDiagram J D :=
  complexOfFunctorsToFunctorToComplex

instance : (send J D).Additive := ⟨by intros; rfl⟩

variable {J D} in
def packed (X : ChDiagram J D) : CochainComplex (J ⥤ D) ℤ where
  X i := X ⋙ eval D _ i
  d i k := {
    app j := (X.obj j).d i k
    naturality _ _ f := (X.map f).comm i k
  }
  shape i k hi := NatTrans.ext (funext fun j ↦ (X.obj j).shape i k hi)
  d_comp_d' i k l _ _ := NatTrans.ext (funext fun j ↦ (X.obj j).d_comp_d i k l)

/-- Inverse exchange. -/
abbrev pack : ChDiagram J D ⥤ CochainComplex (J ⥤ D) ℤ where
  obj := packed
  map f := {
    f i := Functor.whiskerRight f (eval D _ i)
    comm' i k _ := NatTrans.ext (funext fun j ↦ (f.app j).comm i k)
  }

instance : (pack J D).Additive := ⟨by intros; rfl⟩


lemma pack_send : pack J D ⋙ send J D = 𝟭 _ := rfl
lemma send_pack : send J D ⋙ pack J D = 𝟭 _ := rfl

/-- Exchange twice. -/
abbrev sendGrid : Grid J D ⥤ J ⥤ Bichain D :=
  (send J D).mapHomologicalComplex _ ⋙ send J _

/-- Inverse exchange twice. -/
abbrev packGrid : (J ⥤ Bichain D) ⥤ Grid J D :=
  pack J _ ⋙ (pack J D).mapHomologicalComplex _

/-- Postcompose. -/
abbrev post {D D' : Type*} [Category* D] [Category* D'] (W : D ⥤ D') :
    (J ⥤ D) ⥤ (J ⥤ D') :=
  (Functor.whiskeringRight _ _ _).obj W

variable {D' : Type*} [Category* D'] [Preadditive D']

variable {D}

/-- Wire on grids. -/
abbrev postGrid (W : D ⥤ D') [W.Additive] : Grid J D ⥤ Grid J D' :=
  Bichain.mapBi (post J W)

end


variable {J D D' : Type*} [Category* J] [Category* D] [Category* D'] [Abelian D] [Abelian D']
attribute [local instance] Abelian.hasFiniteBiproducts


def Gate (a : J → ℤ) (X : Grid J D) : Prop :=
  ∀ (j : J) (i k : ℤ), i < a j ∨ k < 0 → IsZero (((X.X i).X k).obj j)

variable {X Y Z : Grid J D} {a : J → ℤ}

def Vert (f : X ⟶ Y) : Prop := ∀ i, QuasiIso (f.f i)

/-- Common target of vertical quasi-isomorphisms, locally with lower bounds `a`. -/
structure VMatch (a : J → ℤ) (X Y : Grid J D) : Prop where
  left : Gate a X
  right : Gate a Y
  middle : ∃ (Z : Grid J D) (f : X ⟶ Z) (g : Y ⟶ Z), Gate a Z ∧ Vert f ∧ Vert g


lemma Gate.ofIso (h : Gate a Y) (e : X ≅ Y) : Gate a X :=
  fun j i k r ↦ (h j i k r).of_iso <| (ev D j).mapIso <|
    (eval _ _ k).mapIso <| (eval _ _ i).mapIso e

lemma Gate.lower (h : Gate a X) (j : J) :
    Bichain.Lower (((sendGrid J D).obj X).obj j) :=
  ⟨⟨a j, 0, h j⟩⟩

lemma Vert.iso (f : X ⟶ Y) [IsIso f] : Vert f := by
  intro i
  infer_instance

lemma Vert.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Vert f) (hg : Vert g) : Vert (f ≫ g) := by
  intro i
  have := hf i
  have := hg i
  rw [comp_f]
  infer_instance


@[symm] lemma VMatch.symm (h : VMatch a X Y) : VMatch a Y X := by
  obtain ⟨U,f,g,hU,hf,hg⟩ := h.middle
  exact ⟨h.right, h.left, U,g,f,hU,hg,hf⟩

lemma VMatch.transLeft (h : VMatch a Y Z)
    (v : X ⟶ Y) (hv : Vert v) (hX : Gate a X) :
    VMatch a X Z := by
  obtain ⟨U,f,g,hU,hf,hg⟩ := h.middle
  exact ⟨hX, h.right, U, v ≫ f, g, hU, hv.comp hf, hg⟩

lemma VMatch.transIso (h : VMatch a X Y) (e : Y ≅ Z) : VMatch a X Z :=
  (h.symm.transLeft e.inv (.iso _) (h.right.ofIso e.symm)).symm


section
variable (W : D ⥤ D') [W.Additive]

lemma Gate.post (h : Gate a X) : Gate a ((postGrid J W).obj X) :=
  fun j i k r ↦ W.map_isZero (h j i k r)

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma Vert.post {f : X ⟶ Y} (h : Vert f) : Vert ((postGrid J W).map f) := by
  intro i
  rw [quasiIso_iff_evaluation]
  intro j
  have := (quasiIso_iff_evaluation _).mp (h i) j
  change QuasiIso ((W.mapHomologicalComplex _).map
    (((ev D j).mapHomologicalComplex _).map (f.f i)))
  infer_instance


lemma VMatch.post (h : VMatch a X Y) :
    VMatch a ((postGrid J W).obj X) ((postGrid J W).obj Y) := by
  obtain ⟨U,f,g,hU,hf,hg⟩ := h.middle
  exact ⟨h.left.post W, h.right.post W, _, _, _, hU.post W, hf.post W, hg.post W⟩

end

lemma VMatch.col (h : VMatch a X Y) (i : ℤ) :
    DQRel ((X.X i).asFunctor) ((Y.X i).asFunctor) := by
  obtain ⟨U,f,g,hU,hf,hg⟩ := h.middle
  exact (DQRel.step ((send J D).map (f.f i)) ((quasiIso_iff_evaluation _).mp (hf i))).trans
    (DQRel.step ((send J D).map (g.f i)) ((quasiIso_iff_evaluation _).mp (hg i))).symm


section collapse

/-- Pointwise totalization. -/
def Gate.collapse (h : Gate a X) : ChDiagram J D :=
  have := h.lower
  let F := (sendGrid J D).obj X
  { obj j := (F.obj j).tot
    map s := Bichain.map (F.map s)
    map_id j := by rw [F.map_id, Bichain.map_id]
    map_comp s t := by rw [F.map_comp, Bichain.map_comp] }

def drop (hX : Gate a X) (hY : Gate a Y) (f : X ⟶ Y) : hX.collapse ⟶ hY.collapse :=
  have := hX.lower
  have := hY.lower
  let u := (sendGrid J D).map f
  { app j := Bichain.map (u.app j)
    naturality j k s := by
      dsimp only [Gate.collapse]
      rw [← Bichain.map_comp, ← Bichain.map_comp, u.naturality] }


lemma Vert.drop {f : X ⟶ Y} (hf : Vert f) (hX : Gate a X) (hY : Gate a Y) (j : J) :
    QuasiIso ((drop hX hY f).app j) := by
  have := hX.lower
  have := hY.lower
  exact Bichain.quasiIso_vertical (((sendGrid J D).map f).app j)
    (fun i ↦ (quasiIso_iff_evaluation _).mp (hf i) j)

/-- Recovery passes to complexes after pointwise totalization. -/
lemma VMatch.collapse (h : VMatch a X Y) : DQRel h.left.collapse h.right.collapse := by
  obtain ⟨U,f,g,hU,hf,hg⟩ := h.middle
  exact (DQRel.step _ (hf.drop h.left hU)).trans (DQRel.step _ (hg.drop h.right hU)).symm

/-- Totalization commutes with additive postcomposition. -/
def Gate.postIso (W : D ⥤ D') [W.Additive] (h : Gate a X) :
    (h.post W).collapse ≅ h.collapse ⋙ W.mapHomologicalComplex _ :=
  have := h.lower
  NatIso.ofComponents
    (fun j ↦ Bichain.mapTotIso W (((sendGrid J D).obj X).obj j))
    (fun s ↦ Bichain.mapTotIso_naturality W (((sendGrid J D).obj X).map s))

lemma VMatch.collapsePost (hX : Gate a X)
    (W : D ⥤ D') [W.Additive] {Y' : Grid J D'} (h : VMatch a ((postGrid J W).obj X) Y') :
    DQRel (hX.collapse ⋙ W.mapHomologicalComplex _) h.right.collapse :=
  (DQRel.iso (hX.postIso W).symm).trans h.collapse

end collapse


/-! Further diagram helpers. -/
lemma qRel_send {K L : CochainComplex (J ⥤ D) ℤ} (h : QRel K L) :
    DQRel ((send J D).obj K) ((send J D).obj L) := by
  induction h with
  | step f hf => exact .step ((send J D).map f) ((quasiIso_iff_evaluation _).mp hf)
  | symm _ p => exact p.symm
  | trans _ _ p q => exact p.trans q

lemma dqRel_pack {K L : ChDiagram J D} (h : DQRel K L) :
    QRel ((pack J D).obj K) ((pack J D).obj L) := by
  induction h with
  | step f hf => exact .step ((pack J D).map f) ((quasiIso_iff_evaluation _).mpr hf)
  | symm _ p => exact p.symm
  | trans _ _ p q => exact p.trans q


section
variable (i : ℤ)

lemma splitHObj_nat (K : CochainComplex (J ⥤ D) ℤ) {j k : J} (f : j ⟶ k) :
    (K.homology i).map f ≫ (K.mapHomologyIso (ev D k) i).inv =
    (K.mapHomologyIso (ev D j) i).inv ≫ homologyMap (K.asFunctor.map f) i :=
  K.mapHomologyIso_inv_naturality_natTrans ((evaluation J D).map f) i

/-- Homology computed objectwise. -/
def splitHObj (K : CochainComplex (J ⥤ D) ℤ) :
    K.homology i ≅ K.asFunctor ⋙ homologyFunctor D _ i :=
  NatIso.ofComponents
    (fun j ↦ (K.mapHomologyIso (ev D j) i).symm)
    (splitHObj_nat i K)


def splitH : homologyFunctor (J ⥤ D) (.up ℤ) i ≅
    send J D ⋙ post J (homologyFunctor D _ i) :=
  NatIso.ofComponents (splitHObj i)
    (fun f ↦ NatTrans.ext (funext fun j ↦ mapHomologyIso_inv_naturality (ev D j) i f))

variable {K L : CochainComplex (J ⥤ D) ℤ}

lemma vanishes (h : ∀ j, IsZero ((K.asFunctor.obj j).homology i)) :
    IsZero (K.homology i) :=
  (Functor.isZero_iff _ |>.mpr h).of_iso (splitHObj i K)

lemma zero_of_app (f : K ⟶ L)
    (h : ∀ j, homologyMap (((send J D).map f).app j) i = 0) :
    homologyMap f i = 0 := by
  have hz : (send J D ⋙ post J (homologyFunctor D _ i)).map f = 0 :=
    NatTrans.ext (funext h)
  change (homologyFunctor (J ⥤ D) _ i).map f = 0
  rw [← cancel_mono ((splitH i).hom.app L), (splitH i).hom.naturality,
    hz, comp_zero, zero_comp]

end

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
