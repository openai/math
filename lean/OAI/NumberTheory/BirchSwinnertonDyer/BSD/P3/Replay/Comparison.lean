module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Engine
import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Bichain.Quasi

/-!
# Saving an axis

Strict finite models arise from starting at H⁰ and "saving" twice.
A layer of auxiliary coefficients saves an axis by letting us use the
fiber of the second map, instead of the first object, in a short exact
sequence. This improves approximation by **one** cohomological degree
if that degree is effaced. We can carry this out strictly diagram-wise:
we compare against actual cochains in a parallel model (rather than
comparing to smart truncations in a derived category).
-/

section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open BSD.SharedCat
namespace BSD.P3.Replay

namespace Engine

attribute [local instance] Abelian.hasFiniteBiproducts

variable {E D : Type*} [Category* E] [Preadditive E] [Category* D] [Abelian D]

section
open mappingFiber

/-- A good approximation through degree n, with the source strictly zero above. -/
public structure Through {X Y : CochainComplex D ℤ} (f : X ⟶ Y) (n : ℤ) : Prop where
  le : X.IsStrictlyLE n
  quasi (j : ℤ) (h : j ≤ n) : QuasiIsoAt f j

variable {X X' Y Y' : CochainComplex D ℤ}


public lemma Through.finish {f : X ⟶ Y} {n : ℤ} (h : Through f n)
    (g : X' ⟶ Y) (hg : QuasiIso g) (hle : X'.IsLE n) :
    QuasiIso f := by
  have := h.le
  constructor
  intro j
  rcases le_or_gt j n with hj|hj
  · exact h.quasi _ hj
  · rw [quasiIsoAt_iff_exactAt _ _ (X.exactAt_of_isLE n j hj),
      ← exactAt_iff_of_quasiIsoAt g]
    exact X'.exactAt_of_isLE n j hj

/-- Key: saving improves by one if the projection vanishes at the next degree. -/
public lemma through_fiber (x : X ⟶ X') (y : Y ⟶ Y') (a : X ⟶ Y) (b : X' ⟶ Y')
    (w : a ≫ y = x ≫ b) (n : ℤ)
    (ha : Through a n) (hb : Through b n)
    (hz : homologyMap (π y) (n+1) = 0) :
    Through (mappingFiber.map x y a b w) (n+1) := by
  have := ha.le
  have := hb.le
  constructor
  · rw [isStrictlyLE_iff]
    intro j hj
    exact isZero_biprod (X.isZero_of_isStrictlyLE n j) (X'.isZero_of_isStrictlyLE n (j-1))
  intro j hj
  let i := j - 1
  have hij : i + 1 = j := sub_add_cancel ..
  have := ha.quasi i (by omega)
  have := hb.quasi i (by omega)
  have p := homologyMap_square w i
  have q := δ'_natural x y a b w i j hij
  have r := π_natural x y a b w j
  rw [quasiIsoAt_iff_isIso_homologyMap]

  rcases le_or_gt j n with hj'|hj'
  · have := ha.quasi j hj'
    have := hb.quasi j hj'
    exact (exact₃' x i j hij).five (exact₁' x i j hij) (exact₂ x j)
      (exact₃' y i j hij) (exact₁' y i j hij) (exact₂ y j)
      _ _ _ _ _ p q r (homologyMap_square w j)
      inferInstance inferInstance inferInstance inferInstance
  · -- j=n+1: boundaries surjective, compare as cokernels.
    have := (exact₃' x i j hij).four_mono (exact₁' x i j hij)
      (exact₃' y i j hij) (exact₁' y i j hij)
      _ _ _ _ p q r inferInstance inferInstance
      ((X.exactAt_of_isLE n j hj').isZero_homology.mono _)
    have := (exact₁' y i j hij).epi_iff.mpr (by rwa [show j=n+1 by omega])
    have e : Epi (homologyMap b i ≫ δ' y i j hij) := inferInstance
    rw [q] at e
    have := epi_of_epi (δ' x i j hij) (homologyMap (mappingFiber.map x y a b w) j)
    exact isIso_of_mono_of_epi _

end


variable {C X Y : Engine E D}

section maps
open mappingFiber

/-- Map on saved models. -/
def step (S : Layer E) (f : X.F ⟶ Y.F) : (X.save S).F ⟶ (Y.save S).F where
  app M := mappingFiber.map _ _ (f.app _) (f.app _) (f.naturality (S.π.app M)).symm
  naturality M N t := by
    dsimp only [save]
    simp only [← mappingFiber.map_comp, f.naturality]

lemma step_quasi (S : Layer E) (f : X.F ⟶ Y.F) (M : E)
    (hB : QuasiIso (f.app (S.B.obj M))) (hQ : QuasiIso (f.app (S.Q.obj M))) :
    QuasiIso ((step S f).app M) :=
  quasiIso_map _ _ _ _ (f.naturality (S.π.app M)).symm

/-- Unit to saved model. -/
def unit (C : Engine E D) (S : Layer E) : C.F ⟶ (C.save S).F where
  app M := kernelMap (C.F.map (S.η.app M)) (C.F.map (S.π.app M))
    (by rw [← C.F.map_comp, S.zero, C.F.map_zero])
  naturality M N t := by
    dsimp only [save]
    apply kernelMap_natural
    exact (C.F.map_comp ((𝟭 E).map t) (S.η.app N)).symm.trans
      ((congrArg C.F.map (S.η.naturality t)).trans (C.F.map_comp ..))

lemma unit_quasi (S : Layer E) (h : C.Good S) (M : E) :
    QuasiIso ((unit C S).app M) :=
  quasiIso_kernelMap _ _ (h M)


def toStep (S : Layer E) (g : C.F ⟶ Y.F) : C.F ⟶ (Y.save S).F :=
  unit C S ≫ step S g

lemma toStep_quasi (S : Layer E) (h : C.Good S) (g : C.F ⟶ Y.F) (M : E)
    (hB : QuasiIso (g.app (S.B.obj M))) (hQ : QuasiIso (g.app (S.Q.obj M))) :
    QuasiIso ((toStep S g).app M) := by
  have := unit_quasi S h M
  have := step_quasi S g M hB hQ
  unfold toStep
  rw [NatTrans.comp_app]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
lemma toStep_π (S : Layer E) (g : C.F ⟶ Y.F) (M : E) :
    (toStep S g).app M ≫ π (Y.F.map (S.π.app M)) =
      C.F.map (S.η.app M) ≫ g.app (S.B.obj M) := by
  dsimp only [toStep, unit, step, NatTrans.comp_app]
  rw [Category.assoc, map_π, kernelMap_π_assoc]


set_option backward.isDefEq.respectTransparency false in
lemma π_zero (S : Layer E) (g : C.F ⟶ Y.F) (M : E) (k : ℤ)
    (h : QuasiIso ((toStep S g).app M))
    (hz : C.Effaces S k M) :
    homologyMap (π (Y.F.map (S.π.app M))) k = 0 := by
  unfold Effaces at hz
  rw [← cancel_epi (homologyMap ((toStep S g).app M) k), comp_zero,
    ← homologyMap_comp, toStep_π, homologyMap_comp, hz, zero_comp]

end maps

/-- Comparison X → Y ← C, approximating through degree n under predicate R. -/
def Approx (C X Y : Engine E D) (n : ℤ) (R : E → Prop) : Prop :=
  ∃ (f : X.F ⟶ Y.F) (g : C.F ⟶ Y.F),
    ∀ M, R M → Through (f.app M) n ∧ QuasiIso (g.app M)

lemma Approx.next {n : ℤ} {R : E → Prop} (a : Approx C X Y n R)
    (S : Layer E) (h : C.Good S) (R' : E → Prop)
    (hr : ∀ M, R' M → R (S.B.obj M) ∧ R (S.Q.obj M) ∧ C.Effaces S (n+1) M) :
    Approx C (X.save S) (Y.save S) (n+1) R' := by
  obtain ⟨f,g,w⟩ := a
  refine ⟨step S f, toStep S g, fun M hM ↦ ?_⟩
  obtain ⟨rB,rQ,rz⟩ := hr M hM
  obtain ⟨fB,gB⟩ := w _ rB
  obtain ⟨fQ,gQ⟩ := w _ rQ

  have hg := toStep_quasi S h g M gB gQ
  have hz := π_zero S g M _ hg rz
  exact ⟨through_fiber _ _ _ _ (f.naturality (S.π.app M)).symm n fB fQ hz, hg⟩

lemma through_lowerEdge (X : CochainComplex D ℤ) [X.IsStrictlyGE 0] :
    Through (X.lowerEdge 0) 0 := by
  refine ⟨inferInstance, ?_⟩
  intro j hj
  rcases lt_or_eq_of_le hj with hj|rfl
  · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ hj.ne)]
    exact X.exactAt_of_isGE 0 j hj
  · infer_instance

lemma approx_center (C : Engine E D) :
    Approx C (center C.H) C 0 (fun _ ↦ True) := by
  let f : (center C.H).F ⟶ C.F := {
    app M := (C.F.obj M).lowerEdge 0
    naturality M N t := lowerEdge_naturality _ _ _ (C.F.map t)
  }
  exact ⟨f, 𝟙 _, fun M _ ↦ ⟨through_lowerEdge (C.F.obj M), inferInstance⟩⟩


/-- Double saving comparison. -/
public theorem compare_core (S T : Layer E) (hS : C.Good S) (hT : C.Good T) :
    let Y := (C.save T).save S
    ∃ (f : (core C.H S T).F ⟶ Y.F) (g : C.F ⟶ Y.F),
      ∀ M, C.Fits S T M → QuasiIso (f.app M) ∧ QuasiIso (g.app M) := by
  have first := (approx_center C).next T hT (C.Effaces T 1)
    (fun _ hz ↦ ⟨trivial, trivial, hz⟩)
  have second : Approx C (core C.H S T) ((C.save T).save S) 2 (C.Fits S T) :=
    first.next S hS (C.Fits S T) (fun _ h ↦ ⟨h.oneB, h.oneQ, h.two⟩)
  obtain ⟨f,g,w⟩ := second
  refine ⟨f,g, fun M h ↦ ?_⟩
  obtain ⟨hf,hg⟩ := w M h
  exact ⟨hf.finish _ hg h.high, hg⟩

end Engine
end BSD.P3.Replay


/-! The replay recipe is compatible with additive realization. -/
namespace BSD.P3.Replay

variable {E D A : Type*} [Category* E] [Preadditive E]
  [Category* D] [Preadditive D] [Category* A] [Preadditive A]

/-- Realization of an engine. -/
def Thread (W : D ⥤ A) [W.Additive] (C : Engine E D) (C' : Engine E A) : Prop :=
  Nonempty (C.F ⋙ W.mapHomologicalComplex _ ≅ C'.F)

namespace Thread
variable {W : D ⥤ A} [W.Additive] {C : Engine E D} {C' : Engine E A}

lemma at_center [HasZeroObject D] [HasZeroObject A]
    (H : E ⥤ D) [H.Additive] (H' : E ⥤ A) [H'.Additive] (e : H ⋙ W ≅ H') :
    Thread W (center H) (center H') :=
  ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft H (singleMapHomologicalComplex W _ 0) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e (single A _ 0)⟩

open mappingFiber

section
variable [HasBinaryBiproducts D] [HasBinaryBiproducts A]

def fiberIso (W : D ⥤ A) [W.Additive] {X Y : CochainComplex D ℤ}
    {X' Y' : CochainComplex A ℤ} (f : X ⟶ Y) (g : X' ⟶ Y')
    (a : (W.mapHomologicalComplex _).obj X ≅ X')
    (b : (W.mapHomologicalComplex _).obj Y ≅ Y')
    (w : a.hom ≫ g = (W.mapHomologicalComplex _).map f ≫ b.hom) :
    (W.mapHomologicalComplex _).obj (mappingFiber f) ≅ mappingFiber g :=
  asIso (mapOver W f g a.hom b.hom w)

set_option backward.isDefEq.respectTransparency false in
lemma save
    (h : Thread W C C') (S : Layer E) : Thread W (C.save S) (C'.save S) := by
  obtain ⟨e⟩ := h
  refine ⟨NatIso.ofComponents (fun M ↦
    fiberIso W (C.F.map (S.π.app M)) (C'.F.map (S.π.app M))
      (e.app _) (e.app _) (e.hom.naturality _).symm) ?_⟩
  intro M N t
  dsimp only [Engine.save, fiberIso, asIso_hom, Iso.app_hom, Functor.comp_map]
  rw [map_mapOver, mapOver_map]
  congr 1
  · exact e.hom.naturality _
  · exact e.hom.naturality _


end

section play

variable [HasFiniteBiproducts D] [HasFiniteBiproducts A]
variable (e : C.F ⋙ W.mapHomologicalComplex (ComplexShape.up ℤ) ≅ C'.F)

-- Thread bicomplexes then totalize.
omit [HasFiniteBiproducts D] [HasFiniteBiproducts A] in
def biIso : C.bi ⋙ Bichain.mapBi W ≅ C'.bi :=
  NatIso.mapHomologicalComplex e _

omit [HasFiniteBiproducts D] [HasFiniteBiproducts A] in
def biAt (M : CochainComplex E ℤ) :
    (Bichain.mapBi W).obj (C.bi.obj M) ≅ C'.bi.obj M :=
  (biIso e).app M

omit [HasFiniteBiproducts D] [HasFiniteBiproducts A] in
lemma biAt_nat {M N : CochainComplex E ℤ} (f : M ⟶ N) :
    (Bichain.mapBi W).map (C.bi.map f) ≫ (biAt e N).hom =
      (biAt e M).hom ≫ C'.bi.map f :=
  (biIso e).hom.naturality f

def playIso (M : CochainComplex E ℤ) [CochainLower M] :
    (W.mapHomologicalComplex _).obj (C.play M) ≅ C'.play M :=
  (Bichain.mapTotIso W (C.bi.obj M)).symm ≪≫ Bichain.mapIso (biAt e M)


lemma playIso_nat {M N : CochainComplex E ℤ} [CochainLower M] [CochainLower N] (f : M ⟶ N) :
    (W.mapHomologicalComplex _).map (C.playMap f) ≫ (playIso e N).hom =
      (playIso e M).hom ≫ C'.playMap f := by
  unfold playIso Engine.playMap Engine.play
  simp only [Iso.trans_hom, Iso.symm_hom, Bichain.mapIso_hom]
  rw [← cancel_epi (Bichain.mapTotIso W (C.bi.obj M)).hom,
    ← Bichain.mapTotIso_naturality_assoc, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id_assoc,
    ← Bichain.map_comp, biAt_nat, Bichain.map_comp]

lemma per (h : Thread W C C') (P : Engine E E) :
    Thread W (C.per P) (C'.per P) := by
  obtain ⟨w⟩ := h
  exact ⟨NatIso.ofComponents (fun M ↦ playIso w (P.F.obj M))
    (fun f ↦ playIso_nat w (P.F.map f))⟩

end play
end Thread


attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- A realization of H⁰ induces a strict match of replay complexes. -/
public theorem recipe_wire [HasFiniteBiproducts D] [HasFiniteBiproducts A]
    (W : D ⥤ A) [W.Additive]
    (H : E ⥤ D) [H.Additive] (H' : E ⥤ A) [H'.Additive]
    (e : H ⋙ W ≅ H')
    (P : Engine E E) (S T : Layer E)
    (M : CochainComplex E ℤ) :
    Nonempty ((Bichain.mapBi W).obj (recipe H P S T M) ≅ recipe H' P S T M) := by
  obtain ⟨w⟩ := (((Thread.at_center H H' e).save T).save S).per P
  exact ⟨Thread.biAt w M⟩

end BSD.P3.Replay


/-! Period and coefficient-complex totalizations. -/
namespace BSD.P3.Replay
namespace Engine

variable {E D : Type*} [Category* E] [Preadditive E] [Category* D] [Abelian D]
attribute [local instance] Abelian.hasFiniteBiproducts

lemma quasi_single (X : CochainComplex D ℤ) [X.IsStrictlyGE 0] {A : D}
    (f : A ⟶ X.X 0) (w : ∀ i, (ComplexShape.up ℤ).Rel 0 i → f ≫ X.d 0 i = 0)
    (hm : Mono f) (h : ExactPair f (X.d 0 1))
    (hh : ∀ i : ℤ, 0 ≤ i → ExactPair (X.d i (i+1)) (X.d (i+1) (i+1+1))) :
    QuasiIso (mkHomFromSingle f w) := by
  constructor
  intro j
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ hj.ne)]
    exact X.exactAt_of_isGE 0 _ hj
  · have : IsIso (X.classOf 0 f (w _ rfl)) := by
      refine ⟨h.lift (X.lowerι 0) (X.lowerι_d 0 1), ?_, ?_⟩
      · rw [← cancel_mono f, Category.assoc, h.lift_f, X.classOf_lowerι, Category.id_comp]
      · rw [← cancel_mono (X.lowerι 0), Category.assoc, X.classOf_lowerι, h.lift_f, Category.id_comp]
    rw [quasiIsoAt_iff_isIso_homologyMap, homologyMap_fromSingle]
    infer_instance

  · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ hj.ne')]
    obtain ⟨i,rfl⟩ : ∃ i, i+1=j := ⟨_,sub_add_cancel ..⟩
    exact (exactAt_iff' X i _ (i+1+1) (by simp) (by simp)).mpr (hh i (by omega)).exact

section
open Bichain
variable (K : Bichain D) [K.Lower] {A : CochainComplex D ℤ}

@[expose] public def fromLeft (f : A ⟶ K.X 0) (w : f ≫ K.d 0 1 = 0) : A ⟶ K.tot where
  f j := f.f j ≫ K.ι 0 j j (zero_add _)
  comm' j k hj := by
    cases hj
    have z : f.f j ≫ (K.d 0 (0+1)).f j = 0 :=
      congrArg (fun g ↦ g.f j) w
    rw [Category.assoc, K.ι_d, Preadditive.comp_add,
      ← Category.assoc, z, zero_comp, zero_add]
    simp

public lemma fromLeft_natural (f : A ⟶ K.X 0) (w : f ≫ K.d 0 1 = 0)
    {L : Bichain D} [L.Lower] {B : CochainComplex D ℤ}
    (g : B ⟶ L.X 0) (v : g ≫ L.d 0 1 = 0) (a : A ⟶ B) (b : K ⟶ L)
    (h : a ≫ g = f ≫ b.f 0) :
    a ≫ fromLeft L g v = fromLeft K f w ≫ map b := by
  ext j
  dsimp only [comp_f, fromLeft]
  rw [Category.assoc, ι_map, ← Category.assoc, ← comp_f, h, comp_f, Category.assoc]


lemma isIso_fromLeft (f : A ⟶ K.X 0) (w : f ≫ K.d 0 1 = 0)
    (hf : IsIso f) (hh : ∀ i : ℤ, i ≠ 0 → IsZero (K.X i)) :
    IsIso (fromLeft K f w) := by
  have : ∀ j, IsIso ((fromLeft K f w).f j) := by
    intro j
    have : IsIso (K.ι 0 j j (zero_add _)) := by
      refine ⟨K.π 0 j j (zero_add _), ι_π .., ?_⟩
      apply ι_ext
      intro i k e
      by_cases hi : i=0
      · subst i
        obtain rfl : k=j := by omega
        simp
      · exact ((eval D _ k).map_isZero (hh i hi)).eq_of_src ..
    dsimp only [fromLeft]
    infer_instance
  exact Hom.isIso_of_components _

abbrev stalk (A : CochainComplex D ℤ) : Bichain D := (single _ _ 0).obj A
abbrev here (A : CochainComplex D ℤ) : (stalk A).X 0 ≅ A :=
  singleObjXSelf _ _ _

lemma there (A : CochainComplex D ℤ) (i : ℤ) (hi : i ≠ 0) : IsZero ((stalk A).X i) :=
  isZero_single_obj_X _ _ _ _ hi

local instance [A.IsStrictlyGE 0] : (stalk A).Lower := by
  refine ⟨⟨0,0, fun i j h ↦ ?_⟩⟩
  by_cases hi : i=0
  · subst i
    exact (A.isZero_of_isStrictlyGE 0 j).of_iso ((eval D _ j).mapIso (here A))
  · exact (eval D _ j).map_isZero (there A i hi)


lemma quasi_fromLeft [A.IsStrictlyGE 0] [CochainComplex.IsStrictlyGE K 0]
    (f : A ⟶ K.X 0) (w : f ≫ K.d 0 1 = 0)
    (hm : Mono f) (h : ExactPair f (K.d 0 1))
    (hh : ∀ i : ℤ, 0 ≤ i → ExactPair (K.d i (i+1)) (K.d (i+1) (i+1+1))) :
    QuasiIso (fromLeft K f w) := by
  let b : stalk A ⟶ K := mkHomFromSingle f (by rintro _ rfl; exact w)
  have hb : b.f 0 = (here A).hom ≫ f := mkHomFromSingle_f ..
  have := quasiIso_horizontal b (quasi_single K f _ hm h hh)
  let v : (here A).inv ≫ (stalk A).d 0 1 = 0 := (there A 1 (by decide)).eq_of_tgt ..
  have := isIso_fromLeft (stalk A) _ v inferInstance (there A)
  rw [← Category.id_comp (fromLeft K f w),
    fromLeft_natural (stalk A) _ v f w (𝟙 A) b (by rw [hb, Iso.inv_hom_id_assoc, Category.id_comp])]
  infer_instance

end

variable (C : Engine E D) {P : Engine E E}

public lemma aug_d (e : Aug P) (M : E) :
    C.F.map (e.ι.app M) ≫ C.F.map ((P.F.obj M).d 0 1) = 0 := by
  rw [← C.F.map_comp, e.zero, C.F.map_zero]


@[expose] public def aug (e : Aug P) : C.F ⟶ (C.per P).F where
  app M := fromLeft (C.bi.obj (P.F.obj M)) (C.F.map (e.ι.app M)) (aug_d C e M)
  naturality M N t := fromLeft_natural (C.bi.obj (P.F.obj M))
    (L := C.bi.obj (P.F.obj N))
    (C.F.map (e.ι.app M)) (aug_d C e M) (C.F.map (e.ι.app N)) (aug_d C e N)
    (C.F.map t) (C.bi.map (P.F.map t))
    ((C.F.map_comp ((𝟭 E).map t) (e.ι.app N)).symm.trans
      ((congrArg C.F.map (e.ι.naturality t)).trans (C.F.map_comp ..)))

public lemma quasi_aug (e : Aug P) (M : E) (h : C.Resolved e M) : QuasiIso ((C.aug e).app M) := by
  have : CochainComplex.IsStrictlyGE (C.bi.obj (P.F.obj M)) 0 :=
    (isStrictlyGE_iff _ _).mpr (fun i hi ↦
      C.F.map_isZero ((P.F.obj M).isZero_of_isStrictlyGE 0 i hi))
  exact quasi_fromLeft (C.bi.obj (P.F.obj M)) (A := C.F.obj M)
    (C.F.map (e.ι.app M)) (aug_d C e M) h.mono h.first h.next

section
variable {X Y : Engine E D} (f : X.F ⟶ Y.F)

public abbrev biMap : X.bi ⟶ Y.bi := NatTrans.mapHomologicalComplex f _

@[expose] public def playStep (M : CochainComplex E ℤ) [CochainLower M] : X.play M ⟶ Y.play M :=
  Bichain.map ((biMap f).app M)

public lemma quasi_playStep (M : CochainComplex E ℤ) [CochainLower M]
    (h : ∀ i, QuasiIso (f.app (M.X i))) :
    QuasiIso (playStep f M) :=
  Bichain.quasiIso_vertical ((biMap f).app M) h


public lemma playStep_nat {M N : CochainComplex E ℤ} [CochainLower M] [CochainLower N] (t : M ⟶ N) :
    X.playMap t ≫ playStep f N = playStep f M ≫ Y.playMap t := by
  unfold playMap playStep play
  rw [← Bichain.map_comp, ← Bichain.map_comp, (biMap f).naturality]

@[expose] public def perStep (P : Engine E E) : (X.per P).F ⟶ (Y.per P).F where
  app M := playStep f (P.F.obj M)
  naturality _ _ t := playStep_nat f (P.F.map t)

public lemma quasi_perStep (P : Engine E E) (M : E)
    (h : ∀ i, QuasiIso (f.app ((P.F.obj M).X i))) :
    QuasiIso ((perStep f P).app M) :=
  quasi_playStep f (P.F.obj M) h

end


public theorem replay (e : Aug P) (S T : Layer E)
    (M : CochainComplex E ℤ) (h : C.Ready e S T M) :
    ∃ (a : C.bi.obj M ⟶ envelope C P S T M)
      (b : recipe C.H P S T M ⟶ envelope C P S T M),
      (∀ i, QuasiIso (a.f i)) ∧ (∀ i, QuasiIso (b.f i)) := by
  obtain ⟨f,g,r⟩ := compare_core S T h.goodS h.goodT
  refine ⟨(biMap (C.aug e ≫ perStep g P)).app M,
    (biMap (perStep f P)).app M, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := C.quasi_aug e _ (h.res i)
    have := quasi_perStep g P (M.X i) (fun j ↦ (r _ (h.fit i j)).2)
    change QuasiIso ((C.aug e).app (M.X i) ≫ (perStep g P).app (M.X i))
    infer_instance
  · exact quasi_perStep f P (M.X i) (fun j ↦ (r _ (h.fit i j)).1)

end Engine
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
