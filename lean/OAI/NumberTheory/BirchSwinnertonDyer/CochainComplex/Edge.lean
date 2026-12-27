module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Edge cohomology

`K.classOf n x hx` is the class in degree n of a generalized cocycle.
`K.coclassOf n y hy` is dual.

For K strictly ≥ n, `K.lowerι n` is the inclusion from Hⁿ to Kⁿ,
a kernel of the next differential. `K.lowerEdge n` is the corresponding
map from a single complex. Dually for K strictly ≤ n get `K.upperπ n` and
`K.upperEdge n`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex
open _root_.CochainComplex

variable {C : Type*} [Category* C] [Abelian C]
  (K L : CochainComplex C ℤ) (n : ℤ) {A B : C}

section cocycle

variable (x : A ⟶ K.X n) (hx : x ≫ K.d n (n+1) = 0)

/-- Class of a generalized cocycle. -/
def classOf : A ⟶ K.homology n :=
  K.liftCycles x _ (by simp) hx ≫ K.homologyπ n

@[reassoc]
lemma classOf_ι : K.classOf n x hx ≫ K.homologyι n = x ≫ K.pOpcycles n := by
  rw [classOf, Category.assoc, homology_π_ι, liftCycles_i_assoc]

@[reassoc]
lemma comp_classOf (g : B ⟶ A) :
    g ≫ K.classOf n x hx = K.classOf n (g ≫ x) (by simp [hx]) := by
  rw [← cancel_mono (K.homologyι n), Category.assoc, classOf_ι, classOf_ι, Category.assoc]

variable {L} in
@[reassoc]
lemma classOf_map (f : K ⟶ L) :
    K.classOf n x hx ≫ homologyMap f n =
      L.classOf n (x ≫ f.f n) (by rw [Category.assoc, f.comm, ← Category.assoc, hx, zero_comp]) := by
  rw [← cancel_mono (L.homologyι n), Category.assoc, homologyι_naturality, classOf_ι_assoc,
    classOf_ι, Category.assoc]
  simp

lemma classOf_iCycles : K.classOf n (K.iCycles n) (by simp) = K.homologyπ n := by
  rw [← cancel_mono (K.homologyι n), classOf_ι, homology_π_ι]

end cocycle

section dual

variable (y : K.X n ⟶ A) (hy : K.d (n-1) n ≫ y = 0)

/-- Dual of `classOf`. -/
def coclassOf : K.homology n ⟶ A :=
  K.homologyι n ≫ K.descOpcycles y _ (by simp) hy

@[reassoc]
lemma π_coclassOf : K.homologyπ n ≫ K.coclassOf n y hy = K.iCycles n ≫ y := by
  rw [coclassOf, homology_π_ι_assoc]
  simp

@[reassoc]
lemma coclassOf_comp (g : A ⟶ B) :
    K.coclassOf n y hy ≫ g = K.coclassOf n (y ≫ g) (by rw [← Category.assoc, hy, zero_comp]) := by
  rw [← cancel_epi (K.homologyπ n), π_coclassOf_assoc, π_coclassOf]

variable {L} in
@[reassoc]
lemma map_coclassOf (f : L ⟶ K) :
    homologyMap f n ≫ K.coclassOf n y hy = L.coclassOf n (f.f n ≫ y)
      (by rw [← Category.assoc, ← f.comm, Category.assoc, hy, comp_zero]) := by
  rw [← cancel_epi (L.homologyπ n), homologyπ_naturality_assoc, π_coclassOf, π_coclassOf,
    cyclesMap_i_assoc]

lemma coclassOf_pOpcycles : K.coclassOf n (K.pOpcycles n) (by simp) = K.homologyι n := by
  rw [← cancel_epi (K.homologyπ n), π_coclassOf, homology_π_ι]

end dual

@[reassoc]
lemma classOf_coclassOf (x : A ⟶ K.X n) (hx : x ≫ K.d n (n+1) = 0)
    (y : K.X n ⟶ B) (hy : K.d (n-1) n ≫ y = 0) :
    K.classOf n x hx ≫ K.coclassOf n y hy = x ≫ y := by
  rw [classOf, Category.assoc, π_coclassOf, liftCycles_i_assoc]

section lower

variable [K.IsStrictlyGE n]

/-- Inclusion of cohomology at the lower edge. -/
def lowerι : K.homology n ⟶ K.X n :=
  K.coclassOf n (𝟙 _) ((K.isZero_of_isStrictlyGE n _).eq_of_src ..)

@[reassoc]
lemma classOf_lowerι (x : A ⟶ K.X n) (hx : x ≫ K.d n (n+1) = 0) :
    K.classOf n x hx ≫ K.lowerι n = x := by
  rw [lowerι, classOf_coclassOf, Category.comp_id]

@[reassoc]
lemma π_lowerι : K.homologyπ n ≫ K.lowerι n = K.iCycles n := by
  rw [← classOf_iCycles, classOf_lowerι]

@[reassoc]
lemma lowerι_pOpcycles : K.lowerι n ≫ K.pOpcycles n = K.homologyι n := by
  rw [← cancel_epi (K.homologyπ n), π_lowerι_assoc, homology_π_ι]

instance : Mono (K.lowerι n) := by
  have : Mono (K.lowerι n ≫ K.pOpcycles n) := by rw [lowerι_pOpcycles]; infer_instance
  exact mono_of_mono _ (K.pOpcycles n)

@[reassoc]
lemma lowerι_d (i) : K.lowerι n ≫ K.d n i = 0 := by
  rw [← cancel_epi (K.homologyπ n), π_lowerι_assoc, iCycles_d, comp_zero]

variable {K L} in
@[reassoc]
lemma map_lowerι [L.IsStrictlyGE n] (f : K ⟶ L) :
    homologyMap f n ≫ L.lowerι n = K.lowerι n ≫ f.f n := by
  rw [← cancel_epi (K.homologyπ n), homologyπ_naturality_assoc, π_lowerι, π_lowerι_assoc,
    cyclesMap_i]

end lower

section upper

variable [K.IsStrictlyLE n]

/-- Projection onto cohomology at the upper edge. -/
def upperπ : K.X n ⟶ K.homology n :=
  K.classOf n (𝟙 _) ((K.isZero_of_isStrictlyLE n _).eq_of_tgt ..)

@[reassoc]
lemma upperπ_coclassOf (y : K.X n ⟶ A) (hy : K.d (n-1) n ≫ y = 0) :
    K.upperπ n ≫ K.coclassOf n y hy = y := by
  rw [upperπ, classOf_coclassOf, Category.id_comp]

@[reassoc]
lemma upperπ_ι : K.upperπ n ≫ K.homologyι n = K.pOpcycles n := by
  rw [← coclassOf_pOpcycles, upperπ_coclassOf]

@[reassoc]
lemma iCycles_upperπ : K.iCycles n ≫ K.upperπ n = K.homologyπ n := by
  rw [← cancel_mono (K.homologyι n), Category.assoc, upperπ_ι, homology_π_ι]

instance : Epi (K.upperπ n) := by
  have : Epi (K.iCycles n ≫ K.upperπ n) := by rw [iCycles_upperπ]; infer_instance
  exact epi_of_epi (K.iCycles n) _

@[reassoc]
lemma d_upperπ (i) : K.d i n ≫ K.upperπ n = 0 := by
  rw [← cancel_mono (K.homologyι n), Category.assoc, upperπ_ι, d_pOpcycles, zero_comp]

variable {K L} in
@[reassoc]
lemma upperπ_map [L.IsStrictlyLE n] (f : K ⟶ L) :
    K.upperπ n ≫ homologyMap f n = f.f n ≫ L.upperπ n := by
  rw [← cancel_mono (L.homologyι n), Category.assoc, homologyι_naturality, upperπ_ι_assoc,
    Category.assoc, upperπ_ι]
  simp

end upper

section single

lemma homologyMap_fromSingle (x : A ⟶ K.X n)
    (hx : ∀ i, (ComplexShape.up ℤ).Rel n i → x ≫ K.d n i = 0) :
    homologyMap (mkHomFromSingle x hx) n =
      (singleObjHomologySelfIso _ n A).hom ≫ K.classOf n x (hx _ rfl) := by
  rw [← cancel_epi (((single C _ n).obj A).homologyπ n), homologyπ_naturality,
    homologyπ_singleObjHomologySelfIso_hom_assoc, ← cancel_mono (K.homologyι n),
    Category.assoc, homology_π_ι, cyclesMap_i_assoc, mkHomFromSingle_f]
  simp only [singleObjCyclesSelfIso_hom, Category.assoc, classOf_ι]

lemma homologyMap_toSingle (y : K.X n ⟶ A)
    (hy : ∀ i, (ComplexShape.up ℤ).Rel i n → K.d i n ≫ y = 0) :
    homologyMap (mkHomToSingle y hy) n =
      K.coclassOf n y (hy _ (sub_add_cancel ..)) ≫ (singleObjHomologySelfIso _ n A).inv := by
  rw [← cancel_epi (K.homologyπ n), homologyπ_naturality, π_coclassOf_assoc,
    ← cancel_mono (((single C _ n).obj A).homologyι n), Category.assoc, homology_π_ι,
    cyclesMap_i_assoc, mkHomToSingle_f]
  simp [singleObjOpcyclesSelfIso_hom]

end single

section lower

variable [K.IsStrictlyGE n]

/-- Edge inclusion complex map. -/
def lowerEdge : (single C _ n).obj (K.homology n) ⟶ K :=
  mkHomFromSingle (K.lowerι n) (fun _ _ => lowerι_d ..)

lemma lowerEdge_f :
    (K.lowerEdge n).f n = (singleObjXSelf _ _ _).hom ≫ K.lowerι n :=
  mkHomFromSingle_f ..

lemma homologyMap_lowerEdge :
    homologyMap (K.lowerEdge n) n = (singleObjHomologySelfIso _ _ _).hom := by
  rw [lowerEdge, homologyMap_fromSingle, ← cancel_mono (K.lowerι n),
    Category.assoc, classOf_lowerι]

lemma lowerEdge_naturality [L.IsStrictlyGE n] (f : K ⟶ L) :
    (single C _ n).map (homologyMap f n) ≫ L.lowerEdge n = K.lowerEdge n ≫ f := by
  apply from_single_hom_ext
  simp [single_map_f_self, lowerEdge_f, map_lowerι]

instance : QuasiIsoAt (K.lowerEdge n) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap, homologyMap_lowerEdge]
  infer_instance

lemma quasiIso_lowerEdge [K.IsLE n] : QuasiIso (K.lowerEdge n) := by
  constructor
  intro i
  rcases lt_trichotomy i n with h|rfl|h
  · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ h.ne)]
    exact K.exactAt_of_isGE n _ h
  · infer_instance
  · rw [quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ h.ne')]
    exact K.exactAt_of_isLE n _ h

end lower

section upper

variable [K.IsStrictlyLE n]

/-- Edge projection complex map. -/
def upperEdge : K ⟶ (single C _ n).obj (K.homology n) :=
  mkHomToSingle (K.upperπ n) (fun _ _ => d_upperπ ..)

lemma upperEdge_f :
    (K.upperEdge n).f n = K.upperπ n ≫ (singleObjXSelf _ _ _).inv :=
  mkHomToSingle_f ..

lemma homologyMap_upperEdge :
    homologyMap (K.upperEdge n) n = (singleObjHomologySelfIso _ _ _).inv := by
  rw [upperEdge, homologyMap_toSingle, ← cancel_epi (K.upperπ n), upperπ_coclassOf_assoc]

lemma upperEdge_naturality [L.IsStrictlyLE n] (f : K ⟶ L) :
    f ≫ L.upperEdge n = K.upperEdge n ≫ (single C _ n).map (homologyMap f n) := by
  apply to_single_hom_ext
  simp [single_map_f_self, upperEdge_f, upperπ_map_assoc]

instance : QuasiIsoAt (K.upperEdge n) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap, homologyMap_upperEdge]
  infer_instance

lemma quasiIso_upperEdge [K.IsGE n] : QuasiIso (K.upperEdge n) := by
  constructor
  intro i
  rcases lt_trichotomy i n with h|rfl|h
  · rw [quasiIsoAt_iff_exactAt' _ _ (exactAt_single_obj _ _ _ _ h.ne)]
    exact K.exactAt_of_isGE n _ h
  · infer_instance
  · rw [quasiIsoAt_iff_exactAt' _ _ (exactAt_single_obj _ _ _ _ h.ne')]
    exact K.exactAt_of_isLE n _ h

end upper

end CochainComplex

end OAI.NumberTheory.BirchSwinnertonDyer
