module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Condition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Laurent bridge: Galois complexes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact

open _root_.HomologicalComplex HomologicalComplex Raw Common Selmer

section Ambient

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [CompactSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  [SecondCountableTopology H]
  (i : G →ₜ* H) (hi : Function.Injective i)

def standard (M : Coeff G) (k : ℤ) :
    ((cochains i hi).obj M).homology k ≅ (rep M).obj.H k :=
  have := CRep.ambientRes_quasiIso (rep M).obj _ hi
  asIso (homologyMap ((rep M).obj.ambientRes i) k)

lemma standard_map {M N : Coeff G} (a : M.Map N) (k : ℤ) :
    homologyMap ((cochains i hi).map a) k ≫ (standard i hi N k).hom =
      (standard i hi M k).hom ≫ (arrow a).hom.H k :=
  homologyMap_square (CRep.ambientRes_naturality (arrow a).hom) k

abbrev decode (M : Coeff G) :
    ((cochains i hi).obj M).homology 1 ≃+ (rep M).obj.H1 :=
  (standard i hi M 1).toLinearEquiv.toAddEquiv.trans
    (rep M).obj.h1Equiv.toAddEquiv

lemma decode_map {M N : Coeff G} (a : M.Map N) (x) :
    decode i hi N (homologyMap ((cochains i hi).map a) 1 x) =
      (arrow a).hom.H1 (decode i hi M x) := by
  change (rep N).obj.h1Equiv ((standard i hi N 1).hom _) = _
  rw [← ConcreteCategory.comp_apply, standard_map, ConcreteCategory.comp_apply, CRep.h1Equiv_natural]
  rfl

variable {M : Coeff G} (U : AddSubgroup (((cochains i hi).obj M).homology 1))

def decodeU : AddSubgroup (rep M).obj.H1 :=
  U.comap (decode i hi M).symm

lemma decode_mem (x) : decode i hi M x ∈ decodeU i hi U ↔ x ∈ U := by
  change (decode i hi M).symm (decode i hi M x) ∈ U ↔ _
  rw [AddEquiv.symm_apply_apply]

lemma encodes_test {N} (a : M.Map N) :
    Encodes (cochains i hi) U a ↔ Function.Injective (arrow a).hom ∧
      ∀ y, (arrow a).hom.H1 y = 0 ↔ y ∈ decodeU i hi U := by
  rw [(decode i hi M).surjective.forall]
  refine and_congr Iff.rfl (forall_congr' fun x => ?_)
  rw [← decode_map, AddEquiv.map_eq_zero_iff, decode_mem]

def decodeCode {N} {a : M.Map N} (h : Encodes (cochains i hi) U a) :
    Encoding (rep M) (decodeU i hi U) :=
  ⟨rep N, arrow a,
    ((encodes_test i hi U a).mp h).1, ((encodes_test i hi U a).mp h).2⟩

lemma encode [Finite ((rep M).obj.H 1)] :
    ∃ N, ∃ a : M.Map N, Encodes (cochains i hi) U a := by
  have : Finite (rep M).obj.H1 :=
    Finite.of_equiv _ (rep M).obj.h1Equiv.toEquiv
  let c := Encoding.choose (rep M) (decodeU i hi U)
  exact ⟨coeff c.E, unarrow c.inc, (encodes_test i hi U _).mpr ⟨c.injective, c.test⟩⟩

end Ambient

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (A : Atlas K S)

abbrev lobby : Lobby where
  S := S
  V := SPlace K S
  Q := GalS K S
  H := GalAbs K
  D w := GalAbs w.val.Completion
  q := GalS.proj K S
  sub w := A.ref.loc w.val

abbrev globalC (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes) :=
  cochains (ContinuousMonoidHom.id (GalS K S)) (fun _ _ h => h)

abbrev localC (w : Place K) :=
  cochains (A.ref.loc w) (A.ref.loc_injective w)


abbrev globalStandard (M : Coeff (GalS K S)) :=
  standard (ContinuousMonoidHom.id (GalS K S)) (fun _ _ h => h) M

abbrev localStandard (w : Place K) :=
  standard (A.ref.loc w) (A.ref.loc_injective w)

def compactStandard (M : Coeff (GalS K S)) (i : ℤ) :
    ((rep M).obj.ambientCompact A.ref).homology i ≅ (rep M).obj.Hc A.ref i :=
  have : QuasiIso ((rep M).obj.ambientCompactRes A.ref) := CRep.quasiIso_ambientCompactRes A.ref
  asIso (homologyMap ((rep M).obj.ambientCompactRes A.ref) i)

lemma finite_before {X Y : BSDSpec.Laurent.Ab} (e : X ≅ Y) (h : Finite Y) : Finite X :=
  Finite.of_equiv _ e.symm.toLinearEquiv.toEquiv

abbrev source : Source (lobby A) where
  G := globalC K S
  D w := localC A w.val
  restricts w :=
    have := ((A.ref.loc w.val).continuous.isClosedEmbedding
      (A.ref.loc_injective w.val)).isEmbedding.secondCountableTopology
    computes (A.ref.loc w.val) (A.ref.loc_injective w.val)
  loc M w := (rep M).obj.ambientLocAt A.ref w.val
  loc_read _ _ _ _ _ := rfl
  fiber M := gather ((rep M).obj.ambientLocMap A.ref)
    (A.ambientParts (rep M)) _ (piComplex.lift_π _)
  globally M i h := finite_before (globalStandard M i) ((rep M).obj.finite_H_global h i)
  locally w M i := finite_before (localStandard A w.val M i)
    (CRep.finite_H_place w.val (rep M).obj i)
  compactly M i h := finite_before (compactStandard A M i) ((rep M).obj.finite_Hc A.ref h i)
  encode w M U :=
    have := CRep.finite_H_place w.val (rep M).obj 1
    encode (A.ref.loc w.val) (A.ref.loc_injective w.val) U

variable {M : Coeff (GalS K S)} (U : (source A).Conditions M)

def condition : Condition A.ref (rep M) where
  U w := decodeU (A.ref.loc w.val) (A.ref.loc_injective w.val) (U w)

lemma loc_standard (w : SPlace K S) (i : ℤ) :
    homologyMap ((source A).loc M w) i ≫
        (localStandard A w.val (M.res ((lobby A).loc w)) i).hom =
      (globalStandard M i).hom ≫ (rep M).obj.locAtH A.ref w.val i :=
  (homologyMap_square (CRep.ambientRes_locAt (M := (rep M).obj) A.ref w.val) i).symm

abbrev classOf (M : Coeff (GalS K S)) :=
  decode (ContinuousMonoidHom.id _) (fun _ _ h => h) M

lemma sel_iff (x) :
    classOf M x ∈ (condition A U).sel ↔
      ∀ w, homologyMap ((source A).loc M w) 1 x ∈ U w := by
  rw [Condition.mem_sel]
  refine forall_congr' fun w => ?_
  rw [← decode_mem _ (A.ref.loc_injective w.val) (U w)]
  let e := (localStandard A w.val (M.res ((lobby A).loc w)) 1).hom
  change _ ↔ ((rep M).obj.loc A.ref w.val).h1Equiv
    (e (homologyMap ((source A).loc M w) 1 x)) ∈ (condition A U).U w
  rw [← ConcreteCategory.comp_apply, loc_standard]
  exact iff_of_eq (congrArg (· ∈ (condition A U).U w)
    (CRep.h1Equiv_rest ((lobby A).loc w) ((globalStandard M 1).hom x)).symm)

abbrev includeSel : (condition A U).selObj ⟶ ((source A).G.obj M).homology 1 :=
  (condition A U).incl ≫ (globalStandard M 1).inv

lemma include_class (t : (condition A U).selObj) :
    classOf M (includeSel A U t) = t.val := by
  change (rep M).obj.h1Equiv ((globalStandard M 1).hom (includeSel A U t)) = _
  rw [← ConcreteCategory.comp_apply, includeSel, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Condition.incl_class ..

abbrev sel : Sel U where
  group := (condition A U).selObj
  incl := includeSel A U
  mono := inferInstanceAs (Mono ((condition A U).incl ≫ (globalStandard M 1).inv))
  mem x := by
    rw [← sel_iff A U]
    constructor
    · rintro ⟨t,rfl⟩
      rw [include_class]
      exact t.property
    · intro h
      exact ⟨⟨_,h⟩, (classOf M).injective (include_class A U _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
