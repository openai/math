module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Condition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.InvertLoop
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import Mathlib.Algebra.Category.ModuleCat.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

section

variable {A B : ModuleCat.{0} ℤ}

abbrev contains (S : Subobject A) (x : A) : Prop :=
  x ∈ A.subobjectModule S

lemma contains_iff (S : Subobject A) (x : A) :
    contains S x ↔ ∃ y, S.arrow y = x := Iff.rfl

lemma eq_of_contains {S T : Subobject A} (h : ∀ x, contains S x ↔ contains T x) : S = T :=
  A.subobjectModule.injective (Submodule.ext h)

lemma contains_kernel (f : A ⟶ B) (x : A) :
    contains (kernelSubobject f) x ↔ f x = 0 := by
  rw [contains_iff]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← ConcreteCategory.comp_apply, kernelSubobject_arrow_comp]
    rfl
  · exact fun h ↦ ⟨_, ModuleCat.toKernelSubobject_arrow (f := f) ⟨x,h⟩⟩

lemma contains_image (f : A ⟶ B) (y : B) :
    contains (imageSubobject f) y ↔ ∃ x, f x = y := by
  rw [contains_iff]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (factorThruImageSubobject f)).mp
      inferInstance z
    exact ⟨x, by rw [← ConcreteCategory.comp_apply, imageSubobject_arrow_comp]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨factorThruImageSubobject f x, by
      rw [← ConcreteCategory.comp_apply, imageSubobject_arrow_comp]⟩

lemma push_le {f : A ⟶ B} {S : Subobject A} {T : Subobject B}
    (h : ∀ x, contains S x → contains T (f x)) : S.push f ≤ T := by
  rw [← B.subobjectModule.le_iff_le]
  intro y hy
  obtain ⟨x,rfl⟩ := (contains_image (S.arrow ≫ f) y).mp hy
  exact h _ ⟨x,rfl⟩

end

open CochainComplex.mappingFiber Common Raw

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {E : Type 1} [LargeCategory E] {r : Ref K} {X : E ⥤ FRep (GalS K S)}

variable (r X) in
structure Ticket where
  base : E
  cond : Selmer.Condition r (X.obj base)

namespace Ticket

variable (t : Ticket r X)

abbrev M := X.obj t.base

@[ext]
structure Map (s t : Ticket r X) where
  base : s.base ⟶ t.base
  resp : s.cond.Respects t.cond (X.map base)

instance : LargeCategory (Ticket r X) where
  Hom := Map
  id s := ⟨𝟙 _, by
    rw [X.map_id]
    intro v x hx
    change CRep.Hom.H1 (𝟙 _) x ∈ s.cond.U v
    rw [CRep.Hom.H1_id]
    exact hx⟩
  comp {s t u} f g := ⟨f.base ≫ g.base, by
    rw [X.map_comp]
    intro v x hx
    change ((X.map f.base).hom.loc r _ ≫ (X.map g.base).hom.loc r _).H1 x ∈ u.cond.U v
    rw [CRep.Hom.H1_comp]
    exact g.resp v _ (f.resp v x hx)⟩
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc ..)

variable (r X) in
abbrev forget : Ticket r X ⥤ E where
  obj := base
  map f := f.base

variable (v : SPlace K S)

abbrev localM := t.M.res (GalS.loc S r v)

section read
variable (r)

abbrev air (M : FRep (GalAbs v.val.Completion)) :=
  loop (M.obj.ambient (r.loc v))

abbrev move {M N : FRep (GalAbs v.val.Completion)} (f : M ⟶ N) :
    air r v M ⟶ air r v N :=
  loopMap (f.hom.ambient _)

variable (M : FRep (GalAbs v.val.Completion))

def scan : (air r v M).homology 2 ⟶ M.obj.H 1 :=
  inv (loopH _ 1 2 rfl) ≫ homologyMap (M.obj.ambientRes _) 1

instance : IsIso (scan r v M) := by
  have := M.obj.ambientRes_quasiIso _ (r.loc_injective v)
  unfold scan
  infer_instance

@[reassoc] lemma loopH_scan :
    loopH _ 1 2 rfl ≫ scan r v M = homologyMap (M.obj.ambientRes _) 1 := by
  rw [scan, IsIso.hom_inv_id_assoc]

def read : (air r v M).homology 2 ≃ₗ[ℤ] M.obj.H1 :=
  (asIso (scan r v M)).toLinearEquiv.trans M.obj.h1Equiv

variable {M} {N : FRep (GalAbs v.val.Completion)}

lemma read_move (f : M ⟶ N) (x : (air r v M).homology 2) :
    read r v N (homologyMap (move r v f) 2 x) =
      f.hom.H1 (read r v M x) := by
  have h : homologyMap (move r v f) 2 ≫ scan r v N =
      scan r v M ≫ f.hom.H 1 := by
    rw [← cancel_epi (loopH _ 1 2 rfl), move, ← Category.assoc, ← loopH_natural,
      Category.assoc, loopH_scan, loopH_scan_assoc]
    exact homologyMap_square (CRep.ambientRes_naturality _) _
  change N.obj.h1Equiv ((homologyMap (move r v f) 2 ≫ scan r v N) x) = _
  rw [h, ConcreteCategory.comp_apply, CRep.h1Equiv_natural]
  rfl

end read

abbrev zone := air r v (t.localM v)

def asModule {A : ModuleCat.{0} ℤ} (U : AddSubgroup A) : Submodule ℤ A where
  __ := U
  smul_mem' n x h := by
    rw [← @Int.cast_id n, Int.cast_smul_eq_zsmul]
    exact U.zsmul_mem h n

/-- Local condition, transported to the zone complex. -/
def bin : Subobject ((t.zone v).homology 2) :=
  (ModuleCat.subobjectModule _).symm (asModule
    ((t.cond.U v).comap (read r v (t.localM v)).toAddEquiv.toAddMonoidHom))

lemma contains_bin (x : (t.zone v).homology 2) :
    contains (t.bin v) x ↔ read _ _ _ x ∈ t.cond.U v := by
  rw [contains, bin, OrderIso.apply_symm_apply]
  rfl

lemma encode (c : t.cond.Codes) :
    t.bin v = kernelSubobject (homologyMap (move r v (c v).inc) 2) :=
  eq_of_contains fun x ↦ by
    rw [contains_bin, contains_kernel, ← (read r v (c v).E).injective.eq_iff, _root_.map_zero,
      read_move, (c v).test]

variable {t} {s : Ticket r X}

abbrev localMap (h : s ⟶ t) : s.localM v ⟶ t.localM v :=
  ⟨(X.map h.base).hom.loc r v⟩

lemma map_bin (h : s ⟶ t) :
    (s.bin v).push (homologyMap (move r v (localMap v h)) 2) ≤ t.bin v :=
  push_le fun x ↦ by
    rw [contains_bin, contains_bin, read_move]
    exact h.resp v _

variable (t)

/-- Global cohomology restriction to standard cochains. -/
abbrev sky : t.M.obj.homogeneous.homology 1 ⟶ t.M.obj.H 1 :=
  homologyMap (t.M.obj.ambientRes _) 1

lemma sky_loc (x : t.M.obj.homogeneous.homology 1) :
    read _ _ (t.localM v) ((homologyMap (t.M.obj.ambientLocAt r v) 1 ≫ loopH _ 1 2 rfl) x) =
      t.M.obj.restH1 (GalS.loc S r v) (t.M.obj.h1Equiv (t.sky x)) := by
  rw [← CRep.h1Equiv_rest]
  have h : (homologyMap (t.M.obj.ambientLocAt r v) 1 ≫ loopH _ 1 2 rfl) ≫
      scan r v (t.localM v) = t.sky ≫ t.M.obj.restH (GalS.loc S r v) 1 := by
    erw [Category.assoc, loopH_scan _ _ (t.localM v)]
    exact (homologyMap_square (CRep.ambientRes_locAt r v) _).symm
  rw [← ConcreteCategory.comp_apply, ← h]
  rfl

variable {t} in
lemma sky_natural (h : s ⟶ t) :
    homologyMap (X.map h.base).hom.homogeneous 1 ≫ t.sky =
      s.sky ≫ (X.map h.base).hom.H 1 :=
  homologyMap_square (CRep.ambientRes_naturality _) 1

variable (r X)

/-- The corresponding Selmer group diagram. -/
abbrev group : Ticket r X ⥤ ModuleCat ℤ where
  obj t := t.cond.selObj
  map h := h.resp.push
  map_id s := by
    rw [← cancel_mono s.cond.incl, Selmer.Condition.Respects.natural, Category.id_comp]
    change s.cond.incl ≫ (X.map (𝟙 _)).hom.H 1 = _
    rw [X.map_id]
    change s.cond.incl ≫ CRep.Hom.H (𝟙 _) 1 = _
    rw [CRep.Hom.H_id, Category.comp_id]
  map_comp {s t u} h i := by
    rw [← cancel_mono u.cond.incl, Category.assoc, Selmer.Condition.Respects.natural,
      Selmer.Condition.Respects.natural, Selmer.Condition.Respects.natural_assoc,
      ← CRep.Hom.H_comp]
    change s.cond.incl ≫ (X.map (h.base ≫ i.base)).hom.H 1 = _
    rw [X.map_comp]
    rfl

end Ticket

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
