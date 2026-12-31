module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Functions

/-!
Canonical affine realization assuming a floor of bare tests.
Tests are initialized toward affines, via port; every arrow of
realized tests therefore induces a map of bases (read).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}

/-- Bare test: all maps into it classified by base arrows. -/
def Bare (Y : D.Test) : Prop :=
  ∀ X : D.Test, Bijective (fun a : X ⟶ Y => baseMap a)

/-- Bare tests at all bases; any map from bare forces bare. -/
structure Floor (D : Display k) where
  data (S) : D.Obj S
  bare (S) : Bare (⟨_, data S⟩ : D.Test)
  close {X Y : D.Test} : Bare X → (X ⟶ Y) → Bare Y

structure Scene (D : Display k) (C : Type 2) [Category.{1} C]
    extends Lens D C where
  floor : Floor D

variable {X Y Z : D.Test}

namespace Bare

def up (h : Bare Y) (a : X.base ⟶ Y.base) : X ⟶ Y :=
  ((h X).2 a).choose

@[simp] lemma base_up (h : Bare Y) (a : X.base ⟶ Y.base) : baseMap (h.up a) = a :=
  ((h X).2 a).choose_spec

lemma ext (h : Bare Y) {a b : X ⟶ Y} : baseMap a = baseMap b → a = b :=
  fun e => (h X).1 e

lemma cart (h : Bare X) (h' : Bare Y) (f : X ⟶ Y) : Cartesian f := by
  intro Z a p e
  exact ⟨h.up p, ⟨h'.ext (by simp [e]), h.base_up _⟩,
    fun _ k => h.ext (by rw [k.2,h.base_up])⟩

lemma of_cart {f : X ⟶ Y} (h : Bare Y) (hf : Cartesian f) : Bare X := by
  intro Z
  constructor
  · intro a b e
    change baseMap a = baseMap b at e
    apply hf.ext e
    apply h.ext
    rw [baseMap_comp,baseMap_comp,e]
  · intro p
    obtain ⟨a,_,e⟩ := hf.exists_lift (h.up (p ≫ baseMap f)) p (h.base_up _)
    exact ⟨a,e⟩

end Bare

namespace Lens

variable (L : Lens D C) [IsSite D]

lemma base_eq {a b : X ⟶ Y} (e : L.map a = L.map b) : baseMap a = baseMap b := by
  apply Quiver.Hom.unop_inj; ext x
  apply Locally.eq_of_coeff (X := X)
  refine (L.faithful e).mono ?_
  intro Z p h
  change coeff (baseMap p ≫ baseMap a) x = coeff (baseMap p ≫ baseMap b) x
  rw [← baseMap_comp,h,baseMap_comp]

private lemma read_one (a : L.obj X ⟶ L.obj Y) (x : Y.base.unop) :
    ∃ y : X.base.unop, ∀ {Z} (p : Z ⟶ X) (b : Z ⟶ Y),
      L.map b = L.map p ≫ a → coeff (baseMap p) y = coeff (baseMap b) x := by
  let P : ∀ {Z}, (Z ⟶ X) → Z.base.unop → Prop := fun {Z} p y =>
    ∃ b : Z ⟶ Y, L.map b = L.map p ≫ a ∧ coeff (baseMap b) x = y
  refine (existsUnique_glue D.isSheaf_functions (X := X) (@P) ?_ ?_ ?_).exists.imp
    (fun _ hy _ p b e => hy p _ ⟨b,e,rfl⟩)
  · exact (L.full a).mono (by rintro _ _ ⟨b,h⟩; exact ⟨_,b,h,rfl⟩)
  · rintro Z p _ ⟨b,h,rfl⟩ W q
    exact ⟨q ≫ b, by simp [h], by rw [baseMap_comp]; rfl⟩
  · rintro Z p _ _ ⟨b,h,rfl⟩ ⟨c,i,rfl⟩
    rw [L.base_eq (h.trans i.symm)]

lemma bij_bare (h : Bare Y) : Bijective (L.map (X := X) (Y := Y)) := by
  refine ⟨fun _ _ e => h.ext (L.base_eq e), fun a => ?_⟩
  choose z hz using L.read_one a
  have claim : ∃ g : Y.base.unop →ₐ[k] X.base.unop, ∀ x, g x = z x := by
    refine ⟨⟨⟨⟨⟨z,?_⟩,?_⟩,?_,?_⟩,?_⟩, fun _ => rfl⟩
    all_goals
      intros
      apply Locally.eq_of_coeff (X := X)
      refine (L.full a).mono ?_
      rintro Z p ⟨b,e⟩
      simp [hz _ p b e]
  obtain ⟨g,hg⟩ := claim
  refine ⟨h.up (CommAlgCat.ofHom g).op, L.sep ((L.full a).mono ?_)⟩
  rintro Z p ⟨b,e⟩
  rw [← e, ← L.map_comp]
  congr 1
  apply h.ext
  rw [baseMap_comp,h.base_up]
  apply Quiver.Hom.unop_inj
  ext x
  change coeff (baseMap p) (g x) = _
  rw [hg,hz x p b e]

end Lens

namespace Scene

variable (S : Scene D C) {U V : Aff k}

abbrev low (U : Aff k) : D.Test := ⟨_, S.floor.data U⟩

lemma bare (U) : Bare (S.low U) := S.floor.bare U

def send (p : X.base ⟶ U) : X ⟶ S.low U := (S.bare U).up p

@[simp] lemma base_send (p : X.base ⟶ U) : baseMap (S.send p) = p :=
  (S.bare U).base_up p

def lowest : Aff k ⥤ D.Test where
  obj := S.low
  map p := S.send p
  map_id _ := (S.bare _).ext (by simp)
  map_comp _ _ := (S.bare _).ext (by simp)

/-- Canonical affine embedding. -/
def aff := S.lowest ⋙ S.toFunctor

def emit (p : X.base ⟶ U) : S.obj X ⟶ S.aff.obj U := S.map (S.send p)

lemma aff_map (p : U ⟶ V) : S.aff.map p = S.emit (X := S.low U) p := rfl

lemma pre (f : X ⟶ Y) (p : Y.base ⟶ U) : S.map f ≫ S.emit p = S.emit (baseMap f ≫ p) :=
  (S.map_comp f (S.send p)).symm.trans (congrArg S.map ((S.bare _).ext (by simp)))

lemma post (p : X.base ⟶ U) (q : U ⟶ V) :
    S.emit p ≫ S.aff.map q = S.emit (p ≫ q) :=
  (S.map_comp (S.send p) (S.send q)).symm.trans (congrArg S.map ((S.bare _).ext (by simp)))

def port (X : D.Test) := S.emit (X := X) (𝟙 _)

lemma port_emit (p : X.base ⟶ U) : S.port X ≫ S.aff.map p = S.emit p := by
  rw [port,post,Category.id_comp]

lemma port_nat (f : X ⟶ Y) :
    S.map f ≫ S.port Y = S.port X ≫ S.aff.map (baseMap f) := by
  rw [port_emit,port,pre,Category.comp_id]

lemma port_low (U) : S.port (S.low U) = 𝟙 _ := S.aff.map_id U

variable [IsSite D]

lemma bij : Bijective (S.emit (X := X) (U := U)) := by
  have hb : Bijective (S.send (X := X) (U := U)) :=
    bijective_iff_has_inverse.mpr ⟨baseMap, S.base_send, fun _ => (S.bare _).ext (S.base_send _)⟩
  exact (S.bij_bare (S.bare U)).comp hb

lemma ff : Bijective (S.aff.map (X := U) (Y := V)) := S.bij (X := S.low U)

/-- The base arrow of any map of realized tests. -/
def read (a : S.obj X ⟶ S.obj Y) : X.base ⟶ Y.base :=
  (S.bij.2 (a ≫ S.port Y)).choose

lemma read_ok (a : S.obj X ⟶ S.obj Y) : a ≫ S.port Y = S.emit (S.read a) :=
  (S.bij.2 _).choose_spec.symm

lemma read_pre (a : S.obj X ⟶ S.obj Y) (p : Y.base ⟶ U) :
    a ≫ S.emit p = S.emit (S.read a ≫ p) := by
  rw [← S.port_emit, ← Category.assoc,S.read_ok,S.post]

@[simp] lemma read_map (f : X ⟶ Y) : S.read (S.map f) = baseMap f :=
  S.bij.1 (by rw [← S.read_ok,S.port_nat,S.port_emit])

@[simp] lemma read_comp (a : S.obj X ⟶ S.obj Y) (b : S.obj Y ⟶ S.obj Z) :
    S.read (a ≫ b) = S.read a ≫ S.read b :=
  S.bij.1 (by rw [← S.read_ok,Category.assoc,S.read_ok,S.read_pre])

@[simp] lemma read_id : S.read (𝟙 (S.obj X)) = 𝟙 _ := by
  rw [← S.map_id,S.read_map,baseMap_id]

omit [IsSite D] in
lemma port_iso (h : Bare X) : IsIso (S.port X) := by
  have : IsIso (S.send (X := X) (𝟙 _)) :=
    ⟨h.up (𝟙 _), h.ext (by simp), (S.bare _).ext (by simp)⟩
  exact S.toFunctor.map_isIso (S.send (X := X) (𝟙 _))

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
