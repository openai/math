module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.RelFun.RelRepresentable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : R →+* T} {X Y Z : Sch R}

namespace LineBundle

structure VecRaw {P : Type} (M : P → LineMod S) where
  point : P
  val : M point

abbrev Vec (L : LineBundle X) (f : R →+* S) := VecRaw (P := X.pt f) L.fiber

def mapVec (L : LineBundle X) (i : S →+* T) (h : i.comp f = g) (z : L.Vec f) : L.Vec g :=
  ⟨_, L.map i h rfl z.val⟩

lemma mapVec_mk (L : LineBundle X) {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y)
    (a : L.fiber x) :
    L.mapVec i h ⟨x,a⟩ = ⟨y,L.map i h e a⟩ := by subst y; rfl

namespace VecRep

variable (L : LineBundle X)

private def F : X.RelFun where
  pt := L.Vec
  map := L.mapVec
  proj := VecRaw.point
  naturality _ _ _ := rfl

variable (x : X.pt f)

private abbrev D := (L⁻¹).fiber x
private abbrev Alg := SymmetricAlgebra S (D L x)
private abbrev gen := SymmetricAlgebra.ι S (D L x)

variable (i : S →+* T)

private abbrev Fiber (i : S →+* T) := (F L).fiberPt x i
private abbrev Probe (i : S →+* T) :=
  (Sch.spec (algebraMap S (Alg L x))).pt i

private def eval (y : Fiber L x i) (d : D L x) : T :=
  L.pair _ ((L⁻¹).map i rfl y.property.symm d) y.val.val

private lemma lift (y : Fiber L x i) :
    ∃ p : Probe L x i, ∀ d, p.val (gen L x d) = eval L x i y d := by
  let := i.toAlgebra
  let g : D L x →ₗ[S] T := {
    toFun := eval L x i y
    map_add' := by intros; simp [eval]
    map_smul' := by
      intros; rw [RingHom.id_apply, Algebra.smul_def]; simp [eval]; rfl }
  exact ⟨⟨_, (SymmetricAlgebra.lift g).comp_algebraMap⟩,
    fun d => SymmetricAlgebra.lift_ι_apply g d⟩

private def send (y : Fiber L x i) : Probe L x i := (lift L x i y).choose

private lemma formula (y d) : (send L x i y).val (gen L x d) = eval L x i y d :=
  (lift L x i y).choose_spec d

private lemma ext {p q : Probe L x i}
    (h : ∀ d, p.val (gen L x d) = q.val (gen L x d)) : p = q := by
  let := i.toAlgebra
  let b (p : Probe L x i) : Alg L x →ₐ[S] T :=
    ⟨p.val, DFunLike.congr_fun p.property⟩
  have e : b p = b q := SymmetricAlgebra.algHom_ext (LinearMap.ext h)
  exact Subtype.ext (congrArg AlgHom.toRingHom e)

private lemma bijective : Function.Bijective (send L x i) := by
  let t := L.map i (g := i.comp f) rfl (x := x) rfl
  constructor
  · intro y z h
    have e d : eval L x i y d = eval L x i z d := by rw [← formula,← formula,h]
    rcases y with ⟨⟨a,v⟩,ha⟩
    rcases z with ⟨⟨b,w⟩,hb⟩
    change a = _ at ha
    change b = _ at hb
    subst a b
    have : v = w := t.ext_pair' e
    subst w; rfl
  · intro p
    let m : (D L x) →ₛₗ[i] T := {
      toFun := fun d => p.val (gen L x d)
      map_add' := by intros; simp
      map_smul' := by
        intro r d; rw [map_smul, Algebra.smul_def, map_mul, ← DFunLike.congr_fun p.property r]; rfl }
    obtain ⟨v,e⟩ := t.exists_pair' m
    refine ⟨⟨⟨_,v⟩,rfl⟩,ext _ _ _ fun d => ?_⟩
    rw [formula]
    exact e d

private lemma naturality {U : Type} [CommRing U] {j : S →+* U}
    (k : T →+* U) (w : k.comp i = j) (y : Fiber L x i) :
    send L x j ((F L).fiberMap x k w y) =
      (Sch.spec _).map k w (send L x i y) := by
  subst j
  refine ext _ _ _ fun d => ?_
  rw [formula]
  change _ = k ((send L x i y).val _)
  rw [formula,eval,eval,← L.pair_map k rfl rfl,(L⁻¹).map_map]
  rfl

private theorem represents : (F L).Representable :=
  fun x => SchemeModel.of_bijective (Sch.spec _) (send L x)
    (fun k w y => naturality _ _ _ k w y) (bijective L x)

end VecRep

variable (L : LineBundle X)

theorem vectorsRepresentable :
    Nonempty (SchemeModel (fun f => L.Vec f) (fun i h => L.mapVec i h)) :=
  (VecRep.F L).representable (VecRep.represents L)

/-- Total space of the line (all vectors, not just frames). -/
@[instance_reducible]
def vectors : Sch R where
  pt := L.Vec
  map := L.mapVec
  representable := L.vectorsRepresentable

def vectorProj : L.vectors ⟶ X where
  app _ := VecRaw.point
  naturality _ _ _ := rfl

/-- Tautological section. -/
def taut : (L.pull L.vectorProj).Section where
  app := VecRaw.val
  naturality := by
    intro S T _ _ f g x y i h e
    subst y; rfl

lemma vectors_bc : (L.bc f).vectors = L.vectors.bc f := rfl

lemma vectorProj_bc : (L.bc f).vectorProj = L.vectorProj.bc f := rfl

def vectorPull (u : Y ⟶ X) : (L.pull u).vectors ⟶ L.vectors where
  app _ z := ⟨u.app _ z.point,z.val⟩
  naturality i h z := (L.mapVec_mk i h (point_naturality u rfl) z.val).symm

@[simp] lemma vectorPull_proj (u : Y ⟶ X) :
    L.vectorPull u ≫ L.vectorProj = (L.pull u).vectorProj ≫ u := rfl

def vectorLift (u : Y ⟶ X) (s : (L.pull u).Section) : Y ⟶ L.vectors where
  app _ y := ⟨u.app _ y,s.app y⟩
  naturality i h y :=
    (congrArg (VecRaw.mk (M := L.fiber) (u.app _ (Y.map i h y)))
      (s.naturality (x := y) i h rfl).symm).trans
      (L.mapVec_mk i h (point_naturality u rfl) (s.app y)).symm

@[simp] lemma vectorLift_proj (u : Y ⟶ X) (s : (L.pull u).Section) :
    L.vectorLift u s ≫ L.vectorProj = u := rfl

lemma vectorLift_taut (j : Y ⟶ L.vectors) :
    L.vectorLift (j ≫ L.vectorProj) (L.taut.pull j) = j := rfl

lemma exists_vectorLift {j : Y ⟶ L.vectors} {u : Y ⟶ X}
    (h : j ≫ L.vectorProj = u) : ∃ s, L.vectorLift u s = j := by
  subst u; exact ⟨_, L.vectorLift_taut j⟩

lemma vectorLift_injective (u : Y ⟶ X) : Function.Injective (L.vectorLift u) := by
  intro s t e
  refine Section.ext fun y => ?_
  exact (VecRaw.mk.inj (congr($(e).app _ y))).2.eq

variable {L} {M : LineBundle X}

/-- Section as a morphism into the total space. -/
def Section.hom (s : L.Section) : X ⟶ L.vectors :=
  L.vectorLift (𝟙 X) s

lemma Section.hom_app (s : L.Section) (x : X.pt f) :
    s.hom.app f x = ⟨x,s.app x⟩ := rfl

@[simp] lemma Section.hom_proj (s : L.Section) :
    s.hom ≫ L.vectorProj = 𝟙 X := rfl

lemma Section.hom_injective : Function.Injective (hom (L := L)) := L.vectorLift_injective (𝟙 X)

lemma Section.hom_bc (s : L.Section) : (s.bc f).hom = s.hom.bc f := rfl

lemma Section.hom_pull (s : L.Section) (u : Y ⟶ X) :
    (s.pull u).hom ≫ L.vectorPull u = u ≫ s.hom := rfl

def Iso.vectorsHom (e : L.Iso M) : L.vectors ⟶ M.vectors where
  app _ z := ⟨z.point,e.app z.point z.val⟩
  naturality i h z := congrArg (VecRaw.mk _) (e.naturality i h rfl z.val).symm

def Iso.vectorsIso (e : L.Iso M) : L.vectors ≅ M.vectors where
  hom := e.vectorsHom
  inv := e.symm.vectorsHom
  hom_inv_id := Sch.hom_ext fun _ z =>
    congrArg (VecRaw.mk _) ((e.app z.point).symm_apply_apply z.val)
  inv_hom_id := Sch.hom_ext fun _ z =>
    congrArg (VecRaw.mk _) ((e.app z.point).apply_symm_apply z.val)

lemma Iso.vectors_over (e : L.Iso M) :
    e.vectorsIso.hom ≫ M.vectorProj = L.vectorProj := rfl

lemma Iso.sections_hom (e : L.Iso M) (s : L.Section) :
    (e.sections s).hom = s.hom ≫ e.vectorsIso.hom := rfl

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
