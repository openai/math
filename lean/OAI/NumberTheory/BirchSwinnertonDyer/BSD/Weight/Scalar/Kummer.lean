module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Kummer covers

When a line admits an nth root, we can take the cover of nth roots of a section.
We check finiteness (n>0) and étaleness (for a generating section, n>0
invertible on base) using ordinary nth power in frame coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch BSD.Plate

set_option backward.isDefEq.respectTransparency false

namespace BSD.Weight.Scalar

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y : Sch R} {a : R →+* S} {b : R →+* T} {n : ℕ}

@[expose] public section

def npow (R : Type) [CommRing R] (n : ℕ) : (GS.Ga R).space ⟶ (GS.Ga R).space :=
  ⟨fun {S} _ _ (x : S) => x^n, fun i _ x => (map_pow i x n).symm⟩

def gpow (R : Type) [CommRing R] (n : ℕ) : (GS.Gm R).space ⟶ (GS.Gm R).space :=
  (n • 𝟙 (GS.Gm R)).space

lemma gpow_app (n : ℕ) (x : Sˣ) :
    (gpow R n).app a (.ofMul x) = Additive.ofMul (x^n) := rfl

lemma gpow_etale (hu : IsUnit (n:R)) : Etale (gpow R n).scheme.left :=
  (GS.Gm R).nsmul_etale n hu

end

private lemma ring_fin [Algebra R S] [Algebra R T] (i : S →ₐ[R] T) (s : S) (t : T)
    (hn : 0 < n) (h : i s = t^n)
    (g : ∀ B : Subalgebra R T, t ∈ B → ∀ z : T, z ∈ B) :
    i.toRingHom.Finite := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' i.comp_algebraMap.symm
  let B := Algebra.adjoin S {t}
  have : Module.Finite S B :=
    Algebra.finite_adjoin_simple_of_isIntegral (IsIntegral.of_pow hn
      (h ▸ isIntegral_algebraMap))
  exact Module.Finite.of_surjective B.val.toLinearMap
    (fun z => ⟨⟨z,g (B.restrictScalars R) (Algebra.self_mem_adjoin_singleton S _) z⟩,rfl⟩)

public lemma npow_finite (hn : 0 < n) : IsFinite (npow R n).scheme.left := by
  let A := (GS.Ga R).space
  let p := npow R n
  let t : A.Func := A.gpt
  apply ((prop_pullFun p @IsFinite).trans (IsFinite.SpecMap_iff _)).mpr
  apply ring_fin p.pullFun t t hn
  · have h := eval_pullFun p A.gpt t
    rw [eval_gpt] at h
    exact h.trans (map_eval_gpt (p.app _ A.gpt))
  intro B ht z
  let x : A.pts B := (⟨t,ht⟩ : B)
  have eq := (eval_map_apply B.val.toRingHom B.val.comp_algebraMap x z).symm
  change _ = A.eval A.gpt z at eq
  rw [eval_gpt,RingHom.id_apply] at eq
  rw [← eq]
  exact (A.eval x z).property

private def gmIn (R : Type) [CommRing R] : (GS.Gm R).space ⟶ (GS.Ga R).space :=
  ⟨fun _ (x : Additive _) => x.toMul.val, fun _ _ _ => rfl⟩

private lemma right (hn : 0 < n) : IsPullback (gmIn R) (gpow R n) (npow R n) (gmIn R) := by
  apply PtPullback.pb
  constructor
  · rfl
  · intro S _ _ _ _ h _
    exact Additive.toMul.injective (Units.ext h)
  · intro S _ _ x y e
    change S at x
    change Additive Sˣ at y
    change x ^ n = y.toMul.val at e
    have : IsUnit x := (isUnit_pow_iff hn.ne').mp (e.symm ▸ y.toMul.isUnit)
    exact ⟨Additive.ofMul this.unit,rfl,Additive.toMul.injective (Units.ext e)⟩

public lemma gpow_finite (hn : 0 < n) : IsFinite (gpow R n).scheme.left :=
  MorphismProperty.of_isPullback (pb_scheme (right hn)) (npow_finite hn)

private lemma etale (hn : 0 < n) (hu : IsUnit (n:R))
    {f : X ⟶ (GS.Ga R).space} {g : Y ⟶ (GS.Ga R).space} {π : Y ⟶ X}
    (h : IsPullback g π (npow R n) f)
    (u : ∀ {S : Type} [CommRing S] {a : R →+* S} (x : X.pt a), IsUnit (f.app _ x : S)) :
    Etale π.scheme.left := by
  let f' : X ⟶ (GS.Gm R).space :=
    ⟨fun _ x => Additive.ofMul (u x).unit,
     fun i hi x => Additive.toMul.injective (Units.ext (f.naturality i hi x))⟩
  have r := right (R := R) hn
  have e : g ≫ npow R n = (π ≫ f') ≫ gmIn R := h.w
  have h' : IsPullback (r.lift g (π ≫ f') e) π (gpow R n) f' :=
    IsPullback.of_right (by rw [r.lift_fst]; exact h) (r.lift_snd ..) r
  exact MorphismProperty.of_isPullback (pb_scheme h') (gpow_etale hu)

@[expose] public section

variable {L : LineBundle X}

def Radical.vec (N : Radical n L) (x : X.pt a) (v : N.line.fiber x) : L.fiber x :=
  N.power.app x (LineMod.tpow v n)

lemma Radical.vec_coord (N : Radical n L) (x : X.pt a)
    (e : (N.line.fiber x).Frame) (v : N.line.fiber x) :
    (N.on x e).coord (N.vec x v) = (e.coord v)^n := by
  exact ((e.pow n).coord_map (N.power.app x) _).trans (e.coord_pow _ _)

lemma Radical.vec_val (N : Radical n L) (x : X.pt a) (e : (N.line.fiber x).Frame) :
    N.vec x e.val = (N.on x e).val := by
  rw [on,LineMod.Frame.val_map,LineMod.Frame.val_pow]; rfl

def Radical.pull (N : Radical n L) (f : Y ⟶ X) : Radical n (L.pull f) :=
  ⟨N.line.pull f,N.power.pull f⟩

structure Kummer (X : Sch R) (n : ℕ) where
  cut : Cut X
  rad : Radical n cut.L

namespace Kummer

variable (D : Kummer X n)

def bc (a : R →+* S) : Kummer (X.bc a) n := ⟨D.cut.bc a,D.rad.bc a⟩

def pull (f : Y ⟶ X) : Kummer Y n := ⟨D.cut.pull f,D.rad.pull f⟩

/-- Equation on the total space: section minus nth power of the universal vector. -/
def equation : Cut D.rad.line.vectors :=
  let p := D.rad.line.vectorProj
  ⟨D.cut.L.pull p,
    D.cut.s.pull p - (D.rad.power.pull p).sections (D.rad.line.taut.pow n)⟩

abbrev space := D.equation.zero

def proj : D.space ⟶ X := D.equation.ι ≫ D.rad.line.vectorProj

def sectionY : (D.rad.line.pull D.proj).Section :=
  D.rad.line.taut.pull D.equation.ι

lemma equation_zero (x : X.pt a) (v : D.rad.line.fiber x) :
    D.equation.Zero (a := a) ⟨x,v⟩ ↔ D.rad.vec x v = D.cut.s.app x :=
  sub_eq_zero.trans eq_comm

lemma solution (y : D.space.pt a) :
    D.rad.vec (D.proj.app _ y) (D.sectionY.app y) = D.cut.s.app (D.proj.app _ y) :=
  (D.equation_zero ..).mp y.property

def sol (x : X.pt a) (v : D.rad.line.fiber x)
    (e : D.rad.vec x v = D.cut.s.app x) : D.space.pt a :=
  ⟨⟨x,v⟩,(D.equation_zero ..).mpr e⟩

def pullMap (f : Y ⟶ X) : (D.pull f).space ⟶ D.space :=
  ⟨fun _ y => D.sol (f.app _ ((D.pull f).proj.app _ y)) _ ((D.pull f).solution y),
   fun _ _ _ => Subtype.ext ((D.rad.line.vectorPull f).naturality _ _ _)⟩

lemma pullback (f : Y ⟶ X) :
    PtPullback (D.pullMap f) (D.pull f).proj D.proj f where
  w := rfl
  ext := by
    rintro _ _ _ ⟨⟨y,v⟩,h⟩ ⟨⟨z,w⟩,k⟩ e p
    change y = z at p
    subst z
    have : v = w := by
      have t := congrArg Subtype.val e
      change LineBundle.VecRaw.mk (f.app _ y) v = LineBundle.VecRaw.mk (f.app _ y) w at t
      injection t
    subst w
    rfl
  lift := by
    rintro _ _ _ ⟨⟨x,v⟩,h⟩ y e
    change x = f.app _ y at e
    subst x
    exact ⟨⟨⟨y,v⟩,h⟩,rfl,rfl⟩

def Unbranched : Prop := D.cut.s.Everywhere

lemma sectionY_frame (hn : 0 < n) (h : D.Unbranched) : D.sectionY.Everywhere := by
  apply LineBundle.Section.Everywhere.of_field
  intro S _ a y
  let x := D.proj.app _ y
  let e : (D.rad.line.fiber x).Frame := Classical.ofNonempty
  apply LineMod.Generates.ne_zero
  apply (LineMod.Generates.iff_coord e).mpr
  apply (isUnit_pow_iff hn.ne').mp
  rw [← D.rad.vec_coord, D.solution y]
  exact (LineMod.Generates.iff_coord _).mp (h x)

end Kummer
end

namespace Kummer

variable (D : Kummer X n)

private abbrev onFrame := D.pull D.rad.line.framesProj

private def g : D.rad.line.frames ⟶ (GS.Ga R).space where
  app _ z := (D.rad.on z.point z.frame).coord (D.cut.s.app z.point)
  naturality i h z := by
    let x := z.point
    let v := z.frame
    change (D.rad.on _ ((D.rad.line.map i h (x := x) rfl).frame v)).coord _ =
      i ((D.rad.on _ v).coord _)
    rw [D.rad.on_map, (D.cut.L.map i h (x := x) rfl).coord,D.cut.s.naturality]
    rfl

private def q : D.onFrame.space ⟶ (GS.Ga R).space where
  app _ y := (D.onFrame.proj.app _ y).frame.coord (D.onFrame.sectionY.app y)
  naturality i h _ := ((D.rad.line.map i h rfl).coord _ _).symm

private lemma coordPB : IsPullback D.q D.onFrame.proj (npow R n) D.g := by
  apply PtPullback.pb
  constructor
  · apply hom_ext
    intro S _ a y
    let z := D.onFrame.proj.app _ y
    exact (D.rad.vec_coord z.point z.frame _).symm.trans <|
      congrArg _ (D.onFrame.solution y)
  · rintro _ _ _ ⟨⟨z,v⟩,_⟩ ⟨⟨z',v'⟩,_⟩ e p
    change z = z' at p
    subst z'
    have eq : v = v' := z.frame.coord.injective e
    subst v'; rfl
  · intro S _ a t z e
    obtain ⟨v,hv⟩ := z.frame.coord.surjective t
    refine ⟨D.onFrame.sol z v ?_,hv,rfl⟩
    change D.rad.vec z.point v = D.cut.s.app z.point
    apply (D.rad.on z.point z.frame).coord.injective
    rw [D.rad.vec_coord,hv]
    exact e

open MorphismProperty in
private lemma descent (P : MorphismProperty Scheme.{0}) [P.DescendsAlong fpqcMap]
    (h : P D.onFrame.proj.scheme.left) : P D.proj.scheme.left :=
  of_isPullback_of_descendsAlong
    (D.pullback D.rad.line.framesProj).scheme.flip
    (show fpqcMap _ from ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩) h

public lemma finite (hn : 0 < n) : IsFinite D.proj.scheme.left :=
  D.descent @IsFinite (MorphismProperty.of_isPullback (pb_scheme D.coordPB) (npow_finite hn))

public lemma etale_unbranched (hn : 0 < n) (hu : IsUnit (n:R)) (h : D.Unbranched) :
    Etale D.proj.scheme.left := D.descent @Etale <|
  etale hn hu D.coordPB fun z => (LineMod.Generates.iff_coord _).mp (h z.point)

end Kummer

public lemma fiber_card {U Z : Sch R} {p : U ⟶ X} {q : U ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (h : PtPullback p q u v) (y : Y.pt a) :
    Nat.card {z // q.app a z = y} = Nat.card {x // u.app a x = v.app a y} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun z => ⟨p.app a z.val, congr(($(h.w)).app a z.val).trans (congrArg (v.app a) z.property)⟩)
    ⟨fun z w e => Subtype.ext (h.ext (congrArg Subtype.val e) (z.property.trans w.property.symm)),?_⟩)
  rintro ⟨x,e⟩
  obtain ⟨z,hz,hy⟩ := h.lift x y e
  exact ⟨⟨z,hy⟩,Subtype.ext hz⟩

variable {K : Type} [Field K] [IsAlgClosed K] {k : R →+* K}

open Polynomial in
private lemma pow_card (hn : 0 < n) (hu : IsUnit (n:K)) {z : K} (hz : IsUnit z) :
    Nat.card {y // y^n = z} = n := by
  let s : Finset K := ⟨nthRoots n z,nodup_roots (separable_X_pow_sub_C _ hu.ne_zero hz.ne_zero)⟩
  have e : {y // y^n = z} ≃ s := Equiv.subtypeEquivRight fun _ => (mem_nthRoots hn).symm
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans natDegree_X_pow_sub_C

public lemma gpow_card (hn : 0 < n) (hu : IsUnit (n:K)) (x : (GS.Gm R).space.pt k) :
    Nat.card {z // (gpow R n).app k z = x} = n :=
  (fiber_card (.of (right hn)) x).trans
    (pow_card hn hu (Additive.toMul (x : Additive Kˣ)).isUnit)

public lemma Kummer.card (D : Kummer X n) (hn : 0 < n) (hu : IsUnit (n:K))
    {x : X.pt k} (h : D.cut.Good x) : Nat.card {z // D.proj.app k z = x} = n :=
  let y : D.rad.line.frames.pt k := ⟨x,Classical.ofNonempty⟩
  (fiber_card (D.pullback D.rad.line.framesProj) y).symm.trans <|
    (fiber_card (.of D.coordPB) y).trans <|
      pow_card hn hu ((LineMod.Generates.iff_coord _).mp h)

public lemma Radical.vec_zero {L : LineBundle X} (N : Radical n L)
    (hn : 0 < n) (x : X.pt a) : N.vec x 0 = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold vec
  rw [LineMod.tpow_succ]
  have e : LineMod.tmul (LineMod.tpow (0 : N.line.fiber x) m) (0 : N.line.fiber x) = 0 :=
    TensorProduct.tmul_zero ..
  exact (congrArg _ e).trans (map_zero _)

public lemma Kummer.equation_section (D : Kummer X n) (hn : 0 < n) :
    D.equation.pull (0 : D.rad.line.Section).hom = D.cut := by
  have : D.equation.s.pull (0 : D.rad.line.Section).hom = D.cut.s := by
    refine LineBundle.Section.ext (fun x => ?_)
    change D.cut.s.app x - D.rad.vec x 0 = _
    rw [D.rad.vec_zero hn,sub_zero]
  exact congrArg (Cut.mk D.cut.L) this

public lemma Kummer.one_over_zero (D : Kummer X n) (hn : 0 < n)
    [IsLocalRing S] [IsDomain S] {x : X.pt a} (h : D.cut.Zero x) :
    ∃! z, D.proj.app a z = x := by
  refine ⟨D.sol x 0 ((D.rad.vec_zero hn x).trans h.symm),rfl,?_⟩
  rintro ⟨⟨y,v⟩,e⟩ hy
  change y = x at hy
  subst y
  let w : (D.rad.line.fiber x).Frame := Classical.ofNonempty
  have t : w.coord v ^ n = 0 := by
    rw [← D.rad.vec_coord, (D.equation_zero ..).mp e,h,map_zero]
  have : v = 0 := w.coord.injective (by rw [map_zero]; exact (pow_eq_zero_iff hn.ne').mp t)
  subst v; rfl

end BSD.Weight.Scalar

end OAI.NumberTheory.BirchSwinnertonDyer
