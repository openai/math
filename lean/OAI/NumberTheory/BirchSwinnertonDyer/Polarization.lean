module

public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Presents
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Half
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw

/-!
# Comparing definitions of polarization

In characteristic zero, for AVs the internal graph-line criterion of
polarization is equivalent to the spec criterion via actual ample
bundles over an algebraic closure.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Abelian
open CategoryTheory

variable {R : Type} [CommRing R] {A B C : Points R}

namespace Line

def Morphism.trans {L : Line A} {M : Line B} {N : Line C} {u : A ⟶ B} {v : B ⟶ C}
    (i : L.Morphism M u) (j : M.Morphism N v) : L.Morphism N (u ≫ v) where
  app f x := j.app f (i.app f x)
  pt_app _ _ := by rw [j.pt_app,i.pt_app]; rfl
  app_smul _ _ _ := by rw [i.app_smul,j.app_smul]
  naturality _ _ _ := by rw [i.naturality,j.naturality]

variable {L M : Line A} (i : L.Morphism M (𝟙 _))

def Coordinates.pull {n k} (c : M.Coordinates n k) : L.Coordinates n k where
  app f x := c.app f (i.app f x)
  weight _ _ _ _ := by rw [i.app_smul,c.weight]
  naturality _ _ _ _ := by rw [i.naturality,c.naturality]
  basepointFree _ _ := c.basepointFree ..
  separates _ _ _ _ h := by rw [← i.pt,← i.pt]; exact c.separates _ _ _ _ h

include i in
lemma Ample.pull : M.Ample → L.Ample
  | ⟨n,h,k,c⟩ => ⟨n,h,k,c.map (Coordinates.pull i)⟩

end Line

namespace BiLine
variable {L M : Line A} (i : L.Morphism M (𝟙 _)) {P : BiLine A B} {u : A ⟶ B}

def Cross.pull (d : P.Cross u M) : P.Cross u L where
  app x y z := d.app (i.app _ x) (i.app _ y) (i.app _ z)
  pt_app e := by rw [d.pt_app,i.pt,i.pt]; rw [i.pt,i.pt,i.pt,e]
  weight _ _ _ e := by rw [i.app_smul,i.app_smul,i.app_smul,d.weight]; rw [i.pt,i.pt,i.pt,e]
  naturality := by
    intro _ _ _ _ _ _ _ _ _ _ _ e
    rw [i.naturality,i.naturality,i.naturality,d.naturality]; rw [i.pt,i.pt,i.pt,e]

include i in
lemma Induced.pull (h : P.Induced u M) : P.Induced u L :=
  h.map (Cross.pull i)

end BiLine
end BSDSpec.Abelian

namespace BSD.Common.LineBundle
open CategoryTheory BSDSpec.Abelian

variable {R : Type} [CommRing R] {G H : GS R}
variable {L : LineBundle G.space} {M : LineBundle H.space}

lemma spec_morphism (u : G ⟶ H) :
    Nonempty (L.spec.Morphism M.spec u.spec) ↔ L.cl = u.space.pullCls M.cl := by
  constructor
  · rintro ⟨e⟩
    let C := L.loose (𝟙 _)
    let x : L.Label C (𝟙 _) := L.label _ (𝟙 _)
    let y : M.Label C u.space := {
      val := fun s => e.app _ (x.val s)
      pt := fun s => (e.pt_app ..).trans (congrArg _ (x.pt s))
      naturality := fun i s => (e.naturality ..).symm.trans (congrArg _ (x.naturality i s)) }
    exact x.recipe.cl_eq y.recipe (Ctx.Code.ext fun _ s t => (y.weight_val
      ((e.app_smul _ _ _).symm.trans (congrArg _ (x.weight_smul s t)))).symm)
  · intro h
    obtain ⟨e⟩ : Nonempty (L.Iso (M.pull u.space)) := cl_eq.mp h
    refine ⟨fun _ s => Total.ofPull u.space (e.total s),fun _ _ => rfl, ?_, ?_⟩
    · intro _ _ _ _ _
      rw [e.total_smul]
      rfl
    · intro _ _ _ _ _ _ i hi x
      refine (congrArg (Total.ofPull u.space) (e.total_map x i hi)).trans ?_
      exact Total.mapTo_eq (Total.ofPull u.space (e.total x)) i hi
        (u.space.naturality i hi _).symm

namespace Models

lemma morphism {L' : Line G.spec} {M' : Line H.spec}
    (i : L.Models L') (j : M.Models M') (u : G ⟶ H) :
    Nonempty (L'.Morphism M' u.spec) ↔ L.cl = u.space.pullCls M.cl := by
  obtain ⟨x⟩ := i
  obtain ⟨y⟩ := j
  rw [← spec_morphism]
  exact ⟨Nonempty.map (fun f => (x.inv.trans f).trans y),
    Nonempty.map (fun f => (x.trans f).trans y.inv)⟩

lemma symmetric {L' : Line G.spec} (i : L.Models L') :
    L'.Symmetric ↔ (-𝟙 G).space.pullCls L.cl = L.cl :=
  (i.morphism i (-𝟙 G)).trans eq_comm

end Models

variable {n k : ℕ}

lemma coordinates_of_separates {s : Fin k → (L ^ n).Section} (h : Separates s) :
    Nonempty (L.spec.Coordinates n k) := by
  refine ⟨fun _ x j => (Total.pow x n).coord (s j), ?_, ?_, ?_, ?_⟩
  · intro _ _ _ r x j
    rw [Total.smul_pow, Total.smul_coord, ← Units.val_pow_eq_pow_val, Units.mul_inv_cancel_left]
  · intro _ _ _ _ _ _ i hi x j
    change (Total.pow (L.mapTotal i hi x) _).coord _ = _
    rw [← Total.map_pow, mapTotal_coord]
  · intro _ _ _ x
    let y := Total.pow x n
    obtain ⟨j,e⟩ := Generated.field h.generated y.point
    exact ⟨j,map_ne_zero_iff _ y.frame.coord.injective |>.mpr e⟩
  · intro _ _ _ _ x y r e
    exact h.separate (r⁻¹ • Total.pow x n) (Total.pow y n)
      fun i => by rw [Total.smul_coord, inv_inv, e]

lemma coordinate_is_section (c : L.spec.Coordinates n k) (j : Fin k) :
    ∃ s : (L ^ n).Section, ∀ {S : Type} [CommRing S] {f : R →+* S} (x : L.Total f),
      c.app f x j = (x.pow n).coord s := by
  let v := ((Ctx.Recipe.taut L).pow n)
  refine (L.frameCtx.section_desc (L := L ^ n)
    (fun p x => c.app _ ⟨p.x,x⟩ j • (v.app x).val) ?_ ?_).imp
    (fun s e _ _ _ x => (LineMod.Frame.eq_coord_iff ..).mpr (e (.of x.point) x.frame).symm)
  · intro p q i x
    have h : L.spec.map i.φ i.base.w ⟨p.x,x⟩ = ⟨q.x,L.frameCtx.map i x⟩ :=
      (Total.mapTo_eq (L := L) ⟨p.x,x⟩ _ _ i.comm).symm
    rw [LineMod.Trans.map_smul, ← h, c.naturality, ← v.naturality]
    rfl
  · intro p x y
    change (L.modAt p).Frame at x y
    obtain ⟨r, rfl⟩ : ∃ r : pˣ, r • y = x := ⟨_, LineMod.Frame.ratio_smul ..⟩
    have : v.app (r • y) = r ^ n • v.app y := LineMod.Frame.smul_pow ..
    rw [this,LineMod.Frame.val_smul,smul_smul, mul_comm]
    exact congrArg (· • _) (c.weight _ r ⟨p.x,y⟩ j)

lemma separates_of_coordinates (c : L.spec.Coordinates n k) :
    ∃ s : Fin k → (L ^ n).Section, Separates s := by
  choose s e using coordinate_is_section c
  refine ⟨s,Generated.of_field _ ?_,?_⟩
  · intro _ _ f x
    let y : L.Total f := ⟨x,Classical.ofNonempty⟩
    obtain ⟨j,h⟩ := c.basepointFree f y
    rw [e] at h
    exact ⟨j,fun k => h ((congrArg (y.pow n).frame.coord k).trans (map_zero _))⟩
  · intro S _ _ f x y h
    have pow (z : (L ^ n).Total f) : ∃ (u : L.Total f) (a : Sˣ), z = a • u.pow n := by
      let u : L.Total f := ⟨z.point,Classical.ofNonempty⟩
      obtain ⟨a,e⟩ := ((L ^ n).spec.torsor z (u.pow n) rfl).exists
      exact ⟨_,_,e.symm⟩
    obtain ⟨x,a,rfl⟩ := pow x
    obtain ⟨y,b,rfl⟩ := pow y
    refine c.separates _ x y (b*a⁻¹) fun j => ?_
    specialize h j
    rw [Total.smul_coord,Total.smul_coord] at h
    rw [e,e,Units.val_mul,mul_assoc,h, Units.mul_inv_cancel_left]

section
open AlgebraicGeometry

variable [IsProper G.scheme.hom]

lemma spec_ample : L.spec.Ample ↔ L.IsAmpleClosed := by
  have : IsProper G.space.scheme.hom := ‹IsProper G.scheme.hom›
  constructor
  · rintro ⟨n,hn,k,⟨c⟩⟩
    obtain ⟨_,h⟩ := separates_of_coordinates c
    exact ⟨n,hn,h.isVeryAmpleClosed⟩
  · rintro ⟨n,hn,e⟩
    obtain ⟨k,_,h⟩ := e.exists_separates
    exact ⟨n,hn,k,coordinates_of_separates h⟩

lemma Models.ample {L' : Line G.spec} (i : L.Models L') :
    L'.Ample ↔ L.IsAmpleClosed := by
  obtain ⟨m⟩ := i
  rw [← spec_ample]
  exact ⟨Line.Ample.pull m.inv,Line.Ample.pull m⟩

end
end BSD.Common.LineBundle

namespace BSD.Common
open CategoryTheory BSDSpec.Abelian
variable {K : Type} [Field K] {A B : GS K} (P : Biext A B) (u : A ⟶ B)

lemma Biext.spec_induced (L : LineBundle A.space) :
    P.spec.Induced u.spec L.spec ↔ GS.prodPull (𝟙 A) u P.line.cl = A.crossCls L.cl := by
  rw [← patch_iff]
  constructor
  · rintro ⟨d⟩
    exact ⟨d.app, fun e => Prod.mk.inj (d.pt_app e), d.weight, fun i h _ _ _ e => (d.naturality i h e).symm⟩
  · rintro ⟨d⟩
    exact ⟨d.app, fun e => Prod.ext (d.pt e).1 (d.pt e).2, d.weight,
      fun i h _ _ _ e => (d.naturality i h e).symm⟩

lemma LineBundle.Models.induced {L : LineBundle A.space} {L' : Line A.spec} (i : L.Models L') :
    P.spec.Induced u.spec L' ↔ GS.prodPull (𝟙 A) u P.line.cl = A.crossCls L.cl := by
  obtain ⟨m⟩ := i
  rw [← Biext.spec_induced]
  exact ⟨BiLine.Induced.pull m.inv,BiLine.Induced.pull m⟩

lemma Biext.spec_exists_ample [A.IsAV] :
    (∃ L, Line.Ample L ∧ P.spec.Induced u.spec L) ↔
      ∃ L, LineBundle.IsAmpleClosed L ∧ GS.prodPull (𝟙 A) u P.line.cl = A.crossCls L.cl := by
  constructor
  · rintro ⟨L,hL,e⟩
    obtain ⟨M,m⟩ := L.exists_models
    exact ⟨M,m.ample.mp hL,(m.induced ..).mp e⟩
  · rintro ⟨L,hL,e⟩
    exact ⟨L.spec,LineBundle.spec_ample.mpr hL,(P.spec_induced ..).mpr e⟩

lemma Biext.spec_exists_symmetric :
    (∃ L, Line.Symmetric L ∧ P.spec.Induced u.spec L) ↔
      ∃ L : LineBundle A.space, (-𝟙 A).space.pullCls L.cl = L.cl ∧
        GS.prodPull (𝟙 A) u P.line.cl = A.crossCls L.cl := by
  constructor
  · rintro ⟨L,hL,e⟩
    obtain ⟨M,m⟩ := L.exists_models
    exact ⟨M,m.symmetric.mp hL,(m.induced ..).mp e⟩
  · rintro ⟨L,hL,e⟩
    exact ⟨L.spec,L.models_spec.symmetric.mpr hL,(P.spec_induced ..).mpr e⟩

end BSD.Common

namespace BSD.Common
open CategoryTheory GS.Var

variable {K : Type} [Field K] {A B : AV K}

namespace Biext
variable (P : Biext A.toGS B.toGS) (u : A.Hom B)

open GS

private lemma cross_diagonal (h : P.IsAdjoint P.flip u u) :
    A.crossCls (P.diagonal u).cl = (2:ℕ) • prodPull (𝟙 A.toGS) u P.line.cl := by
  let p := prodPull (𝟙 A.toGS) u P.line.cl
  have hp := P.biPrimitive.prodPull (𝟙 A.toGS) u
  have hs : p = swapCls A.toGS A.toGS p := (isAdjoint_iff.mp h)
  let a := Var.fst A.toGS A.space
  let b := Var.snd A.space A.toGS
  change (a+b).pullCls (pairCls (gen _) (gen _) p) -
    a.pullCls (pairCls (gen _) (gen _) p) - b.pullCls (pairCls (gen _) (gen _) p) +
    (0 : A.Var _).pullCls _ = (2:ℕ) • pairCls a b p
  rw [zero_pullCls_local,add_zero]
  change pairCls (a+b) (a+b) p - pairCls a a p - pairCls b b p = _
  have he : pairCls b a p = pairCls a b p := by nth_rw 1 [hs]; rw [pairCls_swap]
  rw [hp.left a b, hp.right_add a, hp.right_add b, he, two_smul]
  abel

private lemma cancel [CharZero K] {p q}
    (hp : A.BiPrimitive B.toGS p) (hq : A.BiPrimitive B.toGS q)
    (e : (2 : ℕ) • p = (2 : ℕ) • q) : p = q := by
  obtain ⟨P,rfl⟩ := (exists_iff _).mpr hp
  obtain ⟨Q,rfl⟩ := (exists_iff _).mpr hq
  have h : P.IsAdjoint Q ((2:ℕ) • 𝟙 _) ((2:ℕ) • 𝟙 _) := by
    rw [two_smul,two_smul,isAdjoint_iff]
    let a := Var.fst A.toGS B.space
    let b := Var.snd A.space B.toGS
    change pairCls a (b+b) _ = pairCls (a+a) b _
    rw [hp.right_add,hq.left a a,← two_smul ℕ, ← two_smul ℕ]
    exact e
  rw [← P.linear_inj Q]
  have hr := (isAdjoint_iff_linear ..).mp h
  have hs := (isAdjoint_iff_linear ..).mp ((IsAdjoint.refl Q).nsmul 2)
  have epi := Sch.FpqcEpi.epi (B.nsmul_finiteIsogeny (n := 2) (by norm_num)).exact.fpqcEpi
  apply (forgetSpace _).map_injective
  rw [← cancel_epi (NatHom.space ((2:ℕ) • 𝟙 B.toGS))]
  exact congrArg NatHom.space (hr.trans hs.symm)

private lemma sufficient [IsAlgClosed K] [CharZero K] (h : P.IsAdjoint P.flip u u)
    (a : (P.diagonal u).IsAmpleClosed) :
    ∃ L, LineBundle.IsAmpleClosed L ∧ prodPull (𝟙 A.toGS) u P.line.cl = A.crossCls L.cl := by
  obtain ⟨L,k⟩ := P.exists_half u h
  refine ⟨L, .of_pow 4 (by decide) ((a.pow 2 (by decide)).of_cl_eq ?_), ?_⟩
  · rw [LineBundle.cl_pow,LineBundle.cl_pow,k]
  · have p := P.biPrimitive.prodPull (𝟙 A.toGS) u
    have q := (A.cubical L.cl).biPrimitive
    have m := congrArg A.crossCls k
    rw [map_nsmul,map_nsmul,cross_diagonal P u h] at m
    apply cancel p q
    apply cancel
    · rw [two_smul]; exact p.add p
    · rw [two_smul]; exact q.add q
    · rw [← m, smul_smul]; rfl

private lemma necessary (L : LineBundle A.space) (a : L.IsAmpleClosed)
    (e : prodPull (𝟙 A.toGS) u P.line.cl = A.crossCls L.cl) :
    P.IsAdjoint P.flip u u ∧ (P.diagonal u).IsAmpleClosed := by
  constructor
  · rw [isAdjoint_iff]
    change prodPull (𝟙 A.toGS) u P.line.cl = swapCls _ _ (prodPull (𝟙 A.toGS) u P.line.cl)
    rw [e,swap_cross]
  · apply (AV.ample_symmetrization a).of_cl_eq
    change _ = pairCls (gen _) (gen _) (prodPull (𝟙 A.toGS) u P.line.cl)
    rw [e,(A.cubical L.cl).diagonal_cross]; rfl

theorem spec_isPolarization [CharZero K] :
    P.spec.IsPolarization u.spec ↔
      P.IsAdjoint P.flip u u ∧ (P.diagonal u).IsAmpleClosed := by
  let i := algebraMap K (AlgebraicClosure K)
  let C := A.bc i
  let D := B.bc i
  let Q : Biext C.toGS D.toGS := P.bc i
  let v : C.Hom D := u.bc i
  change (∃ L, BSDSpec.Abelian.Line.Ample L ∧ Q.spec.Induced v.spec L) ↔ _
  rw [spec_exists_ample]
  constructor
  · rintro ⟨L,a,e⟩
    obtain ⟨g,b⟩ := necessary Q v L a e
    exact ⟨(P.isAdjoint_bc_iff _ _ _ i).mp g,.of_bc i b⟩
  · exact fun ⟨g,b⟩ => sufficient Q v (g.bc i) (b.bc i)

end Biext

theorem AV.spec_isPolarization [CharZero K] (u : A.Hom A.dual) :
    A.poincare.spec.IsPolarization u.spec ↔ AV.IsPolarization u :=
  (Biext.spec_isPolarization ..).trans
    ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.symmetric,h.ample⟩⟩

open GS
theorem Biext.spec_isPolarization_linear [CharZero K] (P : Biext A.toGS B.toGS)
    (u : A.Hom B) {v : B.Hom A.dual} (q : A.poincare.IsAdjoint P (𝟙 _) v) :
    P.spec.IsPolarization u.spec ↔ AV.IsPolarization (u ≫ v) := by
  let w := u ≫ v
  rw [← A.spec_isPolarization w,P.spec_isPolarization,A.poincare.spec_isPolarization]
  apply and_congr
  · rw [Biext.isAdjoint_iff,Biext.isAdjoint_iff]
    let a := Var.fst A.toGS A.space
    let b := Var.snd A.space A.toGS
    exact Iff.of_eq (congrArg₂ (· = ·) (q.pair_eq a (push u b)).symm
      (q.pair_eq b (push u a)).symm)
  · have e : (A.poincare.diagonal w).cl = (P.diagonal u).cl :=
      q.pair_eq (gen _) (push u (gen _))
    exact ⟨fun h => h.of_cl_eq e.symm, fun h => h.of_cl_eq e⟩

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
