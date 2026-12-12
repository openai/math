import OAI.Geometry.ExoticSphere.Annulus.WebModels
import OAI.Geometry.Skein.CompositionEnhancement

/-!
Relate the two boundary actions to stacking a web on the left or right of a fixed endpoint diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.MarkedDG
open Skein.SignedDisk.WebSector Skein.SignedDisk.ResolutionCube
open _root_.CategoryTheory Category MonoidalCategory
open Function (Bijective Surjective Injective)

variable {A B C : MarkedDG}

private lemma after_ap {A B : MarkedDG} (f : A ⟶ B) (g : B ⟶ A)
    (e : f ≫ g = 𝟙 A) {i j} (u : A.dg.cohomHom i j) :
    ArrowMonoid.tag (g.map (f.map u)) = ArrowMonoid.tag u := by
  have k := congrArg (fun t => ArrowMonoid.tag (t.map u)) e
  rw [comp_map, id_map] at k
  exact k

private lemma rpair {i j} (u : A.dg.cohomHom i j) :
    (ρ_ A).inv.map u = MarkedDG.pair (Y := 𝟙_ MarkedDG) u (Morita.scalarAlgebra.one ()) := by
  have k :=
    after_ap _ _ (ρ_ A).hom_inv_id (MarkedDG.pair (Y := 𝟙_ MarkedDG) u
        (Morita.scalarAlgebra.one ()))
  rw [right_pair] at k
  exact ArrowMonoid.tag_inj k

private lemma lpair {i j} (u : A.dg.cohomHom i j) :
    (λ_ A).inv.map u = MarkedDG.pair (X := 𝟙_ MarkedDG) (Morita.scalarAlgebra.one ()) u := by
  have k :=
    after_ap _ _ (λ_ A).hom_inv_id (MarkedDG.pair (X := 𝟙_ MarkedDG) (Morita.scalarAlgebra.one ())
        u)
  rw [left_pair] at k
  exact ArrowMonoid.tag_inj k

lemma slotL_h {i j} (y : B.Obj) (u : A.dg.cohomHom i j) :
    (factorL A y).map u = MarkedDG.pair u (B.dg.one y) := by
  unfold factorL
  rw [comp_map, rpair]
  erw [tensor_pair, id_map u]
  exact congrArg (MarkedDG.pair u) ((state y).map_one ())

lemma slotR_h (x : A.Obj) {i j} (u : B.dg.cohomHom i j) :
    (factorR x B).map u = MarkedDG.pair (A.dg.one x) u := by
  unfold factorR
  rw [comp_map, lpair]
  erw [tensor_pair, id_map u]
  exact congrArg (fun a => MarkedDG.pair a u) ((state x).map_one ())

lemma slotL_comparison (A : MarkedDG) {b b' : B.Obj} (h : IsoObjects B b b') :
    NaturallyIso (factorL A b) (factorL A b') := by
  have v : Comparison (state b) (state b') (fun _ => ArrowUnit.ofIso h.some) :=
    comparison_ground (ArrowUnit.representsIso_ofIso _)
  exact (NaturallyIso.via ((Comparison.refl (𝟙 A)).tensor v)).pre _

lemma slotR_comparison (B : MarkedDG) {a a' : A.Obj} (h : IsoObjects A a a') :
    NaturallyIso (factorR a B) (factorR a' B) := by
  have v : Comparison (state a) (state a') (fun _ => ArrowUnit.ofIso h.some) :=
    comparison_ground (ArrowUnit.representsIso_ofIso _)
  exact (NaturallyIso.via (v.tensor (Comparison.refl (𝟙 B)))).pre _

variable {a b c : BoundaryDegree}

def tensorFunctor (a b c) :
    PlanarLines.WebCategory a b ⊗ PlanarLines.WebCategory b c ⟶ PlanarLines.WebCategory a c :=
  (Morita.toQuasiFunctor (stackFunctor .special)).markedMap

def stackLeft (x : Web a b) (c) : PlanarLines.WebCategory b c ⟶ PlanarLines.WebCategory a c :=
  factorR (webObj x) _ ≫ tensorFunctor _ _ _

def stackRight (a) (y : Web b c) : PlanarLines.WebCategory a b ⟶ PlanarLines.WebCategory a c :=
  factorL _ (webObj y) ≫ tensorFunctor _ _ _

lemma tensorFunctor_map {i j k l} (m : (PlanarLines.WebCategory a b).dg.cohomHom i j)
    (n : (PlanarLines.WebCategory b c).dg.cohomHom k l) :
    (tensorFunctor a b c).map (MarkedDG.pair m n) = (stackFunctor .special).mapCohomology₂ m n :=
  (MarkedDG.marked_map ..).trans (Morita.toQuasiFunctor_cohomology ..)

variable {x x' : Web a b} {y y' : Web b c}

def stackLeft_iso (x : Web a b) (y : Web b c) :
    Morita.CohomologyIso (PlanarLines.WebCategory a c).dg (webObj (x.stack y))
      ((stackLeft x c).obj (webObj y)) := stackIso x y

def stackRight_iso (x : Web a b) (y : Web b c) :
    Morita.CohomologyIso (PlanarLines.WebCategory a c).dg (webObj (x.stack y))
      ((stackRight a y).obj (webObj x)) := stackIso x y

lemma stackLeft_square (x : Web a b) (n : WebArrow y y') :
    Morita.CohomologyIso.Square (stackLeft_iso x y) (stackLeft_iso x y')
      (webHom (stackHom (webIdentity x) n))
      ((stackLeft x c).map (webHom n)) := by
  unfold stackLeft
  rw [comp_map, slotR_h]
  erw [tensorFunctor_map]
  have h := stackIso_square (webIdentity x) n
  rw [webHom_unit] at h
  exact h

lemma stackRight_square (m : WebArrow x x') (y : Web b c) :
    Morita.CohomologyIso.Square (stackRight_iso x y) (stackRight_iso x' y)
      (webHom (stackHom m (webIdentity y)))
      ((stackRight a y).map (webHom m)) := by
  unfold stackRight
  rw [comp_map, slotL_h]
  erw [tensorFunctor_map]
  have h := stackIso_square m (webIdentity y)
  rw [webHom_unit] at h
  exact h

abbrev Intertwines {d : BoundaryDegree} (K : PlanarLines.WebModel A a b)
    (L : PlanarLines.WebModel B c d)
    (g : A ⟶ B) (f : PlanarLines.WebCategory a b ⟶ PlanarLines.WebCategory c d) :=
  NaturallyIso (g ≫ L.comparison) (K.comparison ≫ f)

namespace Intertwines
variable {d : BoundaryDegree} {K : PlanarLines.WebModel A a b} {L : PlanarLines.WebModel B c d}
    {g : A ⟶ B} {f : PlanarLines.WebCategory a b ⟶ PlanarLines.WebCategory c d}
    (v : Intertwines K L g f) {i j : A.Obj}
    {z z' : Web c d}

def extend (p : K.RepresentsWeb i x)
    (e : Morita.CohomologyIso (PlanarLines.WebCategory c d).dg (webObj z) (f.obj (webObj x))) :
    L.RepresentsWeb (g.obj i) z :=
  (v.some.components i).trans ((feed f p).trans e.symm)

lemma inducedHom (p : K.RepresentsWeb i x) (q : K.RepresentsWeb j x')
    (e : Morita.CohomologyIso (PlanarLines.WebCategory c d).dg (webObj z) (f.obj (webObj x)))
    (e' : Morita.CohomologyIso (PlanarLines.WebCategory c d).dg (webObj z') (f.obj (webObj x')))
    (u : A.dg.cohomHom i j) (n : WebArrow z z')
    (h : Morita.CohomologyIso.Square e e' (webHom n)
        (f.map (webHom ((K.gradedWebIso p q).map u)))) :
    (L.gradedWebIso (v.extend p e) (v.extend q e')).map (g.map u) = n := by
  have s := v.some.natural u
  rw [comp_map, comp_map] at s
  rw [L.hom_eq_iff_square]
  exact s.trans ((feed_square f (K.calibrated p q u)).trans h.symm)

lemma surjectiveOnEnd (v : Intertwines K L g f)
    (p : K.RepresentsWeb i x)
    (e : Morita.CohomologyIso (PlanarLines.WebCategory c d).dg (webObj z) (f.obj (webObj x)))
    (h : ∀ n : WebArrow z z, ∃ m : WebArrow x x, Morita.CohomologyIso.Square e e (webHom n)
        (f.map (webHom m))) :
    SurjectiveOnEnd g i := by
  intro t
  let r := L.gradedWebIso (v.extend p e) (v.extend p e)
  obtain ⟨m, hm⟩ := h (r.map t)
  obtain ⟨u, rfl⟩ := (K.gradedWebIso p p).bij.2 m
  exact ⟨u, r.bij.1 (v.inducedHom p p e e u _ hm)⟩

end Intertwines

lemma stackLeft_surjectiveOnEnd {K : PlanarLines.WebModel A b b} {L : PlanarLines.WebModel B a b}
    {g : A ⟶ B} (v : Intertwines K L g (stackLeft x b))
    {i j} (hx : CircleFree x) (ha : a.size = 0)
    (actor : K.models i (through b)) (coeff : L.models j x) :
    IsoObjects B (g.obj i) j ∧ SurjectiveOnEnd g i := by
  refine ⟨L.iso_of_webIso ⟨v.extend actor.some (stackLeft_iso x (through b))⟩ coeff
      (stackRightUnitor x),
    v.surjectiveOnEnd actor.some (stackLeft_iso x (through b)) ?_⟩
  intro n
  obtain ⟨m, rfl⟩ :=
    TracePairing.rightColors_depth (through_circleFree b) ((stackRightUnitor x).symm.circleFree hx)
      ha n
  exact ⟨m, stackLeft_square x m⟩

lemma stackRight_surjectiveOnEnd {K : PlanarLines.WebModel A b b} {L : PlanarLines.WebModel B b c}
    {g : A ⟶ B} (v : Intertwines K L g (stackRight b y))
    {i j} (hy : CircleFree y) (hc : c.size = 0)
    (actor : K.models i (through b)) (coeff : L.models j y) :
    IsoObjects B (g.obj i) j ∧ SurjectiveOnEnd g i := by
  refine ⟨L.iso_of_webIso ⟨v.extend actor.some (stackRight_iso (through b) y)⟩ coeff
      (stackLeftUnitor y),
    v.surjectiveOnEnd actor.some (stackRight_iso (through b) y) ?_⟩
  intro n
  obtain ⟨m, rfl⟩ :=
    TracePairing.leftColors_depth (through_circleFree b) ((stackLeftUnitor y).symm.circleFree hy) hc
      n
  exact ⟨m, stackRight_square m y⟩

def CompatibleWithStack (P : PlanarLines.WebModel A a b) (Q : PlanarLines.WebModel B b c)
    (R : PlanarLines.WebModel C a c)
    (f : A ⊗ B ⟶ C) :=
  NaturallyIso (f ≫ R.comparison) ((P.comparison ⊗ₘ Q.comparison) ≫ tensorFunctor ..)

variable {P : PlanarLines.WebModel A a b} {Q : PlanarLines.WebModel B b c}
  {R : PlanarLines.WebModel C a c}
    {f : A ⊗ B ⟶ C}

lemma CompatibleWithStack.stackLeft {i} (v : CompatibleWithStack P Q R f) (h : P.models i x) :
    Intertwines Q R (factorR i B ≫ f) (stackLeft x c) := by
  have s := NaturallyIso.pre v (factorR i B)
  rw [← assoc, ← assoc, factorR_nat, assoc Q.comparison] at s
  change IsoObjects (PlanarLines.WebCategory a b) (P.comparison.obj i) (webObj x) at h
  exact s.trans (((slotR_comparison _ h).post (tensorFunctor ..)).pre _)

lemma CompatibleWithStack.stackRight {j} (v : CompatibleWithStack P Q R f) (h : Q.models j y) :
    Intertwines P R (factorL A j ≫ f) (stackRight a y) := by
  have s := NaturallyIso.pre v (factorL A j)
  rw [← assoc, ← assoc, factorL_nat, assoc P.comparison] at s
  change IsoObjects (PlanarLines.WebCategory b c) (Q.comparison.obj j) (webObj y) at h
  exact s.trans (((slotL_comparison _ h).post (tensorFunctor ..)).pre _)

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.ParallelCores.PlanarLines

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  Skein.SignedDisk.WebSector

variable {F M : Type} {A X Y : MarkedDG}

structure WebCalibration (a : M → A.Obj) (ms : M → Pairing F) (n k : ℕ) where
  p : BoundaryDegree
  q : BoundaryDegree
  p_n : p.size = n
  q_n : q.size = k
  w : List F
  e : List F
  completeOrder : CompleteOrder w e
  web : M → Web p q
  realizesMatching (m) : RealizesMatching (ms m) w e (web m)
  K : PlanarLines.WebModel A p q
  mark (m) : K.models (a m) (web m)

structure LeftCalibration (t : A ⟶ Y) (y : Y.Obj) (a : M → A.Obj)
    (τ : Pairing F) (ms : M → Pairing F) (n k : ℕ) extends WebCalibration a ms n k where
  z : BoundaryDegree
  l : Web z p
  r : Web z q
  left : RealizesMatching τ [] w l
  right : RealizesMatching τ [] e r
  L : PlanarLines.WebModel Y z q
  represents : L.models y r
  intertwiner : Intertwines K L t (stackLeft l q)

structure RightCalibration (s : A ⟶ X) (x : X.Obj) (a : M → A.Obj)
    (τ : Pairing F) (ms : M → Pairing F) (n k : ℕ) extends WebCalibration a ms n k where
  z : BoundaryDegree
  l : Web p z
  r : Web q z
  left : RealizesMatching τ w [] l
  right : RealizesMatching τ e [] r
  L : PlanarLines.WebModel X p z
  represents : L.models x l
  intertwiner : Intertwines K L s (stackRight p r)

variable {s : A ⟶ X} {t : A ⟶ Y} {x : X.Obj} {y : Y.Obj}
  {a : M → A.Obj} {τ : Pairing F} {ms : M → Pairing F} {n k : ℕ}

namespace LeftCalibration
variable (b : LeftCalibration t y a τ ms n k)

def webComparison (m : M) :
    b.L.RepresentsWeb (t.obj (a m)) (b.l.stack (b.web m)) :=
  b.intertwiner.extend (b.mark m).some (stackLeft_iso ..)

include b
lemma loop :
    DimensionAndSupport Y y y (k/2) := by
  have e : b.z.size = 0 := b.left.lengths.1.symm
  simpa only [b.q_n, e, zero_add] using b.L.dimensionAndSupport_end b.represents b.right.thin

lemma path [Fintype F] (m) :
    DimensionAndSupport Y (t.obj (a m)) y (Nat.card (Loops (ms m) τ)) := by
  rw [←(b.realizesMatching m).west b.left b.right b.completeOrder]
  exact b.L.dimensionAndSupport ⟨b.webComparison m⟩ b.represents

end LeftCalibration

namespace RightCalibration
variable (b : RightCalibration s x a τ ms n k)

def webComparison (m : M) :
    b.L.RepresentsWeb (s.obj (a m)) ((b.web m).stack b.r) :=
  b.intertwiner.extend (b.mark m).some (stackRight_iso ..)

include b
lemma loop :
    DimensionAndSupport X x x (n/2) := by
  have e : b.z.size = 0 := b.left.lengths.2.symm
  simpa only [b.p_n, e, add_zero] using b.L.dimensionAndSupport_end b.represents b.left.thin

lemma path [Fintype F] (m) :
    DimensionAndSupport X x (s.obj (a m)) (Nat.card (Loops (ms m) τ)) := by
  rw [←(b.realizesMatching m).east b.left b.right b.completeOrder]
  exact b.L.dimensionAndSupport b.represents ⟨b.webComparison m⟩

end RightCalibration

namespace WebModel
variable {p q : BoundaryDegree} (K : PlanarLines.WebModel Y p q)

def pre {f : X ⟶ Y} (u : QuasiFullyFaithful f) : PlanarLines.WebModel X p q :=
  ⟨f ≫ K.comparison, u.comp K.fullyFaithful⟩

lemma pre_models {f : X ⟶ Y} (u : QuasiFullyFaithful f) {w} (h : IsoObjects Y (f.obj x) y)
    (k : K.models y w) : (K.pre u).models x w :=
  ⟨(feed K.comparison h.some).trans k.some⟩

end WebModel

lemma Intertwines.pre {p q r s : BoundaryDegree} {A' Y' : MarkedDG}
    {K : PlanarLines.WebModel A p q} {L : PlanarLines.WebModel Y r s}
    {v : WebCategory p q ⟶ WebCategory r s}
    (h : Intertwines K L t v)
    {f : A' ⟶ A} {g : Y' ⟶ Y} (u : QuasiFullyFaithful f) (w : QuasiFullyFaithful g)
    {t' : A' ⟶ Y'} (sq : NaturallyIso (t' ≫ g) (f ≫ t)) :
    Intertwines (K.pre u) (L.pre w) t' v := by
  change NaturallyIso (t' ≫ g ≫ _) ((f ≫ K.comparison) ≫ v)
  rw [← Category.assoc, Category.assoc f]
  refine (sq.post _).trans ?_
  rw [Category.assoc]
  exact NaturallyIso.pre h f

variable {A' X' Y' : MarkedDG} {a' : M → A'.Obj}

def WebCalibration.pre (b : WebCalibration a ms n k) {f : A' ⟶ A} (u : QuasiFullyFaithful f)
    (h : ∀ m, IsoObjects A (f.obj (a' m)) (a m)) :
    WebCalibration a' ms n k :=
  { b with
    K := b.K.pre u
    mark := fun m => b.K.pre_models u (h m) (b.mark m) }

def LeftCalibration.pre (b : LeftCalibration t y a τ ms n k)
    {f : A' ⟶ A} {g : Y' ⟶ Y}
    (u : QuasiFullyFaithful f) (w : QuasiFullyFaithful g)
    {t' : A' ⟶ Y'} {y' : Y'.Obj}
    (sq : NaturallyIso (t' ≫ g) (f ≫ t))
    (h : ∀ m, IsoObjects A (f.obj (a' m)) (a m))
    (hy : IsoObjects Y (g.obj y') y) :
    LeftCalibration t' y' a' τ ms n k where
  toWebCalibration := b.toWebCalibration.pre u h
  z := b.z
  l := b.l
  r := b.r
  left := b.left
  right := b.right
  L := b.L.pre w
  represents := b.L.pre_models w hy b.represents
  intertwiner := b.intertwiner.pre u w sq

def RightCalibration.pre (b : RightCalibration s x a τ ms n k)
    {f : A' ⟶ A} {g : X' ⟶ X}
    (u : QuasiFullyFaithful f) (w : QuasiFullyFaithful g)
    {s' : A' ⟶ X'} {x' : X'.Obj}
    (sq : NaturallyIso (s' ≫ g) (f ≫ s))
    (h : ∀ m, IsoObjects A (f.obj (a' m)) (a m))
    (hx : IsoObjects X (g.obj x') x) :
    RightCalibration s' x' a' τ ms n k where
  toWebCalibration := b.toWebCalibration.pre u h
  z := b.z
  l := b.l
  r := b.r
  left := b.left
  right := b.right
  L := b.L.pre w
  represents := b.L.pre_models w hx b.represents
  intertwiner := b.intertwiner.pre u w sq

lemma SurjectiveOnEnd.pre {t : X ⟶ Y} (h : SurjectiveOnEnd t x)
    {f : X' ⟶ X} {g : Y' ⟶ Y} (u : QuasiFullyFaithful f) (w : QuasiFullyFaithful g)
    {t' : X' ⟶ Y'} (sq : NaturallyIso (t' ≫ g) (f ≫ t))
    {x' : X'.Obj} (hx : IsoObjects X (f.obj x') x) :
    SurjectiveOnEnd t' x' := by
  have s :=
    sq.symm.surjectiveOnEnd (SurjectiveOnEnd.post (show SurjectiveOnEnd f x' from (u ..).2)
        (h.move hx.symm))
  intro z
  obtain ⟨a, ha⟩ := s (g.map z)
  rw [comp_map] at ha
  exact ⟨a, (w ..).1 ha⟩

lemma NaturallyIso.pre_fullyFaithful
    {f : X' ⟶ X} {g : Y' ⟶ Y} {t : X ⟶ Y}
    {t' : X' ⟶ Y'} (sq : NaturallyIso (t' ≫ g) (f ≫ t))
    (u : QuasiFullyFaithful f) (w : QuasiFullyFaithful g) (h : QuasiFullyFaithful t) :
    QuasiFullyFaithful t' :=
  w.of_comp (sq.symm.fullyFaithful (u.comp h))

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
