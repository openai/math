module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QCArrow
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec

import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.FiniteArrow
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.StrictFiber
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pi
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Pullback injectivity along finite free covers

For the additive group, along a finite free cover of affines,
the basis gives an arrow from the corresponding free sheaf downstairs.
This identifies fibers by the strict-fiber calculation and hence
gives isomorphism on cohomology. Its composite with each component
inclusion is pullback times basis element; injectivity follows.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.EtO
open _root_.AlgebraicGeometry CategoryTheory OverPoint Function

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {ι : Type} [Fintype ι]

abbrev powAb (Y : Scheme.{0}) (ι : Type) [Fintype ι] :=
  (ModSh.pi (fun _ : ι => (EtO Y).self)).toAbSh

def weight (r : Γ(X, ⊤)) : (ab X).Hom (ab X) where
  app x := AddMonoidHom.mulRight (x.germ r)
  map _ _ h := Sheets.Good.mul h (global_germ r _)

abbrev proj (Y : Scheme.{0}) (i : ι) : (powAb Y ι).Hom (ab Y) :=
  (ModSh.proj _ i).toAbSh

abbrev incl (Y : Scheme.{0}) [DecidableEq ι] (i : ι) : (ab Y).Hom (powAb Y ι) :=
  (ModSh.single (fun _ => (EtO Y).self) i).toAbSh

variable (b : ι → Γ(X, ⊤))

def fuse : ((EtSite.map f).pullAb (powAb Y ι)).Hom (ab X) :=
  ∑ i, (weight (b i)).comp ((arrow f).hom.comp ((EtSite.map f).pullAbHom (proj Y i)))

lemma fuse_app (x : X.GeomPt) (a) :
    (fuse f b).app x a = ∑ i, x.mapO f (a i) * x.germ (b i) := by
  let e : (((EtSite.map f).pullAb (powAb Y ι)).Hom (ab X)) →+ x.O :=
    { toFun := fun u => u.app x a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum e _ _

lemma inj_of_fuse (n : ℤ)
    (h : Bijective ((AbSh.Arrow.ofHom (EtSite.map f) (fuse f b)).H n)) (i : ι) :
    Injective ((arrow f).H n) := by
  classical
  let F := AbSh.Arrow.ofHom (EtSite.map f) (fuse f b)
  have sq : F.comp (incl Y i).arrow = (weight (b i)).arrow.comp (arrow f) := by
    apply AbSh.Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm)
    intro x
    apply heq_of_eq
    refine AddMonoidHom.ext fun v => ?_
    let w : ((EtO Y).self).stalk ((EtSite.map f).pt x) := v
    change (fuse f b).app x (Pi.single i w) = x.mapO f w * x.germ (b i)
    refine (fuse_app f b x (Pi.single i w)).trans ?_
    rw [Finset.sum_eq_single i, Pi.single_eq_same]
    · intro j _ ne; rw [Pi.single_eq_of_ne ne, map_zero, zero_mul]
    · simp
  have sqH := congrArg (·.H n) sq
  rw [AbSh.Arrow.comp_H, AbSh.Arrow.comp_H] at sqH
  have one : (proj Y i).comp (incl Y i) = .id _ :=
    AbSh.Hom.ext (funext fun _ => AddMonoidHom.ext fun v => Pi.single_eq_same (M := fun _ => _) i v)
  have inj : Injective ((incl Y i).H n) :=
    LeftInverse.injective (g := (proj Y i).H n) (fun v =>
      DFunLike.congr_fun (by rw [← AbSh.Hom.comp_H, one, AbSh.Hom.id_H] :
        ((proj Y i).H n).comp ((incl Y i).H n) = AddMonoidHom.id _) v)
  exact Injective.of_comp (by
    change Injective (((weight (b i)).arrow.H n).comp ((arrow f).H n))
    rw [← sqH, AbSh.Hom.arrow_H]; exact h.injective.comp inj)

lemma fuse_fiber (y : Y.GeomPt) (a : ι → y.O) :
    EtSite.fiberLift f (A := fun y => ι → y.O) (B := fun x => x.O)
      (fun x => (fuse f b).app x) y a =
        ∑ i, y.diagFiber f (a i) * y.fiberGerm f ⊤ trivial (b i) := by
  funext t
  induction y,t using Lift.induction with
  | taut x =>
    refine (EtSite.fiberLift_taut f (A := fun y => ι → y.O) (B := fun x => x.O)
      (fun x => (fuse f b).app x) x a).trans ?_
    refine (fuse_app f b x a).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ =>
      congrArg (x.mapO f (a i) * ·) (DFunLike.congr_fun x.germU_top.symm (b i)))

open CommRingCat (ofHom)

lemma free_bc {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] (c : Module.Basis ι R S) (g : R →+* T) (i : S →+* U) (j : T →+* U)
    (p : IsPushout (ofHom (algebraMap R S)) (ofHom g) (ofHom i) (ofHom j)) :
    Bijective (fun a : ι → T => ∑ h, j (a h) * i (c h)) := by
  algebraize [g,i,j,j.comp g]
  have : IsScalarTower R S U := .of_algebraMap_eq (ConcreteCategory.congr_hom p.w.symm)
  have : Algebra.IsPushout R T S U := CommRingCat.isPushout_iff_isPushout.mp p.flip
  have bc := Algebra.IsPushout.out (R := R) (S := T) (R' := S) (S' := U)
  convert! (bc.basis c).equivFun.symm.bijective using 1
  funext a
  rw [Module.Basis.equivFun_symm_apply]
  simp_rw [bc.basis_apply,Algebra.smul_def]; rfl

public lemma injective_finite_free [EtIntegralBC.{0}]
    (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Free R S] [Nontrivial S] (i : ℤ) :
    Injective ((arrow (Sp.map (algebraMap R S))).H i) := by
  let f := Sp.map (algebraMap R S)
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  let c := Module.Free.chooseBasis R S
  obtain ⟨t⟩ := c.index_nonempty
  let b := fun h => Sp.global (c h)
  refine inj_of_fuse f b i (EtSite.bijective_H_of_fiber f _ (fun y => ?_) i) t
  rw [funext (fuse_fiber f b y)]
  refine free_bc c ((y.germU ⊤ trivial).comp Sp.global.toRingHom)
    ((y.fiberGerm f ⊤ trivial).comp Sp.global.toRingHom) (y.diagFiber f) ?_
  exact (y.pushout_fiber f (isAffineOpen_top _) trivial).of_iso'
    Sp.global.toCommRingCatIso Sp.global.toCommRingCatIso (.refl _) (.refl _)
    (ConcreteCategory.hom_ext _ _ (Sp.appTop_map_global _)) rfl rfl rfl

end OAI.NumberTheory.Transcendence.EtO
