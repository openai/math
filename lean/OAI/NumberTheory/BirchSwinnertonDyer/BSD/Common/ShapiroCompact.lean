module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalMackey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MackeyShapiro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiHomology
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.LES


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory
open Ref (translator)

variable {R : Type} [CommRing R]

namespace piComplex

variable {I A : Type} (d : A → I)
  {X : I → CochainComplex (ModuleCat R) ℤ}
  (Y : A → CochainComplex (ModuleCat R) ℤ)

private def regroup : piComplex (fun i => piComplex
    (fun a : {a // d a = i} => Y a.val)) ≅ piComplex Y where
  hom := lift fun a => π _ (d a) ≫ π (fun b : {b // d b = d a} => Y b.val) ⟨a,rfl⟩
  inv := lift fun _ => lift fun a => π _ a.val
  hom_inv_id := by
    refine hom_ext fun i => hom_ext ?_
    rintro ⟨a,rfl⟩
    rfl
  inv_hom_id := rfl

variable {Y}

theorem regroup_quasiIso (f : ∀ {i} (a), d a = i → (X i ⟶ Y a))
    (hf : ∀ i, QuasiIso (lift fun a : {a // d a = i} => f a.val a.prop)) :
    QuasiIso (lift (fun a => π X (d a) ≫ f a rfl)) := by
  let g i := lift fun a : {a // d a = i} => f a.val a.prop
  have : QuasiIso (map g) := map_quasiIso _ hf
  change QuasiIso (map g ≫ (regroup d Y).hom)
  infer_instance

end piComplex

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

section Ram
variable {T : Set Nat.Primes} (h : FieldUnram K L T)
    (r : Ref K) (s : Ref L)
    {v : Place K} {w : Place L} (hw : w.below K = v)
open GalRam

include h in
theorem Above.mackeyRam {A : Type} {z : A → Place L} (hz : Above v z) :
    IsCMackey (restrict T i) (loc T r v) (fun a => loc T s (z a))
      (fun a => localRestrict (hz.below a))
      (fun a => proj K T (translator i r s (hz.below a))) :=
  (hz.mackey i r s).descend (proj K T).toMonoidHom (proj L T).toMonoidHom
    (restrict T i).toMonoidHom (proj_surjective K T)
    (fun σ => (restrict_proj T i σ).symm) (restrict_lift i h)

variable (T) in
theorem GalRam.translator_comm (e) :
    restrict T i (loc T s w e) * proj K T (translator i r s hw) =
      proj K T (translator i r s hw) * loc T r v (localRestrict hw e) := by
  rw [loc_apply, restrict_proj, ← map_mul, Ref.translator_comm, map_mul]
  rfl

namespace CRep

variable (M : CRep R (GalRam L T))

/-- Coinduction up a number field extension unramified outside T. -/
abbrev coindRam : CRep R (GalRam K T) :=
  M.coind _ (restrict_isOpenEmbedding i h)

abbrev Hom.coindRam {M N : CRep R (GalRam L T)} (f : M ⟶ N) :
    M.coindRam i h ⟶ N.coindRam i h :=
  f.coind _ _

/-- Evaluation at a translator. -/
abbrev coindRamEval (hw : w.below K = v) :
    ((M.coindRam i h).loc r v).res (localRestrict hw) ⟶ M.loc s w :=
  coindEvalAt (GalRam.restrict T i) (restrict_isOpenEmbedding i h) M
    ((GalRam.loc T r v).comp (localRestrict hw)) (GalRam.loc T s w)
    (proj K T (translator i r s hw)) (GalRam.translator_comm i T r s hw)

abbrev translatorTuple : C(GalAbs L, GalAbs K) :=
  ⟨fun g => GalAbs.restrict i g * translator i r s hw,
    (GalAbs.restrict i).continuous.mul continuous_const⟩

theorem translatorTuple_mul (g e) :
    translatorTuple i r s hw (g * s.loc w e) =
      translatorTuple i r s hw g * r.loc v (localRestrict hw e) := by
  dsimp [translatorTuple]
  rw [map_mul, mul_assoc, Ref.translator_comm, ← mul_assoc]

/-- Shapiro on local ambient cochains, component indexed by w. -/
def ambientPlaceShapiro (hw : w.below K = v) :
    ((M.coindRam i h).loc r v).ambient (r.loc v) ⟶ (M.loc s w).ambient (s.loc w) :=
  ambientMap (localRestrict hw) (M.coindRamEval i h r s hw) (translatorTuple i r s hw)
    (translatorTuple_mul i r s hw)

theorem ambientPlaceShapiro_apply (n : ℕ)
    (f : ((M.coindRam i h).loc r v).Amb (r.loc v) n) (y) :
    (((M.ambientPlaceShapiro i h r s hw).f n f : (M.loc s w).Amb (s.loc w) n).1 y) =
      (f.1 (fun j => GalAbs.restrict i (y j) * translator i r s hw)).1
        (proj K T (translator i r s hw)) := rfl

theorem ambientPlaceShapiro_quasiIso {A : Type} {z : A → Place L} (hz : Above v z) :
    QuasiIso (piComplex.lift (fun a => M.ambientPlaceShapiro i h r s (hz.below a))) := by
  refine ambientShapiroAt_quasiIso (ι := r.loc v) (j := fun a => s.loc (z a))
    (restrict_isOpenEmbedding i h) M (hz.mackeyRam i h r s)
    (fun _ => localRestrict_isOpenEmbedding _)
    (fun a => translatorTuple i r s (hz.below a))
    (fun _ => translatorTuple_mul i r s _) ?_
  obtain ⟨u, hu⟩ := exists_slice_open _ (GalAbs.restrict_isOpenEmbedding i)
  intro a
  let t := translator i r s (hz.below a)
  refine ⟨⟨fun x => u (x * t⁻¹), u.continuous.comp (continuous_id.mul continuous_const)⟩,
    fun x e => ?_⟩
  change u _ = u (x * t⁻¹) * _
  rw [← hu]
  apply congrArg u
  apply mul_right_cancel (b := t)
  rw [inv_mul_cancel_right, mul_assoc (x * _), Ref.translator_comm, ← mul_assoc,
    inv_mul_cancel_right]

@[reassoc]
theorem ambientPlaceShapiro_naturality {M N : CRep R (GalRam L T)} (f : M ⟶ N) :
    ((f.coindRam i h).loc r v).ambient _ ≫ N.ambientPlaceShapiro i h r s hw =
      M.ambientPlaceShapiro i h r s hw ≫ (f.loc s w).ambient _ :=
  Nonneg.hom_ext ambient_isZero_neg (fun _ => rfl)

end CRep
end Ram

namespace CRep

variable {S : Finset Nat.Primes} (h : FieldUnram K L S)
    (r : Ref K) (s : Ref L)
    (M : CRep R (GalS L S))

/-- Global ambient component. -/
abbrev ambientGlobalShapiro :
    (M.coindRam i h).homogeneous ⟶ M.homogeneous :=
  homogeneousShapiro _ _ M

theorem ambientGlobalShapiro_quasiIso : QuasiIso (M.ambientGlobalShapiro i h) :=
  homogeneousShapiro_quasiIso ..

@[reassoc]
theorem ambientGlobalShapiro_loc {v : Place K} {w : Place L} (hw : w.below K = v) :
    M.ambientGlobalShapiro i h ≫ M.ambientLocAt s w =
      (M.coindRam i h).ambientLocAt r v ≫ M.ambientPlaceShapiro i h r s hw := by
  let t := GalS.proj K S (translator i r s hw)
  refine Nonneg.hom_ext ambient_isZero_neg (fun n => ConcreteCategory.hom_ext _ _ ?_)
  intro (f : (M.coindRam i h).Amb (ContinuousMonoidHom.id _) n)
  refine Subtype.ext (ContinuousMap.ext fun y => ?_)
  change (f.1 (fun j => GalS.restrict S i (GalS.proj L S (y j)))).1 1 =
    (f.1 (fun j => GalS.proj K S (GalAbs.restrict i (y j) * translator i r s hw))).1 t
  simp only [map_mul]
  let x j := GalS.restrict S i (GalS.proj L S (y j))
  change (f.1 x).1 1 = (f.1 (fun j => x j * ContinuousMonoidHom.id _ t)).1 t
  rw [f.equivariance x t]
  change (f.1 x).1 1 = (f.1 x).1 (t * t⁻¹)
  rw [mul_inv_cancel]

/-- Local block. -/
def ambientLocalShapiro :
    (M.coindRam i h).ambientLocal r ⟶ M.ambientLocal s :=
  piComplex.lift fun w => piComplex.π _ (SPlace.below K w) ≫
    M.ambientPlaceShapiro i h r s (w := w.val) rfl

theorem ambientLocalShapiro_quasiIso : QuasiIso (M.ambientLocalShapiro i h r s) :=
  piComplex.regroup_quasiIso
    (X := fun v : SPlace K S => ((M.coindRam i h).loc r v).ambient (r.loc v))
    (Y := fun w : SPlace L S => (M.loc s w).ambient (s.loc w))
    (SPlace.below K)
    (fun _ hw => M.ambientPlaceShapiro i h r s (congrArg Subtype.val hw))
    (fun v => M.ambientPlaceShapiro_quasiIso i h r s (Above.fiberS L v))

@[reassoc]
theorem ambientLocalShapiro_π {v : SPlace K S} {w : SPlace L S} (hw : SPlace.below K w = v) :
    M.ambientLocalShapiro i h r s ≫ piComplex.π _ w =
      piComplex.π _ v ≫ M.ambientPlaceShapiro i h r s (congrArg Subtype.val hw) := by
  subst v
  rfl

@[reassoc]
theorem ambientGlobalShapiro_square :
    M.ambientGlobalShapiro i h ≫ M.ambientLocMap s =
      (M.coindRam i h).ambientLocMap r ≫ M.ambientLocalShapiro i h r s :=
  piComplex.hom_ext fun w => M.ambientGlobalShapiro_loc i h r s (w := w.val) rfl

open _root_.CochainComplex CochainComplex

/-- Compact Shapiro, as a map of fibers. -/
def ambientCompactShapiro :
    (M.coindRam i h).ambientCompact r ⟶ M.ambientCompact s :=
  mappingFiber.map _ _ _ _ (M.ambientGlobalShapiro_square i h r s)

theorem ambientCompactShapiro_quasiIso :
    QuasiIso (M.ambientCompactShapiro i h r s) := by
  have := M.ambientGlobalShapiro_quasiIso i h
  have := M.ambientLocalShapiro_quasiIso i h r s
  unfold ambientCompactShapiro
  infer_instance

variable {M} {N : CRep R (GalS L S)}

@[reassoc]
theorem ambientGlobalShapiro_naturality (f : M ⟶ N) :
    (f.coindRam i h).homogeneous ≫ N.ambientGlobalShapiro i h =
      M.ambientGlobalShapiro i h ≫ f.homogeneous :=
  Nonneg.hom_ext ambient_isZero_neg fun _ => rfl

@[reassoc]
theorem ambientLocalShapiro_naturality (f : M ⟶ N) :
    (f.coindRam i h).ambientLocal r ≫ N.ambientLocalShapiro i h r s =
      M.ambientLocalShapiro i h r s ≫ f.ambientLocal s :=
  Nonneg.hom_ext ambientLocal_isZero_neg fun _ => rfl

@[reassoc]
theorem ambientCompactShapiro_naturality (f : M ⟶ N) :
    (f.coindRam i h).ambientCompact r ≫ N.ambientCompactShapiro i h r s =
      M.ambientCompactShapiro i h r s ≫ f.ambientCompact s := by
  unfold ambientCompactShapiro Hom.ambientCompact
  rw [← mappingFiber.map_comp, ← mappingFiber.map_comp]
  congr 1
  · exact ambientGlobalShapiro_naturality i h f
  · exact ambientLocalShapiro_naturality i h r s f

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
