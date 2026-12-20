module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Param
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.HermitianSurfaces.Sheet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Generic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.GridDiagonal

/-!
# Surjectivity of Chern for the Hermitian endpoint

Finite prime-to-p constant degree-two cohomology restricts to zero over
the function field: after Frobenius the generic point factors through
affine space. Apply injectivity on Brauer.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat

open Plane BFlag

variable {k : Type} [Field k] {d : ℕ}

private lemma z_generic (S : Sheet k d) :
    S.F.z (genericPoint S.X) = 1 := by
  apply S.F.normalize_z
  obtain ⟨a,e,_⟩ := S.roots .Y ⟨0, S.pos⟩
  have za : a.rawMap S.F.z = 1 := by
    rw [Sheet.F, flag, pull_z, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap,e,corner_z]
  let x := genericPoint (Sp k)
  have ha : IsUnit (S.F.z (a x)) := by
    rw [← isUnit_map_iff (a.mapOs x), ← Scheme.Hom.rawMap_apply,za,Pi.one_apply]
    exact isUnit_one
  exact S.F.reg_z.mem_unitOpen.mp
    ((genericPoint_specializes _).mem_open (S.X.unitOpen S.F.z).isOpen
      (S.F.reg_z.mem_unitOpen.mpr ha))

variable [EtHomotopy]
    [IsAlgClosed k] {p e : ℕ} [Fact p.Prime] [CharP k p]
    {n : ℕ} (hn : (n : k) ≠ 0) (hq : 1 < p^e)
include hn hq

private lemma zero_field {K : Type} [Field K]
    (M : Model k (p^e+1)) (η : M.X.pt K) (hz : η.eval M.Fg.z = 1)
    (a : Et.cohom (ZMod n) M.X 2) :
    Et.pullH (ZMod n) η.hom 2 a = 0 := by
  have := CharP.of_ringHom_of_ne_zero (M.s.pt η).toRingHom p (Fact.out : p.Prime).ne_zero
  obtain ⟨b,g,E⟩ := M.factor hq η hz
  let i := AffineSpace.SpecIso (Fin 2) (.of k)
  have e' : Sp.map (iterateFrobenius K p e) ≫ η.hom =
      (Sp.map g ≫ i.inv) ≫ i.hom ≫ b.hom := by
    rw [Category.assoc, i.inv_hom_id_assoc]
    exact congrArg Scheme.pt.hom E
  have v : Et.pullH (ZMod n) (i.hom ≫ b.hom) 2 a = 0 :=
    (OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.FinitenessPD.affine_vanish hn 2 (by decide)).elim ..
  have v' : Et.pullH (ZMod n) (Sp.map (iterateFrobenius K p e) ≫ η.hom) 2 a = 0 := by
    rw [e', Et.pullH_comp, LinearMap.comp_apply,v,map_zero]
  rwa [Et.pullH_comp, LinearMap.comp_apply, ← Scheme.iterateFrobenius_Sp,
    Et.pullH_iterateFrobenius,LinearMap.id_apply] at v'

omit hn hq [EtHomotopy] in
private lemma exists_generic (X : Scheme) [IsIntegral X] :
    ∃ (K : Type) (_ : Field K) (η : X.pt K), Flat η.hom ∧ Mono η.hom ∧
      η.support = genericPoint X := by
  refine ⟨X.functionField, inferInstance, X.ptOs (genericPoint X), ?_, ?_, ?_⟩
  · unfold Scheme.ptOs
    infer_instance
  · unfold Scheme.ptOs
    infer_instance
  exact Scheme.pt.support_ptOs _

lemma c1 [Fld.Generic] (S : Sheet k (p^e+1)) (h : Equation S)
    [Smooth S.s] (z : KummerRoot.On n S.X)
    (a : Et.cohom (ZMod n) S.X 2) :
    ∃ b, Mu.c1 (.of_root z) b = Mu.exp z 2 a := by
  have : IsProper S.s := S.cover.proper
  obtain ⟨K,_,η,_,_,hg⟩ := exists_generic S.X
  have : IsSFT S.s := ⟨⟩
  let X : SchFT k := ⟨_,S.s⟩
  have : Smooth X.π := inferInstanceAs (Smooth S.s)
  have : IrreducibleSpace X.X := inferInstanceAs (IrreducibleSpace S.X)
  refine (Mu.toBr_zero_iff _ _).mp (Fld.Generic.br X η.hom hn _ (Mu.kill_toBr _) ?_)
  have v := zero_field hn hq (ofSheet S h) η (by
    have hz : S.F.z η.support = 1 := by rw [hg]; exact z_generic S
    change η.eval S.F.z = _
    rw [Scheme.pt.eval_def,hz,map_one]) a
  rw [← Mu.toBr_pull, Mu.pull_exp,v,map_zero,map_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Fermat
