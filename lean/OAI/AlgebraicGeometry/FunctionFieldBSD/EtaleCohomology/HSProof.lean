module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HS
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Rational
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec

import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSFrame
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.FieldBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Sky
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.SUL
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Frob
import OAI.NumberTheory.Transcendence.Arith.Local.Degree

/-!
# Hochschild–Serre comparison proof

The intermediate frame has geometric complex given by the stalk
of `Rpush` to the finite base. Its termwise invariants are exactly
the arithmetic sections. Its termwise coinvariants are uniquely
divisible: terms are sky-split, admitting partitions of unity
of all lengths permuted by Frobenius.

This frame maps to the desired frame by equivariant field extension
base change. Strict-local BC applies since the extension is separable
algebraic.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.HS

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge

universe u
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

section
variable [Finite k] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
variable (σ : Gal(Ω/k))

local notation "b" => OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge.pt k Ω

variable (M : CxSh.{1, max 1 u} (site k))

abbrev fieldFrame : Sel.Frame where
  ar := M.globalCx
  geo := M.stalk b
  Φ := (gen σ).actCx M
  res := M.globalEval b
  comm := (gen σ).actCx_global M

lemma goodField (hf : IsFrob k σ.toRingHom) (sky : ∀ i, (M.term i).SkySplit) :
    (fieldFrame σ M).Good := by
  apply Sel.Frame.good_of_terms
  · exact fun _ _ _ e => Gen.sections_ext (Ω := Ω) e
  · intro i x
    change x - (gen σ).act (M.sheets i) x = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
    constructor
    · exact fun h => ((Gen.sections_dense (M.sheets i) (FiniteFrob.dense σ hf) x).mp h).exists
    · rintro ⟨s,rfl⟩
      exact Cx.Hom.congr_f (fieldFrame σ M).comm s
  · intro i n _
    let d := Cx.Hom.id _ - (gen σ).actCx M
    exact Coinvar.bijective ((gen σ).actAdd (M.sheets i)) (d.range.π.f i)
      (d.exact_range i) (d.range.shortExact.surj i)
      (Gen.periodic (M.sheets i) σ) (Sky.partition (M.term i) σ hf (sky i)) n

end

open Arith.Local.FiniteFrob in
lemma IsFrob.algEquiv [Finite k] [Algebra.IsAlgebraic k Ω]
    {f : Ω →+* Ω} (hf : IsFrob k f) :
    ∃ σ : Gal(Ω/k), σ.toRingHom = f := by
  rcases hf with h|h
  · exact ⟨arith k Ω, RingHom.ext fun x => (arith_apply ..).trans (h x).symm⟩
  · exact ⟨(arith k Ω).symm, RingHom.ext fun x =>
      ((arith k Ω).symm_apply_eq).mpr ((arith_apply ..).trans (h x)).symm⟩

variable [EtLocalBC.{u}]
    {X Y : Scheme.{0}} {A : AbSh.{1,u} (EtSite X)} {B : AbSh.{1,u} (EtSite Y)} {D : Data A B}

attribute [local irreducible] CxSh.Arrow.rg

lemma isGood (h : D.Valid) : D.frame.Good := by
  obtain @⟨π,φ,setup,e,g,bij⟩ := h
  obtain @⟨k,Ω,_,_,_,_,_,_,_,a,b,pb,_,s,hf,w⟩ := setup
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨σ,rfl⟩ := hf.algEquiv
  have : QuasiCompact a := (quasiCompact_iff_compactSpace a).mpr inferInstance
  have : QuasiSeparated a := (quasiSeparated_iff_quasiSeparatedSpace a).mpr inferInstance
  have := StrictUniqueLift.of_separable k Ω
  let u := D.res.single 0
  let v := D.Φ.single 0
  let f := EtSite.map a
  let p := EtSite.map b
  let M := f.Rpush (A.single 0)
  change u.base = _ at e
  change v.base = _ at g
  have sq : (base k Ω).comp p = f.comp u.base := by rw [e]; exact EtSite.cart pb
  have sqv : (shift σ).comp p = p.comp v.base := by rw [g]; exact EtSite.square ⟨w⟩
  let c : (fieldFrame σ M).Hom D.frame :=
    { ar := f.pushGlobalCx (A.single 0).god
      geo := Gen.bc u sq
      res := by
        change u.rg.comp _ = _
        rw [← Gen.bc_toStalk u sq, Cx.Hom.comp_assoc]
        exact congrArg _ (f.pushToStalk_counit ..)
      phi := Gen.bc_equivariance u sq σ v sqv (congrArg (·.single 0) D.comm) }
  have qi : c.geo.Qiso :=
    Gen.bc_qiso u sq (EtLocalBC.bc pb ⟨_,AbSh.single.isGE _ _⟩) e
      (fun y i => ⟨Cx.single.map_f_injective _ _ _ (bij y).1,
        Cx.single.map_f_surjective _ _ _ (bij y).2⟩)
  exact (c.good_iff_of_qiso (f.pushGlobalCx_qiso _) qi).mp
    (goodField σ M hf (CxSh.skySplit_Rpush _ _))

lemma qi [RationalEt.{u}] (h : D.Valid) (ht : ∀ x, IsAddTorsion (A.stalk x)) :
    D.frame.hs.Qiso := by
  have g := isGood h
  obtain @⟨π,φ,⟨pb,_,_,_⟩,_,_,bij⟩ := h
  have : IsAffineHom π :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) pb.flip inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace π).mp inferInstance
  have : QuasiSeparatedSpace Y := (quasiSeparated_iff_quasiSeparatedSpace π).mp inferInstance
  have hb : ∀ y, IsAddTorsion (B.stalk y) := by
    intro y b
    obtain ⟨a,rfl⟩ := (bij y).2 b
    exact AddMonoidHom.isOfFinAddOrder _ (ht _ a)
  have ty := RationalEt.torsion B hb
  exact Cx.Hom.Qmod.qiso g (RationalEt.torsion A ht) (Cx.fiber.torsion_H _ ty ty)

public instance assembled [RationalEt.{u}] : HS.{u} where
  good := isGood
  qiso := qi

end OAI.AlgebraicGeometry.FunctionFieldBSD.HS
