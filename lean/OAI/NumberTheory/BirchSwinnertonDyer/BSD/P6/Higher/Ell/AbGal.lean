module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt

/-!
# Pullback by a geometric homomorphism and Galois action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology

open Sing Common CategoryTheory

namespace Ell

variable {K : Type} [Field K] {A B : AV K}

/-- First Betti cohomology. -/
abbrev Space (A : AV K) (b : K →+* Qbar) :=
  ((A.qp.B (arch b) ℚ).slice 1)

/-- First-cohomology system. -/
abbrev page (A : AV K) (b : K →+* Qbar) : Rzn (Space A b) :=
  A.qp.realizeN b 1

variable (A B)

abbrev gmap (a : K →+* Qbar) (u : (A.bc a).Hom (B.bc a)) :
    A.qp.bc a ⟶ B.qp.bc a :=
  ⟨u.space⟩

local notation "σ" => qbarComplex.toRingHom

abbrev pull (a : K →+* Qbar) (u : (A.bc a).Hom (B.bc a)) :
    Space B a →ₗ[ℚ] Space A a :=
  ((gmap A B a u).B σ ℚ).sliceQ 1


private theorem move (a b : K →+* Qbar) (u : (A.bc a).Hom (B.bc a))
    (i : Qbar →+* Qbar) (hi : i.comp a = b) (x : B.qp.B (arch a) ℚ_[2]) :
    (gmap A B b (u.bcMap i hi)).B σ ℚ_[2]
      (B.qp.galAt ℚ_[2] a σ (arch i) (a := arch a) rfl (congrArg arch hi) x) =
    A.qp.galAt ℚ_[2] a σ (arch i) (a := arch a) rfl (congrArg arch hi)
      ((gmap A B a u).B σ ℚ_[2] x) := by
  subst b
  exact (QP.gal_B (.id Qbar) σ (arch i) ℚ_[2] (gmap A B a u) x).symm

private theorem inflate_pull (a : K →+* Qbar) (u : (A.bc a).Hom (B.bc a))
    (x : ℚ_[2] ⊗[ℚ] Space B a) :
    inflateN (A.qp.pt (arch a)) ℚ_[2] 1 ((pull A B a u).baseChange ℚ_[2] x) =
      ((gmap A B a u).B σ ℚ_[2]).slice 1 (inflateN (B.qp.pt (arch a)) ℚ_[2] 1 x) := by
  apply Subtype.ext
  let hc := (gmap A B a u).cont σ
  change _ = bPull hc ℚ_[2] (inflateN (B.qp.pt (arch a)) ℚ_[2] 1 x).val
  erw [coe_inflateN,coe_inflateN,←inflate_bPull]
  let iA := (A.qp.B (arch a) ℚ).sliceIn ℚ 1
  let iB := (B.qp.B (arch a) ℚ).sliceIn ℚ 1
  have left := LinearMap.baseChange_comp (A := ℚ_[2]) (pull A B a u) iA
  have right := LinearMap.baseChange_comp (A := ℚ_[2]) iB (bPull hc ℚ).overQ
  exact congrArg (inflate (A.qp.pt (arch a)) ℚ_[2])
    ((DFunLike.congr_fun left x).symm.trans (DFunLike.congr_fun right x))

section

variable (A B : AV ℚ)
local notation "q" => algebraMap ℚ Qbar

private theorem gal (u : A.HomOver B.toGS Qbar) (g : GalAbs ℚ)
    (x : ℚ_[2] ⊗[ℚ] Space B q) :
    (pull A B q (u.gal g)).baseChange ℚ_[2] ((page B q).ρ g x) =
      (page A q).ρ g ((pull A B q u).baseChange ℚ_[2] x) := by
  apply inflateN_injective (A.qp.pt (arch q)) ℚ_[2] 1
  erw [inflate_pull,QP.inflateN_realizeN_ρ,QP.inflateN_realizeN_ρ,inflate_pull]
  have hg : g ∈ fixer q := by rw [fixer_rat]; trivial
  rw [←QP.galAt_eq_gact _ _ q hg,←QP.galAt_eq_gact _ _ q hg]
  apply Subtype.ext
  exact move A B q q u _ g.toAlgHom.comp_algebraMap _

theorem gal_pull (u : A.HomOver B.toGS Qbar) (g : GalAbs ℚ)
    (x : ℂ ⊗[ℚ] Space B q) :
    (pull A B q (u.gal g)).baseChange ℂ ((page B q).rhoC g x) =
      (page A q).rhoC g ((pull A B q u).baseChange ℂ x) := by
  have h : (pull A B q (u.gal g)).baseChange ℚ_[2] ∘ₗ (page B q).ρ g =
      (page A q).ρ g ∘ₗ (pull A B q u).baseChange ℚ_[2] :=
    LinearMap.ext (gal A B u g)
  have h := congrArg (changeL dy) h
  rw [changeL_comp,changeL_comp,changeL_baseChange,changeL_baseChange] at h
  exact DFunLike.congr_fun h x

end

end Ell

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
