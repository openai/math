module

public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.FRep.Chi
public import OAI.NumberTheory.Langlands.FRep.Artin

import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.ResBasic

/-!
# Equivariant order formulas

P9 Thm bk:artin.

We express multiplicities using ℓ-adic τ directly. This includes τ
transported from ℂ via ι⁻¹ and allows any finite-dimensional τ (no
irreducibility needed). For the tower assertion we quantify over
Artin representations (`OpenKer`) of `G_K`; for finite levels see
`VirtualWith.finite` and `GenuineWith.finite` on Gal(D/K).

Totalizations of dimension and order as for the scalar formulas. In
particular one also needs well-definedness results. For fixed points
in the tower, smoothness, admissibility, restriction compatibility,
etc., see `FRep.Tower` and `FRep.Artin`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Langlands

open Langlands.FinPlace

variable [PeriodRings] [LocalWDData]

/-- Virtual multiplicity formula at every level K/F
(with τ the ℓ-adic twist itself). -/
def VirtualWith (R : ℤ → ℤ → Prop) : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)},
    X.Geometric → ∀ (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F))
      (i : ClosureHom F K) {τ : FRep (QpBar p) (AbsGal K)}, τ.OpenKer →
      R ((τ.multIn ((X.selmerTower p T).along i.galMap.toMonoidHom) : ℤ) -
          τ.multIn (X.towerZero.along i.galMap.toMonoidHom))
        (((X.dagger.galRes i).tensor τ).ordL ι (above i.base T))

/-- Genuine multiplicity formula at central weight at every level K/F
(with τ the ℓ-adic representation itself; note contragredient). -/
def GenuineWith (R : ℤ → ℤ → Prop) : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ},
    X.Geometric → X.HasWeight ι (-1) → ∀ (i : ClosureHom F K)
      {τ : FRep (QpBar p) (AbsGal K)}, τ.OpenKer →
      R (τ.multIn ((X.selmerTower p ∅).along i.galMap.toMonoidHom))
        (((X.galRes i).tensor τ.dual).ordL ι ∅)

abbrev Virtual : Prop := VirtualWith Eq
abbrev Genuine : Prop := GenuineWith Eq

variable {R : ℤ → ℤ → Prop} {F K D : Type} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field D] [NumberField D]
  {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}

section Level

variable (X) (T : Finset (FinPlace F)) (i : ClosureHom F K) (j : ClosureHom K D)
  (h : j.base.IsGalois) (τ : FRep (QpBar p) j.base.Gal)

omit [LocalWDData] in
theorem selmerGal_multIn :
    τ.multIn ((X.galRes i).selmerGal p (above i.base T) j h) =
      (τ.inflateGal j h).multIn ((X.selmerTower p T).along i.galMap.toMonoidHom) :=
  (((X.galRes i).selmerGalEval p (above i.base T) j h τ).symm.trans
    (X.selmerEvalOver p T i (τ.openKer_inflateGal j h))).finrank_eq

omit [PeriodRings] [LocalWDData] in
theorem invariantsGal_multIn :
    τ.multIn ((X.galRes i).invariantsGal j h) =
      (τ.inflateGal j h).multIn (X.towerZero.along i.galMap.toMonoidHom) :=
  (((X.galRes i).invariantsGalEval j h τ).symm.trans
    (X.towerZeroEvalOver i (τ.openKer_inflateGal j h))).finrank_eq

end Level

theorem VirtualWith.finite (hv : VirtualWith R)
    (hX : X.Geometric) (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F))
    (i : ClosureHom F K) (j : ClosureHom K D) (h : j.base.IsGalois)
    (τ : FRep (QpBar p) j.base.Gal) :
    R ((τ.multIn ((X.galRes i).selmerGal p (above i.base T) j h) : ℤ) -
        τ.multIn ((X.galRes i).invariantsGal j h))
      (((X.dagger.galRes i).tensor (τ.inflateGal j h)).ordL ι (above i.base T)) := by
  rw [selmerGal_multIn, invariantsGal_multIn]
  exact hv hX ι T i (τ.openKer_inflateGal j h)

theorem GenuineWith.finite (hg : GenuineWith R)
    (hX : X.Geometric) (hw : X.HasWeight ι (-1))
    (i : ClosureHom F K) (j : ClosureHom K D) (h : j.base.IsGalois)
    (τ : FRep (QpBar p) j.base.Gal) :
    R (τ.multIn ((X.galRes i).selmerGal p ∅ j h))
      (((X.galRes i).tensor (τ.inflateGal j h).dual).ordL ι ∅) := by
  have e := selmerGal_multIn X ∅ i j h τ
  rw [above_empty] at e
  rw [e]
  exact hg hX hw i (τ.openKer_inflateGal j h)

section Twist

variable (X) (i : ClosureHom F K) {τ : FRep (QpBar p) (AbsGal K)}

omit [LocalWDData] in
lemma selmerTower_multIn (hτ : τ.OpenKer) (T : Finset (FinPlace F)) :
    τ.multIn ((X.selmerTower p T).along i.galMap.toMonoidHom) =
      (τ.linHom (X.galRes i)).hSelmer (above i.base T) :=
  (X.selmerEvalOver p T i hτ).symm.finrank_eq

omit [PeriodRings] [LocalWDData] in
lemma towerZero_multIn (hτ : τ.OpenKer) :
    τ.multIn (X.towerZero.along i.galMap.toMonoidHom) =
      (τ.linHom (X.galRes i)).h0 :=
  (X.towerZeroEvalOver i hτ).symm.finrank_eq.trans (FRep.homDim_one _).symm

variable (τ)
omit [PeriodRings] [LocalWDData]

open Langlands.FRep

omit [NumberField F] [NumberField K] in
lemma eval_iso :
    (τ.linHom (X.galRes i)).Iso ((X.galRes i).tensor τ.dual) :=
  (τ.dual_tensor_hom _).symm.trans (tensor_comm ..)

omit [NumberField K] in
lemma tate_tensor_first (Y : FRep (QpBar p) (AbsGal K)) (a : ℤ) :
    ((Y.tensor τ).tate a).Iso ((Y.tate a).tensor τ) :=
  (tensor_comm Y τ).tate a |>.trans <|
    (tensor_tateLine _ a).symm.trans <|
      (tensor_assoc ..).trans <|
        ((Iso.refl _).tensor (tensor_tateLine ..)).trans (tensor_comm ..)

lemma eval_dagger_iso :
    (τ.linHom (X.galRes i)).dagger.Iso ((X.dagger.galRes i).tensor τ) := by
  rw [galRes_dagger]
  refine (eval_iso X i τ).dagger.trans ?_
  exact ((dual_tensor ..).tate 1).trans ((tate_tensor_first ..).trans
    ((Iso.refl _).tensor (dual_dual τ)))

end Twist

theorem VirtualWith.base (hv : VirtualWith R)
    (hX : X.Geometric) (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F))
    {τ : FRep (QpBar p) (AbsGal F)} (hτ : τ.OpenKer) :
    R ((τ.multIn (X.selmerTower p T) : ℤ) - τ.multIn X.towerZero)
      ((X.dagger.tensor τ).ordL ι T) := by
  have h := hv hX ι T (.id F) hτ
  have : (ClosureHom.id F).galMap.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext ClosureHom.id_galMap_apply
  rw [FRep.galRes_id, this, show (ClosureHom.id F).base = RingHom.id _ from rfl, above_id] at h
  exact h

theorem GenuineWith.base (hg : GenuineWith R)
    (hX : X.Geometric) (hw : X.HasWeight ι (-1))
    {τ : FRep (QpBar p) (AbsGal F)} (hτ : τ.OpenKer) :
    R (τ.multIn (X.selmerTower p ∅))
      ((X.tensor τ.dual).ordL ι ∅) := by
  have h := hg hX hw (.id F) hτ
  have : (ClosureHom.id F).galMap.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext ClosureHom.id_galMap_apply
  rw [FRep.galRes_id, this] at h
  exact h

end OAI.NumberTheory.Langlands.BlochKato
