module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# Comparing restriction of scalars

**Definitional** for Weil restriction, evaluation and kernel.
`spec_resTrace` and `spec_traceKernel` (not definitional):
comparison of the choices in the specification with the
constructions via the adjunction.

For matching `X.spec.res K` with `(X.res K).spec` at class-instance
transparency (e.g. mixed addition), consider

```
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian in
attribute [local implicit_reducible]
  Weil.BC Weil.BC.left Weil.BC.right Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc
```

or work consistently on one side and convert at the boundary.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common
open BSDSpec.Abelian

namespace GS

section
variable (K : Type) [CommRing K] {L : Type} [CommRing L] [Algebra K L]
variable (X : GS L) [HasRes K X]

lemma spec_res : (X.res K).spec = X.spec.res K := rfl

lemma spec_hasEv : X.spec.HasEv K :=
  fun _ _ _ => (X.resEval K).naturality _ _ _

lemma spec_resEval :
    (X.resEval K).spec = X.spec.resEv K (X.spec_hasEv K) := rfl

lemma spec_resPts :
    (X.resPts K).toAddMonoidHom = X.spec.resPts K := rfl

variable {K} {Y Z : GS K}

lemma spec_ker (u : Y ⟶ Z) : (ker u).spec = Points.ker u.spec := rfl

variable (Y) [HasRes K (Y.bc (algebraMap K L))] {S : Type} [CommRing S]

lemma spec_resBCoord (f : K →+* S) (i : L →+* S) (h : i.comp (algebraMap K L) = f) :
    Y.spec.resBCoord f i h = (Y.resBCoord f i h).app (.id S) := by
  subst f
  rw [resBCoord_eq]
  rfl

end

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K

-- As in GS.hom_ext_ac, here just for abelian varieties.
open AlgebraicGeometry in
private lemma ext_av {Y Z : GS K} [Y.IsAV] [Z.IsAV] {u v : Y ⟶ Z}
    (h : ∀ x, u.app (algebraMap K Ω) x = v.app _ x) : u = v := by
  apply bc_injective_ff (ff_field (algebraMap K Ω))
  apply (forgetSpace Ω).map_injective
  have := GeometricallyIntegral.isIntegral_of_subsingleton
    (Y.bc (algebraMap K Ω)).space.scheme.hom
  change (u.bc _).space = (v.bc _).space
  exact Sch.hom_ext_ac h

variable [PerfectField K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (Y : GS K) [Y.IsAV]

open scoped WeilSep in
lemma isTrace : Y.spec.IsTrace (L := L) (Y.resTrace L).spec := by
  intro x
  change ((Y.resTrace L).bc (algebraMap K Ω)).app (.id Ω) x = _
  rw [resTrace_split Y (RingPushout.embeddings K L Ω), sum_app]
  simp only [Y.spec_resBCoord]
  rfl

lemma isTrace_iff (u : Y.spec.resB L ⟶ Y.spec) :
    Y.spec.IsTrace u ↔ u = (Y.resTrace L).spec := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := (spec_surjective (X := (Y.bc (algebraMap K L)).res K) (Y := Y)) u
    apply spec_inj.mpr
    refine ext_av fun x => ?_
    exact (h x).trans (Y.isTrace L x).symm
  · rintro rfl
    exact Y.isTrace L

lemma spec_resTrace : Y.spec.resTrace L = (Y.resTrace L).spec := by
  have h : ∃ t, Y.spec.IsTrace (L := L) t := ⟨_, Y.isTrace L⟩
  rw [Points.resTrace, _root_.dite_eq_left h]
  exact (Y.isTrace_iff L _).mp h.choose_spec

end GS

lemma AV.spec_traceKernel {K : Type} [Field K] [PerfectField K] (L : Type) [Field L]
    [Algebra K L] [FiniteDimensional K L] (A : AV K) :
    A.spec.traceKernel L = (A.traceKernel L).spec := by
  rw [Points.traceKernel, A.toGS.spec_resTrace L]
  rfl

end BSD.Common

namespace BSDSpec.Abelian

open BSD.Common

theorem weilRestriction : WeilRestriction := by
  intro K L _ _ _ _ _
  exact {
    bc _ h := h.bc _
    res _ h := (h.av.res K).spec_isAV
    pts _ h := (h.av.resPts K).bijective
    hasEv _ h := h.av.toGS.spec_hasEv K
    trace _ h t := by
      change _ ↔ t = h.av.spec.resTrace L
      rw [h.av.toGS.spec_resTrace L]
      exact h.av.toGS.isTrace_iff L t
    traceKernel _ h := by
      change (h.av.spec.traceKernel L).IsAV
      rw [h.av.spec_traceKernel L]
      exact (h.av.traceKernel L).spec_isAV
  }

end BSDSpec.Abelian

end OAI.NumberTheory.BirchSwinnertonDyer
