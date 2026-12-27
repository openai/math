module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Diagram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.PlanF
open _root_.CategoryTheory CategoryTheory _root_.CategoryTheory.Limits CategoryTheory.Limits Raw Common

open _root_.HomologicalComplex HomologicalComplex

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}

variable {M N : FRep (GalS K S)} {C : P4.Context}

variable (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)
  (u : Condition A.ref M) (v : Condition A.ref N)
  (c : u.Codes)

/-- Evaluate on the Selmer subgroup. -/
def eval : (D.PWC .f).obj u.selObj ⟶ (A.meroC .f D J M).homology 1 :=
  (D.PWC .f).map u.incl ≫ A.meroAlphaC .f D J M 1

section

variable {u}

/-- Target of the section-side test at one place. -/
abbrev atPlace (w : SPlace K S) := (A.anyC .f D J w.val (c w).E).homology 1

/-- At one place, change coefficients (via the dial used for arbitrary local
coefficients). -/
def switch (w : SPlace K S) :
    (A.laurentC .f D J M w.val).homology 1 ⟶ atPlace A D J c w :=
  homologyMap (A.toAnyC .f D J M w.val).hom 1 ≫
    homologyMap ((A.anyFunctorC .f D J w.val).map (c w).inc) 1

def test : (A.meroC .f D J M).homology 1 ⟶ ∏ᶜ atPlace A D J c :=
  Pi.lift fun w => homologyMap (A.locAtC .f D J M w.val) 1 ≫ switch A D J c w

lemma test_π (w : SPlace K S) :
    test A D J c ≫ Pi.π _ w =
      homologyMap (A.locAtC .f D J M w.val) 1 ≫ switch A D J c w :=
  Pi.lift_comp_π _ _

lemma laurentAlpha_switch (w : SPlace K S) :
    A.laurentAlphaC .f D J M w.val 1 ≫ switch A D J c w =
      (D.PWC .f).map ((c w).inc.hom.H 1) ≫ A.anyAlphaC .f D J w.val (c w).E 1 := by
  rw [switch, ← Category.assoc, A.laurentAlpha_toAnyC]
  exact A.anyAlpha_naturalityC .f D J w.val (c w).inc 1

/-- Comparison intertwines tests. -/
lemma meroAlpha_test (w : SPlace K S) :
    A.meroAlphaC .f D J M 1 ≫ test A D J c ≫ Pi.π _ w =
      (D.PWC .f).map (u.test c w) ≫ A.anyAlphaC .f D J w.val (c w).E 1 := by
  rw [test_π, ← Category.assoc, A.meroAlpha_locAtC, Category.assoc, laurentAlpha_switch,
    ← Category.assoc, ← Functor.map_comp]
  rfl

/-- Change all coefficients at once. -/
def switches : (A.placesC .f D J M).homology 1 ⟶ ∏ᶜ atPlace A D J c :=
  Pi.lift fun w => homologyMap ((A.placesPartsC .f D J M).π w) 1 ≫ switch A D J c w

lemma loc_switches :
    homologyMap (A.locC .f D J M) 1 ≫ switches A D J c = test A D J c := by
  refine Pi.hom_ext _ _ fun w => ?_
  rw [Category.assoc, switches, Pi.lift_comp_π, ← Category.assoc,
    ← homologyMap_comp, A.loc_πC, test_π]

variable {A D J}

variable (h : A.FComparison D J) (hJ : 2 ≤ J.card)
include h hJ

/-- Local change kernels are covered by local Galois classes, by
comparison on coefficient-sequence boundaries and surjectivity in H⁰. -/
lemma covers_change (w : Place K)
    {L R : FRep (GalAbs w.Completion)} (f : L ⟶ R)
    (hf : Function.Injective f.hom) :
    Covers (A.anyAlphaC .f D J w L 1)
      (homologyMap ((A.anyFunctorC .f D J w).map f) 1) := by
  have := f.hom.finite_coker
  have := f.hom.discrete_coker
  let T := FRep.of f.hom.coker
  let g : R ⟶ T := ⟨f.hom.cokerπ⟩
  have ses : FRep.SES f g :=
    FRep.ses_iff_strict.mpr (f.hom.strictSES_coker hf)
  have := (h.any w T).iso 0 (by unfold shortRange; omega)
  exact local_covers ((A.any_isSESC .f D J w ses).exact₁ 0)
    (inferInstance : Epi (A.anyAlphaC .f D J w T 0))
    (A.anyAlpha_δC .f D J w ses 0)

lemma covers_switch (w : SPlace K S) :
    Covers (A.laurentAlphaC .f D J M w.val 1) (switch A D J c w) :=
  (covers_change h hJ w.val (c w).inc (c w).injective).pre_iso
    (homologyMap (A.toAnyC .f D J M w.val).hom 1)
    (A.laurentAlpha_toAnyC .f D J M w.val 1)

lemma covers_switches :
    Covers (A.placesAlphaC .f D J M 1) (switches A D J c) := by
  let := Fintype.ofFinite (SPlace K S)
  exact place_covers
    (p := fun w => homologyMap ((A.placesPartsC .f D J M).π w) 1)
    (j := fun w => homologyMap ((A.placesPartsC .f D J M).ι w) 1)
    (l := fun w => (D.PWC .f).map (M.obj.localIncl A.ref w 1))
    (covers_switch c h hJ)
    (((A.placesPartsC .f D J M).homology 1).total (by simp))
    (fun w => (A.ι_placesAlphaC .f D J M 1 w).symm)

variable (hM : Admissible S M.obj)
include hM

/-- Detection by injectivity at the compact edge gives coverage globally. -/
lemma covers_test :
    Covers (A.meroAlphaC .f D J M 1) (test A D J c) := by
  rw [← loc_switches]
  have := (h.compact M hM).iso 1 (by omega)
  exact global_covers
    ((M.obj.loc_exact₃ A.ref 1).map (D.PWC .f))
    (A.loc_exact₂C .f D J M 1) (A.loc_exact₃C .f D J M 1).zero
    (inferInstance : Epi (A.alphaC .f D J M 1))
    (covers_switches c h hJ)
    ((h.compact M hM).mono (1+1) (by omega))
    (A.alpha_fromCompactC .f D J M 1)
    (A.meroAlpha_locC .f D J M 1)
    (A.placesAlpha_toCompactC .f D J M 1)

theorem comparison :
    Identifies (eval A D J u) (test A D J c) := by
  have r : 1 ≤ shortRange J := by unfold shortRange; omega
  exact selmer (D.PWC .f) (u.exact_test c) ((h.mero M hM).mono 1 r)
    (fun w => (h.any w.val (c w).E).mono 1 r)
    (meroAlpha_test A D J c)
    (covers_test c h hJ hM)

end

lemma eval_natural {f : M ⟶ N} (hf : u.Respects v f) :
    (D.PWC .f).map hf.push ≫ eval A D J v =
      eval A D J u ≫ homologyMap ((A.meroFunctorC .f D J).map f) 1 := by
  rw [eval, eval, Category.assoc, A.meroAlpha_naturalityC,
    ← Category.assoc, ← Functor.map_comp, hf.natural, Functor.map_comp,
    Category.assoc]

section

variable {B : AV K} {p : Nat.Primes} (ready : Ready B p S) (n : ℕ)

/-- Evaluate on the classical Selmer group via inverse inflation. -/
def kummerEval : (D.PWC .f).obj (classicalSel B p n A.ref) ⟶
    (A.meroC .f D J (ready.coeff n)).homology 1 :=
  (D.PWC .f).map (inv (ready.inflateSel n A.ref)) ≫
    eval A D J (ready.kummer n A.ref)

variable {A D J}

/-- Specialization to the classical pⁿ-Selmer group. -/
theorem classical_comparison (h : A.FComparison D J) (hJ : 2 ≤ J.card)
    (code : (ready.kummer n A.ref).Codes) :
    Identifies (kummerEval A D J ready n) (test A D J code) :=
  (comparison code h hJ (ready.admissible n)).of_iso
    ((D.PWC .f).mapIso (asIso (ready.inflateSel n A.ref)).symm)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.PlanF
