module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Diagram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Raw Common

open _root_.HomologicalComplex HomologicalComplex

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}

variable {M N : FRep (GalS K S)} {C : P4.Context}

section

variable {r : Ref K}

lemma Condition.codes_nonempty (u : Condition r M) : Nonempty u.Codes :=
  ⟨u.choose (fun w => CRep.finite_H_place w.val _ _)⟩

lemma Condition.finite (u : Condition r M) (h : Admissible S M.obj) :
    Finite u.selObj :=
  have := M.obj.finite_H_global h 1
  u.finite_sel

end

variable (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)
  (u : Condition A.ref M) (v : Condition A.ref N)
  (c : u.Codes)

/-- Evaluate on the Selmer subgroup. -/
def eval : D.PW.obj u.selObj ⟶ (A.mero D J M).homology 1 :=
  D.PW.map u.incl ≫ A.meroAlpha D J M 1

section

variable {u}


/-- Target of the section-side test at one place. -/
abbrev atPlace (w : SPlace K S) := (A.any D J w.val (c w).E).homology 1

/-- At one place, change coefficients (via the dial used for arbitrary local
coefficients). -/
def switch (w : SPlace K S) :
    (A.laurent D J M w.val).homology 1 ⟶ atPlace A D J c w :=
  homologyMap (A.toAny D J M w.val).hom 1 ≫
    homologyMap ((A.anyFunctor D J w.val).map (c w).inc) 1

def test : (A.mero D J M).homology 1 ⟶ ∏ᶜ atPlace A D J c :=
  Pi.lift fun w => homologyMap (A.locAt D J M w.val) 1 ≫ switch A D J c w

lemma test_π (w : SPlace K S) :
    test A D J c ≫ Pi.π _ w =
      homologyMap (A.locAt D J M w.val) 1 ≫ switch A D J c w :=
  Pi.lift_comp_π _ _

lemma laurentAlpha_switch (w : SPlace K S) :
    A.laurentAlpha D J M w.val 1 ≫ switch A D J c w =
      D.PW.map ((c w).inc.hom.H 1) ≫ A.anyAlpha D J w.val (c w).E 1 := by
  rw [switch, ← Category.assoc, A.laurentAlpha_toAny]
  exact A.anyAlpha_naturality D J w.val (c w).inc 1

/-- Comparison intertwines tests. -/
lemma meroAlpha_test (w : SPlace K S) :
    A.meroAlpha D J M 1 ≫ test A D J c ≫ Pi.π _ w =
      D.PW.map (u.test c w) ≫ A.anyAlpha D J w.val (c w).E 1 := by
  rw [test_π, ← Category.assoc, A.meroAlpha_locAt, Category.assoc, laurentAlpha_switch,
    ← Category.assoc, ← Functor.map_comp]
  rfl

/-- Change all coefficients at once. -/
def switches : (A.places D J M).homology 1 ⟶ ∏ᶜ atPlace A D J c :=
  Pi.lift fun w => homologyMap ((A.placesParts D J M).π w) 1 ≫ switch A D J c w

lemma loc_switches :
    homologyMap (A.loc D J M) 1 ≫ switches A D J c = test A D J c := by
  refine Pi.hom_ext _ _ fun w => ?_
  rw [Category.assoc, switches, Pi.lift_comp_π, ← Category.assoc,
    ← homologyMap_comp, A.loc_π, test_π]

variable {A D J}

variable (h : A.Comparison D J) (hJ : 2 ≤ J.card)
include h hJ

/-- Local change kernels are covered by local Galois classes, by
comparison on coefficient-sequence boundaries and surjectivity in H⁰. -/
lemma covers_change (w : Place K)
    {L R : FRep (GalAbs w.Completion)} (f : L ⟶ R)
    (hf : Function.Injective f.hom) :
    Covers (A.anyAlpha D J w L 1)
      (homologyMap ((A.anyFunctor D J w).map f) 1) := by
  have := f.hom.finite_coker
  have := f.hom.discrete_coker
  let T := FRep.of f.hom.coker
  let g : R ⟶ T := ⟨f.hom.cokerπ⟩
  have ses : FRep.SES f g :=
    FRep.ses_iff_strict.mpr (f.hom.strictSES_coker hf)
  have := (h.any w T).iso 0 (by unfold localRange; omega)
  exact local_covers ((A.any_isSES D J w ses).exact₁ 0)
    (inferInstance : Epi (A.anyAlpha D J w T 0))
    (A.anyAlpha_δ D J w ses 0)

lemma covers_switch (w : SPlace K S) :
    Covers (A.laurentAlpha D J M w.val 1) (switch A D J c w) :=
  (covers_change h hJ w.val (c w).inc (c w).injective).pre_iso
    (homologyMap (A.toAny D J M w.val).hom 1)
    (A.laurentAlpha_toAny D J M w.val 1)

lemma covers_switches :
    Covers (A.placesAlpha D J M 1) (switches A D J c) := by
  let := Fintype.ofFinite (SPlace K S)
  exact place_covers
    (p := fun w => homologyMap ((A.placesParts D J M).π w) 1)
    (j := fun w => homologyMap ((A.placesParts D J M).ι w) 1)
    (l := fun w => D.PW.map (M.obj.localIncl A.ref w 1))
    (covers_switch c h hJ)
    (((A.placesParts D J M).homology 1).total (by simp))
    (fun w => (A.ι_placesAlpha D J M 1 w).symm)

variable (hM : Admissible S M.obj)
include hM

/-- Detection by injectivity at the compact edge gives coverage globally. -/
lemma covers_test :
    Covers (A.meroAlpha D J M 1) (test A D J c) := by
  rw [← loc_switches]
  have := (h.compact M hM).iso 1 (by omega)
  exact global_covers
    ((M.obj.loc_exact₃ A.ref 1).map D.PW)
    (A.loc_exact₂ D J M 1) (A.loc_exact₃ D J M 1).zero
    (inferInstance : Epi (A.alpha D J M 1))
    (covers_switches c h hJ)
    ((h.compact M hM).mono (1+1) (by omega))
    (A.alpha_fromCompact D J M 1)
    (A.meroAlpha_loc D J M 1)
    (A.placesAlpha_toCompact D J M 1)

theorem comparison :
    Identifies (eval A D J u) (test A D J c) := by
  have r : 1 ≤ localRange J := by unfold localRange; omega
  exact selmer D.PW (u.exact_test c) ((h.mero M hM).mono 1 r)
    (fun w => (h.any w.val (c w).E).mono 1 r)
    (meroAlpha_test A D J c)
    (covers_test c h hJ hM)

end

lemma eval_natural {f : M ⟶ N} (hf : u.Respects v f) :
    D.PW.map hf.push ≫ eval A D J v =
      eval A D J u ≫ homologyMap ((A.meroFunctor D J).map f) 1 := by
  rw [eval, eval, Category.assoc, A.meroAlpha_naturality,
    ← Category.assoc, ← Functor.map_comp, hf.natural, Functor.map_comp,
    Category.assoc]

section

variable {B : AV K} {p : Nat.Primes} (ready : Ready B p S) (n : ℕ)

/-- Evaluate on the classical Selmer group via inverse inflation. -/
def kummerEval : D.PW.obj (classicalSel B p n A.ref) ⟶
    (A.mero D J (ready.coeff n)).homology 1 :=
  D.PW.map (inv (ready.inflateSel n A.ref)) ≫
    eval A D J (ready.kummer n A.ref)

variable {A D J}

/-- Specialization to the classical pⁿ-Selmer group. -/
theorem classical_comparison (h : A.Comparison D J) (hJ : 2 ≤ J.card)
    (code : (ready.kummer n A.ref).Codes) :
    Identifies (kummerEval A D J ready n) (test A D J code) :=
  (comparison code h hJ (ready.admissible n)).of_iso
    (D.PW.mapIso (asIso (ready.inflateSel n A.ref)).symm)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
