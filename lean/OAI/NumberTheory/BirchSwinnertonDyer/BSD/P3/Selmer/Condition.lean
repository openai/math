module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Encoding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Selmer subgroup

Here we work on the ordinary cohomology side of the comparison. We define
Selmer by the cocycle description of H¹. We have an exact row
Sel → H¹ → ∏ H'¹, where H' is local cohomology with changed coefficients,
for any encodings of the given local conditions. Also record naturality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Raw Common

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {S : Finset Nat.Primes}

/-- Prescribed subgroup at each place over S (including archimedean). -/
structure Condition (r : Ref K) (M : FRep (GalS K S)) where
  U : (w : SPlace K S) → AddSubgroup (M.obj.loc r w).H1

namespace Condition

variable {M N : FRep (GalS K S)} {r : Ref K}
variable (u : Condition r M) (v : Condition r N)

/-- The corresponding Selmer subgroup of ordinary H¹. -/
def sel : AddSubgroup M.obj.H1 :=
  ⨅ w : SPlace K S, (u.U w).comap
    (M.obj.restH1 (GalS.loc S r w)).toAddMonoidHom

lemma mem_sel (x : M.obj.H1) :
    x ∈ u.sel ↔ ∀ w : SPlace K S, M.obj.restH1 (GalS.loc S r w) x ∈ u.U w :=
  AddSubgroup.mem_iInf

/-- Bundle Selmer as an abelian group. -/
abbrev selObj : ModuleCat ℤ := ModuleCat.of ℤ u.sel

/-- Local coefficient changes testing the conditions u. -/
abbrev Codes := (w : SPlace K S) →
    Encoding (M.res (GalS.loc S r w)) (u.U w)

def fromAdd {X Y : ModuleCat.{0} ℤ} (f : X →+ Y) : X ⟶ Y :=
  ModuleCat.ofHom {
    __ := f
    map_smul' n x := by
      simpa only [Int.cast_id] using! map_intCast_smul f ℤ ℤ n x
  }

/-- Inclusion of Selmer into H¹ of the global cochain complex. -/
def incl : u.selObj ⟶ M.obj.H 1 :=
  fromAdd <| M.obj.h1Equiv.symm.toLinearMap.toAddMonoidHom.comp u.sel.subtype

lemma incl_class (x : u.selObj) :
    M.obj.h1Equiv (u.incl x) = x.val :=
  M.obj.h1Equiv.apply_symm_apply x.val

instance : Mono u.incl :=
  (ModuleCat.mono_iff_injective _).mpr fun x y h =>
    Subtype.ext (by rw [← u.incl_class, h, u.incl_class])

section

variable (c : u.Codes)

/-- Localize a class and change coefficients. -/
def test (w : SPlace K S) : M.obj.H 1 ⟶ (c w).E.obj.H 1 :=
  M.obj.restH (GalS.loc S r w) 1 ≫ (c w).inc.hom.H 1

lemma test_class (w : SPlace K S) (x : M.obj.H 1) :
    u.test c w x = 0 ↔
      M.obj.restH1 (GalS.loc S r w) (M.obj.h1Equiv x) ∈ u.U w := by
  rw [← (c w).E.obj.h1Equiv.injective.eq_iff, map_zero, test,
    ConcreteCategory.comp_apply, CRep.h1Equiv_natural, CRep.h1Equiv_rest, (c w).test]

@[reassoc] lemma incl_test (w : SPlace K S) :
    u.incl ≫ u.test c w = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change (u.incl ≫ u.test c w) x = 0
  rw [ConcreteCategory.comp_apply, test_class, incl_class]
  exact (u.mem_sel x.val).mp x.property w

lemma exact_test :
    ExactPair u.incl (Pi.lift (u.test c)) := by
  have h : u.incl ≫ Pi.lift (u.test c) = 0 := Pi.hom_ext _ _ fun w => by
    rw [Category.assoc, Pi.lift_comp_π, zero_comp, incl_test]
  refine ⟨h, (ShortComplex.moduleCat_exact_iff _).mpr ?_⟩
  change ∀ x, Pi.lift (u.test c) x = 0 → ∃ y, u.incl y = x
  intro x hx
  have hm : M.obj.h1Equiv x ∈ u.sel := by
    rw [mem_sel]
    intro w
    rw [← test_class u c, ← Pi.lift_comp_π (u.test c) w,
      ConcreteCategory.comp_apply, hx, map_zero]
  exact ⟨⟨_, hm⟩, M.obj.h1Equiv.injective (u.incl_class _)⟩

end

/-- A coefficient morphism respects local conditions. -/
def Respects (f : M ⟶ N) : Prop :=
  ∀ w : SPlace K S, ∀ x ∈ u.U w, (f.hom.loc r w).H1 x ∈ v.U w

variable {u v} {f : M ⟶ N}

lemma Respects.sel (h : u.Respects v f) {x : M.obj.H1} (hx : x ∈ u.sel) :
    f.hom.H1 x ∈ v.sel := by
  rw [mem_sel] at hx ⊢
  intro w
  rw [← LinearMap.comp_apply, CRep.restH1_naturality, LinearMap.comp_apply]
  exact h w _ (hx w)

def Respects.push (h : u.Respects v f) : u.selObj ⟶ v.selObj :=
  fromAdd <| (f.hom.H1.toAddMonoidHom.comp u.sel.subtype).codRestrict v.sel
    (fun x => h.sel x.property)

lemma Respects.push_val (h : u.Respects v f) (x : u.selObj) :
    (h.push x).val = f.hom.H1 x.val := rfl

@[reassoc] lemma Respects.natural (h : u.Respects v f) :
    h.push ≫ v.incl = u.incl ≫ f.hom.H 1 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change (h.push ≫ v.incl) x = (u.incl ≫ f.hom.H 1) x
  apply N.obj.h1Equiv.injective
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, incl_class, h.push_val,
    CRep.h1Equiv_natural, incl_class]

lemma finite_sel (u : Condition r M) [Finite (M.obj.H 1)] :
    Finite u.selObj :=
  Finite.of_injective _ ((ModuleCat.mono_iff_injective u.incl).mp inferInstance)

def choose (u : Condition r M) (fin : ∀ w : SPlace K S, Finite ((M.obj.loc r w).H 1)) :
    u.Codes := fun w =>
  haveI := fin w
  haveI : Finite ((M.obj.loc r w).H1) :=
    Finite.of_equiv _ (M.obj.loc r w).h1Equiv.toEquiv
  Encoding.choose _ _

end Condition
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
