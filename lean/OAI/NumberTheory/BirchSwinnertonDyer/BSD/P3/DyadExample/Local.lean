module

public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatLift
public import Mathlib.NumberTheory.Padics.PadicIntegers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample

open Common _root_.CategoryTheory CategoryTheory Function

def p : Nat.Primes := ⟨2, Nat.prime_two⟩
lemma pval : p.val = 2 := rfl
abbrev S : Finset Nat.Primes := {p}
abbrev R := ℤ_[p]

lemma mem : p ∈ S := Finset.mem_singleton_self _

/-- Place over 2. -/
abbrev dy : SPlace ℚ S := SPlace.rat p mem

/-- The real place. -/
abbrev arch : SPlace ℚ S := SPlace.arch S

lemma distinct : arch ≠ dy :=
  fun e => by cases e

lemma either (v : SPlace ℚ S) : v = dy ∨ v = arch := by
  obtain ⟨_ | q,rfl⟩ := (SPlace.ratEquiv S).surjective v
  · exact .inr rfl
  obtain ⟨q,h⟩ := q
  cases Finset.mem_singleton.mp h
  exact .inl rfl

/-- Minkowski for ℚ. -/
private lemma mink (K : Type) [Field K] [NumberField K] [Places K]
    (h : FieldUnram ℚ K ∅) : Module.finrank ℚ K = 1 := by
  by_contra hn
  have hp : 0 < Module.finrank ℚ K := Module.finrank_pos
  have ht : 2 < |NumberField.discr K| := NumberField.abs_discr_gt_two (by omega)
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd
    (show (NumberField.discr K).natAbs ≠ 1 by rw [← Int.natCast_natAbs] at ht; omega)
  apply (not_dvd_discr_iff_ramificationIdx K ⟨q,hq⟩).mpr (fun v _ => h v (by simp))
  rw [← Int.dvd_natAbs]
  exact_mod_cast hd

private lemma mink_any (K : Type) [Field K] [NumberField K] [Places K] (a : Algebra ℚ K) :
    letI := a
    FieldUnram ℚ K ∅ → Module.finrank ℚ K = 1 := by
  rw [Subsingleton.elim a DivisionRing.toRatAlgebra]
  exact mink K

private lemma mink_gal (x : GalRam ℚ ∅) : x = 1 := by
  by_contra h
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_compl_singleton (show 1 ∈ ({x} : Set _)ᶜ from Ne.symm h)
  obtain ⟨K,_,_,_,a,i,hu,hr,-⟩ := GalRam.exists_extension U.toSubgroup U.isOpen
  have ht : U.toSubgroup = ⊤ := by
    rw [← Subgroup.index_eq_one, ← hr, GalRam.index_range_restrict i hu]
    exact mink_any K a hu
  exact hU (show x ∈ U.toSubgroup by simp [ht]) rfl

lemma mink_subgroup : GalRam.subgroup ℚ ∅ = ⊤ := by
  rw [← GalRam.proj_ker]
  exact top_le_iff.mp fun _ _ => mink_gal _

/-- A closed normal subgroup containing dyadic inertia is the whole group. -/
lemma dy_detect (r : Ref ℚ) (N : Subgroup (GalS ℚ S)) [N.Normal]
    (h : IsClosed (N : Set (GalS ℚ S)))
    (i : ∀ a ∈ localInertia (ratPlace p).Completion, GalS.loc S r dy a ∈ N) :
    N = ⊤ := by
  suffices GalRam.subgroup ℚ ∅ ≤ N.comap (GalS.proj ℚ S).toMonoidHom by
    rw [mink_subgroup] at this
    refine top_le_iff.mp (fun x _ => ?_)
    obtain ⟨x,rfl⟩ := GalRam.proj_surjective ℚ S x
    exact this (Subgroup.mem_top x)
  apply GalRam.subgroup_le (h.preimage (GalS.proj ℚ S).continuous)
  intro v _
  by_cases hv : v.p ∈ (S : Set _)
  · have h' : v = ratPlace p := Finset.mem_singleton.mp hv
    subst v
    rintro _ ⟨a,ha,rfl⟩
    change GalS.proj ℚ S ((Ref.canon ℚ).loc dy a) ∈ N
    rw [r.loc_eq_conj, map_mul, map_mul, map_inv]
    exact (inferInstance : N.Normal).conj_mem _ (i a ha) _
  · intro a ha
    have : GalS.proj ℚ S a = 1 := GalRam.inertia_proj v hv ha
    change GalS.proj ℚ S a ∈ N
    rw [this]
    exact N.one_mem

section

variable {G G' : Type} [Group G] [TopologicalSpace G]
  [Group G'] [TopologicalSpace G'] {M : CRep R G}

/-- Trivial action. -/
def Triv (M : CRep R G) : Prop :=
  ∀ g, M.ρ g = 1

variable (t : Triv M)

lemma Triv.res (φ : G' →ₜ* G) (t : Triv M) : Triv (M.res φ) :=
  fun g => t (φ g)

variable [IsTopologicalGroup G] [IsTopologicalGroup G']

/-- H⁰ for trivial coefficients. -/
def Triv.constant (t : Triv M) : M.H 0 ≃ₗ[R] M :=
  M.h0Equiv.trans {
    toFun x := x
    invFun x := ⟨x,fun g => by rw [t g]; rfl⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

include t

lemma Triv.bijective_rest_zero (φ : G' →ₜ* G) : Bijective (M.restH φ 0) := by
  let c := (t.res φ).constant
  have h : c ∘ (M.restH φ 0) = t.constant := funext fun x =>
    congrArg Subtype.val (CRep.h0Equiv_rest φ x)
  exact (Bijective.of_comp_iff' c.bijective _).mp (by rw [h]; exact t.constant.bijective)

lemma Triv.bijective_cls : Bijective M.cls1 := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz
    obtain ⟨x,rfl⟩ := (M.cls1_eq_zero_iff _).mp hz
    exact CRep.Z1.ext fun g => by rw [CRep.coboundary_apply, t g]; exact sub_self _
  · exact M.h1Equiv.symm.surjective.comp CRep.H1.mk_surjective

/-- H¹ as continuous characters (Z¹ = continuous characters here). -/
def Triv.char : M.H 1 ≃ₗ[R] M.Z1 :=
  (LinearEquiv.ofBijective _ t.bijective_cls).symm

lemma Triv.char_cls (z : M.Z1) : t.char (M.cls1 z) = z :=
  t.char.apply_symm_apply z

lemma Triv.char_rest (φ : G' →ₜ* G) (x : M.H 1) (a : G') :
    (t.res φ).char (M.restH φ 1 x) a = t.char x (φ a) := by
  obtain ⟨z,rfl⟩ := t.bijective_cls.surjective x
  have h : M.restH φ 1 (M.cls1 z) = (M.res φ).cls1 (M.restZ1 φ z) := by
    apply (M.res φ).h1Equiv.injective
    rw [CRep.h1Equiv_rest, CRep.h1Equiv_cls1, CRep.h1Equiv_cls1]
    rfl
  rw [h, char_cls, char_cls]
  rfl

end

lemma map_cls {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M M' : CRep R G} (f : M ⟶ M') (z : M.Z1) :
    f.H 1 (M.cls1 z) = M'.cls1 (f.Z1 z) := by
  apply M'.h1Equiv.injective
  rw [CRep.h1Equiv_natural, CRep.h1Equiv_cls1, CRep.h1Equiv_cls1]
  rfl

namespace Triv

variable {M : CRep R (GalS ℚ S)} (t : Triv M) (r : Ref ℚ)

include t

lemma loc (v : Place ℚ) : Triv (M.loc r v) := t.res _

/-- Unramified character at 2. -/
def Unram (y : (M.loc r dy).H 1) : Prop :=
  ∀ a ∈ localInertia (ratPlace p).Completion, (t.loc r dy).char y a = 0

lemma unram_zero : t.Unram r 0 :=
  fun _ _ => by rw [map_zero]; rfl

lemma vanish [T2Space M] (x : M.H 1)
    (h : t.Unram r (M.locAtH r dy 1 x)) : x = 0 := by
  have top : (t.char x).ker = ⊤ :=
    dy_detect r _ (t.char x).isClosed_ker (fun a ha =>
      ⟨t _, (t.char_rest _ x a).symm.trans (h a ha)⟩)
  apply t.char.injective
  rw [map_zero]
  exact CRep.Z1.ext fun g => (show g ∈ (t.char x).ker by rw [top]; trivial).2

omit t

private lemma here (v : SPlace ℚ S) (i : ℤ) (x : (M.loc r v).H i) :
    M.localProj r v i (M.localIncl r v i x) = x :=
  ConcreteCategory.congr_hom (M.localIncl_proj r v i) x

private lemma there {v w : SPlace ℚ S} (h : v ≠ w) (i : ℤ) (x : (M.loc r v).H i) :
    M.localProj r w i (M.localIncl r v i x) = 0 :=
  ConcreteCategory.congr_hom (M.localIncl_proj_ne r h i) x

private lemma both (v : SPlace ℚ S) (i : ℤ) (x : M.H i) :
    M.localProj r v i (M.locH r i x) = M.locAtH r v i x :=
  M.localHEquiv_locH r i x v

include t

/-- Local constants at ∞ compute degree one. -/
lemma constants [T2Space M] : Bijective (M.toCompactAt r arch 0) := by
  have b : Bijective (M.locAtH r dy 0) := t.bijective_rest_zero _
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,e⟩ := ((M.loc_exact₃ r 0).ex (M.localIncl r arch 0 x)).mp hx
    have yz : y = 0 := b.injective (by rw [map_zero, ← both, e, there _ distinct])
    rw [← here r arch 0 x, ← e, yz, map_zero, map_zero]
  · intro y
    have hy : M.fromCompact r 1 y = 0 :=
      t.vanish r _ (by
        rw [← both, (M.loc_exact₂ r 1).ex.apply_apply_eq_zero, map_zero]
        exact t.unram_zero r)
    obtain ⟨x,rfl⟩ := ((M.loc_exact₁ r 0).ex y).mp hy
    obtain ⟨z,e⟩ := b.surjective (M.localProj r dy 0 x)
    let a := M.localProj r arch 0 (x - M.locH r 0 z)
    have ha : M.localIncl r arch 0 a = x - M.locH r 0 z := by
      apply M.localH_ext r
      intro v
      rcases either v with rfl|rfl
      · rw [there _ distinct, map_sub, both, e, sub_self]
      · exact here r _ _ _
    refine ⟨a,?_⟩
    change M.toCompact r 0 (M.localIncl r arch 0 a) = _
    rw [ha, map_sub, (M.loc_exact₃ r 0).ex.apply_apply_eq_zero, sub_zero]

lemma independent [T2Space M]
    {y : (M.loc r dy).H 1} (h : t.Unram r y) (z : (M.loc r arch).H 1)
    (e : M.toCompactAt r dy 1 y + M.toCompactAt r arch 1 z = 0) :
    y = 0 ∧ z = 0 := by
  obtain ⟨x,hx⟩ := ((M.loc_exact₃ r 1).ex (M.localIncl r dy 1 y + M.localIncl r arch 1 z)).mp
    (by rw [map_add]; exact e)
  have ey : M.locAtH r dy 1 x = y := by
    rw [← both, hx, map_add, here, there _ distinct, add_zero]
  have ez : M.locAtH r arch 1 x = z := by
    rw [← both, hx, map_add, here, there _ distinct.symm, zero_add]
  rw [← ey, ← ez, t.vanish r x (ey.symm ▸ h), map_zero, map_zero]
  exact ⟨rfl,rfl⟩

end Triv

local instance : TotallyDisconnectedSpace (Multiplicative R) :=
  inferInstanceAs (TotallyDisconnectedSpace R)

/-- Projection of unramified degree to ℤ₂. -/
def power : GalAbs (ratPlace p).Completion →ₜ* Multiplicative R :=
  (ZHat.lift (Multiplicative.ofAdd (1 : R))).comp (localDegreeMap _)
private lemma power_apply (a) : power a =
    ZHat.lift (Multiplicative.ofAdd (1 : R)) (localDegreeMap (ratPlace p).Completion a) := rfl

namespace Triv

variable {M : CRep R (GalS ℚ S)} [ContinuousSMul R M] (t : Triv M) (r : Ref ℚ)

/-- Unramified character of prescribed value on arithmetic Frobenius. -/
def frobCharacter (t : Triv M) (r : Ref ℚ) : M →ₗ[R] (M.loc r dy).Z1 where
  toFun x := .mk (fun a => (power a).toAdd • x)
    ((show Continuous (fun a => (power a).toAdd) from power.continuous).smul
      (continuous_const (y := x)))
    (fun a b => by rw [map_mul, toAdd_mul, add_smul, t.loc r dy a]; rfl)
  map_add' x y := CRep.Z1.ext fun a => smul_add (power a).toAdd x y
  map_smul' r x := CRep.Z1.ext fun a => smul_comm (power a).toAdd r x

def frobClass : M →ₗ[R] (M.loc r dy).H 1 :=
  (M.loc r dy).cls1.comp (t.frobCharacter r)

lemma char_frobClass (x : M) (a) :
    (t.loc r dy).char (t.frobClass r x) a = (power a).toAdd • x := by
  rw [frobClass, LinearMap.comp_apply, char_cls]
  rfl

lemma frobClass_unram (x : M) : t.Unram r (t.frobClass r x) := by
  intro a ha
  rw [char_frobClass, power_apply,
    localDegreeMap_eq_one_iff.mpr ha, map_one, toAdd_one, zero_smul]

lemma frobClass_frob (x : M) :
    (t.loc r dy).char (t.frobClass r x) (localFrob (ratPlace p).Completion) = x := by
  rw [char_frobClass, power_apply,
    localDegreeMap_frob, ZHat.lift_gen, toAdd_ofAdd, one_smul]

lemma unram_iff [T2Space M] (y : (M.loc r dy).H 1) :
    t.Unram r y ↔ ∃ x, t.frobClass r x = y := by
  refine ⟨fun h => ?_, by rintro ⟨x,rfl⟩; exact t.frobClass_unram r x⟩
  let F := (ratPlace p).Completion
  use (t.loc r dy).char y (localFrob F)
  apply (t.loc r dy).char.injective
  apply CRep.Z1.ext
  intro a
  have : T2Space (M.loc r dy) := inferInstanceAs (T2Space M)
  refine GalAbs.local_induction (F := F) a
    (fun _ h' => (t.frobClass_unram r _ _ h').trans (h _ h').symm) (t.frobClass_frob r _)
    ?_ (isClosed_eq (CRep.Z1.continuous _) (CRep.Z1.continuous _))
  intro a b ha hb
  rw [CRep.Z1.mul, CRep.Z1.mul, ha, hb]

/-- The degree-two candidate basis. -/
def pair : M × (M.loc r arch).H 1 →ₗ[R] M.Hc r 2 :=
  LinearMap.coprod ((M.toCompactAt r dy 1).hom.comp (t.frobClass r))
    (M.toCompactAt r arch 1).hom

lemma pair_apply (x : M) (y) : t.pair r (x,y) =
    M.toCompactAt r dy 1 (t.frobClass r x) + M.toCompactAt r arch 1 y := rfl

lemma pair_injective [T2Space M] : Injective (t.pair r) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := t.independent r (t.frobClass_unram r x) y h
  rw [hy, ← t.frobClass_frob r x, hx, map_zero]
  rfl

variable {N : CRep R (GalS ℚ S)} [ContinuousSMul R N]

lemma map_frobClass (u : Triv N) (f : M ⟶ N) (x : M) :
    (f.loc r dy).H 1 (t.frobClass r x) = u.frobClass r (f x) := by
  rw [frobClass, frobClass, LinearMap.comp_apply, map_cls, LinearMap.comp_apply]
  exact congrArg _ (CRep.Z1.ext fun a => f.hom.map_smul (power a).toAdd x)

lemma map_pair (u : Triv N) (f : M ⟶ N) (x : M) (y) :
    f.Hc r (1+1) (t.pair r (x,y)) = u.pair r (f x,(f.loc r arch).H 1 y) := by
  rw [pair_apply, pair_apply, map_add, ← t.map_frobClass r u f]
  exact congrArg₂ _ (ConcreteCategory.congr_hom (CRep.toCompactAt_naturality r f dy 1).symm _)
    (ConcreteCategory.congr_hom (CRep.toCompactAt_naturality r f arch 1).symm _)

end Triv
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample
