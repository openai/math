module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import Mathlib.Data.ZMod.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
open CategoryTheory CategoryTheory.Limits Raw Common

variable {G : Type} [Group G] [TopologicalSpace G]

/-- An inclusion into a larger discrete finite coefficient group, killing
precisely the classes in U. -/
structure Encoding (M : FRep G) (U : AddSubgroup M.obj.H1) where
  E : FRep G
  inc : M ⟶ E
  injective : Function.Injective inc.hom
  test (x : M.obj.H1) : inc.hom.H1 x = 0 ↔ x ∈ U

namespace Encoding
open CRep

section construction

variable (M : FRep G) {X : Type} [AddCommGroup X]
variable (c : X →+ M.obj.Z1)

def spin (g : G) : M.obj × X →+ M.obj × X where
  toFun p := (M.obj.ρ g p.1 + c p.2 g, p.2)
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Z1.add_apply, Prod.mk_add_mk]
    rw [add_add_add_comm]

def spinLin (g : G) : Module.End ℤ (M.obj × X) where
  __ := spin M c g
  map_smul' z a := by
    simpa only [Int.cast_id, id_eq] using! map_intCast_smul (spin M c g) ℤ ℤ z a

lemma spinLin_apply (g : G) (p : M.obj × X) :
    spinLin M c g p = (M.obj.ρ g p.1 + c p.2 g, p.2) := rfl

variable [TopologicalSpace X] [DiscreteTopology X]

/-- Extension with off-diagonal action given by c. -/
def extension : CRep ℤ G :=
  CRep.of (W := M.obj × X) {
    toFun := spinLin M c
    map_one' := LinearMap.ext fun p => by simp [spinLin_apply]
    map_mul' g h := LinearMap.ext fun p => by
      simp only [spinLin_apply, map_mul, Module.End.mul_apply, map_add, Z1.mul]
      rw [← add_assoc, add_right_comm]
  } (continuous_prod_of_discrete_right.2 fun p =>
    ((CRep.continuous_ρ continuous_id (continuous_const (y := p.1))).add
      (c p.2).continuous).prodMk (continuous_const (y := p.2)))

instance [Finite X] : Finite (extension M c) :=
  (inferInstance : Finite (M.obj × X))

instance : DiscreteTopology (extension M c) :=
  (inferInstance : DiscreteTopology (M.obj × X))

/-- Inclusion into the extension, as left summand. -/
def extensionInc : M.obj ⟶ extension M c :=
  Hom.ofAdd (AddMonoidHom.inl ..)
    (fun g a => by
      change (_, 0) = (M.obj.ρ g a + c 0 g, 0)
      simp)
    continuous_of_discreteTopology

lemma extensionInc_injective : Function.Injective (extensionInc M c) :=
  fun _ _ h => congrArg (Prod.fst (α := M.obj) (β := X)) h

lemma extensionInc_Z1_injective : Function.Injective (extensionInc M c).Z1 :=
  fun _ _ h => Z1.ext fun g =>
    extensionInc_injective M c (DFunLike.congr_fun h g)

/-- Lifting `t` through the extension: its boundary is the cocycle
`c t` up to coboundary. -/
lemma extension_coboundary (a : M.obj) (t : X) :
    (extension M c).coboundary (a, t) =
      (extensionInc M c).Z1 (M.obj.coboundary a + c t) := by
  apply Z1.ext
  intro g
  rw [coboundary_apply, Hom.Z1_apply, Z1.add_apply, coboundary_apply]
  change (M.obj.ρ g a + c t g, t) - (a, t) = (_, 0)
  rw [Prod.mk_sub_mk, sub_self, add_sub_right_comm]

lemma extensionInc_kernel (x : M.obj.H1) :
    (extensionInc M c).H1 x = 0 ↔ ∃ t, x = H1.mk (c t) := by
  cases x with
  | mk z =>
    rw [Hom.H1_mk, H1.mk_eq_zero_iff]
    constructor
    · rintro ⟨⟨a, t⟩, h⟩
      rw [extension_coboundary] at h
      exact ⟨t, (H1.mk_eq_mk_iff _ _).mpr
        ⟨a, eq_sub_iff_add_eq.mpr (extensionInc_Z1_injective M c h)⟩⟩
    · rintro ⟨t, h⟩
      obtain ⟨a, ha⟩ := (H1.mk_eq_mk_iff _ _).mp h
      exact ⟨(a,t), by rw [extension_coboundary, ha, sub_add_cancel]⟩

def boundaryRange : AddSubgroup M.obj.H1 :=
  (H1.mk.toAddMonoidHom.comp c).range

/-- Encoding using any surjective list of classes in the subgroup. -/
def of_columns [Finite X] (U : AddSubgroup M.obj.H1)
    (h : boundaryRange M c = U) : Encoding M U where
  E := FRep.of (extension M c)
  inc := ⟨extensionInc M c⟩
  injective := extensionInc_injective M c
  test x := by
    change (extensionInc M c).H1 x = 0 ↔ _
    rw [extensionInc_kernel, ← h, boundaryRange, AddMonoidHom.mem_range]
    exact exists_congr (fun _ => eq_comm)

end construction

section generators

def multiples (e : ℕ) {A : Type} [AddCommGroup A] (x : A) (hx : e • x = 0) :
    ZMod e →+ A :=
  ZMod.lift e ⟨zmultiplesHom _ x, by rw [zmultiplesHom_apply, natCast_zsmul, hx]⟩

lemma multiples_cast (e : ℕ) {A : Type} [AddCommGroup A] (x : A)
    (hx : e • x = 0) (n : ℤ) :
    multiples e x hx n = n • x :=
  ZMod.lift_coe e _ n

variable (M : FRep G) {e : ℕ} (he : ∀ a : M.obj, e • a = 0)
variable {I : Type} [Fintype I] (z : I → M.obj.Z1)

include he in
omit [Fintype I] in
lemma kills (i : I) : e • z i = 0 :=
  Z1.ext fun g => he (z i g)

def columns : (I → ZMod e) →+ M.obj.Z1 :=
  .mk' (fun t => ∑ i, multiples e (z i) (kills M he z i) (t i)) (by
    intros; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib])

lemma columns_apply (t : I → ZMod e) :
    columns M he z t = ∑ i, multiples e (z i) (kills M he z i) (t i) := rfl

lemma columns_single [DecidableEq I] (i : I) :
    columns M he z (Pi.single i 1) = z i := by
  rw [columns_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, ← Int.cast_one (R := ZMod e), multiples_cast, one_zsmul]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, map_zero]

lemma range_columns :
    boundaryRange M (columns M he z) =
      AddSubgroup.closure (Set.range fun i => H1.mk (z i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    change H1.mk (columns M he z t) ∈ _
    rw [columns_apply, map_sum]
    refine AddSubgroup.sum_mem _ (fun i _ => ?_)
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (t i)
    rw [← hn, multiples_cast, map_zsmul]
    apply AddSubgroup.zsmul_mem
    apply AddSubgroup.subset_closure
    exact ⟨i, rfl⟩
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, congrArg H1.mk (columns_single M he z i)⟩

def of_generators [NeZero e] (U : AddSubgroup M.obj.H1)
    (hz : AddSubgroup.closure (Set.range fun i => H1.mk (z i)) = U) : Encoding M U :=
  letI : TopologicalSpace (I → ZMod e) := ⊥
  letI : DiscreteTopology (I → ZMod e) := ⟨rfl⟩
  of_columns M (columns M he z) U ((range_columns M he z).trans hz)

end generators

/-- Every finite subgroup can be encoded. Take as generators all the elements. -/
def choose (M : FRep G) (U : AddSubgroup M.obj.H1) [Finite U] : Encoding M U :=
  letI := Fintype.ofFinite U
  let z (i : U) := (H1.mk_surjective i.val).choose
  haveI : NeZero (Nat.card M.obj) := ⟨Nat.card_pos.ne'⟩
  of_generators M (fun _ => card_nsmul_eq_zero') z U (by
    have hr : (fun i => H1.mk (z i)) = (Subtype.val : U → M.obj.H1) :=
      funext fun i => (H1.mk_surjective i.val).choose_spec
    rw [hr, Subtype.range_coe, U.closure_eq])

end Encoding
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer
