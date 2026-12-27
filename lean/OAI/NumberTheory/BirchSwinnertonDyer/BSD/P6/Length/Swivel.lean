module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.TallyProof

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Roster
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuned
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CochainAb

/-!
# Reading patch models as presentations of anchored cocycles

Also reading H² and shortfall on packet products.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Patch Common Function
open Nat (Primes)

variable {S : Finset Primes} {R : Type} [CommRing R]

section swivel
variable (M : CRep R (GalS ℚ S))

local notation "π" => GalS.proj ℚ S

variable {J ι O A : Type} [Finite J] [Fintype ι] [DecidableEq ι]
    [CommRing O] [TopologicalSpace O] [Tight O] [Algebra R O]
    [AddCommGroup A] [Module O A] [Module R A] [IsScalarTower R O A]
    [TopologicalSpace R] [Tight R] [TopologicalSpace A]
    [Module.Finite O A] [IsModuleTopology O A] [IsModuleTopology R A]
    [Module.Finite R M] [IsModuleTopology R M]
    {ρ : J → RepMat Γ ι O} {P : J → Screen O (Γ × ι)}
    (e : M ≃ₗ[R] (J → ι → A))

/-- A model identifies the space of anchored cocycles over finite type modules.
Product form, allowing finite restriction of scalars. -/
theorem swivel
    (model : ∀ j, Model S (ρ j) (P j))
    (eqv : ∀ g x j, e (M.ρ (π g) x) j = act (ρ j g) (e x j)) :
    ∃ F : M.Pr ≃ₗ[R] (∀ j, (P j).space A), ∀ z j g i,
      (F z j).val (g,i) = e (z.val (π g)) j i := by
  have := Tight.t2_module R M
  have := _root_.IsModuleTopology.isTopologicalAddGroup R A
  have ce := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have cs := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let f : M.Pr →ₗ[R] (∀ j, (P j).space A) := {
    toFun z j := ⟨uncurry (fun g => e (z.val (π g)) j), ((model j).rel _).mpr (by
      obtain ⟨⟨c,l⟩,a⟩ := (M.mem_Pr _).mp z.property
      constructor
      · intro g g'
        beta_reduce
        rw [map_mul, l, map_add, Pi.add_apply, eqv]
      · exact (continuous_apply j).comp (ce.comp (c.comp (π).continuous))
      · intro q hq g hg
        have zo : z.val 1 = 0 := CRep.Z1.one (M := M) ⟨_,z.property.1⟩
        beta_reduce
        rw [proj_quiet q hq g hg, zo, map_zero, Pi.zero_apply]
      · rw [a, map_zero, Pi.zero_apply])⟩
    map_add' z z' := funext fun j => Subtype.ext (funext fun _ =>
      congrFun (congrFun (map_add e _ _) j) _)
    map_smul' r z := funext fun j => Subtype.ext (funext fun _ =>
      congrFun (congrFun (map_smul e _ _) j) _) }
  suffices Bijective f by exact ⟨.ofBijective f this, fun _ _ _ _ => rfl⟩
  constructor
  · intro z z' h
    refine Subtype.ext (funext fun σ => ?_)
    obtain ⟨g,rfl⟩ := GalRam.proj_surjective _ _ σ
    exact e.injective (funext fun j => funext fun i =>
      congrArg (fun x : (P j).space A => x.val (g,i)) (congrFun h j))
  · intro t
    let X := fun g j => curry (t j).val g
    have rel (j) : Relative S (ρ j) (fun g => X g j) := ((model j).rel _).mp (t j).property
    obtain ⟨z,hz⟩ := descend M (fun g => e.symm (X g))
      (cs.comp (continuous_pi fun j => (rel j).continuous))
      (fun g g' => e.injective (funext fun j => by
        rw [map_add, Pi.add_apply, eqv, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
        exact (rel j).law ..))
      (fun q hq g hg => (congrArg e.symm (funext fun j => (rel j).quiet q hq g hg)).trans (map_zero _))
      ((congrArg e.symm (funext fun j => (rel j).arch)).trans (map_zero _))
    refine ⟨z, funext fun j => Subtype.ext (funext fun ⟨g,i⟩ => ?_)⟩
    change e (z.val (π g)) j i = X g j i
    rw [hz, e.apply_symm_apply]

end swivel

variable {p : Primes} {J ι O : Type} [Fintype J] [Fintype ι] [DecidableEq ι]
    [CommRing O] [Algebra ℤ_[p] O]
    (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]
    {ρ : J → RepMat Γ ι O} {P : J → Screen O (Γ × ι)}
    (model : ∀ j, Model S (ρ j) (P j))
    (e : M ≃ₗ[ℤ_[p]] (J → ι → O))
    (eqv : ∀ g x j, e (M.ρ (GalS.proj ℚ S g) x) j = act (ρ j g) (e x j))

local notation "π" => GalS.proj ℚ S
local notation "Z" => ℤ_[p]

include e eqv
include model

variable [TopologicalSpace O] [Tight O]
    [Module.Finite ℤ_[p] O] [Module.Free ℤ_[p] O]
    [Module.Finite ℤ_[p] M]

open Module (finrank)

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem ok_swivel :
    M.PrOK ↔ ∀ j, finrank O ((P j).space O) = Fintype.card ι := by
  have : ContinuousSMul Z O := Tight.continuousSMul
  have := Tight.isModuleTopology Z O
  obtain ⟨F,_⟩ := swivel M e model eqv
  have : ∀ i, Module.Free O ((P i).space O) := fun _ => inferInstance
  rw [CRep.PrOK, e.finrank_eq, F.finrank_eq,
    ← Module.finrank_mul_finrank Z O, ← Module.finrank_mul_finrank Z O (J → ι → O),
    mul_right_inj' Module.finrank_pos.ne',
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, Module.finrank_pi, eq_comm,
    Finset.sum_eq_sum_iff_of_le (fun j _ => (P j).le_finrank (model j).size)]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun _ => eq_comm

end BSD.P6.Length

namespace BSD.P6.Length

open Common Patch Function
open Nat (Primes)

open _root_.CategoryTheory CategoryTheory

variable {S : Finset Primes} {p : Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Second cohomology from the finite free model. -/
theorem rosterDefect
    {R : Type} [CommRing R] [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
    {ρ : RepMat Γ ι R} {P : Screen R (Γ × ι)}
    (h : Ready S ρ)
    (A : Type) [AddCommGroup A] [Module R A]
    [TopologicalSpace A] [IsModuleTopology R A] [Module.Finite R A]
    (m : Model S ρ P) (hp : p ∈ S) :
    Nonempty ((roster h A).plusH 2 ≃ₗ[R] P.Defect A) := by
  obtain ⟨w⟩ := Tuning.tune h hp m
  exact ⟨(Cok.equiv (f:=actL A P.D)
    (w.exact_klass (Tuning.box R A)) (w.onto_klass _)).symm⟩

private theorem forget {R : Type} [CommRing R] (M : CRep R (GalS ℚ S)) :
    Nonempty (M.ab.plusH 2 ≃ M.plusH 2) := by
  let α := GalS.loc S (Ref.canon ℚ) (Place.infinite ratInf)
  let f : M.ab.plusComplex ⟶ (CRep.forgetComplex R).obj M.plusComplex :=
    CochainComplex.mappingFiber.map _ _ _ _ (M.cochainsAb_rest α).symm ≫
      inv (CochainComplex.mappingFiber.comm (SharedCat.forgetAb R) _)
  have : IsIso f := by unfold f; infer_instance
  exact ⟨(CRep.forgetHIso f 2).toLinearEquiv.toEquiv⟩

variable {J : Type} [Fintype J]

private theorem project {C : Type*} [Category* C] [Preadditive C] {M : C} {N : J → C}
    (pr : ∀ j, M ⟶ N j) (inl : ∀ j, N j ⟶ M)
    (ext : ∀ a b : M ⟶ M, (∀ j, a ≫ pr j = b ≫ pr j) → a = b)
    (diag : ∀ j, inl j ≫ pr j = 𝟙 _)
    (off : ∀ j k, j ≠ k → inl j ≫ pr k = 0)
    (F : C ⥤ ModuleCat ℤ) [F.Additive] :
    Nonempty (F.obj M ≃ (∀ j, F.obj (N j))) := by
  have one : ∑ j, pr j ≫ inl j = 𝟙 _ := ext _ _ fun k => by
    rw [Preadditive.sum_comp,Fintype.sum_eq_single k, Category.assoc,diag,
      Category.comp_id,Category.id_comp]
    intro j ne; rw [Category.assoc, off j k ne, Limits.comp_zero]
  refine ⟨⟨fun x j => F.map (pr j) x, fun x => ∑ j, F.map (inl j) (x j), ?_,?_⟩⟩
  · intro x
    let e : (F.obj M ⟶ F.obj M) →+ F.obj M :=
      ⟨⟨fun f => f x, rfl⟩,fun _ _ => rfl⟩
    change ∑ j, e (F.map (pr j) ≫ F.map (inl j)) = x
    simp_rw [← F.map_comp]
    rw [← map_sum, ← F.map_sum, one, F.map_id]
    rfl
  · intro y
    funext k
    beta_reduce
    rw [map_sum,Fintype.sum_eq_single k, ← ConcreteCategory.comp_apply, ← F.map_comp,
      diag,F.map_id]
    · rfl
    · intro j ne
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, off j k ne, F.map_zero]; rfl

variable {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    [TopologicalSpace O] [Tight O] [Module.Finite ℤ_[p] O]
    (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]
    {ρ : J → RepMat Γ ι O} {P : J → Screen O (Γ × ι)}
    (model : ∀ j, Model S (ρ j) (P j))
    (e : M ≃ₗ[ℤ_[p]] (J → ι → O))
    (eqv : ∀ g x j, e (M.ρ (GalS.proj ℚ S g) x) j = act (ρ j g) (e x j))
include e eqv

local notation "Z" => ℤ_[p]

omit [Fintype J] [Module.Finite ℤ_[p] O] in
private theorem ready_part (j) : Ready S (ρ j) := by
  have : ContinuousSMul Z O := Tight.continuousSMul
  let v (k) := e.symm (fun _ => Pi.single k 1)
  have obs g i k : ρ j g i k = e (M.ρ (GalS.proj ℚ S g) (v k)) j i := by
    rw [eqv,act_apply, e.apply_symm_apply,bill_single,smul_eq_mul,mul_one]
  constructor
  · have c := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    refine continuous_matrix fun i k => ?_
    simp_rw [obs]
    exact (continuous_apply i).comp ((continuous_apply j).comp
      (c.comp (M.cont.comp ((GalS.proj ℚ S).continuous.prodMk continuous_const))))
  · intro q hq g hg
    rw [← map_one (ρ j)]
    exact Matrix.ext fun i k => by rw [obs,obs,map_one,proj_quiet q hq g hg]

include model

theorem defect_packet (hp : p ∈ S) :
    Nonempty (M.plusH 2 ≃ (∀ j, (P j).Defect O)) := by
  classical
  have : ContinuousSMul Z O := Tight.continuousSMul
  have := Tight.isModuleTopology Z O
  let h := ready_part M e eqv
  let N (j) := roster (h j) O
  let f (j) := (LinearMap.proj j).comp e.toLinearMap
  let g (j) := e.symm.toLinearMap.comp (LinearMap.single _ _ j)
  let pr (j) : M.ab ⟶ (N j).ab := {
    hom := (f j).restrictScalars ℤ
    comm σ x := by
      obtain ⟨a,rfl⟩ := GalRam.proj_surjective _ _ σ
      exact eqv ..
    cont := IsModuleTopology.continuous_of_linearMap (f j) }
  let pl (j) : (N j).ab ⟶ M.ab := {
    hom := (g j).restrictScalars ℤ
    comm σ x := by
      obtain ⟨a,rfl⟩ := GalRam.proj_surjective _ _ σ
      refine e.injective (funext fun k => ?_)
      change e (e.symm (Pi.single j (act (ρ j a) x))) k =
        e (M.ρ (GalS.proj ℚ S a) (e.symm (Pi.single j x))) k
      rw [eqv,e.apply_symm_apply,e.apply_symm_apply]
      obtain rfl|ne := eq_or_ne k j
      · rw [Pi.single_eq_same,Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne ne,Pi.single_eq_of_ne ne,act_zero]
    cont := IsModuleTopology.continuous_of_linearMap (g j) }
  refine (project pr pl ?_ ?_ ?_ (CRep.plusHFunctor ℤ S 2)).elim (fun w =>
    ⟨(forget M).some.symm.trans (w.trans (Equiv.piCongrRight (fun j =>
      (forget (N j)).some.trans (rosterDefect (h j) O (model j) hp).some.toEquiv)))⟩)
  · intro a b eq
    exact CRep.hom_ext fun x => e.injective (funext fun j =>
      congrArg (fun t => t x) (eq j))
  · intro j
    exact CRep.hom_ext fun x => (congrFun (e.apply_symm_apply (Pi.single j x)) j).trans
      (Pi.single_eq_same ..)
  · intro j k ne
    exact CRep.hom_ext fun x => (congrFun (e.apply_symm_apply (Pi.single j x)) k).trans
      (Pi.single_eq_of_ne ne.symm ..)

theorem shortfall [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] M]
    [IsDomain O] [IsDiscreteValuationRing O] (hp : p ∈ S) (ok : M.PrOK) :
    M.shortfall = ∑ j, alog p ((P j).Defect O) := by
  have h := (ok_swivel M model e eqv).mp ok
  have : ∀ j, Finite ((P j).Defect O) := fun j =>
    (finite_length_z p _).mpr ((P j).defect_short ℤ_[p] (model j).size
      (((P j).volume_finrank (model j).size).mpr (h j)))
  obtain ⟨w⟩ := defect_packet M model e eqv hp
  exact (alog_congr p w).trans (alog_pi ..)

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
