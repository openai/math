module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round.Dial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Short splitting fields, with a ramification application
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
open CategoryTheory Common CRep
open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Places K]
    [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

omit [Places K] in
lemma short {M : CRep ℤ (GalAbs K)} [Finite M] [DiscreteTopology M] (x : M.H1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E),
      Module.finrank K E ≤ Nat.card M ∧ pull i M x = 0 := by
  obtain ⟨x,rfl⟩ := H1.mk_surjective x
  let S : Subgroup (GalAbs K) := {
    carrier := x ⁻¹' {0}
    one_mem' := x.one
    mul_mem' := by
      intro a b (ha : x a = 0) (hb : x b = 0)
      change x _ = 0
      rw [Z1.mul,ha,hb,map_zero,zero_add]
    inv_mem' := by
      intro a (ha : x a = 0)
      change x _ = 0
      rw [Z1.inv,ha,map_zero,neg_zero]
  }
  have hS : IsOpen (S : Set (GalAbs K)) := (isOpen_discrete {0}).preimage x.continuous
  let E := IntermediateField.fixedField S
  have : FiniteDimensional K E := GalAbs.finite_fixedField S hS
  have := NumberField.of_module_finite K E
  obtain ⟨i,hi⟩ := GalAbs.embedding_surjective E.val
  have e : (GalAbs.restrict i).range = S := by
    rw [GalAbs.range_restrict, hi, IntermediateField.fieldRange_val]
    exact GalAbs.fixingSubgroup_fixedField S hS
  refine ⟨E,_,this,_,i,?_,?_⟩
  · rw [← GalAbs.index_range_restrict i, e]
    refine Nat.card_le_card_of_injective (fun a => x a.out) ?_
    intro a b (h : x a.out = x b.out)
    rw [← a.out_eq,← b.out_eq]
    apply QuotientGroup.eq.mpr
    change x _ = 0
    rw [Z1.mul, Z1.inv,h, neg_add_cancel]
  rw [pull, restH1_mk, ← map_zero H1.mk]
  apply congrArg H1.mk
  ext σ
  exact show GalAbs.restrict i σ ∈ S by rw [← e]; exact ⟨_,rfl⟩

variable (K) in
abbrev ramBelow (w : FPlace L) : ℕ :=
  letI := (pl w).completionAlg (show (pl w).below K = pl (w.below K) from rfl)
  localRam (pl (w.below K)).Completion (pl w).Completion

lemma sink (n : ℕ) [NeZero n] (s : Set (FPlace K)) (hs : s.Finite)
    (hn : ∀ v ∈ s, ‖(n : (pl v).Completion)‖ = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (_ : Places E) (_ : AlgebraicClosure K →ₐ[K] AlgebraicClosure E),
      Module.finrank K E ≤ n ∧ ∀ w : FPlace E, w.below K ∈ s → n ∣ ramBelow K w := by
  have : Finite s := hs
  choose π hπ using fun v : FPlace K => orderVal_surjective (F := (pl v).Completion) 1
  obtain ⟨x,hx⟩ := muRep.locAbsH1_surjective
    (fun v : s => pl v.val) (fun _ _ e => Subtype.ext (Place.finite.inj e)) (.canon K)
    (fun v => muRep.kummer _ n (π v.val))
  obtain ⟨E,_,_,_,i,hdeg,hi⟩ := short x
  let := Classical.choice (Places.nonempty E)
  rw [muRep.card] at hdeg
  refine ⟨E,_,inferInstance,_,inferInstance,i,hdeg,?_⟩
  intro w hw
  let v := w.below K
  have e : (pl w).below K = pl v := rfl
  let := (pl w).completionAlg e
  have he := congrFun hx ⟨v,hw⟩
  unfold muRep.locAbsH1 muRep.alongH1 at he
  beta_reduce at he
  rw [mapH1_eq] at he
  let f : here (pl v) (muRep K n) ⟶ _ := muRep.along n (pl v).prolong
  change f.H1 (loc (pl v) (muRep K n) x) = muRep.kummer _ n (π v) at he
  have he0 : pull (localLift e) _ (muRep.kummer _ n (π v)) = 0 := by
    change (muRep _ n).restH1 (localRestrict e) _ = _
    rw [← he, ← LinearMap.comp_apply, restH1_naturality, LinearMap.comp_apply,
      ← bend_pull i, hi, map_zero, map_zero]
  have u := ((ur_mu_multiple (π v) (hπ v) (hn v hw) 0).mpr (dvd_zero n)).pull (localLift e)
  rw [map_nsmul, he0, smul_zero] at u
  exact (ur_mu_pull (localLift e) (π v) (hπ v) (hn v hw)).mp (he0 ▸ u)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Round
