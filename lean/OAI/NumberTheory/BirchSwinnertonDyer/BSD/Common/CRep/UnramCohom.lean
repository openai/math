module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Disc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Finsum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eventual

/-!
# Cohomology of the unramified group, finite support
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Filter Function

variable {R : Type} [CommRing R]

section ZHat
variable (M : CRep R (Multiplicative ZHat)) [Finite M] [DiscreteTopology M]

omit [Finite M] in
lemma injective_Z1_gen : Injective (Z1.eval (M := M) ZHat.gen) := by
  intro x y h
  change x ZHat.gen = y ZHat.gen at h
  ext g
  refine ZHat.denseRange_pow_gen.induction_on g
    (isClosed_eq x.continuous y.continuous) fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,Z1.mul,Z1.mul,ih,h]

lemma bijective_Z1_gen : Bijective (Z1.eval (M := M) ZHat.gen) := by
  refine ⟨M.injective_Z1_gen, fun x => ?_⟩
  let T : Equiv.Perm M := {
    toFun := fun y => x + M.ρ ZHat.gen y
    invFun := fun y => M.ρ ZHat.gen⁻¹ (y - x)
    left_inv := fun y => by simp
    right_inv := fun y => by simp
  }
  let : TopologicalSpace (Equiv.Perm M) := ⊥
  let : DiscreteTopology (Equiv.Perm M) := ⟨rfl⟩
  obtain ⟨f,hf⟩ := ZHat.exists_lift T
  have hc y : Continuous (fun g => f g y) :=
    (continuous_of_discreteTopology (f := fun e : Equiv.Perm M => e y)).comp f.continuous

  have ha g y : f g y = f g 0 + M.ρ g y := by
    refine ZHat.denseRange_pow_gen.induction_on g
      (isClosed_eq (hc y) ((hc 0).add (continuous_ρ continuous_id continuous_const))) fun n => ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,hf,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
      simp [T,add_assoc]
  have he g g' : f (g*g') 0 = f g 0 + M.ρ g (f g' 0) := by
    rw [map_mul]; exact ha ..
  refine ⟨Z1.mk _ (hc 0) he,?_⟩
  change f ZHat.gen 0 = x
  simp [hf,T]

lemma card_H_zhat : Nat.card (M.H 1) = Nat.card (M.H 0) := by
  have : Finite M.Z1 := Finite.of_injective _ M.injective_Z1_gen
  let f := M.coboundary
  have he : LinearMap.ker f = M.invariants := by
    ext; exact M.coboundary_eq_zero_iff _
  rw [Nat.card_congr M.h1Equiv.toEquiv, Nat.card_congr M.h0Equiv.toEquiv, ← he]
  have h := (LinearMap.ker f).card_eq_card_quotient_mul_card
  rw [Nat.card_congr f.quotKerEquivRange.toEquiv,
    ← Nat.card_congr (Equiv.ofBijective _ M.bijective_Z1_gen),mul_comm] at h
  exact mul_left_cancel₀ Nat.card_pos.ne'
    ((LinearMap.range f).card_eq_card_quotient_mul_card.symm.trans h)

lemma surjective_H_zhat {N : CRep R (Multiplicative ZHat)} [DiscreteTopology N]
    (f : M ⟶ N) (hf : Surjective f) : Surjective (f.H 1) := by
  intro y
  obtain ⟨c,hc⟩ := H1.mk_surjective (N.h1Equiv y)
  obtain ⟨x,hx⟩ := hf (c ZHat.gen)
  obtain ⟨b,hb⟩ := M.bijective_Z1_gen.2 x
  refine ⟨M.h1Equiv.symm (H1.mk b), N.h1Equiv.injective ?_⟩
  rw [h1Equiv_natural,LinearEquiv.apply_symm_apply,Hom.H1_mk, ← hc]
  exact congrArg H1.mk (N.injective_Z1_gen ((congrArg f.hom hb).trans hx))

lemma subsingleton_H_zhat (i : ℤ) (hi : 1 < i) : Subsingleton (M.H i) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑(n+1)+1 := ⟨(i-2).toNat, by omega⟩
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
    suffices ∀ x : M.H (↑(n+1)+1), x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    obtain ⟨N,hN⟩ := (M.eventually_efface_quotient (by omega) x).exists
    let e := M.tableSES N.quotient
    obtain ⟨y,rfl⟩ := ((e.exact₁ _).ex x).mp hN
    rw [((e.exact₃ _).ex y)]

    cases n with
    | zero => exact surjective_H_zhat _ _ e.surjective y
    | succ n =>
      have : Subsingleton ((M.tableQ N.quotient).H (↑(n+1)+1)) := ih n (by omega) _ (by omega)
      exact ⟨0,this.allEq ..⟩

lemma finite_H_zhat (i : ℤ) : Finite (M.H i) := by
  have h : Finite (M.H 0) := Finite.of_injective _ M.h0Equiv.injective
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · have : Subsingleton (M.cochains.X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg hi)
    exact Finite.of_surjective _ (M.cochains.clsMap_surjective i)
  · exact h
  · rcases (show 1 ≤ i by omega).eq_or_lt with rfl | hi
    · exact (Nat.card_pos_iff.mp (M.card_H_zhat ▸ Nat.card_pos (α := M.H 0))).2
    · have := M.subsingleton_H_zhat i hi
      infer_instance

end ZHat

variable {K : Type} [Field K] [NumberField K] [Places K]

private lemma away (S : Finset Nat.Primes) : ∀ᶠ v : FPlace K in cofinite, v.p ∉ S :=
  FPlace.tendsto_p.eventually (show ∀ᶠ p in cofinite, p ∉ S from S.finite_toSet.compl_mem_cofinite)

lemma eventually_unramLoc {s : Set Nat.Primes} (M : CRep R (GalRam K s))
    [DiscreteTopology M] (r : Ref K) (i : ℤ) (f : M.absGal.cochains.X i) :
    ∀ᶠ v : FPlace K in cofinite, ∀ hv : v.p ∉ s,
      let l := r.loc (.finite v)
      let q := l.comp (localFrobSection v.Completion)
      (M.absGal.rest l).f i f =
        (map (M := M.unram r v) _ (M.unramHom r v hv)).f i ((M.absGal.rest q).f i f) := by
  rcases lt_or_ge i 0 with hi|hi
  · filter_upwards with v
    intro hv l q
    exact (ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg hi)).allEq ..
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ↑n := ⟨i.toNat, by omega⟩
  change M.absGal.Cochain n at f
  obtain ⟨S,g,hg⟩ := (GalS.eventually_factor_tuple f).exists
  filter_upwards [away (K := K) S] with v hv
  intro _ l q
  ext x
  change f (l ∘ x) = f (q ∘ (localDegreeMap v.Completion ∘ x))
  rw [hg,hg]
  exact congrArg g (funext fun _ => (GalRam.unramLoc_degree r v (s := S) hv _).symm)

lemma eventually_unramLocH {s : Set Nat.Primes} (M : CRep R (GalRam K s))
    [DiscreteTopology M] (r : Ref K) (i : ℤ) (x : M.absGal.H i) :
    ∀ᶠ v : FPlace K in cofinite, ∀ hv : v.p ∉ s,
      let l := r.loc (.finite v)
      let q := l.comp (localFrobSection v.Completion)
      M.absGal.restH l i x =
        mapH (M := M.unram r v) _ (M.unramHom r v hv) i (M.absGal.restH q i x) := by
  obtain ⟨f,hf,rfl⟩ := M.absGal.cochains.exists_cls i x
  filter_upwards [M.eventually_unramLoc r i f] with v h
  intro hv l q
  unfold restH mapH
  erw [CochainComplex.homologyMap_cls,CochainComplex.homologyMap_cls,CochainComplex.homologyMap_cls]
  exact CochainComplex.cls_congr _ _ (h hv)

lemma eventually_restH_loc_zero (M : CRep R (GalAbs K)) [Finite M] [DiscreteTopology M]
    (r : Ref K) (i : ℤ) (hi : 1 < i) (x : M.H i) :
    ∀ᶠ v in cofinite, M.restH (r.loc v) i x = 0 := by
  obtain ⟨S,hS⟩ := M.exists_unramOutside
  let A := M.descend hS
  apply Place.eventually_cofinite_iff.mpr
  filter_upwards [A.eventually_unramLocH r i x, away S] with v h hv
  have := (A.unram r v).subsingleton_H_zhat i hi
  exact (h hv).trans ((congrArg (mapH (M := A.unram r v) _ (A.unramHom r v hv) i)
    (this.allEq _ 0)).trans (map_zero _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
