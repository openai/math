module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo

/-!
# Counting cocycles using local duality; tools for counting and cutting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


open Common Function

variable {p q : Primes}

section Cardinal

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma size (f : A →+ B) : Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

lemma size_onto (f : A →+ B) (hf : Surjective f) :
    Nat.card A = Nat.card B * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv]

lemma size_le [Finite B] (f : A →+ B) :
    Nat.card A ≤ Nat.card B * Nat.card f.ker :=
  (size f).le.trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective _ f.range.subtype_injective))

lemma onto_mod (f : A →+ ZMod p) {x : A} (hne : f x ≠ 0) : Surjective f := by
  intro y
  exact ⟨(y / f x).val • x, by rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hne]⟩

lemma cyclic_mod (p : Primes) : CyclicOf p (ZMod p) :=
  ⟨p.2.ne_zero, inferInstance, by simp⟩

/-- Budgeted cutting. At each index use one of a family of probes. -/
lemma cut [Finite A] {X : Type*} [Nonempty X] {n : ℕ} (P : A → Prop) (h0 : P 0)
    (f : Fin n → X → A →+ ZMod p)
    (d : ∀ i a, (∀ x, f i x a = 0) → P a)
    (bd : Nat.card A ≤ p.val ^ n) :
    ∃ x : Fin n → X, ∀ a, (∀ i, f i (x i) a = 0) → P a := by
  induction n generalizing A with
  | zero =>
    rw [pow_zero, Finite.card_le_one_iff_subsingleton] at bd
    exact ⟨Fin.elim0, fun a _ => (Subsingleton.elim 0 a) ▸ h0⟩
  | succ n ih =>
    by_cases h : ∀ a, P a
    · exact ⟨fun _ => Classical.ofNonempty, fun a _ => h a⟩
    obtain ⟨a,ha⟩ := not_forall.mp h
    obtain ⟨x,hx⟩ := not_forall.mp (mt (d 0 a) ha)
    rw [size_onto _ (onto_mod _ hx), (cyclic_mod p).card, pow_succ'] at bd
    let T := (f 0 x).ker
    obtain ⟨y,hy⟩ := ih (fun a : T => P a) h0
      (fun i t => (f i.succ t).comp T.subtype) (fun _ a => d _ a)
      (Nat.le_of_mul_le_mul_left bd p.2.pos)
    refine ⟨Fin.cons x y,fun a h => hy ⟨a,h 0⟩ ?_⟩
    intro i
    change f _ _ a = _
    simpa using h i.succ

end Cardinal

/-- An integer-linear CRep constructor from concrete action formulas. -/
abbrev intRep {G A : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (a : G → A → A) (one : ∀ x, a 1 x = x) (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (add : ∀ g x y, a g (x+y) = a g x + a g y)
    (cont : ∀ x, Continuous fun g => a g x) :
    CRep ℤ G :=
  letI : ContinuousConstSMul ℤ A := ⟨fun _ => continuous_of_discreteTopology⟩
  CRep.of (W := A)
    { toFun := fun g =>
        AddMonoidHom.toIntLinearMap {
          toFun := a g
          map_add' := add g
          map_zero' := by simpa using add g 0 0 }
      map_one' := LinearMap.ext one
      map_mul' := fun g h => LinearMap.ext (mul g h) }
    (continuous_prod_of_discrete_right.mpr cont)

/-- Underlying scalar of the p-adic cyclotomic character. -/
abbrev cyclo (F : Type*) [Field F] (p : Primes) : GalAbs F →ₜ* ℤ_[p] where
  __ := (Units.coeHom _).comp (cyc F p)
  continuous_toFun := Units.continuous_val.comp (cyc_continuous ..)

section Euler

variable {K : Type} [Field K]

/-- Invariants of the Cartier dual for a chosen cyclic group D. -/
def recip (p : Primes) (M : CRep ℤ (GalAbs K))
    (D : Type*) [AddCommGroup D] [Module ℤ_[p] D] :
    AddSubgroup (M →+ D) where
  carrier := {f | ∀ g x, f (M.ρ g x) = cyclo K p g • f x}
  zero_mem' := by simp
  add_mem' := fun hf hh g x => by simp [hf g x,hh g x]
  neg_mem' := fun hf g x => by simp [hf g x]

scoped instance {A D : Type*} [AddZeroClass A] [AddZeroClass D] [Finite A] [Finite D] :
    Finite (A →+ D) :=
  Finite.of_injective _ DFunLike.coe_injective

lemma mu_action [CharZero K] (D : Type*) [AddCommGroup D] [Module ℤ_[p] D]
    (n : ℕ) (f : muRep K (p.val^n) →+ D) (g : GalAbs K) (x : muRep K (p.val^n)) :
    f ((muRep K _).ρ g x) = cyclo K p g • f x := by
  let a := (cycMod K (p.val^n) g).val.val
  have e : (muRep K (p.val^n)).ρ g x = a • x := by
    apply muRep.ext
    rw [muRep.val_nsmul]
    exact cycMod_spec g (muRep.pow_val x)
  have mul := muRep.killedBy K (p.val^n) x
  have d : (p : ℤ_[p])^n ∣ cyclo K p g - a := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast]
    simp only [a,ZMod.natCast_zmod_val,← cyc_toZModPow]
    exact sub_self _
  obtain ⟨b,h⟩ := d
  rw [e,map_nsmul, sub_eq_iff_eq_add.mp h,add_smul,mul_comm _ b,mul_smul,← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul,← map_nsmul f (p.val^n),mul,map_zero,smul_zero,zero_add,Nat.cast_smul_eq_nsmul]

open _root_.CategoryTheory CategoryTheory in
private lemma hom_card [CharZero K] (M : CRep ℤ (GalAbs K)) [DiscreteTopology M]
    (D : Type*) [AddCommGroup D] [Module ℤ_[p] D] (n : ℕ) (d : CyclicOf (p.val^n) D) :
    Nat.card (M.ab ⟶ muRep K (p.val^n)) = Nat.card (recip p M D) := by
  have := d.cyclic
  let e : muRep K (p.val^n) ≃+ D :=
    addEquivOfAddCyclicCardEq ((muRep.card ..).trans d.card.symm)
  let a (f : M.ab ⟶ muRep K (p.val^n)) : recip p M D :=
    ⟨e.toAddMonoidHom.comp f.hom.toAddMonoidHom, by
      intro g x
      change e (f (M.ab.ρ g x)) = _
      rw [f.comm]
      exact mu_action D n e.toAddMonoidHom _ _⟩
  let b (f : recip p M D) : M.ab ⟶ muRep K (p.val^n) :=
    CRep.Hom.ofAdd (e.symm.toAddMonoidHom.comp f.val)
      (by
        intro g x
        apply e.injective
        change e (e.symm (f.val (M.ρ g x))) = _
        refine (e.apply_symm_apply _).trans ((f.property g x).trans (Eq.symm ?_))
        exact (mu_action D n e.toAddMonoidHom _ _).trans
          (congrArg _ (e.apply_symm_apply _)))
      continuous_of_discreteTopology
  exact Nat.card_congr ⟨a,b,fun _ => CRep.hom_ext fun _ => e.left_inv _,
    fun _ => Subtype.ext (DFunLike.ext _ _ fun _ => e.right_inv _)⟩

lemma z_card {G R : Type} [CommRing R] [Group G] [TopologicalSpace G] (M : CRep R G) :
    Nat.card M.Z1 * Nat.card M.invariants = Nat.card M.H1 * Nat.card M := by
  let f := M.coboundary.toAddMonoidHom
  let g := (CRep.H1.mk (M := M)).toAddMonoidHom
  have h : g.ker = f.range := SetLike.ext fun z => CRep.H1.mk_eq_zero_iff z
  have e : f.ker = M.invariants.toAddSubgroup := SetLike.ext M.coboundary_eq_zero_iff
  rw [size_onto g CRep.H1.mk_surjective, size f,h,e,mul_assoc]; rfl

variable (M : CRep ℤ (Gq q)) [DiscreteTopology M] [Finite M]
    (D : Type*) [AddCommGroup D] [Module ℤ_[p] D]

/-- Euler formula for local cocycles. -/
lemma euler (n : ℕ) (d : CyclicOf (p.val^n) D) (k : KilledBy (p.val^n) M)
    (m : ℕ) (hc : Nat.card M = p.val^m) :
    Nat.card M.Z1 = Nat.card M * Nat.card (recip p M D) *
      (if q=p then Nat.card M else 1) := by
  have h := M.euler_local q
  rw [M.card_H_local_two_hom k, hom_card M D n d,
    Nat.card_congr M.h0Equiv.toEquiv, Nat.card_congr M.h1Equiv.toEquiv,
    Module.finrank_self,pow_one] at h
  let t := if q=p then Nat.card M else 1
  have e : (t : ℝ) * ‖(Nat.card M : ℚ_[q])‖ = 1 := by
    unfold t
    rw [hc, Nat.cast_pow, norm_pow]
    split
    · subst q
      rw [Padic.norm_p, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀,one_pow]
      exact_mod_cast p.2.ne_zero
    · rw [Modular.norm_prime_one (by assumption), one_pow, Nat.cast_one,mul_one]
  have hm : Nat.card M.H1 = t * (Nat.card M.invariants * Nat.card (recip p M D)) := by
    apply_fun ((t : ℝ)*·) at h
    rw [← mul_assoc (t:ℝ) ‖(Nat.card M : ℚ_[q])‖,e,one_mul] at h
    exact_mod_cast h.symm
  change _ = _ * t
  apply mul_right_cancel₀ (show Nat.card M.invariants ≠ 0 from Nat.card_pos.ne')
  rw [z_card, hm]
  ac_rfl

lemma euler_mod (p : Primes) (k : KilledBy p M) (m : ℕ) (hc : Nat.card M = p.val^m) :
    Nat.card M.Z1 = p.val ^ (if q=p then m+m else m) * Nat.card (recip p M (ZMod p)) := by
  rw [euler M (ZMod p) 1 (by rw [pow_one]; exact cyclic_mod _) (by simpa) m hc,hc]
  split
  · rw [pow_add]; ac_rfl
  · rw [mul_one]

end Euler

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
