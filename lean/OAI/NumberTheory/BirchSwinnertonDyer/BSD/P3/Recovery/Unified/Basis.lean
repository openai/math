module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.PTSecond
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS.BaselineImpl


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified

open P2 Common NumberField
open _root_.CategoryTheory CategoryTheory Function

variable {S : Finset Nat.Primes} {ℓ : Nat.Primes}
variable {M : CRep ℤ (GalS ℚ S)}

/-! ## PT and the S-unit count -/

lemma card_real (ℓ : Nat.Primes) : Nat.card (muRep ℝ ℓ.val).H1 =
    if ℓ.val = 2 then 2 else 1 := by
  let neg := Additive.ofMul (-1 : ℝˣ)
  let f := muRep.kummer ℝ ℓ.val
  have zero (x) (h : 0 ≤ (Additive.toMul x : ℝˣ).val) : f x = 0 := by
    -- As in muS.real_zero_of_nonneg in BaselineImpl
    have hx := lt_of_le_of_ne h x.toMul.ne_zero.symm
    refine (muRep.kummer_eq_zero_iff _).mpr
      ⟨Additive.ofMul (Units.mk0 (x.toMul.val ^ (ℓ.val : ℝ)⁻¹) (by positivity)), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    simpa using Real.rpow_inv_natCast_pow h ℓ.prop.ne_zero
  have alt y : y = 0 ∨ y = f neg := by
    obtain ⟨x,rfl⟩ := muRep.kummer_surjective ℝ ℓ.val y
    rcases le_total 0 x.toMul.val with h | h
    · exact .inl (zero x h)
    · exact .inr (sub_eq_zero.mp ((map_sub f x neg).symm.trans
        (zero (x-neg) (by simpa [neg, div_neg]))))
  split_ifs with h
  · refine Nat.card_eq_two_iff.mpr ⟨0, f neg, ?_, Set.eq_univ_of_forall alt⟩
    intro e
    obtain ⟨y,hy⟩ := (muRep.kummer_eq_zero_iff neg).mp e.symm
    have eq := congrArg (fun x => x.toMul.val) hy
    simp [neg, h] at eq
    nlinarith [sq_nonneg y.toMul.val]
  · have e : f neg = 0 := (muRep.kummer_eq_zero_iff _).mpr
      ⟨neg, Additive.toMul.injective (by simpa [neg] using
        (ℓ.prop.odd_of_ne_two h).neg_one_pow (α := ℝˣ))⟩
    have z (y : (muRep ℝ ℓ.val).H1) : y = 0 := (alt y).elim id (fun k => k.trans e)
    have : Subsingleton (muRep ℝ ℓ.val).H1 := ⟨fun y y' => (z y).trans (z y').symm⟩
    exact Nat.card_unique

section

attribute [local instance 1101] Pi.module

lemma card_mu (h : SupportedOn S ℓ.val) :
    Nat.card ((muS ℚ ℓ.val h).H 1) = ℓ.val ^ S.card * if ℓ.val = 2 then 2 else 1 := by
  let r := Ref.canon ℚ
  let f := (muS ℚ ℓ.val h).locInfiniteH r 1
  let : Unique (IPlace ℚ) := ⟨⟨ratInf⟩, fun _ => Subsingleton.elim _ _⟩
  let e := ((f.quotKerEquivOfSurjective (muS.surjective_locInfiniteH_one h r)).toEquiv.trans
    (Equiv.piUnique _)).trans (muS.locFast h r (.infinite ratInf)).toEquiv
  rw [f.ker.card_eq_card_quotient_mul_card, Nat.card_congr e, muS.card_ker_infinite h r]
  exact congrArg (_ * ·) (card_real ℓ)

end

lemma count [Finite M] [DiscreteTopology M] (r : Ref ℚ)
    (hl : ℓ ∈ S) (hc : Nat.card M = ℓ.val)
    (triv : ∀ g x, M.ρ g x = x) :
    Nat.card (M.Hc r 2) = ℓ.val ^ S.card * if ℓ.val = 2 then 2 else 1 := by
  have h := SupportedOn.prime hl
  have k : KilledBy ℓ.val M := hc ▸ KilledBy.card M
  rw [M.card_Hc_two r h k, ← card_mu h]
  let Y := muS ℚ ℓ.val h
  have := isAddCyclic_of_prime_card hc
  obtain ⟨x,hx⟩ := IsAddCyclic.exists_addMonoid_generator (α := M)
  let f : M.cartier Y ⟶ Y :=
    ⟨((AddMonoidHom.eval x).comp (M.cartierEquiv Y).toAddMonoidHom).toIntLinearMap,
      fun g u => by
        have e := CRep.cartier_ρ_apply_ρ g u x
        rw [triv] at e
        exact e,
      continuous_of_discreteTopology⟩
  have : IsIso f := by
    apply CRep.Hom.isIso_of_bijective_discrete
    have cy : CyclicOf ℓ.val Y := ⟨h.ne_zero, inferInstance, muS.card ..⟩
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun u v e => CRep.cartier_ext fun y => ?_, ?_⟩
    · obtain ⟨n,rfl⟩ := hx y
      rw [map_nsmul,map_nsmul]
      exact congrArg (n • ·) e
    · exact (M.card_cartier Y cy k).trans (hc.trans (muS.card ..).symm)
  exact Nat.card_congr ((CRep.HFunctor ℤ _ 1).mapIso (asIso f)).toLinearEquiv.toEquiv

abbrev Seats (S : Finset Nat.Primes) (ℓ : Nat.Primes) :=
  {v : SPlace ℚ S // Active ℓ v.val}

lemma seats_count [Finite M] [DiscreteTopology M] (r : Ref ℚ)
    (hl : ℓ ∈ S) (hc : Nat.card M = ℓ.val)
    (triv : ∀ g x, M.ρ g x = x) :
    Nat.card (Seats S ℓ → M) = Nat.card (M.Hc r 2) := by
  rw [count r hl hc triv, Nat.card_fun, hc]
  split_ifs with h
  · have all : ∀ v : SPlace ℚ S, Active ℓ v.val := by
      rintro ⟨(_ | _),_⟩ <;> [trivial; exact h]
    let e : Seats S ℓ ≃ Option S :=
      (Equiv.subtypeUnivEquiv all).trans (SPlace.ratEquiv S).symm
    rw [Nat.card_congr e]
    simp [Nat.card_eq_fintype_card, pow_succ, h]
  · have a : ∀ x : Option S, x.isSome = true ↔ Active ℓ (SPlace.ratEquiv S x).val := by
      rintro (_|x)
      · exact iff_of_false (by simp) h
      · exact iff_of_true rfl True.intro
    let e : Seats S ℓ ≃ S :=
      ((SPlace.ratEquiv S).subtypeEquiv a).symm.trans (Equiv.optionIsSomeEquiv S)
    rw [Nat.card_congr e]
    simp

/-! ## Independence

On the model of DyadExample.Local, for general ℓ and S but here
only using canonical reference places.
-/

section Restrict

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : CRep ℤ G}

lemma bij (t : ∀ g x, X.ρ g x = x) : Bijective X.cls1 := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z h
    obtain ⟨x,rfl⟩ := (X.cls1_eq_zero_iff z).mp h
    exact CRep.Z1.ext fun _ => by rw [CRep.coboundary_apply, t, sub_self]; rfl
  · exact X.h1Equiv.symm.surjective.comp CRep.H1.mk_surjective

lemma rest (φ : H →ₜ* G) (z : X.Z1) :
    X.restH φ 1 (X.cls1 z) = (X.res φ).cls1 (X.restZ1 φ z) := by
  apply (X.res φ).h1Equiv.injective
  rw [CRep.h1Equiv_rest, CRep.h1Equiv_cls1, CRep.h1Equiv_cls1]
  rfl

end Restrict

abbrev r := Ref.canon ℚ

abbrev localClass (v : SPlace ℚ S) (c : M.absGal.Z1) : (M.loc r v.val).H 1 :=
  M.absGal.restH v.val.loc 1 (M.absGal.cls1 c)

def tuple (c : SPlace ℚ S → M.absGal.Z1) : M.localH r 1 :=
  (M.localHEquiv r 1).symm fun v => localClass v (c v)

lemma proj_tuple (c : SPlace ℚ S → M.absGal.Z1) (v) :
    M.localProj r v 1 (tuple c) = localClass v (c v) :=
  congrFun ((M.localHEquiv r 1).apply_symm_apply _) v

lemma independent [DiscreteTopology M] (triv : ∀ g x, M.ρ g x = x)
    {c d : SPlace ℚ S → M.absGal.Z1}
    (hc : ∀ v, Unram v.val (c v)) (hd : ∀ v, Unram v.val (d v))
    (h : M.toCompact r 1 (tuple c) = M.toCompact r 1 (tuple d)) :
    ∀ (v : SPlace ℚ S) x, c v (v.val.loc x) = d v (v.val.loc x) := by
  obtain ⟨y,hy⟩ := ((M.loc_exact₃ r 1).ex (tuple c - tuple d)).mp (by rw [map_sub,h,sub_self])
  obtain ⟨z,rfl⟩ := (bij triv).surjective y
  let p := GalS.proj ℚ S
  have read (v : SPlace ℚ S) x :
      z (p (v.val.loc x)) = c v (v.val.loc x) - d v (v.val.loc x) := by
    let ψ := v.val.loc
    let φ := GalS.loc S r v.val
    suffices e : M.restZ1 φ z =
        M.absGal.restZ1 ψ (c v) - M.absGal.restZ1 ψ (d v) by
      exact congrArg (fun a => a x) e
    apply (bij (X := M.loc r v.val) (fun _ _ => triv _ _)).injective
    have eq : M.locAtH r v.val 1 (M.cls1 z) = localClass v (c v) - localClass v (d v) := by
      rw [← M.locH_proj r v 1, ConcreteCategory.comp_apply, hy, map_sub, proj_tuple, proj_tuple]
    exact (rest φ z).symm.trans (eq.trans
      ((congrArg₂ (· - ·) (rest ψ (c v)) (rest ψ (d v))).trans
        (map_sub (M.absGal.res ψ).cls1 _ _).symm))
  suffices htop : GalRam.subgroup ℚ ∅ ≤ z.ker.comap p.toMonoidHom by
    rw [DyadExample.mink_subgroup] at htop
    exact fun v x => sub_eq_zero.mp ((read v x).symm.trans
      (htop (Subgroup.mem_top _)).2)
  apply GalRam.subgroup_le (z.isClosed_ker.preimage p.continuous)
  intro v _
  by_cases hv : v.p ∈ (S : Set _)
  · let w : SPlace ℚ S := ⟨.finite v, hv⟩
    rintro _ ⟨x,hx,rfl⟩
    have hw : w.val.loc x ∈ v.inertia := ⟨x,hx,rfl⟩
    exact ⟨LinearMap.ext fun _ => triv _ _, (read w x).trans
      (sub_eq_zero.mpr ((hc w _ hw).trans (hd w _ hw).symm))⟩
  · intro a ha
    have e : p a = 1 := GalRam.inertia_proj v hv ha
    change p a ∈ z.ker
    rw [e]
    exact z.ker.one_mem

lemma nsmul_unram {v : Place ℚ} {c : M.absGal.Z1} (h : Unram v c) (n : ℕ) :
    Unram v (n • c : M.absGal.Z1) := by
  cases v
  · intro x hx
    rw [CRep.Z1.nsmul_apply,h x hx,smul_zero]
  · trivial

/-! ## Assembly -/

public theorem spanning [Finite M] [DiscreteTopology M]
    (hl : ℓ ∈ S) (h : three ∈ S)
    (hc : Nat.card M = ℓ.val)
    (triv : ∀ g x, M.ρ g x = x) :
    let r := Ref.canon ℚ
    ∃ F : Level, Suitable S F ∧ ∃ A : ModuleCat.{0} ℤ, Finite A ∧
      ∃ (c : SPlace ℚ S → A →+ M.absGal.Z1) (y : A → M.localH r 1),
        Bijective (fun a => M.toCompact r 1 (y a)) ∧
        (∀ a v, M.localProj r v 1 (y a) = M.absGal.restH v.val.loc 1 (M.absGal.cls1 (c v a))) ∧
        ∀ v, ∃ E, Extension F E v.val ∧ ∀ a, Function.FactorsThrough (c v a) E.res := by
  classical
  obtain ⟨F,hF,rep⟩ := representatives triv hc h
  refine ⟨F,hF,?_⟩
  have := isAddCyclic_of_prime_card hc
  obtain ⟨x,hx⟩ := IsAddCyclic.exists_addMonoid_generator (α := M)
  choose n hn using (show ∀ y, ∃ n : ℕ, n • x = y from hx)
  choose c a u g using fun v : SPlace ℚ S => rep v.val x
  let d (b : Seats S ℓ → M) (v : SPlace ℚ S) :=
    (if hv : Active ℓ v.val then n (b ⟨v,hv⟩) else 0) • c v
  have val b (v : Seats S ℓ) :
      d b v.val (v.val.val.loc (probe _)) = b v := by
    unfold d
    rw [_root_.dite_eq_left v.prop, CRep.Z1.nsmul_apply, g _ v.prop, hn]
  let f b := M.toCompact r 1 (tuple (d b))
  have i : Injective f := by
    have un b v : Unram v.val (d b v) := nsmul_unram (u v) _
    intro b b' e
    funext v
    rw [← val b v, ← val b' v]
    exact independent triv (un b) (un b') e v.val _
  have card := seats_count r hl hc triv
  have : Finite (M.Hc r (1+1)) :=
    (Nat.card_pos_iff.mp (card ▸ Nat.card_pos)).2
  have add v b b' : d (b + b') v = d b v + d b' v := by
    dsimp only [d]
    split_ifs with hv
    · rw [Pi.add_apply, ← add_smul]
      suffices aux : ∀ y z t : M, n (y+z) • t = (n y+n z) • t by
        exact CRep.Z1.ext fun _ => (CRep.Z1.nsmul_apply ..).trans ((aux ..).trans (CRep.Z1.nsmul_apply ..).symm)
      intro y z t
      obtain ⟨k,rfl⟩ := hx t
      rw [smul_comm _ k, smul_comm (_ + _) k, add_smul,hn,hn,hn]
    · simp
  refine ⟨ModuleCat.of ℤ (Seats S ℓ → M), inferInstanceAs (Finite (Seats S ℓ → M)),
    fun v => .mk' _ (add v), fun b => tuple (d b),
    (Nat.bijective_iff_injective_and_card f).mpr ⟨i,card⟩,
    fun b => proj_tuple _, ?_⟩
  intro v
  obtain ⟨E,e,g⟩ := a v
  refine ⟨E,e,?_⟩
  intro b σ τ t
  change d b v σ = d b v τ
  unfold d
  rw [CRep.Z1.nsmul_apply,CRep.Z1.nsmul_apply,g t]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified
