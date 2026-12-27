module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Base
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalDegrees
import Mathlib.RingTheory.ZMod.UnitsCyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# Cyclotomic layers

We use one cyclic ℤp-tower at each requested prime. At each finite place,
the local image of the cyclotomic character contains an integer > 1, enough
to see arbitrarily large p-power divisibility of the local degrees.

For the purely local assertions (no restriction on primes), use unramified
extensions at finite places.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

open Common
open BSDSpec.Laurent.Layers

namespace Provision

open Function

variable (p : Nat.Primes) (k : ℕ)

private abbrev cut : (ZMod (p.val ^ (k+2)))ˣ →* (ZMod (p.val ^ 2))ˣ :=
  ZMod.unitsMap (pow_dvd_pow _ (by omega))

private lemma cut_card : Nat.card (cut p k).ker = p.val ^ k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (ZMod (p.val ^ 2))ˣ))
  have idx : (cut p k).ker.index = Nat.card (ZMod (p.val ^ 2))ˣ := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective _),
      Subgroup.card_top]
  conv_lhs => rw [← idx, Subgroup.index_mul_card]
  simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ p.prop]
  ring

private lemma cut_generator : ∃ g : (cut p k).ker, orderOf g = p.val ^ k := by
  let x := 1 + (p.val : ZMod (p.val ^ (k+2))) ^ 2
  have hp : ¬ (p.val : ℤ) ∣ 1 := by exact_mod_cast p.prop.not_dvd_one
  have hx : orderOf x = p.val ^ k := by
    simpa using ZMod.orderOf_one_add_mul_prime_pow p.prop 2 two_ne_zero
      (by have := p.prop.two_le; omega) 1 hp k
  have : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, by rw [hx]; exact NeZero.pos _, pow_orderOf_eq_one x⟩
  obtain ⟨u,hu⟩ := this.isUnit
  refine ⟨⟨u,?_⟩, by rwa [← Subgroup.orderOf_coe, ← orderOf_units, hu]⟩
  change cut p k u = 1
  refine Units.ext ?_
  change ZMod.castHom (pow_dvd_pow _ (by omega)) _ _ = 1
  rw [hu]
  unfold x
  rw [map_add, map_one, map_pow, map_natCast,
    ← Nat.cast_pow, ZMod.natCast_self, add_zero]

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (two : HasTwo S) (r : Ref K)

private lemma cut_cyclic (l : Lease S) :
    IsCyclic (∀ p : S, (cut p.val (l p)).ker) := by
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice (fun p : S => cut_generator p.val (l p))
  refine isCyclic_iff_exists_orderOf_eq_natCard.mpr
    ⟨g,Nat.dvd_antisymm (orderOf_dvd_natCard _) ?_⟩
  rw [Nat.card_pi]
  simp_rw [cut_card]
  apply Fintype.prod_dvd_of_isRelPrime
  · intro a b h
    exact Nat.coprime_iff_isRelPrime.mp <|
      ((Nat.coprime_primes a.val.prop b.val.prop).mpr
        (fun e => h (Subtype.ext (Subtype.ext e)))).pow _ _
  · intro i
    rw [← hg]
    exact orderOf_map_dvd (Pi.evalMonoidHom _ i) g

private def into (p : Nat.Primes) (k : ℕ) :
    GalS K S →* (cut p k).ker :=
  (beam (tableau two r).mu p k).toMonoidHom.codRestrict _ fun g => by
    change cut p k (_ ^ (p.val * (p.val - 1))) = 1
    rw [map_pow, show p.val * _ = (p.val ^ 2).totient by
      rw [Nat.totient_prime_pow_succ p.prop 1, pow_one]]
    exact ZMod.pow_totient _

lemma cyclic (l : Lease S) :
    IsCyclic (GalS K S ⧸ ((tableau two r).lease l).toSubgroup) := by
  let f := MonoidHom.pi fun p : S => into two r p.val (l p)
  have eq : ((tableau two r).lease l).toSubgroup = f.ker := by
    ext g
    refine (tableau_lease two r l g).trans ⟨fun h => ?_, fun h p => ?_⟩
    · exact show f g = 1 from funext fun p => Subtype.ext (h p)
    · exact congrArg Subtype.val (congr_fun (show f g = 1 from h) p)
  have := cut_cyclic l
  suffices ∀ [((tableau two r).lease l).toSubgroup.Normal],
      IsCyclic (GalS K S ⧸ ((tableau two r).lease l).toSubgroup) from this
  rw [eq]
  intro _
  exact isCyclic_of_injective _ (QuotientGroup.kerLift_injective f)

private lemma beam_weaker (p : S) {j k : ℕ} (h : j ≤ k)
    (g) (hg : beam (tableau two r).mu p.val k g = 1) :
    beam (tableau two r).mu p.val j g = 1 := by
  have d : p.val.val ^ (j+2) ∣ p.val.val ^ (k+2) := pow_dvd_pow _ (by omega)
  obtain ⟨g,rfl⟩ := GalRam.proj_surjective K S g
  replace hg := congrArg (ZMod.unitsMap d) hg
  change ZMod.unitsMap d ((tableau two r).mu _ _ ^ _) = _ at hg
  change (tableau two r).mu _ _ ^ _ = _
  rw [tableau_mu two r ((SupportedOn.prime p.prop).pow _)] at hg ⊢
  rwa [map_pow, unitsMap_cycMod, map_one] at hg

lemma anti : Antitone (tableau two r).lease := by
  intro l l' h g hg
  rw [tableau_lease] at hg ⊢
  exact fun p => beam_weaker two r p (h p) g (hg p)

open scoped BSD.LocalNorm

private lemma growing (v : FPlace K) :
    ∃ q : ℕ, 1 < q ∧ ∃ g, (cyc v.Completion p g).val = q := by
  by_cases h : v.p = p
  swap
  · exact ⟨_,v.one_lt_q, _,(congrArg Units.val (cyc_loc v p (localFrob _))).symm.trans
      (cyc_arithFrob v h)⟩
  subst p
  let a := v.p.val + 1
  obtain ⟨u,hu⟩ : IsUnit (a : ℤ_[v.p.val]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (by simp [a]))
  obtain ⟨g,-,hg⟩ := cyc_pow_localInertia v.Completion v.p u
  have ha : 1 < a := by unfold a; have := v.p.prop.pos; omega
  refine ⟨a ^ Module.finrank ℚ_[v.p.val] v.Completion,
    one_lt_pow₀ ha Module.finrank_pos.ne',g,?_⟩
  rw [hg,Units.val_pow_eq_pow_val, hu, Nat.cast_pow]

private lemma pow_card_mem {G : Type} [Group G] [TopologicalSpace G]
    (B : Subgroup G) (N : Level G) {x} (hx : x ∈ B) :
    x ^ Nat.card (B.map (QuotientGroup.mk' N.toSubgroup)) ∈ N := by
  let y := (⟨_,x,hx,rfl⟩ : B.map (QuotientGroup.mk' N.toSubgroup))
  refine (QuotientGroup.eq_one_iff _).mp ?_
  rw [QuotientGroup.mk_pow]
  exact congrArg Subtype.val (pow_card_eq_one' (x := y))

private lemma deep_aux (H : Level (GalS K S)) (p : S) (a : ℕ)
    (v : SPlace K S) (hv : ¬ (tableau two r).arch v) :
    ∃ k, ∀ l : Lease S, k ≤ l p →
      Depth (p.val.val ^ a) (H.toSubgroup ⊓ (GalS.loc S r v.val).range)
        ((tableau two r).lease l) := by
  obtain ⟨q,hq,g,hg⟩ :
      ∃ q : ℕ, 1 < q ∧ ∃ g, (cyc v.val.Completion p.val g).val = q := by
    rw [tableau_arch] at hv
    obtain ⟨_ | _, _⟩ := v
    · exact growing _ _
    · exact (hv ⟨_,rfl⟩).elim
  let m := p.val.val * (p.val.val - 1)
  let u := g ^ H.toSubgroup.index
  let b := (q ^ H.toSubgroup.index) ^ m
  have eq : ((cyc _ p.val u) ^ m).val = b := by simp [u,b,hg]
  have hb : 1 < b :=
    one_lt_pow₀ (one_lt_pow₀ hq Nat.card_pos.ne')
      (mul_ne_zero p.val.prop.ne_zero (Nat.sub_pos_of_lt p.val.prop.one_lt).ne')
  have cp : b.Coprime p.val.val := by
    rw [Nat.coprime_comm, ← PadicInt.norm_natCast_eq_one_iff,
      ← PadicInt.isUnit_iff, ← eq]
    exact Units.isUnit _
  obtain ⟨k,hk⟩ := exists_order_level hb p.val.prop cp a
  refine ⟨k, fun l hl => hk _ ?_⟩
  set B := H.toSubgroup ⊓ (GalS.loc S r v.val).range
  set N := (tableau two r).lease l
  set d := Nat.card (B.map (QuotientGroup.mk' N.toSubgroup))
  have hu : GalS.loc S r v.val u ∈ B :=
    ⟨by rw [show u = g ^ _ from rfl, map_pow]; exact H.toSubgroup.pow_index_mem _, u,rfl⟩
  have h := (tableau_lease two r l _).mp (pow_card_mem B N hu) p
  rw [map_pow] at h
  change ((tableau two r).mu _ _ ^ m) ^ d = _ at h
  rw [tableau_loc two r ((SupportedOn.prime p.prop).pow _) v u, tableau_nu] at h
  have z : (cycMod _ (p.val.val ^ k) u ^ m) ^ d = 1 := by
    rw [← unitsMap_cycMod (pow_dvd_pow _ (show k ≤ l p + 2 by omega)),
      ← map_pow, ← map_pow, h, map_one]
  rw [← map_natCast (PadicInt.toZModPow (p := p.val.val) k), ← eq,
    Units.val_pow_eq_pow_val, map_pow, cyc_toZModPow]
  exact congrArg Units.val z

lemma deep (e : ℕ) (H : Level (GalS K S)) (he : Weight S e) :
    ∃ l, Within e l ∧ (tableau two r).Deep e H ((tableau two r).lease l) := by
  let V := {v // ¬ (tableau two r).arch v}
  choose k hk using fun i : S × V => deep_aux two r H i.1
    (e.factorization i.1.val.val) i.2.val i.2.prop
  obtain ⟨k₀,hk₀⟩ := Finite.exists_le k
  let l : Lease S := fun p => if p.val.val ∣ e then k₀ else 0
  refine ⟨l, fun p h => by_contra fun hn => h (_root_.ite_eq_right hn), ?_⟩
  intro v hv
  rw [Depth, ← Nat.factorization_le_iff_dvd (SupportedOn.ne_zero he) Nat.card_pos.ne']
  intro p
  by_cases hp : p.Prime ∧ p ∣ e
  swap
  · rw [(Nat.factorization_eq_zero_iff ..).mpr (by tauto)]
    exact Nat.zero_le _
  let i : S × V := (⟨⟨p,hp.1⟩, he ⟨p,hp.1⟩ hp.2⟩,⟨v,hv⟩)
  rw [← hp.1.pow_dvd_iff_le_factorization Nat.card_pos.ne']
  exact hk i l (le_trans (hk₀ i) (_root_.ite_eq_left hp.2).symm.le)

lemma depthLocal (v : SPlace K S) (e : ℕ) (H : Level (GalAbs v.val.Completion))
    (hv : ¬ (tableau two r).arch v) (he : e ≠ 0) :
    ∃ N, Depth e H.toSubgroup N := by
  rw [tableau_arch] at hv
  obtain ⟨w | _, _⟩ := v
  swap
  · exact (hv ⟨_,rfl⟩).elim
  let i := H.toSubgroup.index
  have hi : 0 < i := Nat.card_pos
  let n : ℕ+ := ⟨i * e, Nat.mul_pos hi (Nat.pos_of_ne_zero he)⟩
  let χ := (ZHat.evalMul n).comp (localDegreeMap w.Completion)
  let N : Level (GalAbs w.Completion) := {
    toSubgroup := χ.ker
    isOpen' := (isOpen_discrete {1}).preimage χ.continuous
    isNormal' := inferInstance
  }
  refine ⟨N, ?_⟩
  let d := Nat.card (H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup))
  have h : χ ((localFrob w.Completion ^ i) ^ d) = 1 :=
    pow_card_mem _ N (H.toSubgroup.pow_index_mem _)
  rw [← pow_mul, map_pow] at h
  change (ZHat.evalMul n (localDegreeMap _ _)) ^ _ = 1 at h
  rw [localDegreeMap_frob] at h
  change (i * d) • (1 : ZMod n) = 0 at h
  rw [nsmul_one, ZMod.natCast_eq_zero_iff] at h
  exact Nat.dvd_of_mul_dvd_mul_left hi h

include two in
lemma four_weight : Weight S 4 :=
  (SupportedOn.prime two).pow 2

lemma archFaithful (v : SPlace K S) (hv : (tableau two r).arch v) :
    Injective (((tableau two r).mu 4).comp (GalS.loc S r v.val)) := by
  rw [tableau_arch] at hv
  obtain ⟨v,_⟩ := v
  obtain ⟨u,rfl⟩ := hv
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  change (tableau two r).mu 4 (GalS.loc S r (Place.infinite u) g) = _ at hg
  have eq := tableau_loc two r (four_weight two) (.infinite u) g
  rw [tableau_nu] at eq
  by_contra h
  have hc : cycMod u.Completion 4 g = -1 :=
    cycMod_conjugation _ _ u.toComplex.toAlgHom.toRingHom (arch_local_conj u h)
  exact (by decide : (-1 : ZMod 4) ≠ 1)
    (congrArg Units.val (hc.symm.trans (eq.symm.trans hg)))

end Provision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
