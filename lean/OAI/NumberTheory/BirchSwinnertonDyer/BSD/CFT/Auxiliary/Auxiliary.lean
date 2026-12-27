module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Dirichlet.Dirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import Mathlib.GroupTheory.CosetCover
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Auxiliary cyclic characters

Given finitely many finite places, cyclotomic characters of varying level
can force any given local degree as a divisor at each place,
while unramified at all of them, and odd at infinity.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open Common Dirichlet
namespace Auxiliary

open Polynomial

-- Compare Mathlib's Nat.exists_prime_gt_modEq_one.
private lemma high_prime {q : ℕ} (hq : 1 < q) (B : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ r : Nat.Primes, B < r.val ∧ n ∣ orderOf (q : ZMod r.val) := by
  let k := 6*n
  have hk : 1 < k := by omega
  let b := q ^ (B+k).factorial
  have hb : 1 < b := one_lt_pow₀ hq (Nat.factorial_pos _).ne'
  have g := sub_one_lt_natAbs_cyclotomic_eval hk hb.ne'
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt ((show 1 ≤ b - 1 by omega).trans_lt g))
  let : Fact r.Prime := ⟨hr⟩
  have root : (cyclotomic k (ZMod r)).IsRoot b := by
    rw [IsRoot.def, ← map_cyclotomic_int, ← map_natCast (Int.castRingHom (ZMod r)) b,
      eval_map_apply, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast d)
  have nz : (q : ZMod r) ≠ 0 := by
    have cop := (coprime_of_root_cyclotomic (by omega : 0 < k) (a := b) root).symm
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro dvd
    exact hr.coprime_iff_not_dvd.mp cop (dvd.trans (dvd_pow_self _ (Nat.factorial_pos _).ne'))
  have gt : B + k < r := by
    by_contra! le
    have one : (b : ZMod r) = 1 := by
      obtain ⟨a,e⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hr.one_lt) (show r - 1 ≤ B+k by omega)
      rw [show b = _ from rfl, Nat.cast_pow,e,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
    rw [one, IsRoot.def, eval_one_cyclotomic_not_prime_pow] at root
    · exact one_ne_zero root
    intro p hp i eq
    have any (x) (hx : Nat.Prime x) (dx : x ∣ k) : x = p :=
      (Nat.prime_dvd_prime_iff_eq hx hp).mp (hx.dvd_of_dvd_pow (eq ▸ dx))
    have := any 2 (by decide) (by omega)
    have := any 3 (by decide) (by omega)
    omega
  refine ⟨⟨r,hr⟩, show B < r by omega, ?_⟩
  have : NeZero (k : ZMod r) := NeZero.of_not_dvd _ (by
    intro dvd; have := Nat.le_of_dvd (by omega) dvd; omega)
  refine (show n ∣ k from dvd_mul_left ..).trans ?_
  change k ∣ orderOf (q : ZMod r)
  rw [(isRoot_cyclotomic_iff.mp root).eq_orderOf]
  apply orderOf_dvd_of_pow_eq_one
  simp only [b,Nat.cast_pow]
  rw [pow_right_comm, pow_orderOf_eq_one, one_pow]

private def bad {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) : Subgroup QZ where
  carrier := {x | ¬ p^n ∣ orderOf x}
  one_mem' := by
    intro e
    exact (not_le_of_gt (one_lt_pow₀ hp.one_lt hn.ne')) (by simpa using Nat.le_of_dvd (by simp) e)
  inv_mem' := by simp
  mul_mem' := by
    intro x y a b e
    change ¬ p^n ∣ orderOf x at a
    change ¬ p^n ∣ orderOf y at b
    have a0 : orderOf x ≠ 0 := by rintro h; simp [h] at a
    have b0 : orderOf y ≠ 0 := by rintro h; simp [h] at b
    have d := e.trans ((Commute.all x y).orderOf_mul_dvd_lcm)
    rw [hp.pow_dvd_iff_le_factorization a0] at a
    rw [hp.pow_dvd_iff_le_factorization b0] at b
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero a0 b0), Nat.factorization_lcm a0 b0] at d
    exact (max_lt (not_le.mp a) (not_le.mp b)).not_ge d

private lemma cancel (x : QZ) {m n : ℕ} (pos : 0 < m) (h : n*m ∣ orderOf x) :
    n ∣ orderOf (x^m) := by
  apply (Nat.dvd_of_mul_dvd_mul_right pos)
  refine h.trans (orderOf_dvd_of_pow_eq_one ?_)
  rw [mul_comm,pow_mul,pow_orderOf_eq_one]

private lemma simultaneous {I G : Type} [Fintype I] [CommGroup G] (φ : I → G →* QZ)
    (h : ∀ i (n : ℕ), 0 < n → ∃ g, n ∣ orderOf (φ i g))
    {n : ℕ} (pos : 0 < n) : ∃ g, ∀ i, n ∣ orderOf (φ i g) := by
  have prime (p : n.primeFactors) := (Nat.mem_primeFactors.mp p.2).1
  let H (j : I × n.primeFactors) := (bad (prime j.2) pos).comap (φ j.1)
  obtain ⟨g,hg⟩ : ∃ g, ∀ j, g ∉ H j := by
    by_contra! cover
    obtain ⟨⟨i,p⟩,_,fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover
      (H := H) (s := Finset.univ) (g := fun _ => 1) (by simpa [Set.eq_univ_iff_forall] using cover)
    let m := (H (i,p)).index
    have mp : 0 < m := Nat.pos_of_ne_zero fi.index_ne_zero
    obtain ⟨g,e⟩ := h i (p.val^n * m) (mul_pos (pow_pos (prime p).pos _) mp)
    have : ¬ p.val^n ∣ orderOf (φ i (g^m)) := (H (i,p)).pow_index_mem _
    exact this (by rw [map_pow]; exact cancel _ mp e)
  refine ⟨g, fun i => (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr (fun p k hp d => ?_)⟩
  by_cases k0 : k = 0
  · simp [k0]
  have mem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ k0).trans d,pos.ne'⟩
  have le : k ≤ n := (Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd pos d)
  refine (pow_dvd_pow p le).trans ?_
  by_contra e
  exact hg (i,⟨p,mem⟩) e

private lemma inj {G : Type} [Group G] [Finite G] [IsCyclic G] :
    ∃ f : G →* QZ, Function.Injective f := by
  let e : G ≃* rootsOfUnity (Nat.card G) ℂ :=
    mulEquivOfCyclicCardEq (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm
  let f := (Units.coeHom ℂ).comp ((rootsOfUnity _ ℂ).subtype.comp e.toMonoidHom)
  obtain ⟨g,h⟩ := QZ.lift_hom f (fun x =>
    ⟨Nat.card G, Nat.card_pos, by rw [← map_pow,pow_card_eq_one', map_one]⟩)
  exact ⟨g, fun x y eq => e.injective (Subtype.ext (Units.ext
    (show f x = f y by rw [← h, ← h, eq])))⟩

variable {K : Type} [Field K] [NumberField K] [Places K]

variable (K) in
private abbrev Ambient := (GalAbs K →* QZ) × (Classes K →* QZ)

private def At (v : FPlace K) (p : Ambient K) :=
  (∀ g ∈ v.inertia, p.1 g = 1) ∧
  ∀ x, p.2 (lip (.finite v) x) = p.1 v.arithFrob ^ DVR.ord v x

private lemma At.mul {v : FPlace K} {p q : Ambient K}
    (h : At v p) (g : At v q) : At v (p*q) := by
  constructor
  · intro σ hs; simp [h.1 σ hs,g.1 σ hs]
  · intro x; simp [h.2,g.2,mul_zpow]

private lemma At.inv {v : FPlace K} {p : Ambient K} (h : At v p) : At v p⁻¹ := by
  constructor
  · intro σ hs; simp [h.1 σ hs]
  · intro x; simp [h.2]

variable (S : Finset (FPlace K))

private def pairs : Subgroup (Ambient K) where
  carrier := {p | (∀ᶠ x in 𝓝 1, p.1 x = 1) ∧ (∀ᶠ x in 𝓝 1, p.2 x = 1) ∧
    (∀ᶠ v in cofinite, At v p) ∧ ∀ v ∈ S, At v p}
  one_mem' := by simp [At]
  mul_mem' := fun a b =>
    ⟨a.1.mp (b.1.mono fun _ h g => by simp [g,h]),
     a.2.1.mp (b.2.1.mono fun _ h g => by simp [g,h]),
     (a.2.2.1.and b.2.2.1).mono (fun _ h => h.1.mul h.2),
     fun _ h => (a.2.2.2 _ h).mul (b.2.2.2 _ h)⟩
  inv_mem' := fun a =>
    ⟨a.1.mono (fun _ h => by simp [h]), a.2.1.mono (fun _ h => by simp [h]),
     a.2.2.1.mono (fun _ h => h.inv), fun _ h => (a.2.2.2 _ h).inv⟩

private def frob (v : S) : pairs S →* QZ where
  toFun p := p.1.1 v.1.arithFrob
  map_one' := rfl
  map_mul' _ _ := rfl

private def arch (v : IPlace K) : pairs S →* QZ where
  toFun p := p.1.2 (lip (.infinite v) (-1))
  map_one' := rfl
  map_mul' _ _ := rfl

private def bound := max 2 (S.sup fun v => v.p.val)

private lemma cyclo {r : Nat.Primes} (h : bound S < r.val) :
    ∃ p : pairs S, (∀ v, orderOf (frob S v p) = orderOf (v.1.q : ZMod r.val)) ∧
    ∀ v, v.localDegree = 1 → arch S v p ≠ 1 := by
  have : Fact (2 < r.val) := ⟨lt_of_le_of_lt (le_max_left ..) h⟩
  obtain ⟨f,hf⟩ := inj (G := (ZMod r.val)ˣ)
  let p : Ambient K := ⟨f.comp (cycMod K r.val), f.comp (cycClass r K)⟩
  have ok (v : FPlace K) (hv : v.p ≠ r) : At v p := by
    constructor
    · intro g hg; simp [p,cycMod_inertia v (Dirichlet.prime r hv) hg]
    · intro x; simp [p,cycClass_finite r v hv]
  have ne : ∀ v ∈ S, v.p ≠ r := fun v hv e =>
    (ne_of_lt ((Finset.le_sup (f := fun w => w.p.val) hv).trans_lt
      ((le_max_right ..).trans_lt h))) (congrArg Subtype.val e)
  have mem : p ∈ pairs S :=
    ⟨Eventually.mono ((cycMod_open_ker K r.val).mem_nhds (cycMod K r.val).ker.one_mem)
        (fun x (hx : cycMod K r.val x = 1) => by simp [p,hx]),
     (cycClass_small r K).mono (fun _ hx => by simp [p,hx]),
     (FPlace.tendsto_p.eventually (eventually_cofinite_ne r)).mono ok,
     fun v hv => ok v (ne v hv)⟩
  refine ⟨⟨p,mem⟩, ?_, ?_⟩
  · rintro ⟨v,hv⟩
    change orderOf (f (cycMod K r.val v.arithFrob)) = orderOf (v.q : ZMod r.val)
    rw [orderOf_injective f hf, ← cycMod_arithFrob v (Dirichlet.prime r (ne v hv))]
    exact (orderOf_injective (Units.coeHom _) Units.val_injective _).symm
  · intro v hv
    change f (cycClass r K _) ≠ 1
    rw [cycClass_minus r v hv, ← map_one f]
    intro e
    exact ZMod.neg_one_ne_one (congrArg Units.val (hf e))

private def gal (p : pairs S) : GChar K :=
  ⟨p.1.1, Subgroup.isOpen_of_mem_nhds _ p.2.1⟩


private lemma toAux (p : pairs S) {n : ℕ}
    (h : ∀ v, n ∣ orderOf (frob S v p))
    (odd : ∀ v, v.localDegree = 1 → arch S v p ≠ 1) :
    Nonempty (CyclicAux S n) := by
  refine (gal S p).auxiliary p.1.2 (Subgroup.isOpen_of_mem_nhds _ p.2.2.1)
    (p.2.2.2.1.mono ?_) ?_ (fun v hv => h ⟨v,hv⟩) odd
  · exact fun _ h => ⟨fun _ hx => h.1 _ hx,h.2⟩
  · intro v hv
    have m := p.2.2.2.2 v hv
    exact ⟨fun _ hx => m.1 _ hx,m.2⟩

theorem exists_aux {n : ℕ} (hn : 0 < n) : Nonempty (CyclicAux S n) := by
  obtain ⟨r,hr,_⟩ := high_prime (show 1 < 2 by decide) (bound S) hn
  obtain ⟨p,_,odd⟩ := cyclo S hr
  let m := (gal S p).order
  have m0 : 0 < m := (gal S p).pos
  have high (v : S) (k : ℕ) (k0 : 0 < k) : ∃ q, k ∣ orderOf (frob S v q) := by
    obtain ⟨t,ht,d⟩ := high_prime v.1.one_lt_q (bound S) k0
    obtain ⟨q,hq,_⟩ := cyclo S ht
    exact ⟨q, by rwa [hq]⟩
  obtain ⟨q,hq⟩ := simultaneous _ high (show 0 < n * (2 * m) by positivity)
  apply toAux S (p * q^2)
  · intro w
    have e : frob S w p ^ m = 1 := (gal S p).pow_order _
    refine dvd_trans ?_ (orderOf_pow_dvd m)
    rw [map_mul, map_pow, mul_pow, e, one_mul, ← pow_mul]
    exact cancel _ (by positivity) (hq w)
  · intro v hv
    have e : arch S v q ^ 2 = 1 := by
      change q.1.2 (lip (.infinite v) (-1)) ^ 2 = 1
      rw [← map_pow, ← map_pow, sq]
      simp
    rw [map_mul, map_pow, e, mul_one]
    exact odd v hv

end Auxiliary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

/-
Credit

high_prime uses the idea and similar code (modified) to
Nat.exists_prime_gt_modEq_one
(Mathlib/NumberTheory/PrimesCongruentOne.lean).
Credit notice for that source only (not authors of this file);
license copy `LICENSE` at the repository root:

Copyright (c) 2020 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
