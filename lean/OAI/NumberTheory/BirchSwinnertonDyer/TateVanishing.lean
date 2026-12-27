module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.TateVanishing.TateVanishing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Indep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Drops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.muS.BaselineImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lengths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Clearing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ratio


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.TateProof
open Common P4 _root_.CategoryTheory CategoryTheory Function CRep SampleSeed

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
variable {S : Finset Nat.Primes} {p : Nat.Primes}

section
local notation "r" => Ref.canon ℚ

private lemma size_arch {R : Type} [CommRing R] (M : CRep R (GalS ℚ S))
    (h : Surjective (M.locInfiniteH r 0)) :
    Nat.card M.Pr = Nat.card (M.locInfiniteH r 1).ker := by
  have loc (i) (x : M.H i) : M.locInfiniteH r i x ratInf = homologyMap M.toLeft i x :=
    M.locInfiniteH_apply ..
  have sur : Surjective (homologyMap M.toLeft 0) := by
    classical
    intro y
    obtain ⟨x, hx⟩ := h (Pi.single ratInf y)
    exact ⟨x, by rw [← loc, hx, Pi.single_eq_same]⟩
  let f : M.plusH 1 ⟶ M.H 1 := homologyMap (mappingFiber.π M.toLeft) 1
  have hi : Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro x hx
    obtain ⟨y, rfl⟩ := ((mappingFiber.exact₁' M.toLeft 0 1 rfl).ex _).mp hx
    exact ((mappingFiber.exact₃' M.toLeft 0 1 rfl).ex y).mpr (sur y)
  have e : f.hom.range = (M.locInfiniteH r 1).ker := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    refine ((mappingFiber.exact₂ M.toLeft 1).ex x).symm.trans ?_
    rw [← loc]
    exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i ratInf]; exact h,
      fun h => congrFun h ratInf⟩
  rw [← e]
  exact Nat.card_congr (M.prEquiv.trans (.ofInjective _ hi)).toEquiv

private lemma fixed_two (M : CRep ℤ (GalS ℚ S)) (h : Nat.card M = 2)
    (g : GalS ℚ S) (x : M) : M.ρ g x = x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  apply ((Nat.card_eq_two_iff' 0).mp h).unique _ hx
  intro he
  apply hx
  have h1 := congrArg (M.ρ g⁻¹) he
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at h1
  exact h1

private lemma iso_two (M N : CRep ℤ (GalS ℚ S)) [DiscreteTopology M] [DiscreteTopology N]
    (h : Nat.card M = 2) (h' : Nat.card N = 2) : Nonempty (M ≅ N) := by
  let f := addEquivOfPrimeCardEq h h'
  refine ⟨⟨Hom.ofAdd f ?_ continuous_of_discreteTopology,
    Hom.ofAdd f.symm ?_ continuous_of_discreteTopology,
    hom_ext f.left_inv, hom_ext f.right_inv⟩⟩ <;>
    intro g x <;> rw [fixed_two M h, fixed_two N h']

private lemma size_two (M : CRep ℤ (GalS ℚ S)) [DiscreteTopology M]
    (h : Nat.card M = 2) (hS : SupportedOn S 2) :
    Nat.card M.Pr = 2 ^ S.card := by
  obtain ⟨e⟩ := iso_two M (muS ℚ 2 hS) h (muS.card ..)
  rw [Nat.card_congr (prCongr e).toEquiv,
    size_arch _ (muS.surjective_locInfiniteH_zero hS r), muS.card_ker_infinite]

end

private def w : Nat.Primes := ⟨2, Nat.prime_two⟩

private lemma at_two (M : CRep ℤ_[w] (GalS ℚ {w}))
    [Module.Finite ℤ_[w] M] [Module.Free ℤ_[w] M] [IsModuleTopology ℤ_[w] M]
    (rk : Module.finrank ℤ_[w] M = 1) : M.PrOK := by
  have hp : w ∈ ({w} : Finset _) := Finset.mem_singleton_self _
  have h : Nat.card (M.modPow 1) = 2 := by
    change Nat.card (ModPow w 1 M) = _
    rw [FGP.card_eq w, FGP.alog_modPow, rk, FGP.alog_tors_of_tf, add_zero, one_mul, pow_one]
    rfl
  have k : alog w (M.modPow 1).Pr = 1 := by
    apply alog_of_card
    exact size_two (M.modPow 1).ab h (.prime hp)
  rw [(M.prRank hp).count 1, rk] at k
  exact ((M.prRank hp).criterion.mp (show M.gapPr 1 < 1 by omega)).1

section
variable (n : ℕ)
local notation "V" => tate.obj n

private lemma small (hp : p ∈ S) : (V).Small S p :=
  Finset.insert_eq_of_mem hp ▸ ((Supports.falls (Y := tate) (S := S) trivial n).small p)

variable (hn : 0 < n)
include hn

private lemma pr_ok (hp : p ∈ S) :
    tate.ready n p ↔ ((V).repS (small n hp)).PrOK :=
  (tate.ready_iff_full n hn p).trans (((tate.clean n hn).rigid p).full_iff hp _)

private lemma always_ok (hp : p ∈ S) :
    ((V).repS (small n hp)).PrOK := by
  apply (pr_ok n hn hp).mp
  refine tate.ready_of_ready n hn ⟨w, (pr_ok n hn (Finset.mem_singleton_self w)).mpr ?_⟩ p
  apply at_two
  exact (Module.finrank_fintype_fun_eq_card ..).trans Fintype.card_unit

end

private abbrev rat (V : Coeff) (h : V.Small S p) : CRep ℚ_[p] (GalS ℚ S) :=
  (V.matRep p).V.descend fun v hv => by
    rw [MatRep.ker_V, ← MatRep.ker_toCRep]; exact h v hv

private def sheet (V : Coeff) (h : V.Small S p) : (rat V h).ZLattice p where
  T := V.repS h
  inc := ⟨(V.matRep p).zInc.hom, by
    intro g
    obtain ⟨g, rfl⟩ := GalRam.proj_surjective _ _ g
    exact (V.matRep p).zInc.comm g, (V.matRep p).zInc.cont⟩
  injective := (V.matRep p).zLattice.injective
  span := (V.matRep p).zLattice.span

private lemma integral_torsion (M : CRep ℤ_[p] (GalS ℚ S))
    (h : Finite (M.plusH 2)) (x : M.H 2) : ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  let b := Nat.card (GalAbs ratInf.Completion)
  obtain ⟨y, hy⟩ := ((mappingFiber.exact₂ M.toLeft 2).ex (b • x)).mp
    (by rw [map_nsmul]; exact card_smul_H (G := GalAbs ratInf.Completion) M.leftArch (by decide) _)
  refine ⟨Nat.card (M.plusH 2) * b, mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne', ?_⟩
  rw [mul_smul, ← hy, ← map_nsmul, card_nsmul_eq_zero', map_zero]

private lemma rational_vanish {W : CRep ℚ_[p] (GalS ℚ S)}
    [IsModuleTopology ℚ_[p] W] (L : W.ZLattice p)
    (hp : p ∈ S) (h : L.T.PrOK) (x : W.H 2) : x = 0 := by
  obtain ⟨n, y, hy⟩ := (L.invertsP_H 2).surj x
  obtain ⟨k, hk, hk'⟩ := integral_torsion L.T ((L.T.prRank hp).ok.mp h) y
  have hv : ((k * p.val ^ n : ℕ) : ℚ_[p]) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul, mul_smul, ← hy, ← map_nsmul, hk', map_zero]
  exact (smul_eq_zero.mp hv).resolve_left
    (Nat.cast_ne_zero.mpr (mul_ne_zero hk (pow_ne_zero _ p.prop.ne_zero)))

private lemma raw (M : CRep ℚ_[p] (GalS ℚ S))
    (h : ∀ x : M.H 2, x = 0)
    (z : GalAbs ℚ → GalAbs ℚ → M)
    (hc : Continuous (uncurry z))
    (same : ∀ g g' k k', GalS.proj ℚ S g = GalS.proj ℚ S g' →
      GalS.proj ℚ S k = GalS.proj ℚ S k' → z g k = z g' k')
    (hz : ∀ g k t, M.ρ (GalS.proj ℚ S g) (z k t) - z (g*k) t + z g (k*t) - z g k = 0) :
    ∃ b : GalS ℚ S → M, Continuous b ∧
      ∀ g k, M.ρ (GalS.proj ℚ S g) (b (GalS.proj ℚ S k)) -
        b (GalS.proj ℚ S (g*k)) + b (GalS.proj ℚ S g) = z g k := by
  let q := GalS.proj ℚ S
  have surjq : Surjective q := GalRam.proj_surjective _ _
  choose s hs using fun x => surjq x
  let u : GalS ℚ S × GalS ℚ S → M := fun x => z (s x.1) (s x.2)
  have eq (g k) : u (q g, q k) = z g k := same _ _ _ _ (hs _) (hs _)
  have cu : Continuous u :=
    ((q.continuous.prodMap q.continuous).isClosedMap.isQuotientMap (q.continuous.prodMap q.continuous)
      (surjq.prodMap surjq)).continuous_iff.mpr
      (hc.congr (fun x => (eq x.1 x.2).symm))
  let a : M.Cochain 2 := ⟨_, cu.comp ((continuous_apply (0 : Fin 2)).prodMk (continuous_apply 1))⟩
  have eqa (g k) : ev2 (M := M) a (q g) (q k) = z g k := eq g k
  have ha : M.cochains.d 2 (2+1) a = 0 := by
    rw [cycle2_iff]
    intro x y v
    obtain ⟨g, rfl⟩ := surjq x
    obtain ⟨k, rfl⟩ := surjq y
    obtain ⟨t, rfl⟩ := surjq v
    rw [← map_mul, ← map_mul, eqa, eqa, eqa, eqa]
    exact hz g k t
  obtain ⟨b, hb⟩ := (M.cochains.cls_eq_zero_iff' 2 1 rfl a ha).mp (h _)
  refine ⟨ev1 b, (ContinuousMap.continuous b).comp (continuous_pi fun _ => continuous_id), fun g k => ?_⟩
  rw [map_mul, ← ev2_d, hb]
  exact eqa g k

open BSDSpec SAC Laurent TateVanishing

private lemma tw (n : ℕ) (hp : p ∈ S) (g : G)
    (x : rat _ (small n hp)) (i) :
    (rat _ (small n hp)).ρ (GalS.proj ℚ S g) x i = twist p (n+1) g * x i := by
  change (∑ j, algebraMap ℤ_[p] ℚ_[p] ((tate.obj n).act p g i j) * x j) = _
  have : Unique (tate.obj n).ι := inferInstanceAs (Unique Unit)
  rw [Fintype.sum_unique, Subsingleton.elim default i, Coeff.shift_act, Matrix.smul_apply,
    smul_eq_mul]
  change algebraMap ℤ_[p] ℚ_[p] (_ * Coeff.tate.act p g i i) * x i = _
  rw [Coeff.tate_act_apply, map_mul, map_pow, ← pow_succ]
  rfl

private lemma tr (i : G) :
    Trivial S i ↔ GalS.proj ℚ S i = 1 := by
  rw [P3.Spec.trivial_iff, ← GalRam.proj_ker]; rfl

end BSD.P6.TateProof

open BSD BSD.Common BSD.P6.TateProof Function
namespace BSDSpec.TateVanishing

public theorem theorem_proved : Theorem := by
  intro S p hp m hm z hc hs hz
  obtain _ | n := m
  · omega
  let M := rat _ (small n hp)
  have h := rational_vanish (sheet _ (small n hp)) hp (always_ok n (by omega) hp)
  obtain ⟨b, cb, hb⟩ := raw M h (fun g k _ => z g k) (continuous_pi fun _ => hc)
    (by
      intro g g' k k' hg hk
      have v := hs g k (g⁻¹*g') (k⁻¹*k')
        (by rw [tr, map_mul, map_inv, hg, inv_mul_cancel])
        (by rw [tr, map_mul, map_inv, hk, inv_mul_cancel])
      rw [mul_inv_cancel_left, mul_inv_cancel_left] at v
      exact funext fun _ => v.symm)
    (by
      intro g k t
      funext i
      rw [Pi.sub_apply, Pi.add_apply, Pi.sub_apply, tw n hp]
      exact hz g k t)
  refine ⟨fun g => b (GalS.proj ℚ S g) (), (continuous_apply _).comp (cb.comp
    (GalS.proj ℚ S).continuous), fun g i hi => ?_, fun g k => ?_⟩
  · beta_reduce
    rw [map_mul, (tr _).mp hi, mul_one]
  · rw [← tw n hp]
    exact congrFun (hb g k) ()

end BSDSpec.TateVanishing

end OAI.NumberTheory.BirchSwinnertonDyer
