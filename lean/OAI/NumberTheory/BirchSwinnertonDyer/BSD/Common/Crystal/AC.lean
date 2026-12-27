module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Bound

/-!
# The test A_cris→A_cris/p

Reduction receives O_C via lifting to A_cris and taking p-th power.
We can iterate Frobenius enough times so that the composite from O_K
factors through the residue field k. Then we are under a frame and
the Galois action and q-th Frobenius fix that frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

open Hodge IsLocalRing
open scoped BSD.LocalIntAlgebra

variable (p : Nat.Primes)

instance : Regular p (ACris p) := ⟨ACris.regular_p p⟩

abbrev AC : Test p :=
  Test.viaIdeal (pIdeal p (ACris p)) inferInstance (Ideal.subset_span rfl)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (p_mem_pdIdeal (Ideal.subset_span rfl))))


variable {p}

namespace AC

lemma red_zero (x : ACris p) : (AC p).red x = 0 ↔ (p : ACris p) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

@[instance_reducible] def endo (f : ACris p →+* ACris p) : (AC p).Hom (AC p) :=
  Test.ofRing f fun x h => by
    obtain ⟨y, hy⟩ := (red_zero x).mp h
    refine (red_zero (f x)).mpr ⟨f y, ?_⟩
    rw [hy, map_mul, map_natCast]

def gal (g : Gp p) := endo (p:=p) (MulSemiringAction.toRingHom _ _ g)

lemma gal_r (g : Gp p) (x : ACris p) : (gal g).r x = g • x := rfl

def φ (p : Nat.Primes) : ℕ → (AC p).Hom (AC p)
  | 0 => (AC p).id
  | n+1 => (φ p n).trans (endo ACris.phi.toRingHom)

lemma φ_r (n) (x : ACris p) : (φ p n).r x = ACris.phi^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]; rfl

lemma φ_s (n) (x) : (φ p n).s x = x^(p.val^n) := by
  induction n with
  | zero => rw [pow_zero,pow_one]; rfl
  | succ n ih =>
    rw [pow_succ,pow_mul, ← ih]
    let f := endo (p:=p) ACris.phi.toRingHom
    change f.s _ = _
    obtain ⟨y,h⟩ := (AC p).surj ((φ p n).s x)
    rw [← h, ← f.comm, ← map_pow, ← sub_eq_zero, ← map_sub, red_zero]
    exact (ACris.LiftPhi.mod (F:=ACris.phi.toRingHom) ACris.phi_ainf y)

end AC

/-- Setup for evaluating periods. -/
structure Setup (K : Base p) where
  F : Frame p (LocalRes K)
  i : F.test.Hom (AC p)
  red : CpInt p →+* (AC p).S
  e : ℕ
  theta (x : ACris p) : red (ACris.θ x) = (AC p).red (x ^ (p.val^e))
  sq : red.comp (algebraMap (LocalInt K) _) = i.s.comp (residue _)
  fixGal (g : GalAbs K) : i.trans (AC.gal (K.iota g)) = i
  fixPhi (d : ℕ) (h : p.val^d = Nat.card (LocalRes K)) : i.trans (AC.φ p d) = i

lemma Setup.smul {K : Base p} (s : Setup K) (g : Gp p) (x : CpInt p) :
    s.red (g • x) = (AC.gal g).s (s.red x) := by
  obtain ⟨y,rfl⟩ := ACris.θ_surjective p x
  rw [← ACris.θ_smul, s.theta,s.theta, ← Test.Hom.comm,AC.gal_r,smul_pow']

private lemma jump (K : Base p) :
    ∃ n : ℕ, ∀ x : LocalInt K, residue _ x = 0 → (p:LocalInt K) ∣ x^(p.val^n) := by
  obtain ⟨x,hx,h⟩ := (LocalInt.isClosed_ideal (maximalIdeal (LocalInt K))).isCompact.exists_isMaxOn
    ⟨0, (maximalIdeal _).zero_mem⟩ continuous_norm.continuousOn
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr
    (show (p:LocalInt K) ≠ 0 by exact_mod_cast p.2.ne_zero)) (LocalInt.mem_maximalIdeal_iff.mp hx)
  refine ⟨n,fun y hy => LocalInt.dvd_iff.mpr ?_⟩
  rw [norm_pow]
  exact ((pow_le_pow_left₀ (norm_nonneg _) (h ((residue_eq_zero_iff _).mp hy)) _).trans
    (pow_le_pow_of_le_one (norm_nonneg _) x.norm_le_one
      (Nat.lt_pow_self p.2.one_lt).le)).trans hn.le

theorem setup (K : Base p) : Nonempty (Setup K) := by
  let f := (AC.φ p 1).s.comp (AC p).red
  have kf : RingHom.ker ACris.θ ≤ RingHom.ker f := by
    intro x hx
    change (AC.φ p 1).s ((AC p).red x) = _
    rw [AC.φ_s,pow_one, ← map_pow, AC.red_zero]
    obtain ⟨_,e,_⟩ := ACris.pd (p:=p) (x:=x) (by rw [show ACris.θ x=0 from hx]; exact dvd_zero _)
    exact ⟨_,e⟩
  let q := RingHom.liftOfSurjective _ (ACris.θ_surjective p) ⟨f,kf⟩
  obtain ⟨n,hn⟩ := jump K
  let red := (AC.φ p n).s.comp q
  have theta (x) : red (ACris.θ x) = (AC p).red (x^(p.val^(1+n))) := by
    rw [RingHom.comp_apply, RingHom.liftOfSurjective_comp_apply]
    change (AC.φ p n).s ((AC.φ p 1).s ((AC p).red x)) = _
    rw [AC.φ_s,AC.φ_s,← pow_mul, ← pow_add,map_pow]
  let j := algebraMap (LocalInt K) (CpInt p)
  have ker : RingHom.ker (residue _) ≤ RingHom.ker (red.comp j) := by
    intro x hx
    change (AC.φ p n).s (q (j x)) = 0
    rw [AC.φ_s,← map_pow,← map_pow]
    obtain ⟨z,e⟩ := hn _ hx
    rw [e,map_mul,map_mul,map_natCast,map_natCast,(AC p).p_zero,zero_mul]
  let l := RingHom.liftOfSurjective _ residue_surjective ⟨_,ker⟩
  have := charP_localRes K p
  have : IsAdicComplete (AC p).J (AC p).R := by
    have : (AC p).J = pIdeal p _ := by
      ext; rw [pIdeal,Ideal.mem_span_singleton]; apply AC.red_zero
    rw [this]
    exact inferInstanceAs (Complete p (ACris p))
  obtain ⟨F,i,h,u⟩ := Frame.initial (AC p) l
  have sq x : i.s (residue _ x) = red (j x) := by
    rw [h]; apply RingHom.liftOfSurjective_comp_apply
  refine ⟨F,i,red,_,theta,(RingHom.ext sq).symm,fun g => u _ ?_,fun d hd => u _ ?_⟩
  · refine Eq.trans (RingHom.ext (fun x => ?_)) h
    obtain ⟨x,rfl⟩ := residue_surjective x
    change (AC.gal _).s (i.s _) = _
    rw [sq]
    have fixed : K.iota g • (j x) = j x := Subtype.ext (K.smul_algebraMap_cp g x)
    obtain ⟨y,e⟩ := ACris.θ_surjective p (j x)
    rw [← e,theta,← Test.Hom.comm,AC.gal_r,smul_pow',← theta,ACris.θ_smul,e,fixed,← e,theta]
  · refine Eq.trans (RingHom.ext (fun (x : LocalRes K) => ?_)) h
    change (AC.φ p d).s (i.s x) = _
    let := Fintype.ofFinite (LocalRes K)
    rw [AC.φ_s,hd,← map_pow, Nat.card_eq_fintype_card,FiniteField.pow_card]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
