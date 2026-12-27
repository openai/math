module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp

@[expose] public section

noncomputable section

/-!
Finite levels of the dyadic example. We compute the two compact orders,
and the splitting in degree two. In place of the final order check via
second degree PT and Kummer we use third degree PT and Euler zero.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample

open Common _root_.CategoryTheory CategoryTheory Function

/-- Trivial 2-adic lattice. -/
abbrev T : CRep R (GalS ℚ S) :=
  CRep.of (W := R) 1 continuous_snd

/-- The trivial coefficient ℤ₂/2ⁿℤ₂. -/
abbrev M (n : ℕ) := T.modPow n

lemma triv : Triv T := fun _ => rfl

lemma trivM (n : ℕ) : Triv (M n) := by
  intro g
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := T.toModPow_surjective n x
  exact T.modPow_ρ_mk n g x

lemma killed (n : ℕ) : KilledBy (2 ^ n) (M n) := ModPow.nsmul_eq_zero

lemma supported (n : ℕ) : SupportedOn S (2 ^ n) :=
  (SupportedOn.prime mem).pow n

lemma admissible (n : ℕ) : Admissible S (M n) :=
  (killed n).admissible (supported n)

lemma card_M (n : ℕ) : Nat.card (M n) = 2 ^ n :=
  (Nat.card_congr (FGP.modPowEquivCyc p n).toEquiv).trans (FGP.cyc_card p n)

def reduce (n : ℕ) : M n →+ ZMod (p.val ^ n) :=
  ModPow.lift p n (PadicInt.toZModPow (p := p) n).toAddMonoidHom
    (fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])

lemma reduce_bijective (n : ℕ) : Bijective (reduce n) := by
  rw [Nat.bijective_iff_surjective_and_card]
  refine ⟨fun x => ?_, by rw [card_M, Nat.card_zmod, pval]⟩
  obtain ⟨x,rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n) x
  exact ⟨T.toModPow n x,rfl⟩

def residue (n : ℕ) : M n ≃+ ZMod (p.val ^ n) :=
  AddEquiv.ofBijective _ (reduce_bijective n)

lemma residue_mk (n : ℕ) (x : T) :
    residue n (T.toModPow n x) = PadicInt.toZModPow (p := p) n x := rfl

def gen (n : ℕ) : M n := T.toModPow n 1

lemma residue_gen (n : ℕ) : residue n (gen n) = 1 :=
  map_one (PadicInt.toZModPow (p := p) n)

lemma gen_spans {n : ℕ} (x : M n) : ∃ k : ℕ, x = k • gen n := by
  refine ⟨(residue n x).val, (residue n).injective ?_⟩
  rw [map_nsmul, residue_gen, nsmul_one, ZMod.natCast_zmod_val]

/-- Element of order 2. -/
def half (n : ℕ) : M (n+1) :=
  (2 ^ n : ℕ) • gen (n+1)

lemma half_ne (n : ℕ) : half n ≠ 0 := by
  intro h
  have g := congrArg (residue (n+1)) h
  rw [half, map_nsmul, residue_gen, nsmul_one, map_zero, ZMod.natCast_eq_zero_iff, pval] at g
  exact Nat.not_dvd_of_pos_of_lt (by positivity)
    (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) n.lt_succ_self) g

lemma twice_half (n : ℕ) : half n + half n = 0 := by
  rw [← two_nsmul, half, ← mul_nsmul, ← pow_succ]
  exact killed _ _

lemma drop_half (n : ℕ) : T.modPowDesc (Nat.le_succ n) (half n) = 0 := by
  rw [half, map_nsmul]
  exact killed _ _

abbrev RealCharacters (r : Ref ℚ) (n : ℕ) :=
  ((M n).loc r arch).H 1

open scoped Classical in
def sign (r : Ref ℚ) (n : ℕ) : ((M (n+1)).loc r arch).Z1 :=
  .mk (fun σ => if σ = 1 then 0 else half n)
    (by
      have : Finite (GalAbs arch.val.Completion) := Nat.finite_of_card_ne_zero
        (fun h => (by decide : (2:ℕ) ≠ 0) ((ratInf.card_two ratInf.isReal_rat).symm.trans h))
      exact continuous_of_discreteTopology) (by
      intro σ τ
      rw [(trivM _).loc r arch σ, Module.End.one_apply]
      by_cases h : σ = 1
      · simp [h]
      by_cases k : τ = 1
      · simp [k]
      have : σ * τ = 1 := by
        rw [(ratInf.local_eq_or σ).resolve_left h, (ratInf.local_eq_or τ).resolve_left k,
          ← sq, IPlace.localConj_sq]
      rw [_root_.ite_eq_left this, _root_.ite_eq_right h, _root_.ite_eq_right k]
      exact (twice_half n).symm)

/-- The real character sending complex conjugation to the nonzero element of order two. -/
def anomaly (r : Ref ℚ) (n : ℕ) : RealCharacters r (n+1) :=
  ((M (n+1)).loc r arch).cls1 (sign r n)

lemma char_anomaly (r : Ref ℚ) (n : ℕ) (σ) (hσ : σ ≠ 1) :
    ((trivM _).loc r arch).char (anomaly r n) σ = half n := by
  rw [anomaly, Triv.char_cls]
  exact _root_.ite_eq_right hσ

lemma anomaly_ne (r : Ref ℚ) (n : ℕ) : anomaly r n ≠ 0 := by
  intro e
  have h := char_anomaly r n ratInf.localConj
    (fun h => ratInf.localConj_eq_one_iff.mp h ratInf.isReal_rat)
  rw [e, map_zero] at h
  exact half_ne n h.symm

lemma anomaly_drop (r : Ref ℚ) (n : ℕ) :
    ((T.modPowDesc (Nat.le_succ n)).loc r arch).H 1 (anomaly r n) = 0 := by
  rw [anomaly, map_cls]
  refine (congrArg _ (CRep.Z1.ext ?_)).trans (map_zero _)
  classical
  intro σ
  change T.modPowDesc (Nat.le_succ n) (if σ = 1 then 0 else half n) = 0
  split
  · exact map_zero _
  · exact drop_half n

/-! ### Count via PT -/

private lemma plus_minus {n : ℕ}
    (f : (M n).absGal.ab ⟶ muRep ℚ (2 ^ n)) (x : M n) :
    muRep.val (f x) = 1 ∨ muRep.val (f x) = -1 := by
  have h (σ : GalAbs ℚ) : σ (muRep.val (f x)) = muRep.val (f x) := by
    rw [← muRep.val_ρ, ← f.comm]
    change muRep.val (f ((M n).ρ (GalS.proj _ _ σ) x)) = _
    rw [trivM _ _]
    rfl
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_bot_iff_fixed _).mpr h
  change algebraMap ℚ (AlgebraicClosure ℚ) a = _ at ha
  have hp : a ^ (2 ^ n : ℕ) = 1 :=
    (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by
      rw [map_pow, ha, muRep.pow_val, map_one])
  rw [← ha]
  rcases (pow_eq_one_iff_of_ne_zero (by positivity)).mp hp with e|⟨e,-⟩ <;> simp [e]

lemma bound_three (r : Ref ℚ) (n : ℕ) : Nat.card ((M n).Hc r 3) ≤ 2 := by
  classical
  rw [(M n).card_Hc_three_hom_abs r (supported n) (killed n)]
  let b (f : (M n).absGal.ab ⟶ muRep ℚ (2 ^ n)) :=
    decide (muRep.val (f (gen n)) = 1)
  refine (Nat.card_le_card_of_injective b ?_).trans (by simp)
  intro f g h
  have e : f (gen n) = g (gen n) := by
    have iff : muRep.val (f (gen n)) = 1 ↔ muRep.val (g (gen n)) = 1 := by simpa [b] using h
    apply muRep.ext
    by_cases h' : muRep.val (f (gen n)) = 1
    · exact h'.trans (iff.mp h').symm
    · rw [(plus_minus f _).resolve_left h', (plus_minus g _).resolve_left (iff.not.mp h')]
  refine CRep.hom_ext fun x => ?_
  obtain ⟨k,rfl⟩ := gen_spans x
  rw [map_nsmul, e, map_nsmul]

lemma card_one (r : Ref ℚ) (n : ℕ) :
    Nat.card ((M n).Hc r 1) = 2 ^ n :=
  (Nat.card_congr (Equiv.ofBijective _ ((trivM n).constants r)).symm).trans
    ((Nat.card_congr ((trivM n).loc r arch).constant.toEquiv).trans (card_M n))

variable (r : Ref ℚ)

lemma hc_zero (i : ℤ) : Subsingleton ((M 0).Hc r i) := by
  have h (x : (M 0).Hc r i) : x = 0 := by
    simpa using (M 0).killedBy_Hc r (killed 0) i x
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- Exponent of the expected dyadic size in degree two, all precisions. -/
def extra (n : ℕ) : ℕ := if n = 0 then 0 else n + 1

lemma hc_finite (n : ℕ) (i) : Finite ((M n).Hc r i) :=
  (M n).finite_Hc r (admissible n) i

lemma real_finite (n : ℕ) : Finite (RealCharacters r n) := by
  have := hc_finite r n
  have := Finite.of_injective _ ((trivM n).pair_injective r)
  exact Finite.of_injective (Prod.mk (0 : M n)) fun _ _ h => congrArg Prod.snd h

lemma bound_real (n : ℕ) :
    (if n = 0 then 1 else 2) ≤ Nat.card (RealCharacters r n) := by
  have := real_finite r
  cases n with
  | zero => exact Nat.card_pos
  | succ n => exact Finite.one_lt_card_iff_nontrivial.mpr ⟨_,_,anomaly_ne r n⟩

lemma real_le_three (n : ℕ) :
    Nat.card (RealCharacters r n) ≤ Nat.card ((M n).Hc r 3) := by
  have := hc_finite r n
  have h := Nat.card_le_card_of_injective _ ((trivM n).pair_injective r)
  rw [Nat.card_prod, card_M, ← (M n).euler_compact r (admissible n), card_one] at h
  exact le_of_mul_le_mul_left h (by positivity)

lemma card_three (n : ℕ) : Nat.card ((M n).Hc r 3) = if n = 0 then 1 else 2 := by
  cases n with
  | zero =>
    have := hc_zero r 3
    exact Nat.card_unique
  | succ n =>
    exact (bound_three r _).antisymm ((bound_real r (n+1)).trans (real_le_three r _))

lemma card_real (n : ℕ) : Nat.card (RealCharacters r n) = if n = 0 then 1 else 2 :=
  ((real_le_three r n).trans (card_three r n).le).antisymm (bound_real r n)

lemma card_two (n : ℕ) : Nat.card ((M n).Hc r 2) = 2 ^ extra n := by
  rw [← (M n).euler_compact r (admissible n), card_one, card_three]
  cases n <;> simp [extra, pow_succ]

/-- Every degree-two class is uniquely a dyadic unramified character plus
a real character, via local boundary maps. -/
lemma basis (n : ℕ) : Bijective ((trivM n).pair r) := by
  have := hc_finite r n
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨(trivM n).pair_injective r, ?_⟩
  rw [Nat.card_prod, card_M, ← (M n).euler_compact r (admissible n), card_one,
    card_three, card_real]

lemma real_eq_anomaly (n : ℕ) (y : RealCharacters r (n+1)) (h : y ≠ 0) :
    y = anomaly r n :=
  ((Nat.card_eq_two_iff' (0 : RealCharacters r (n+1))).mp (card_real r (n+1))).unique
    h (anomaly_ne r n)

/-- The transition reduces the dyadic component and kills the real one. -/
lemma drop_pair (n : ℕ) (x : M (n+1)) (y : RealCharacters r (n+1)) :
    (T.modPowDesc (Nat.le_succ n)).Hc r (1+1) ((trivM _).pair r (x,y)) =
      (trivM n).pair r (T.modPowDesc (Nat.le_succ n) x, 0) := by
  rw [Triv.map_pair _ _ (trivM n)]
  by_cases h : y = 0
  · rw [h, map_zero]
  · rw [real_eq_anomaly r n y h, anomaly_drop]

lemma drop_pair_iff (n : ℕ) (x : M n) (y : RealCharacters r n) :
    (trivM n).pair r (x,y) ∈ Set.range ((T.modPowDesc (Nat.le_succ n)).Hc r (1+1)) ↔ y = 0 := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := (basis r (n+1)).surjective z
    rw [drop_pair] at h
    exact congrArg Prod.snd ((basis r n).injective h.symm)
  · rintro rfl
    obtain ⟨x,rfl⟩ := T.modPowDesc_surjective (Nat.le_succ n) x
    exact ⟨_, drop_pair r n x 0⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample
