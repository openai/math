module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.VoucherAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic

/-!
# Primarity of Gaussian twists

Artifacts of working simultaneously over ℚ and its imaginary quadratic
extension. Geometrically nothing new over that extension. Locally we
include 2 in bad sets.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter
namespace BSD.P4.Coeff.GaussImpl
open Common
variable {A B : Coeff}

private theorem finiteRange (h : A.KTrivial) (p : Nat.Primes) :
    (Set.range (A.localRep p).act).Finite := by
  refine (Set.toFinite {1, A.conj.castInt ℤ_[p]}).subset ?_
  rintro _ ⟨g,rfl⟩
  rw [atPrime_act]
  by_cases hg : (ratPlace p).loc g ∈ gaussSub
  · exact Or.inl (h _ _ hg)
  · exact Or.inr (h.act_notMem p hg)

private theorem unram (h : A.KTrivial) {p : Nat.Primes} (hp : (p : ℕ) ≠ 2)
    (ℓ : Nat.Primes) (g : GalAbs ℚ_[p]) (hg : g ∈ localInertia ℚ_[p]) :
    (A.atPrime p ℓ).act g = 1 := by
  rw [atPrime_act]
  apply h
  rw [← gaussChar_eq_one, ← Units.val_inj, val_gaussChar]
  have h4 : ¬ p.val ∣ 4 := fun hd =>
    hp ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp (p.2.dvd_of_dvd_pow (n := 2) hd))
  have : cycMod ℚ 4 ((ratPlace p).loc g) = 1 :=
    cycMod_inertia (ratPlace p) h4 ⟨g,hg,rfl⟩
  rw [this]; simp

public theorem drWeights (h : A.KTrivial) : A.DRWeights 0 0 := drWeights_iff.mpr
  fun p => MatRep.drWeights_artin (finiteRange h p)

public theorem goodAt (h : A.KTrivial) {p : Nat.Primes} (hp : (p : ℕ) ≠ 2) :
    A.GoodAt p := by
  refine goodAt_iff.mpr ⟨?_, fun ℓ _ => unram h hp ℓ⟩
  exact MatRep.isCris_artin (finiteRange h p) (unram h hp p)

private theorem ram (h : A.KTrivial) (p : Nat.Primes) : A.RamBounded p := by
  let H : OpenSubgroup (GalAbs ℚ_[p]) :=
    gaussSub.comap (ratPlace p).loc.toMonoidHom (ratPlace p).loc.continuous
  obtain ⟨r,hr⟩ : ∃ r, localUpper ℚ_[p] r ≤ H.toSubgroup :=
    exists_localUpper_le _ _ H.isOpen
  exact ramBounded_iff.mpr ⟨r, fun ℓ _ g hg => h ℓ ((ratPlace p).loc g) (hr hg)⟩

private theorem effective (h : A.KTrivial) : A.Effective :=
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  ⟨(drWeights h).mono le_rfl zero_le_one,
    (eventually_cofinite_ne p).mono fun _ hp => goodAt h (fun h => hp (Subtype.ext h)),
    ram h⟩

private theorem criterion (h : A.Effective) (e : A.KIso B) (k : B.IsLow) :
    A.IsLow := by
  obtain ⟨Y, a, M, hY, ⟨f⟩⟩ := k.geometric
  exact isLow_iff.mpr ⟨h, Y, a, M, hY, ⟨e.trans f⟩⟩

public theorem isLow (h : A.KTrivial) : A.IsLow :=
  criterion (effective h) h.kIso (isLow_triv _)

public theorem isPrimary (h : A.KTrivial) : A.IsPrimary :=
  (isLow h).isPrimary

private theorem effective_tensor (h : A.Effective) (k : B.KTrivial) :
    (A.tensor B).Effective :=
  ⟨h.drWeights.tensor (drWeights k),
    (h.eventually_goodAt.and (effective k).eventually_goodAt).mono
      fun _ hp => hp.1.tensor hp.2,
    fun p => (h.ramBounded p).tensor (ram k p)⟩

public theorem gauss_low (h : A.IsLow) : A.gauss.IsLow :=
  criterion ((effective_tensor h.effective kTrivial_sign).of_iso A.tensorSignIso) A.gaussKIso h

open CategoryTheory

private noncomputable def GF : Coeff ⥤ Coeff where
  obj := Coeff.gauss
  map f := f.gauss
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma sum_gauss (A B : Coeff) : (A.sum B).gauss = A.gauss.sum B.gauss := by
  refine ext rfl (heq_of_eq (funext fun ℓ => MonoidHom.ext fun g => ?_))
  let c := ((gaussChar g).val : ℤ_[ℓ])
  change c • Matrix.fromBlocks (A.act ℓ g) 0 0 (B.act ℓ g) =
    Matrix.fromBlocks (c • A.act ℓ g) 0 0 (c • B.act ℓ g)
  simp only [Matrix.fromBlocks_smul, smul_zero]

private lemma shift_gauss (A : Coeff) (n : ℕ) :
    (A.shift n).gauss = A.gauss.shift n := by
  refine ext rfl (heq_of_eq (funext fun ℓ => MonoidHom.ext fun g => ?_))
  rw [gauss_act, shift_act]
  refine Eq.trans ?_ (A.gauss.shift_act n ℓ g).symm
  exact smul_comm ((gaussChar g).val : ℤ_[ℓ])
    (((cyc ℚ ℓ g).val : ℤ_[ℓ]) ^ n) (A.act ℓ g)

private lemma sticker_gauss (h : A.Sticker) : A.gauss.Sticker := by
  obtain ⟨C,n,hc,hn,⟨e⟩⟩ := h
  refine ⟨C.gauss, n, gauss_low hc, hn, ?_⟩
  rw [← shift_gauss]
  exact ⟨GF.mapIso e⟩


private lemma stamp_gauss {C : Coeff} {i : A ⟶ B} {p : B ⟶ C}
    (h : Stamp i p) : Stamp i.gauss p.gauss where
  on := h.on
  split := h.split
  sound := (h.sound.tensor (effective kTrivial_sign).sound).of_iso B.tensorSignIso
  kTrivial := fun ℓ _ hg => (gauss_act_mem _ _ hg).trans (h.kTrivial ℓ _ hg)
  vouch := h.vouch.gauss

public theorem gauss (h : A.IsPrimary) : A.gauss.IsPrimary := by
  rw [isPrimary_open] at h ⊢
  induction h with
  | low h => exact .low (gauss_low h)
  | sticker h on => exact .sticker (sticker_gauss h) on
  | stamp h _ ih => exact .stamp (stamp_gauss h) ih
  | sum _ _ i j => rw [sum_gauss]; exact .sum i j
  | iso _ e i => exact .iso i (GF.mapIso e)

end BSD.P4.Coeff.GaussImpl

end OAI.NumberTheory.BirchSwinnertonDyer
