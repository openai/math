module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Pair
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Weight-one Artin forms via converse
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

open Modular UpperHalfPlane CongruenceSubgroup Filter
open scoped ComplexConjugate ModularForm MatrixGroups

variable (A : ArtinRep ℚ) {M : ℕ}

@[expose] def f := qsum 1 A.a


lemma growth (hd : A.dim = 2) : PolyGrowth A.a :=
  PolyGrowth.of_isBigO (k:=2) (.of_bound 1 (Eventually.of_forall fun n => by simpa using A.norm_a hd n))

lemma qseries (hd : A.dim = 2) : QSeries 1 A.f A.a :=
  (A.growth hd).qseries zero_lt_one

lemma controlled (hd : A.dim = 2) : Controlled A.f :=
  ((A.growth hd).qsum_spec zero_lt_one).2

lemma good (hd : A.dim = 2) (hc : A.character qbarConj = 0)
    {p : Nat.Primes} (hp : ¬ p.val ∣ A.N) (hsq : A.δ p ^ 2 = 1) :
    Converse.Good A.N A.a (fun n => conj (A.a n)) (A.δ p) p.val := by
  refine ⟨⟨A.τ p, fun n => by rw [a_rec,sub_add_cancel],fun n => ?_⟩,fun χ hχ => ?_⟩
  · have ct : conj (A.τ p) = A.δ p * A.τ p := by
      have t := (A.poly_split p hd).2.2.2.2.2 (fun z => by simp [z] at hsq)
      conv_rhs => rw [← t, ← mul_assoc, ← sq,hsq,one_mul]
    have cd : conj (A.δ p) = A.δ p := by rcases sq_eq_one_iff.mp hsq with h|h <;> simp [h]
    dsimp only
    rw [A.a_rec,map_sub,map_mul,map_mul,cd,ct,apply_ite (starRingEnd ℂ),map_zero,sub_add_cancel]

  · have h' : χ⁻¹ ≠ 1 := by simpa
    have f := (A.tw p χ⁻¹).pair hd (by rw [character_tw,hc,mul_zero])
      (invDim_zero _ _ (A.fixedDim_tw p χ⁻¹ hp h'))
    have t (n : ℕ) : conj ((A.tw p χ⁻¹).a n) = χ n * conj (A.a n) := by
      rw [a_tw _ _ _ hp h',map_mul]
      congr 1
      change star (χ⁻¹ _) = _
      rw [MulChar.star_apply',inv_inv]
    simp only [t] at f
    rw [show (A.tw p χ⁻¹).a = _ from funext (A.a_tw p χ⁻¹ hp h')] at f
    have lift {a b} {n m : ℕ} [NeZero n] [NeZero m] (e : n = m) :
        Converse.Pair n a b → Converse.Pair m a b := by subst m; exact id
    exact lift (by rw [A.N_tw p χ⁻¹ hp h',hd]) f


lemma almost_not_dvd {m : ℕ} (h : 0 < m) :
    ∀ᶠ p : Nat.Primes in cofinite, ¬ p.val ∣ m := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ (show Tendsto _ cofinite cofinite from Subtype.val_injective.tendsto_cofinite)
  exact (ht.eventually (eventually_gt_atTop m)).mono fun _ => Nat.not_dvd_of_pos_of_lt h

lemma transform [NeZero M] (ω : ZMod M → ℂ)
    (hd : A.dim = 2) (hc : A.character qbarConj = 0) (hi : A.invDim = 0)
    (hsq : ∀ x, IsUnit x → ω x ^ 2 = 1)
    (he : ∀ᶠ p : Nat.Primes in cofinite, LinearMap.det (A.ρ (Frob p)) = ω p.val)
    {L : ℕ} [NeZero L] (hN : A.N ∣ L) (hM : M ∣ L)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 L) :
    A.f ∣[(1:ℤ)] γ = ω (γ 0 0) • A.f := by
  have good : ∀ᶠ p : Nat.Primes in cofinite,
      Converse.Good A.N A.a (fun n => conj (A.a n)) (ω p.val) p.val ∧ ω p.val ^ 2 = 1 := by
    filter_upwards [he,almost_not_dvd A.N_pos,almost_not_dvd (NeZero.pos M)] with p hp hp' hp''
    have sq := hsq _ ((ZMod.isUnit_iff_coprime ..).mpr (p.prop.coprime_iff_not_dvd.mpr hp''))
    rw [← A.δ_unram p hd hp'] at hp
    exact ⟨hp ▸ A.good hd hc hp' (by rwa [hp]),sq⟩
  obtain ⟨p,eq,h⟩ := (Converse.signs (A.pair hd hc hi) (A.qseries hd)
    (fun p => ω p.val) good hN hγ).exists
  have ep : (p.val : ZMod M) = γ 0 0 := by simpa using congrArg (ZMod.castHom hM (ZMod M)) eq
  exact ep ▸ h


/-! ## Constructing from matrices -/

variable {R : Type} [CommRing R]
variable (ρ : Gℚ →* Matrix (Fin 2) (Fin 2) R) (ι : R →+* ℂ)
variable (h : IsOpen (ρ.ker : Set Gℚ))

@[expose] def fromMatrix (h : IsOpen (ρ.ker : Set Gℚ)) : ArtinRep ℚ where
  carrier := Fin 2 → ℂ
  ρ := {
    toFun := fun g => ((ρ g).map ι).toLin'
    map_one' := by simp; rfl
    map_mul' _ _ := by rw [map_mul,Matrix.map_mul,Matrix.toLin'_mul]; rfl
  }
  openKer := Subgroup.isOpen_mono (by
    intro g hg
    change Matrix.toLin' _ = 1
    simp [show ρ g = 1 from hg]; rfl) h

lemma dim_fromMatrix : (fromMatrix ρ ι h).dim = 2 := by
  change Module.finrank ℂ (Fin 2 → ℂ) = _
  simp

lemma char_fromMatrix (g) :
    (fromMatrix ρ ι h).character g = ι (ρ g).trace := by
  change LinearMap.trace _ _ (Matrix.toLin' _) = _
  simp [Matrix.trace_fin_two]

lemma det_fromMatrix (g) :
    LinearMap.det ((fromMatrix ρ ι h).ρ g) = ι (ρ g).det := by
  rw [ι.map_det]
  exact LinearMap.det_toLin' _

lemma ker_fromMatrix :
    ρ.ker ≤ (fromMatrix ρ ι h).ρ.ker := by
  intro g hg
  change Matrix.toLin' _ = 1
  simp [show ρ g = 1 from hg]; rfl


lemma invDim_fromMatrix {x y} (hd : ι (ρ x - ρ y).det ≠ 0) :
    (fromMatrix ρ ι h).invDim = 0 := by
  have hu : IsUnit ((ρ x - ρ y).map ι) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [ι.map_det] at hd
    exact isUnit_iff_ne_zero.mpr hd
  rw [FiniteRep.invDim,Submodule.finrank_eq_zero,eq_bot_iff]
  intro z hz
  change Fin 2 → ℂ at z
  have t g : Matrix.mulVec ((ρ g).map ι) z = z := hz g
  change z = 0
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero, Matrix.map_sub,Matrix.sub_mulVec,t,t,sub_self]
  exact map_sub ι

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
