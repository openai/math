module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ALog
public import Mathlib.NumberTheory.Padics.RingHoms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Key
public import Mathlib.RingTheory.LocalRing.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight

/-!
# Length vs order
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Function Common
open Module (length)

section cardinal
open IsLocalRing

variable (R : Type*) [CommRing R] [IsLocalRing R] (A : Type*) [AddCommGroup A] [Module R A]

theorem card_of_length (h : length R A ≠ ⊤) :
    Nat.card A = Nat.card (ResidueField R) ^ (length R A).toNat := by
  rw [Module.length_ne_top_iff] at h
  induction h with
  | of_subsingleton => simp [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N hn h ih =>
    have ex : Exact N.subtype N.mkQ := by
      intro x
      simp
    obtain ⟨m,hm,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hn
    obtain rfl := eq_maximalIdeal hm
    rw [card_of_exact ex N.subtype_injective N.mkQ_surjective,
      Module.length_eq_add_of_exact _ _ N.subtype_injective N.mkQ_surjective ex,
      Module.length_eq_one R (M ⧸ N),
      ENat.toNat_add (Module.length_ne_top_iff.mpr h) (by simp),
      ENat.toNat_one, pow_succ, ih, Nat.card_congr e.toEquiv]
    rfl

theorem finite_iff_length [Finite (ResidueField R)] :
    Finite A ↔ length R A ≠ ⊤ := by
  refine ⟨fun _ => Module.length_ne_top, fun h => ?_⟩
  have hc : 0 < Nat.card A := by rw [card_of_length R A h]; exact pow_pos Nat.card_pos _
  exact (Nat.card_pos_iff.mp hc).2

end cardinal

section z

open IsLocalRing
variable (p : Nat.Primes) (A : Type*) [AddCommGroup A] [Module ℤ_[p] A]

local notation "Z" => ℤ_[p]

theorem card_length_z (h : length Z A ≠ ⊤) :
    Nat.card A = p.val ^ (length Z A).toNat := by
  rw [card_of_length Z A h, Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

theorem finite_length_z :
    Finite A ↔ length Z A ≠ ⊤ := by
  let : Finite (ResidueField Z) := Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
  exact finite_iff_length Z A

theorem length_alog [Finite A] : length Z A = (alog p A : ℕ∞) := by
  have h : length Z A ≠ ⊤ := Module.length_ne_top
  rw [alog_of_card p (card_length_z p A h), _root_.ENat.natCast_toNat h]

open IsDiscreteValuationRing

theorem value_z (x : Z) (hx : x ≠ 0) :
    addVal Z x = x.valuation := by
  have h : Associated ((p : Z) ^ x.valuation) x :=
    ⟨PadicInt.unitCoeff hx, by rw [mul_comm, ← PadicInt.unitCoeff_spec hx]⟩
  rw [← (addVal_eq_iff_associated ..).mpr h, addVal_pow,
    addVal_uniformizer PadicInt.irreducible_p, nsmul_eq_mul, mul_one]

theorem valuation_unit (x : Z) (hx : IsUnit x) : x.valuation = 0 := by
  have h : addVal Z x = 0 := addVal_eq_zero_iff.mpr hx
  rw [value_z _ _ hx.ne_zero] at h
  exact_mod_cast h

end z

open Patch
open Module (finrank)

/-! ## Finite precision -/

open Filter IsDiscreteValuationRing

variable (p : Nat.Primes) (R : Type) [CommRing R]

local notation "Z" => ℤ_[p]

abbrev Slice (n : ℕ) := R ⧸ Ideal.span {(p : R) ^ n}

def slice (n : ℕ) : R →ₗ[R] Slice p R n :=
  Submodule.mkQ _

theorem onto_slice (n : ℕ) : Surjective (slice p R n) :=
  Submodule.mkQ_surjective _

theorem exact_slice (n : ℕ) :
    Exact (LinearMap.lsmul R R ((p : R)^n)) (slice p R n) := by
  intro x
  rw [slice,Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

variable [Algebra ℤ_[p] R]

theorem exact_slice_z (n : ℕ) :
    Exact (LinearMap.lsmul Z R ((p : Z)^n)) ((slice p R n).restrictScalars Z) := by
  have eq : LinearMap.lsmul Z R ((p : Z)^n) =
      (LinearMap.lsmul R R ((p : R)^n)).restrictScalars Z := by
    ext x
    change (p : Z)^n • x = (p : R)^n • x
    rw [Algebra.smul_def,map_pow,map_natCast,smul_eq_mul]
  rw [eq]
  exact exact_slice p R n

section free
variable [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]

theorem length_slice (n : ℕ) :
    length Z (Slice p R n) = ((n * finrank Z R : ℕ) : ℕ∞) := by
  rw [← idx_exact (exact_slice_z p R n) (onto_slice p R n),
    idx_det, show LinearMap.lsmul Z R ((p : Z)^n) = ((p : Z)^n) • LinearMap.id from rfl,
    LinearMap.det_smul, LinearMap.det_id, mul_one, ← pow_mul, addVal_pow,
    addVal_uniformizer PadicInt.irreducible_p, nsmul_eq_mul, mul_one]

theorem finite_slice (n : ℕ) : Finite (Slice p R n) := by
  rw [finite_length_z p, length_slice]
  exact _root_.ENat.natCast_ne_top _

theorem alog_slice (n : ℕ) : alog p (Slice p R n) = n * finrank Z R := by
  let := finite_slice p R n
  rw [← _root_.ENat.natCast_inj, ← length_alog, length_slice]

end free

variable [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]
variable {R} {L U : Type} [Fintype L] (P : Screen R U)

variable [IsDomain R] [IsPrincipalIdealRing R]

open Fintype (linearCombination)

theorem credit_alog (hs : P.Size (Fintype.card L))
    {z : L → P.space R} {h : R}
    (hc : P.Credit (fun i => (z i).val) h)
    (hi : Injective (linearCombination R z)) :
    idx ((linearCombination R z).restrictScalars Z) =
      (((Algebra.norm Z h).valuation + alog p (P.Defect R) : ℕ) : ℕ∞) := by
  obtain ⟨hv,hh⟩ := (Screen.credit_li hc hs).mp hi
  have hv := (P.volume_finrank hs).mpr hv
  have short := P.defect_short Z hs hv
  have := (finite_length_z ..).mpr short
  have finite := (Screen.v_norm_short Z h).mpr hh
  rw [Ne,addVal_eq_top_iff] at finite
  rw [P.credit_cost Z hs hv hc, value_z _ _ finite, length_alog, Nat.cast_add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
