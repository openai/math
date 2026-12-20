module
public import OAI.NumberTheory.RankCircuits.Rectangle.MaskPage
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit
public import OAI.NumberTheory.RankCircuits.Rectangle.Scalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

set_option synthInstance.maxSize 4096

namespace Params

variable (z : Params)

/-- Common normalized log width charge. -/
def credit := z.logSize z.bookingNum

theorem bookingNum_pos : 0 < z.bookingNum := by
  standardize
  exact Finset.prod_pos (fun p _ => pow_pos p.prop.pos _)

theorem bookingNum_dvd (p) (hp : z.Has p) :
    ∃ m : ℕˢ, z.bookingNum = p.nat ^ z.booking * m := by
  standardize with hp
  exact Finset.dvd_prod_of_mem _ hp

theorem credit_eq :
    z.credit = hsumOn z.primes (fun p => z.fare p z.booking) := by
  unfold credit
  standardize
  push_cast
  rw [FMeasure.eval_count,Real.log_prod,Finset.sum_div]
  · simp_rw [Real.log_pow]
  · intro p _; exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)

@[trop_trigger hintCast] theorem booking_load :
    z.floorWide ≤ ((z.booking : ℤˢ) : ℝˢ) / z.n ∧ z.d.Mod (z.load z.booking) := by
  have p : 0 ≤ z.floorWide * z.n := by trop
  have e : z.floorWide * z.n ≤ z.booking ∧
      (z.booking : ℝˢ) < z.floorWide * z.n + 1 := by
    standardize with p
    exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one p⟩
  unfold load
  rw [hintCast_hnatCast]
  exact ⟨(le_div_iff₀ (by trop)).mpr e.1, by trop⟩

@[trop_trigger credit] theorem credit_ok :
    0 ≤ z.credit ∧ z.d.Mod z.credit := by
  constructor
  · exact (z.ht_nonneg _).trans (z.ht_natMat _)
  rw [credit_eq]
  have : z.d.Light z.primes := ⟨by trop [z.u.light_mod z.primes]⟩
  apply heval_mod
  · legal
  · intro p hp
    have : z.Has p := by simpa using hp
    trop

abbrev bank := z.natMat z.bookingNum

theorem bank_ht : z.ht z.bank ≤ z.credit := z.ht_natMat _

theorem bank_cheap : z.Cheap z.bank := by
  have h : z.price z.bank ≤ z.credit := z.price_natMat _
  trop

theorem bank_full : z.Full z.bank := by
  apply z.full_scalar
  have p := z.bookingNum_pos
  standardize with p
  exact_mod_cast p.ne'

theorem natMat_mul (a b) : z.natMat (a*b) = z.natMat a * z.natMat b := by
  rw [natMat,natMat,natMat,← scalar_mul]
  congr 1
  standardize; simp

end Params

theorem Plates.bank_flies {plain} (z : Plates plain) [FlightPage z] (s p n) (hp : z.Has p) :
    z.FliesV s p (n.twist (-z.booking)) n z.bank := by
  obtain ⟨m,e⟩ := z.bookingNum_dvd p hp
  unfold Params.bank
  rw [e,Params.natMat_mul,← Params.powMat_ofNat]
  refine z.fliesV_mul ?_ ((z.ok_natMat m).flies ..)
  simpa only [neg_neg] using z.flies_twist_neg s p n (-z.booking)

end OAI.NumberTheory.RankCircuits.Square
