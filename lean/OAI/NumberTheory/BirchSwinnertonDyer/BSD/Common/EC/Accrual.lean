module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Earn.Profit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Basket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Yields

/-!
# Circle degree from a reference curve

Along a progression the ticket is constant and hence so is q,
so successive gaps have constant ratio. This detects the degree.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed Interpolation Filter
open scoped Topology

variable {E : EC ℚ} {B : Basin} {S : Finset Primes} {I : Finset (EC ℚ)}

private theorem Basket.slope (b : Basket E B S I) {d : ℕ} (h : (b.t b.base).Step 2 d) :
    B.degree (GS.Gm ℚ) = 0 := by
  let t : E.Earn B S b.U := b.t b.base
  have step (m) : t.ticket (2+d*m) = t.ticket 2 := by
    funext p
    by_cases hp : p ∈ b.U.away
    · exact h.2 m p hp
    have s := b.stamp p hp
    rw [t.ticket_zero hp s (by omega), t.ticket_zero hp s le_rfl]
  have hd := h.1
  let a := B.degree (GS.Gm ℚ)
  let g m := t.gap (2+d*m)
  have hg : Tendsto g atTop (𝓝 1) :=
    t.tendsto_gap.comp (BoundedDenom.progression_tendsto 2 hd)
  have hi m : g m * Real.exp ((2*(2+(d:ℝ)*m)+1)*a) = (ell E).q B S 2 := by
    have e := ((t.payout (n := 2+d*m) (by omega)).eq_iff (t.payout le_rfl)).mpr (step m)
    simpa [q,g,Earn.gap,w,a] using e
  let c := Real.exp (2*d*a)
  have hc m : g (m+1) * c = g m := by
    apply mul_right_cancel₀ (Real.exp_ne_zero ((2*(2+(d:ℝ)*m)+1)*a))
    rw [hi, ← hi (m+1), mul_assoc, show c = Real.exp (2*d*a) from rfl,
      ← Real.exp_add, Nat.cast_add, Nat.cast_one]
    ring_nf
  have ht := ((tendsto_add_atTop_iff_nat 1).mpr hg).mul_const c
  have he := tendsto_nhds_unique (ht.congr hc) hg
  rw [one_mul] at he
  have : 2*d*a = 0 := Real.exp_injective (he.trans Real.exp_zero.symm)
  exact (mul_eq_zero.mp this).resolve_left (by positivity)

/-- The elliptic calibration. On the progression from 2, the
reference curve detects the degree; use that progression in the
reduction to zero degree. For every curve we get the individual
match, and hence the unit test at powers. -/
theorem Basket.elliptic (b : Basket E B S I) :
    B.degree (GS.Gm ℚ) = 0 ∧ ∀ i, (b.t i).Match := by
  obtain ⟨_,h⟩ := Earn.steps b.t le_rfl
  have hd := b.slope (h b.base)
  exact ⟨hd,fun i => (h i).absolute hd⟩

theorem Mint.parity (h : E.Mint) (he : E.HasPeer) (B : Basin)
    (A : EC ℚ) (ha : A.HasPeer) :
    B.degree (GS.Gm ℚ) = 0 ∧ ∀ p, A.Parity p := by
  apply h.twin B he ha
  intro S I a b
  obtain ⟨hd,f⟩ := b.elliptic
  refine ⟨hd,fun p => ?_⟩
  apply (b.t ⟨A,a⟩).power
  intro n hn
  rw [(f _).2 n hn, Pi.zero_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
