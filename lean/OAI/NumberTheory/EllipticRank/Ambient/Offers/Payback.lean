module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.NilSale
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.PlayerCredit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096

open DeskTheory
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

private theorem fits (z : Params) {s : Slot} {p} (hp : z.Has p) (hs : z.Live s) :
    z.sepBill s p ≤ z.booking ∧ z.sepBill s p * p.log ≤ z.n * z.floorWide := by
  have l := z.sepBill_le s p
  rw [Params.fare, hintCast_hnatCast] at l
  constructor
  · have e : (z.sepBill s p : ℝˢ) ≤ z.floorWide * z.n := by trop
    standardize with e
    exact_mod_cast e.trans (Nat.le_ceil _)
  · trop

private theorem refund [PrismAPI] (z : Params) {s : Slot} (hs : z.Live s) :
    s.t * s.nu * (z.k.rd / 2) ≤ₐ[z.G.v] hsumOn z.primes (z.voucher s) := by
  have e : s.t * s.nu * (z.k.rd / 2) =
      hsumOn z.primes (fun p => s.t * s.nu * z.k.diff p / 2) := by
    rw [← z.sum_diff]
    standardize
    rw [FMeasure.eval_count,FMeasure.eval_count,← Finset.sum_div,← Finset.mul_sum]
    ring
  rw [e]
  apply show ∀ {x y : ℝˢ}, x =ₐ[z.G.v] y → x ≤ₐ[z.G.v] y by intros; trop
  refine eval_aeqNative _ ?_ (by standardize; exact ⟨_,fun _ => rfl⟩)
    (by standardize; exact ⟨_,fun _ => rfl⟩) (fun p hp => ?_)
  · rw [HMeasure.mass_count]
    exact z.G.light_mod _
  · rw [HMeasure.supp_count] at hp
    exact (z.voucher_est hp hs).symm

theorem Playhouse.nilSale (z : Playhouse) [z.OffBook] [PrismAPI] : z.NilSale := by
  intro s hs _
  obtain ⟨save,h⟩ : ∃ save : hPrimes ⟶ᵢ ★(ℝ), ∀ p, save p = z.high.voucher s p := by
    standardize; exact ⟨_,fun _ => rfl⟩
  refine ⟨save,?_⟩
  rw [funext h]
  refine ⟨fun p hp => ⟨_,?_,fits z.high hp hs⟩, refund z.high hs⟩
  have b := z.high.sale_voucher hp hs
  have a := z.score
  pstd with b a
  exact b _ _ a.laws

end OAI.NumberTheory.EllipticRank.Casting
