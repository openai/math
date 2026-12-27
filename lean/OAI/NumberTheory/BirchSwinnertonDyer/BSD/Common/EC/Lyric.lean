module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Taste
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Critical


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand P4
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes}

structure Lyric (E : EC ℚ) (y : E.cofShape → ℤ) (τ : Branch p)
    (S : Finset Primes) (z : Γ → E.cofShape → Λ p) (d : Λ p) : Prop where
  continuous : Continuous z
  law : Law (E.gear p (wind τ)) z
  verse : E.Verse y p (wind τ) S d z

variable {y : E.cofShape → ℤ} {τ : Branch p} {S : Finset Primes}
variable {z z' : Γ → E.cofShape → Λ p} {d d' : Λ p}

namespace Lyric

theorem zero : E.Lyric y τ S 0 0 :=
  ⟨continuous_const, Law.zero, Verse.zero⟩

theorem add (h : E.Lyric y τ S z d) (h' : E.Lyric y τ S z' d') :
    E.Lyric y τ S (z+z') (d+d') :=
  ⟨h.continuous.add h'.continuous, h.law.add h'.law, h.verse.add h'.verse⟩

theorem smul (h : E.Lyric y τ S z d) (a : Λ p) :
    E.Lyric y τ S (a • z) (a * d) :=
  ⟨h.continuous.const_smul a, h.law.smul _, h.verse.smul a⟩

theorem sum {ι : Type*} {z : ι → Γ → E.cofShape → Λ p} {d : ι → Λ p}
    (s : Finset ι) (h : ∀ i, E.Lyric y τ S (z i) (d i)) :
    E.Lyric y τ S (∑ i ∈ s, z i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (τ := τ) (S := S) (y := y)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _).add ih

theorem quiet (h : E.Lyric y τ S z d) (hs : E.Eligible p S) :
    Quiet S z 0 := hs.quiet_wind h.law h.continuous

theorem of_kato {b : ℤ_[p]} {T : Finset Primes} (hk : E.Kato T τ y b z) (hp : p ∈ S) :
    E.Lyric y τ S (E.fare p (wind τ) S • z) (algebraMap _ _ b) :=
  ⟨hk.relative.continuous.const_smul _, hk.relative.law.smul _, (hk.crit.fare hp).verse⟩

end Lyric

/-- Read the original extension class (with omissions S) after applying
the possible extra Euler multiplier. -/
def Positive (E : EC ℚ) (p : Primes) (n : ℕ) (S : Finset Primes)
    (z : Γ → E.cofShape → Λ p) (d : Λ p) (ξ : E.BridgeExt n) : Prop :=
  ∀ x, E.Align n ξ x →
    Coin ((E.cof.shift n).actQ p) (rinse (cash p n) z)
      (cash p n d • (if p ∈ S then 1 else (E.pFactor p (-(n:ℤ)) : ℚ_[p])) • x.z p)

variable {n : ℕ} {ξ ξ' : E.BridgeExt n}

/-- Compare with any Kato class at this moment. -/
theorem Lyric.taste {x : Symbol (E.cof.shift n)}
    (h : E.Lyric y (n : Branch p) (insert p S) z d)
    (hm : E.Positive p n S z d ξ) (hn : cash p n d ≠ 0) (hx : E.Align n ξ x) :
    E.Taste p y n S x := by
  intro T b w hk
  have h' := Lyric.of_kato hk (Finset.mem_insert_self p S)
  have hc := cash_unique hk.vane h'.law h'.continuous h'.verse
    h.law h.continuous h.verse
  rw [cash_base] at hc
  have hc := hc.trans ((hm _ hx).smul (b : ℚ_[p]))
  rw [smul_comm (b : ℚ_[p])] at hc
  have hc := hc.smul (cash p n d)⁻¹
  rwa [inv_smul_smul₀ hn, inv_smul_smul₀ hn] at hc

/-- Unscaled matching to a class, used additively before
`Positive` normalization. -/
def Refracts (E : EC ℚ) (p : Primes) (n : ℕ) (z : Γ → E.cofShape → Λ p) (ξ : E.BridgeExt n) : Prop :=
  ∃ x, E.Align n ξ x ∧ Coin ((E.cof.shift n).actQ p) (rinse (cash p n) z) (x.z p)

namespace Refracts

theorem zero (hn : 0 < n) : E.Refracts p n 0 0 :=
  ⟨0, align_zero _ hn, by rw [Symbol.z_zero, Pi.zero_apply, rinse_zero]⟩

theorem add (h : E.Refracts p n z ξ) (h' : E.Refracts p n z' ξ') :
    E.Refracts p n (z+z') (ξ+ξ') := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨v, hv, hv'⟩ := h'
  refine ⟨x+v, hx.add hv, ?_⟩
  rw [Symbol.z_add, Pi.add_apply, rinse_add]
  exact hx'.add hv'

theorem int (h : E.Refracts p n z ξ) (a : ℤ) :
    E.Refracts p n ((a : Λ p) • z) ((a : ℚ) • ξ) := by
  obtain ⟨x, hx, hx'⟩ := h
  refine ⟨_, hx.smul _, ?_⟩
  rw [Symbol.z_smul, Pi.smul_apply, rinse_smul, map_intCast, ← Rat.cast_smul_eq_qsmul ℚ_[p]]
  rw [Rat.cast_intCast]
  exact hx'.smul _

theorem sum (hn : 0 < n) {ι : Type*} {z : ι → Γ → E.cofShape → Λ p}
    {ξ : ι → E.BridgeExt n} (s : Finset ι)
    (h : ∀ i, E.Refracts p n (z i) (ξ i)) :
    E.Refracts p n (∑ i ∈ s, z i) (∑ i ∈ s, ξ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _).add ih

/-- Read through the Euler return, allowing any link at the
returned class (so no relation between lifts needed). -/
theorem positive {d₀ : ℚ}
    (h : E.Refracts p n z
      (d₀ • (if p ∈ S then 1 else E.pFactor p (-(n:ℤ))) • ξ))
    (hn : 0 < n) (he : cash p n d = d₀) :
    E.Positive p n S z d ξ := by
  obtain ⟨x, hx, hx'⟩ := h
  intro v hv
  have h := hx'.trans (align_coin hn hx ((hv.smul _).smul _) p)
  rw [Symbol.z_smul, Symbol.z_smul, Pi.smul_apply, Pi.smul_apply,
      ← Rat.cast_smul_eq_qsmul ℚ_[p], ← Rat.cast_smul_eq_qsmul ℚ_[p] (ite ..)] at h
  simpa only [apply_ite, Rat.cast_one, he] using h

end Refracts
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
