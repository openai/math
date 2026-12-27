module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Note
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Purse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Span.Span


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4
open scoped _root_.Matrix Real

variable {E : EC ℚ} {y : E.cofShape → ℤ} {n : ℕ} {S : Finset Primes}
  {x u : Symbol (E.cof.shift n)}

private lemma loop_price_zero (hy : E.Vane ((-1)^n) y) {w : E.cofShape → ℚ}
    (hw : (E.cof.shift n).conj.castInt ℚ *ᵥ w = w) :
    E.brace (fun i => (y i : ℂ)) (fun i => (w i : ℂ)) = 0 := by
  have zq := (hy.fixed_shift _).mp hw
  simpa [zq, Function.comp_def] using (E.map_brace (fun i => (y i : ℚ)) w (Rat.castHom ℂ)).symm

private noncomputable def tone (y : E.cofShape → ℤ) (x : Symbol (E.cof.shift n)) : ℂ :=
  E.brace (fun i => (y i : ℂ)) x.arch

private lemma tone_loop (hy : E.Vane ((-1)^n) y) (x : Symbol (E.cof.shift n))
    {w : E.cofShape → ℚ} (hw : (E.cof.shift n).conj.castInt ℚ *ᵥ w = w) :
    tone y (x + Symbol.loop _ w) = tone y x := by
  erw [tone, Symbol.arch_add, Symbol.arch_loop, brace_add_right, loop_price_zero hy hw, add_zero]
  rfl

private lemma tone_smul (a : ℚ) (x : Symbol (E.cof.shift n)) :
    tone y (a • x) = a * tone y x := by
  rw [tone, Symbol.arch_smul, ← Rat.cast_smul_eq_qsmul ℂ, brace_smul_right]
  rfl

private lemma prop (hn : 0 < n) (hx : x.Backed) (hk : x.BK) (hne : star x.arch ≠ x.arch)
    (hu : u.Backed) (hl : u.BK) :
    ∃ (a : ℚ) (w : E.cofShape → ℚ), (E.cof.shift n).conj.castInt ℚ *ᵥ w = w ∧
      u = a • x + Symbol.loop _ w :=
  RegImage.Span.proportional hn hx hk hne hu hl

theorem loop_of_brace_eq (hy : E.Vane ((-1)^n) y) (hn : 0 < n)
    (hx : x.Backed) (hk : x.BK) (hu : u.Backed) (hl : u.BK)
    (he : E.brace (fun i => (y i : ℂ)) x.arch = E.brace (fun i => (y i : ℂ)) u.arch) :
    ∃ w, (E.cof.shift n).conj.castInt ℚ *ᵥ w = w ∧ x = u + Symbol.loop _ w := by
  obtain ⟨_,v,hv⟩ := peal_standard hy hn
  have hd : E.dues ∅ (-(n:ℤ)) ≠ 0 := by simp [dues]
  have hnr := hv.toSigned.nonreal_of_ne hy hn hd
  change tone y x = tone y u at he
  obtain ⟨a,w,hw,rfl⟩ := prop hn hv.backed hv.bk hnr hx hk
  obtain ⟨b,t,ht,rfl⟩ := prop hn hv.backed hv.bk hnr hu hl
  rw [tone_loop hy _ hw, tone_loop hy _ ht, tone_smul, tone_smul] at he
  obtain rfl : a = b := Rat.cast_injective (mul_right_cancel₀ (hv.toSigned.ne hn hd) he)
  refine ⟨w-t, ?_, ?_⟩
  · erw [Matrix.mulVec_sub, hw, ht]
  · rw [Symbol.loop_sub]; abel

theorem Peal.congr {p : Primes} (hu : E.Peal p y n S u) (hy : E.Vane ((-1)^n) y) (hn : 0 < n)
    (hx : x.Backed) (hk : x.BK)
    (h : E.brace (fun i => (y i : ℂ)) x.arch = E.brace (fun i => (y i : ℂ)) u.arch) :
    E.Peal p y n S x := by
  refine ⟨⟨hx,h.trans hu.arch,?_⟩, hk, hu.taste.congr ?_⟩
  · rw [calibrated_dues, h]
    exact calibrated_dues.mp hu.calibrated
  · obtain ⟨w,_,e⟩ := loop_of_brace_eq hy hn hu.backed hu.bk hx hk h.symm
    rw [e, Symbol.z_add, Pi.add_apply]
    exact ⟨fun i => (w i : ℚ_[p]), rfl⟩

/-- The simultaneous formula, including at first positive.
Here is a uniform argument using just per-prime matches and
proportionality. -/
theorem exists_note (hy : E.Vane ((-1)^n) y) (hn : 0 < n) (S : Finset Primes) :
    ∃ x, E.Note y n S x := by
  obtain ⟨_,x,hx⟩ := peal_standard hy hn
  suffices E.Note y n ∅ x from ⟨_, this.scale hn S⟩
  refine ⟨hx.toSigned, hx.bk, fun p => ?_⟩
  obtain ⟨T,-,hd,_,hu⟩ := peal hy hn p
  have ht := hx.scale hn T
  exact .restore (hu.congr hy hn ht.backed ht.bk (ht.arch.trans hu.arch.symm)).taste hd

theorem note_iff (hy : E.Vane ((-1)^n) y) (hn : 0 < n) :
    E.Note y n S x ↔ x.Backed ∧ x.BK ∧ E.brace (fun i => (y i : ℂ)) x.arch =
      Complex.I * deriv (E.patchL S) (1-n) / (2*π) := by
  refine ⟨fun h => ⟨h.backed,h.bk,h.arch⟩, ?_⟩
  rintro ⟨hx,hk,ha⟩
  obtain ⟨u,hu⟩ := exists_note hy hn S
  have h := ha.trans hu.arch.symm
  have f (p) := (hu.peal p).congr hy hn hx hk h
  exact ⟨(f ⟨2,Nat.prime_two⟩).toSigned, hk, fun p => (f p).taste⟩

theorem Note.agree (hx : E.Note y n S x) (hy : E.Vane ((-1)^n) y) (hn : 0 < n)
    (hu : E.Note y n S u) :
    ∃ w, (E.cof.shift n).conj.castInt ℚ *ᵥ w = w ∧ x = u + Symbol.loop _ w :=
  loop_of_brace_eq hy hn hx.backed hx.bk hu.backed hu.bk (hx.arch.trans hu.arch.symm)

/-- Any nonvanishing backed BK symbol can serve as the
standard, with rational rescaling to exact normalization. -/
theorem exists_note_smul (hy : E.Vane ((-1)^n) y) (hn : 0 < n)
    (hx : x.Backed) (hk : x.BK) (hne : star x.arch ≠ x.arch) :
    ∃ a : ℚ, a ≠ 0 ∧ E.Note y n ∅ (a • x) := by
  obtain ⟨u,hu⟩ := exists_note hy hn ∅
  obtain ⟨a,w,hw,rfl⟩ := prop hn hx hk hne hu.backed hu.bk
  have h := tone_loop hy (a • x) hw
  refine ⟨a, ?_, (note_iff hy hn).mpr ⟨hx.smul a, hk.smul a, h.symm.trans hu.arch⟩⟩
  intro e
  apply hu.toSigned.ne hn (by simp [dues])
  change tone y _ = 0
  rw [h, tone_smul, e, Rat.cast_zero, zero_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
