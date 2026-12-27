module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Corner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ticket

/-!
# The central test

Assume algebraic rank zero. For our schedule, we read the chosen
Kato section also at weight zero: exactly the corner critical formula
on those columns, inserting p as for the positive samples. We get
a regular representative and a quoted determinant norm.

Thus we write |L(1)| as B times a nonnegative rational
with precisely these norms, including zero if L(1) vanishes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {y : E.cofShape → ℤ}
  {z : Γ → E.cofShape → Λ p}

lemma wound_cols :
    Twill.pairCols (E := E) y (E.wound S 0 z) = E.carried S 0 y z := by
  funext i
  fin_cases i
  · change _ = E.carried _ _ _ _ 0
    rw [carried_fst]
    change rinse (algebraMap _ ℚ_[p]) (post (E.cof.act p) (fun i => (y i : ℤ_[p]))) = _
    rw [rinse_post]
    congr 1
  · rfl

def finiteNorm (p : Primes) (q : ℚ) : ℝ :=
  if q = 0 then 0 else rate p (padicValRat p q)

variable {q r : ℚ}

lemma finiteNorm_zero : finiteNorm p q = 0 ↔ q = 0 := by
  by_cases h : q = 0 <;> simp [finiteNorm,h,rate_ne]

lemma eq_of_norms (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : ∀ p, finiteNorm p q = finiteNorm p r) : q = r := by
  let p : Primes := ⟨2,Nat.prime_two⟩
  have z : q = 0 ↔ r = 0 := by rw [← finiteNorm_zero (p := p), h, finiteNorm_zero]
  by_cases eq : q = 0
  · exact eq.trans (z.mp eq).symm
  have ne := z.not.mp eq
  apply Interpolation.eq_of_val (lt_of_le_of_ne hq (Ne.symm eq)) (lt_of_le_of_ne hr (Ne.symm ne))
  intro l
  simpa [finiteNorm,eq,ne,rate_inj] using h l

structure Center (E : EC ℚ) (q : ℚ) : Prop where
  nn : 0 ≤ q
  zero : q = 0 ↔ E.entireL 1 = 0
  arch : ‖E.entireL 1‖ = q * E.B

lemma Center.one :
    E.Center 1 ↔ E.entireL 1 ≠ 0 ∧ ‖E.entireL 1‖ = E.B := by
  constructor
  · intro h
    exact ⟨h.zero.not.mp one_ne_zero, by simpa using h.arch⟩
  · rintro ⟨ne,h⟩
    exact ⟨zero_le_one, by simp [ne], by simpa⟩

lemma Center.unique (a : E.Center q) (b : E.Center r) : q = r := by
  by_cases z : E.entireL 1 = 0
  · rw [a.zero.mpr z,b.zero.mpr z]
  have hb := norm_ne_zero_iff.mpr z
  rw [a.arch] at hb
  exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul hb) (a.arch.symm.trans b.arch)

variable {B : Basin} {U : Office S}

private theorem Earn.central_one (t : E.Earn B S U) (hr : E.rank = 0) (p : Primes) :
    ∃ q : ℚ, E.Center q ∧ t.Quote p 0 (finiteNorm p q) := by
  let d := t.desk p (0:ℕ)
  have off (h : p ∉ S) : E.GoodAt (ratPlace p) := by
    rw [E.goodAt_iff_degree, E.dim_eq_one, mul_one]
    exact t.here.2 p h
  obtain ⟨-,hf,li,test⟩ := d.kato.corner off (.inl hr)
  rw [wound_cols] at li test
  obtain ⟨c,h,w,hc⟩ := d.kato.regular d.model (E.cof_retains p) hf
  obtain ⟨li',read⟩ := w.readback hc (E.cof_retains p)
  have hh := li.symm.trans (li'.trans (and_iff_right hf))
  by_cases z : E.entireL 1 = 0
  · refine ⟨0,⟨by simp, by simp [z],by simp [z]⟩, _,_,w,hc,?_⟩
    rw [finiteNorm_zero.mpr rfl, zero_mul]
    exact norm_eq_zero.mpr (not_ne_iff.mp (fun ne => hh.mpr ne z))
  obtain ⟨q,hq,hv,g⟩ := test z
  specialize read (li.mpr z)
  have ha := abs_ne_zero.mpr hq
  refine ⟨|q|,⟨abs_nonneg _, iff_of_false ha z, ?_⟩,_,_,w,hc,?_⟩
  · have hb : E.B ≠ 0 := by
      rw [g] at z
      exact_mod_cast right_ne_zero_of_mul z
    have : Finite E.Sha := by
      cases finite_or_infinite E.Sha with
      | inl h => exact h
      | inr h => simp [AV.B, Nat.card_eq_zero_of_infinite] at hb
    rw [g, norm_mul, Complex.norm_ratCast, Complex.norm_real, Real.norm_of_nonneg E.B_pos.le, Rat.cast_abs]
  · have hw (a : Λ p) :
        (cash p 0 a).valuation = (weight p ((0:ℕ):ℤ) a).valuation := PadicInt.valuation_coe _
    rw [hw,hw] at read
    have v : padicValRat p |q| = (weight p ((0:ℕ):ℤ) h).valuation -
        ((weight p ((0:ℕ):ℤ) c * d.b).valuation : ℤ) := by
      rw [show padicValRat p |q| = padicValRat p q by rcases abs_choice q with e|e <;> simp [e],
        hv, ← read, PadicInt.valuation_mul hc d.kato.ne,Nat.cast_add]
      rw [← sub_sub, add_sub_cancel_right]
      rfl
    have ne := mul_ne_zero hc d.kato.ne
    rw [finiteNorm,ite_eq_right ha,v,rate_sub, rate_val (hh.mp z), rate_val ne]
    exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)).symm

theorem Earn.central (t : E.Earn B S U) (hr : E.rank = 0) :
    ∃ q : ℚ, E.Center q ∧ ∀ p, t.Quote p 0 (finiteNorm p q) := by
  obtain ⟨q,h,_⟩ := t.central_one hr U.key
  refine ⟨_,h,fun p => ?_⟩
  obtain ⟨r,h',g⟩ := t.central_one hr p
  rwa [h.unique h']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
