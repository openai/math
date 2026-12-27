module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RawComputes

/-!
# Common denominators on progressions

Say a point n repeats prime-locally (among a sequence of inventories),
and the inventory is nonnegative from n on except in a finite set of primes.
Then on some AP beginning at n all prices have a common denominator.
Multiply steps in the finite set (and over a finite list).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open P4 Filter
open Nat (Primes)

/-- Positive rational x with valuations m. -/
def Tags (m : Inventory) (x : ℝ) : Prop :=
  ∃ q : ℚ, 0 < q ∧ (q : ℝ) = x ∧ ∀ p : Primes, padicValRat p q = m p

namespace Tags

variable {m n : Inventory} {x y : ℝ}

lemma one : Tags 0 1 :=
  ⟨1,one_pos,by simp,fun p => by simp⟩

lemma pos (h : Tags m x) : 0 < x := by
  obtain ⟨_,hp,rfl,_⟩ := h
  exact_mod_cast hp

lemma div (h : Tags m x) (g : Tags n y) : Tags (m-n) (x/y) := by
  obtain ⟨_,hq,rfl,v⟩ := h
  obtain ⟨_,hr,rfl,w⟩ := g
  exact ⟨_,div_pos hq hr,Rat.cast_div .., fun p => by rw [Pi.sub_apply,padicValRat.div hq.ne' hr.ne',v,w]⟩

lemma eq_iff (h : Tags m x) (g : Tags n y) : x = y ↔ m = n := by
  obtain ⟨q,hq,rfl,v⟩ := h
  obtain ⟨r,hr,rfl,w⟩ := g
  rw [Rat.cast_inj]
  constructor
  · rintro rfl; exact (funext v).symm.trans (funext w)
  · rintro rfl; exact eq_of_val hq hr (fun p => (v p).trans (w p).symm)

end Tags

def RepeatsAt (t : ℕ → Inventory) (n : ℕ) : Prop :=
  ∀ p, ∃ d : ℕ, 0 < d ∧ ∀ m, t (n+d*m) p = t n p

variable {n : ℕ} {I : Type*} [Fintype I]

lemma repeat_many (t : I → ℕ → Inventory) (h : ∀ i, RepeatsAt (t i) n)
    (s : Finset Primes) :
    ∃ d : ℕ, 0 < d ∧ ∀ m i, ∀ p ∈ s, t i (n+d*m) p = t i n p := by
  choose c hc q using fun i p => h i p
  refine ⟨∏ i, ∏ p ∈ s, c i p, Finset.prod_pos (fun i _ => Finset.prod_pos fun p _ => hc i p),
    fun m i p hp => ?_⟩
  obtain ⟨_,e⟩ := (Finset.dvd_prod_of_mem (c i) hp).trans (Finset.dvd_prod_of_mem
    (fun i => ∏ p ∈ s, c i p) (Finset.mem_univ i))
  rw [e,mul_assoc,q]

lemma bound_progression (t : I → ℕ → Inventory) {s : Finset Primes} {d : ℕ}
    (large : ∀ p ∉ s, ∀ i, ∀ k ≥ n, 0 ≤ t i k p)
    (e : ∀ m i, ∀ p ∈ s, t i (n+d*m) p = t i n p) :
    ∃ N : ℕ, 0 < N ∧
      ∀ m i x, Tags (t i (n+d*m)) x →
      ∃ z : ℤ, N * x = z := by
  let b := fun p => Finset.univ.sup (fun i => (-t i n p).toNat)
  let N := ∏ p ∈ s, p.val ^ b p
  have hn : 0 < N := Finset.prod_pos fun p _ => pow_pos p.prop.pos _
  refine ⟨N,hn,fun m i x r => ?_⟩
  obtain ⟨q,hp,rfl,hq⟩ := r
  suffices g : ∀ p : Primes, 0 ≤ padicValRat p (N*q) by
    obtain ⟨z,hz⟩ := int_of_nonneg_val _ g
    exact ⟨z,by exact_mod_cast hz.symm⟩
  intro p
  rw [padicValRat.mul (by positivity) hp.ne', padicValRat.of_nat, hq]
  by_cases h : p ∈ s
  · have hv : b p ≤ padicValNat p N :=
      (padicValNat_dvd_iff_le hn.ne').mp (Finset.dvd_prod_of_mem (fun p => p.val ^ b p) h)
    have : (-t i n p).toNat ≤ b p := Finset.le_sup (f := fun i => (-t i n p).toNat) (Finset.mem_univ i)
    rw [e m i p h]
    omega
  · exact add_nonneg (by positivity) (large p h i _ (by omega))

open scoped Topology

lemma denominator_tail {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 1))
    {N : ℕ} (hp : 0 < N) (e : ∀ n, ∃ z : ℤ, N * f n = z) :
    ∀ᶠ n in atTop, f n = 1 := by
  have ht := h.const_mul (N:ℝ)
  rw [mul_one] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht 1 one_pos] with n hn
  obtain ⟨z,hz⟩ := e n
  rw [hz,Real.dist_eq] at hn
  have : |z-(N:ℤ)| < 1 := by exact_mod_cast hn
  rw [abs_lt] at this
  exact (mul_eq_left₀ (show (N : ℝ) ≠ 0 by positivity)).mp (by rw [hz]; exact_mod_cast (by omega : z = (N:ℤ)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
