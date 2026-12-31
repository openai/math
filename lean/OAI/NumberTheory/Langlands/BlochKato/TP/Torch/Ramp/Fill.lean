module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Cost.MCost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Hermite
import Mathlib.Tactic.Linarith

/-!
# Block Hermite fill
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial
open scoped Polynomial
open MPoly (slice)

variable {μ K : Type*} [Field K] (i : μ) {m : ℕ} {p q : MvPolynomial μ K}
variable {x y : K} {k l d : ℕ} {a b h : ℝ} {v : Cost K}

/-- Match the input through depth `k` at `x`, vanishing through depth
`l` at a list of other centers, with jets taken blockwise. -/
def fill (m : ℕ) (x : K) (k : ℕ) (ys : List K) (l : ℕ) : MvPolynomial μ K → MvPolynomial μ K :=
  mapBlock i m (fit x k (repeatAll ys l))

variable {ys : List K}

theorem block_fill (hm : 0 < m) (r : Fin m) (e) :
    block i r e (fill i m x k ys l p) = fit x k (repeatAll ys l) (block i r e p) :=
  block_mapBlock i hm (fit_zero ..) _ _ _

theorem fill_degree (hm : 0 < m) (hd : 0 < d) (le : k + ys.length*l ≤ d) :
    degreeOf i (fill i m x k ys l p) < m*d := by
  refine of_block_short i hm hd (fun r e => ?_)
  rw [block_fill i hm]
  exact (fit_short ..).mono (by rwa [repeatAll_length])

theorem fill_other (hm : 0 < m) {j} (hj : j ≠ i) :
    degreeOf j (fill i m x k ys l p) ≤ degreeOf j p :=
  degree_other i hm (fit_zero ..) _ hj

theorem fill_here (hm : 0 < m) :
    factor i m x k ∣ p - fill i m x k ys l p := by
  refine (factor_dvd_iff i hm ..).mpr (fun r e => ?_)
  rw [map_sub, block_fill i hm]
  exact fit_here ..

theorem fill_there (hm : 0 < m) (ne : x ≠ y) (hy : y ∈ ys) :
    factor i m y l ∣ fill i m x k ys l p := by
  refine (factor_dvd_iff i hm ..).mpr (fun r e => ?_)
  rw [block_fill i hm]
  exact fit_there_repeat ne hy ..

namespace Cost

theorem MBound.fill_bound (hp : v.MBound p a) (hm : 0 < m)
    (hs : degreeOf i p < m*d) (le : k + ys.length*l ≤ d)
    (hx : v.allows x b) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hc : ∀ y ∈ ys, v.allows (x-y)⁻¹ h) :
    v.MBound (fill i m x k ys l p) (a + (k+ys.length*l)*h + d*(2*b+4*v.w)) := by
  refine mbound_of_block i hm (fun r e => ?_)
  rw [block_fill i hm, ← Nat.cast_mul, ← repeatAll_length]
  exact (hp.block i _ _).fit_bound (block_short i d hs r e) _ (by rwa [repeatAll_length]) hx hb hh
    (fun y hy => hc y <| of_mem_repeatAll hy)

theorem MBound.fill_save (hp : v.MBound p a) (hm : 0 < m)
    (hs : degreeOf i p < m*d) (le : k ≤ d)
    (hv : factor i m y l ∣ p)
    (hx : v.allows x b) (hb : 0 ≤ b) (hy : v.allows (x-y) (-h)) (hh : 0 ≤ h) :
    v.MBound (fill i m x k [] 0 p) (a + d*(2*b+6*v.w) - (l-(k:ℝ))*h) := by
  refine mbound_of_block i hm (fun r e => ?_)
  rw [block_fill i hm]
  refine (fit_low (a := a + d*(b+3*v.w) - (l-(k:ℝ))*h) [] hx hb (le_refl 0) (by simp) ?_).mono ?_
  · intro n hn
    exact v.weaken ((hp.block i _ _).save hx hb (block_short i d hs r e)
      ((factor_dvd_iff i hm ..).mp hv r e) hy hh n)
      (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) hh])
  · simp
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
      (show 0 ≤ b+3*v.w by linarith [v.w0])]

/-- Many near-collisions force a gain on all coefficients. -/
theorem recover {ι : Type*} [Fintype ι] (hm : 0 < m)
    (x y : ι → K) (inj : Function.Injective x)
    (hs : degreeOf i p < m*d) (le : d ≤ Fintype.card ι * k)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hx : ∀ j, v.allows (x j) b)
    (hc : ∀ j j', j' ≠ j → v.allows (x j - x j')⁻¹ b)
    (hy : ∀ j, v.allows (x j - y j) (-h))
    (collide : ∀ j, ∃ q, degreeOf i q < m*d ∧ v.MBound q a ∧
      factor i m (x j) k ∣ p-q ∧ factor i m (y j) l ∣ q) :
    v.MBound p (a - (l-(k:ℝ))*h + Fintype.card ι * k * (3*b+6*v.w) + Fintype.card ι*v.w) := by
  refine mbound_of_block i hm (fun r e => ?_)
  refine (v.hermite (a := a + d*(b+3*v.w) - (l-(k:ℝ))*h) Finset.univ x inj
    ((block_short i d hs r e).mono le) hb (fun j _ => hx j) (fun j _ j' _ => hc j j') ?_).mono ?_
  · intro j _ n hn
    obtain ⟨q,hq,bq,dvd₁,dvd₂⟩ := collide j
    have eq := (factor_dvd_iff i hm ..).mp dvd₁ r e
    rw [map_sub, vanish_sub] at eq
    rw [eq n hn]
    exact v.weaken ((bq.block i _ _).save (hx j) hb (block_short i d hq r e)
      ((factor_dvd_iff i hm ..).mp dvd₂ r e) (hy j) hh n)
      (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) hh])
  · rw [Finset.card_univ]
    have le' : (d:ℝ) ≤ Fintype.card ι * k := by exact_mod_cast le
    linarith [mul_le_mul_of_nonneg_right le' (show 0 ≤ b+3*v.w by linarith [v.w0])]

end Cost

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
