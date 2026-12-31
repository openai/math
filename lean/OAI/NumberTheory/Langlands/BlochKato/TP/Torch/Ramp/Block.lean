module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Residue
public import OAI.NumberTheory.Langlands.BlochKato.TP.MPoly.Slice

/-!
# Marker reblocking
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial
open scoped Polynomial
open MPoly (slice)

variable {μ K : Type*} [Field K] (i : μ) {m : ℕ} {p q : MvPolynomial μ K}

def block (r : Fin m) (e : μ →₀ ℕ) : MvPolynomial μ K →+ K[X] :=
  (res r).comp (slice i e).toAddMonoidHom

theorem coeff_block (r : Fin m) (e) (p : MvPolynomial μ K) (n) :
    (block i r e p).coeff n = p.coeff (e.update i (r + m*n)) :=
  (coeff_res _ (slice i e p) _).trans (TP.MPoly.coeff_slice ..)

theorem via_block (hm : 0 < m) {P : (μ →₀ ℕ) → Prop}
    (h : ∀ (r : Fin m) (e : μ →₀ ℕ) (n : ℕ), P (e.update i (r + m*n))) (d) : P d := by
  simpa [Nat.mod_add_div] using h ⟨_, Nat.mod_lt (d i) hm⟩ d (d i/m)

theorem block_ext (hm : 0 < m)
    (h : ∀ (r : Fin m) (e), block i r e p = block i r e q) : p = q := by
  ext d
  induction d using via_block i hm with
  | h r e n => rw [← coeff_block, ← coeff_block, h]

def factor (m : ℕ) (x : K) (k : ℕ) : MvPolynomial μ K := (X i ^ m - C x)^k

private theorem factor_ae (x : K) (k) :
    factor i m x k = Polynomial.aeval (X i) ((Polynomial.X ^ m - Polynomial.C x)^k) := by
  rw [map_pow, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

theorem block_factor (x : K) (k) (r : Fin m) (e) (p) :
    block i r e (factor i m x k * p) = (Polynomial.X-Polynomial.C x)^k * block i r e p := by
  change res r (slice i e _) = _
  rw [factor_ae, TP.MPoly.slice_aeval_mul, res_factor]
  rfl

theorem factor_dvd_iff (hm : 0 < m) (x : K) (k) :
    factor i m x k ∣ p ↔ ∀ (r : Fin m) e, Vanish x k (block i r e p) := by
  rw [factor_ae, TP.MPoly.aeval_dvd_iff, @forall_comm (Fin m)]
  exact forall_congr' (fun _ => res_dvd hm)

theorem exists_mapBlock (hm : 0 < m) (f : K[X] → K[X]) (hf : f 0 = 0)
    (p : MvPolynomial μ K) :
    ∃ q, ∀ (r : Fin m) e, block i r e q = f (block i r e p) := by
  choose g hg using fun p => res_surjective hm (fun r => f (res r p))
  obtain ⟨q,hq⟩ := TP.MPoly.slice_transform i p g (res_ext hm (fun r => by rw [hg, map_zero, hf]))
  refine ⟨q, fun r e => (congrArg (res r) (hq e)).trans (hg _ _)⟩

/-- Perform a univariate operation on each block. -/
def mapBlock (m : ℕ) (f : K[X] → K[X]) (p : MvPolynomial μ K) : MvPolynomial μ K := by
  classical
  exact if h : 0 < m ∧ f 0 = 0 then (exists_mapBlock i h.1 f h.2 p).choose else 0

theorem block_mapBlock (hm : 0 < m) {f : K[X] → K[X]} (hf : f 0 = 0)
    (p : MvPolynomial μ K) (r : Fin m) (e) :
    block i r e (mapBlock i m f p) = f (block i r e p) := by
  rw [mapBlock, dite_eq_left ⟨hm,hf⟩]
  exact (exists_mapBlock i hm f hf p).choose_spec ..

theorem block_short (d : ℕ) (le : degreeOf i p < m*d)
    (r : Fin m) (e) : Short (block i r e p) d := by
  classical
  refine short_iff.mpr fun n hn => ?_
  rw [coeff_block]
  by_contra h
  have := (degreeOf_le_iff.mp le_rfl _ (mem_support_iff.mpr h)).trans_lt le
  rw [Finsupp.update_apply, ite_eq_left rfl, res_lt] at this
  exact this.not_ge hn

theorem of_block_short (hm : 0 < m) {d : ℕ} (hd : 0 < d)
    (hs : ∀ (r : Fin m) e, Short (block i r e p) d) : degreeOf i p < m*d := by
  classical
  suffices degreeOf i p ≤ m*d-1 by have := Nat.mul_pos hm hd; omega
  rw [degreeOf_le_iff]
  refine via_block i hm ?_
  intro r e n he
  rw [mem_support_iff, ← coeff_block] at he
  have : r + m*n < m*d := (res_lt ..).mpr (lt_of_not_ge (fun le => he ((hs r e).coeff le)))
  rw [Finsupp.update_apply, ite_eq_left rfl]
  omega

theorem degree_other (hm : 0 < m) {f : K[X] → K[X]} (hf : f 0 = 0)
    (p : MvPolynomial μ K) {j : μ} (hj : j ≠ i) :
    degreeOf j (mapBlock i m f p) ≤ degreeOf j p := by
  classical
  rw [degreeOf_le_iff]
  refine via_block i hm ?_
  intro r e n he
  rw [mem_support_iff, ← coeff_block, block_mapBlock i hm hf] at he
  rw [Finsupp.update_apply, ite_eq_right hj]
  by_contra h
  have hz : block i r e p = 0 := by
    ext k
    rw [coeff_block, Polynomial.coeff_zero]
    by_contra h'
    have := degreeOf_le_iff.mp (le_refl (degreeOf j p)) _ (mem_support_iff.mpr h')
    rw [Finsupp.update_apply, ite_eq_right hj] at this
    exact h this
  rw [hz, hf, Polynomial.coeff_zero] at he
  contradiction

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
