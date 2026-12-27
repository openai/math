module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Transfer
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# A bit of movement, tuned by squaring
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Submodule Filter
open scoped Topology

namespace Rank.Impl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A visible bit, with weaker depth condition on the other coordinates. -/
structure Bit (z : L ι) (k : ℕ) (j : ι) : Prop where
  low (i : ι) : 2^k ∣ z i
  high : ¬ 2^(k+1) ∣ z j

section
omit [Fintype ι] [DecidableEq ι]
variable {k : ℕ} {j : ι} {z : L ι}

lemma reciprocal {a : ℤ_[2]} (h : ¬ 2^(k+1) ∣ a) : a ∣ 2^k := by
  have ha : a ≠ 0 := fun e ↦ h (by rw [e]; exact dvd_zero _)
  rw [slot_le ha] at h
  exact (slot_ge ha).trans (pow_dvd_pow _ (by omega))

lemma bit_some (h : z ≠ 0) : ∃ k j, Bit z k j := by
  obtain ⟨j,k,hj,rfl,-,hall⟩ := shallowest z (Function.ne_iff.mp h)
  exact ⟨_,j,hall, by rw [slot_le hj]; omega⟩

lemma Bit.double (h : Bit z k j) : Bit ((2:ℤ_[2]) • z) (k+1) j where
  low i := by rw [pow_succ']; exact mul_dvd_mul_left _ (h.low i)
  high := by
    rw [pow_succ', Pi.smul_apply, smul_eq_mul, mul_dvd_mul_iff_left (by norm_num)]
    exact h.high

lemma Bit.congr (h : Bit z k j) {w : L ι}
    (hg : ∀ i, 2^(k+1) ∣ w i - z i) : Bit w k j where
  low i := by
    simpa using dvd_add ((pow_dvd_pow _ (Nat.le_succ k)).trans (hg i)) (h.low i)
  high hw := h.high (by simpa using dvd_sub hw (hg j))

end

variable {k : ℕ} {j : ι} {x : L ι}

lemma Bit.square {A : Matrix ι ι ℤ_[2]} (h : Bit (A *ᵥ x - x) k j)
    (four : ∀ i j, 4 ∣ (A - 1) i j) :
    Bit ((A * A) *ᵥ x - x) (k+1) j := by
  refine h.double.congr fun i ↦ ?_
  rw [← Pi.sub_apply,
    show (A * A) *ᵥ x - x - (2:ℤ_[2]) • (A *ᵥ x - x) =
      (A - 1) *ᵥ (A *ᵥ x - x) by
      rw [sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, two_smul]
      abel, show (2:ℤ_[2])^(k+1+1) = 4 * 2^k by ring]
  exact Finset.dvd_sum fun i' _ ↦ mul_dvd_mul (four i i') (h.low i')

lemma Bit.tune {G : Type} [Group G] {ρ : G →* Matrix ι ι ℤ_[2]}
    {g} (h : Bit (ρ g *ᵥ x - x) k j) (four : ∀ g i j, 4 ∣ (ρ g - 1) i j)
    {r : ℕ} (hr : k ≤ r) :
    ∃ g, Bit (ρ g *ᵥ x - x) r j := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨g,h⟩
  | succ r hr ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨g*g, (map_mul ρ g g).symm ▸ hg.square (four g)⟩

lemma Bit.read (h : Bit x k j)
    {F : Fan ι} {v gap} (hf : F.Fits v gap) (hv : x v = 0) :
    2^k ∣ zrow (F.y j) ⬝ᵥ x ∧ zrow (F.y j) ⬝ᵥ x ∣ 2^k := by
  refine ⟨Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (h.low i) _, reciprocal fun bad ↦ ?_⟩
  have d : 2^(k+1) ∣ zrow (F.y j) ⬝ᵥ x - x j := by
    rw [show x j = Pi.single j 1 ⬝ᵥ x by simp, ← sub_dotProduct, pow_succ']
    refine Finset.dvd_sum fun i _ ↦ ?_
    by_cases e : i = v
    · simp [e,hv]
    · refine mul_dvd_mul ?_ (h.low i)
      have a := map_dvd (Int.castRingHom ℤ_[2]) (hf.parity j i e)
      simpa [Pi.single_apply,zrow] using a
  exact h.high (by simpa using dvd_sub bad d)

section
omit [DecidableEq ι]
variable {s : Schedule} {X : ℕ → L ι}

lemma deep_tail (t : Tendsto X s.u (𝓝 x)) (d : ℕ) :
    ∀ᶠ n in s.u, ∀ i, 2^d ∣ X n i - x i := by
  rw [eventually_all]
  intro i
  have lim := ((tendsto_pi_nhds.mp t i).sub_const (x i)).norm
  rw [sub_self,norm_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < 2 ^ (-(d:ℤ))))] with n hn
  simpa only [Ideal.mem_span_singleton, Nat.cast_ofNat] using
    (PadicInt.norm_le_pow_iff_mem_span_pow (X n i - x i) d).mp (by simpa using hn.le)

lemma Bit.tail {A : Matrix ι ι ℤ_[2]} (h : Bit (A *ᵥ x - x) k j)
    (t : Tendsto X s.u (𝓝 x)) :
    ∀ᶠ n in s.u, Bit (A *ᵥ X n - X n) k j := by
  filter_upwards [deep_tail t (k+1)] with n hn
  refine h.congr fun i ↦ ?_
  rw [← Pi.sub_apply, sub_sub_sub_comm, ← mulVec_sub]
  exact dvd_sub (Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hn j) _) (hn i)

end

/-- Short columns have a nonzero dyadic limit. -/
lemma silhouette {s : Schedule} {F : ℕ → Fan ι} {v} {gap : ℕ → ℕ}
    (fits : ∀ᶠ n in s.u, (F n).Fits v (gap n)) :
    ∃ z : L ι, z ≠ 0 ∧ z v = 0 ∧ Tendsto (fun n => zrow (F n).x) s.u (𝓝 z) := by
  let u := s.u.map fun n => zrow (F n).x
  let z := u.lim
  have t : Tendsto (fun n => zrow (F n).x) s.u (𝓝 z) := u.le_nhds_lim
  refine ⟨z, fun h ↦ ?_, tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp t v) tendsto_const_nhds ?_, t⟩
  · rw [h] at t
    obtain ⟨n,hf,hx⟩ := (fits.and (deep_tail t 1)).exists
    obtain ⟨i,hi⟩ := hf.primitive
    apply hi
    simpa using (PadicInt.pow_p_dvd_int_iff (p := 2) 1 _).mp
      (by simpa [zrow] using hx i)
  · filter_upwards [fits] with n hf
    simp [zrow,hf.x0]

end Rank.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
