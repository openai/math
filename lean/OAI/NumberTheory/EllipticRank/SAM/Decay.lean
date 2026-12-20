module
public import OAI.NumberTheory.EllipticRank.SAM.Clock
public import OAI.NumberTheory.EllipticRank.SAM.Balance
public import OAI.NumberTheory.RankCircuits.NSA.Step
import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}

variable (c : Clock G)
open scoped Clock
variable {n : ℕˢ}

theorem descend (f : ℕˢ → G.R) (hn : (n : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    (step : ∀ i < n, f (i+1) ≤ₐ[c.d] f i) (lf : Legal f := by legal) :
    f n ≤ₐ[c.d] f 0 := by
  have := Scale.small_hFin (G:=G) (n:=n) (by trop)
  suffices f n - f 0 ≤ₐ[c.d] 0 by trop only [this]
  rw [←lf.sum_step]
  focus_sum +side
  · intro i; trop only [step (hval i) (by standardize; exact i.isLt)]
  all_goals first | legal | (change G.res _ ≼ₐ[c.d] _; rw [hcard_hFin]; rtrop)

theorem ascend (f : ℕˢ → G.R) (hn : (n : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    (step : ∀ i < n, f i ≤ₐ[c.d] f (i+1)) (lf : Legal f := by legal) :
    f 0 ≤ₐ[c.d] f n := by
  trop only [descend c (fun i => -f i) hn (fun i h => by trop only [step i h])]

private theorem power_range {a : ℝˢ} (i : ℕˢ) (l : 0 ≤ a) (r : a ≤ 1) :
    0 ≤ a^i ∧ a^i ≤ 1 := by standardize with l r; exact ⟨pow_nonneg l _,pow_le_one₀ l r⟩

/-- Telescope polynomially many steps each with negligible additive error. -/
theorem decay (f : ℕˢ → G.R) (a : ℝˢ) (l : 0 ≤ a) (r : a ≤ 1)
    (hn : (n : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    (step : ∀ i < n, f (i+1) ≤ₐ[c.d] G.res a * f i) (lf : Legal f := by legal) :
    f n ≤ₐ[c.d] G.res (a^n) * f 0 := by
  let g i := G.res (a^(n-i))
  have lg : Legal g := Scale.legal_res_of_mod (by legal) (fun i => by trop only [power_range (n-i) l r])
  suffices g n * f n ≤ₐ[c.d] g 0 * f 0 by
    unfold g at this
    rw [show a^(n-n) = 1 by standardize; simp,
        show n-0 = n by standardize; simp] at this
    simpa using this
  refine descend c (fun i => g i * f i) hn ?_
  intro i h
  have p := power_range (n-(i+1)) l r
  have eq : g i = g (i+1) * G.res a := by
    unfold g; rw [←Scale.res_mul (by trop only [p]) (by trop only [l,r])]
    congr 1; standardize with h; rw [←pow_succ]; congr 1; omega

  rw [eq,mul_assoc]
  have bd : 0 ≤ g (i+1) ∧ g (i+1) ≤ 1 := by unfold g; rtrop only [p]
  exact (step i h).mul_left_nonneg bd.1 (by trop only [bd])

theorem ascend_decay (f : ℕˢ → G.R) (a : ℝˢ) (l : 0 ≤ a) (r : a ≤ 1)
    (hn : (n : ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1)
    (step : ∀ i < n, G.res a * f i ≤ₐ[c.d] f (i+1)) (lf : Legal f := by legal) :
    G.res (a^n) * f 0 ≤ₐ[c.d] f n := by
  have h := decay c (fun i => -f i) a l r hn (fun i w => by rw [mul_neg]; trop only [step i w])
  rw [mul_neg] at h
  trop only [h]

/-- A fixed-away-from-one contraction raised internally. -/
theorem geometric {a : ℝˢ} (p : 0 < a) (l : 1 ≼ a) (r : a < 1) (g : 1 ≼ 1-a) (n : ℕˢ) :
    let e := ((2^n : ℕˢ) : ℝˢ)
    let b := (a^n)⁻¹
    0 < a^n ∧ a^n ≤ 1 ∧ b ≼ₐ[e] 1 ∧ e ≼ₐ[b] 1 := by
  obtain ⟨k,h⟩ := (show a⁻¹ ≼ 1 by trop)
  obtain ⟨m,w⟩ := (show 1 ≼ a⁻¹-1 by rw [show a⁻¹-1 = (1-a)/a by field_simp]; trop)
  refine ⟨by standardize with p; positivity,(power_range n p.le r.le).2, ⟨k,?_⟩, ⟨2^m,?_⟩⟩
  · standardize with p h
    norm_num [abs_of_pos p, ←inv_pow] at *
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    rw [pow_right_comm]
    gcongr
  · standardize with p r w
    have u : 1 ≤ a⁻¹ := (one_le_inv₀ p).mpr r.le
    rw [abs_of_nonneg (sub_nonneg.mpr u)] at w
    norm_num at w
    have b : 2 ≤ a⁻¹^(2^m) := by
      apply le_trans _ (one_add_mul_sub_le_pow (by linarith only [u]) _)
      push_cast; linarith only [w]
    norm_num [abs_of_pos p, ←inv_pow]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    rw [pow_right_comm]
    gcongr

variable {a : ℝˢ} (p : 0 < a) (l : 1 ≼ a) (r : a < 1) (g : 1 ≼ 1-a)
include p l r g

theorem decay_long :
    G.res (a^c.t) ≺ₐ[c.d] 1 := by
  have h := geometric p l r g c.t
  rw [show (2^c.t : ℕˢ) = c.S from rfl] at h
  dsimp at h
  rtrop only [h]

theorem decay_mod (w : (n : ℝˢ) ≼ c.L) :
    0 < G.res (a^n) ∧ G.res (a^n) ≤ 1 ∧ 1 ≼ₐ[c.d] G.res (a^n) := by
  have h := geometric p l r g n
  dsimp at h
  have m := two_mod n c.L w
  rw [show (2^c.L : ℕˢ) = c.q from rfl] at m
  rtrop only [h,m]

theorem decay_gap :
    G.res (a^c.L) ≺ 1 ∧ c.d ≼ₐ[(G.res (a^c.L))⁻¹] 1 := by
  have h := geometric p l r g c.L
  rw [show (2^c.L : ℕˢ) = c.q from rfl] at h
  dsimp at h
  rtrop only [h]

end OAI.NumberTheory.EllipticRank.SAM
