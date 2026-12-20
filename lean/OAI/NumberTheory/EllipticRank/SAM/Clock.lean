module
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

/-- Parameters in a Fixed HX with summation scale G.

* q = 2^L sets “polynomial” here,
* S = 2^(L·g) suppression,
* M⁻¹ = movement tolerance,
* N = phase lanes.
-/
structure Clock (G : Scale) where
  L : ℕˢ
  g : ℕˢ
  g_inf : 1 ≺ (g : ℝˢ)
  g_le : g ≤ L
  N_mod : G.Mod ((2^(L*g^3) : ℕˢ) : ℝˢ)
  room : (2 : ℕˢ) ^ ((2^L : ℕˢ)^10) ≤ horizonN

variable {G : Scale}
namespace Clock
variable (c : Clock G)

def q : ℕˢ := 2^c.L
def S : ℕˢ := 2^(c.L*c.g)
def M : ℕˢ := 2^(c.L*c.g^2)
def N : ℕˢ := 2^(c.L*c.g^3)
def t : ℕˢ := c.L*c.g

/-- Summation room for binary gossip. -/
class Fast : Prop where
  gossip : G.Mod ((2^(c.t ^ 2) : ℕˢ) : ℝˢ)

end Clock

/-! ## Powers -/

theorem nat_bdd (n : ℕ) : (n:ℝˢ) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; trop
  | succ n ih => rw [Nat.cast_succ]; trop

theorem pow_mod (x : ℝˢ) (n : ℕ) : x ^ n ≼ₐ[x] 1 :=
  by simpa using (show x ≼ₐ[x] 1 from by trop).pow n

-- As in ScaleSeq.
private theorem much_of_pow {x y : ℝˢ} (hx : 2 ≤ x)
    (h : ∀ n : ℕ, x ^ n < y) : 1 ≺ₐ[x] y := by
  rintro ⟨n,hn⟩
  rw [abs_one, mul_one, abs_of_pos (show 0 < x by trop), max_eq_right hx] at hn
  exact (h n).not_ge ((le_abs_self y).trans hn)

theorem two_fast (x : ℕˢ) (h : 1 ≺ (x:ℝˢ)) :
    1 ≺ₐ[(x:ℝˢ)] ((2^x:ℕˢ):ℝˢ) := by
  apply much_of_pow (by trop); intro n
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds zero_lt_one))
  have hh : (N:ℝˢ) ≤ x := by trop [nat_bdd N]
  standardize with hh
  simpa using (div_lt_one (by positivity)).mp (hN x (by exact_mod_cast hh))

theorem two_gap (x y : ℕˢ) (hx : 1 ≤ (x:ℝˢ)) (h : (x:ℝˢ) ≺ y) :
    1 ≺ₐ[((2^x:ℕˢ):ℝˢ)] ((2^y:ℕˢ):ℝˢ) := by
  apply much_of_pow
  · standardize with hx
    have : x ≠ 0 := by rintro rfl; norm_num at hx
    exact_mod_cast le_self_pow₀ (by decide : 1 ≤ (2:ℕ)) this
  intro n
  have hh : (x:ℝˢ) * n < y := by trop [nat_bdd n]
  standardize with hh
  push_cast
  rw [←pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by exact_mod_cast hh)

theorem two_mod (x y : ℕˢ) (h : (x:ℝˢ) ≼ y) :
    ((2^x:ℕˢ):ℝˢ) ≼ₐ[((2^y:ℕˢ):ℝˢ)] 1 := by
  obtain ⟨n,hn⟩ := h
  refine ⟨2^n, ?_⟩
  standardize with hn
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hn
  norm_num at hn
  rw [abs_one,mul_one]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
  push_cast
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_comm]
  exact_mod_cast hn

/-! ## Clock triggers -/
variable (c : Clock G)

@[scoped trop_trigger hnatCast]
theorem Clock.g_trigger : 1 ≺ (c.g:ℝˢ) ∧ (c.g:ℝˢ) ≤ c.L := by
  xrtrop +cash [c.g_inf,c.g_le]

@[scoped trop_trigger hnatCast]
theorem Clock.L_trigger :
    1 ≺ (c.L:ℝˢ) ∧ 1 ≺ₐ[(c.L:ℝˢ)] (c.q:ℝˢ) := by
  have h : 1 ≺ (c.L:ℝˢ) := by trop [c.g_trigger]
  exact ⟨h,two_fast _ h⟩

@[scoped trop_trigger hnatCast]
theorem Clock.N_trigger :
    G.Mod c.N ∧ 1 ≺ₐ[(c.M:ℝˢ)] (c.N:ℝˢ) := by
  constructor
  · exact c.N_mod
  · apply two_gap <;> xrtrop +cash

@[scoped trop_trigger hnatCast]
theorem Clock.M_trigger :
    1 ≺ₐ[(c.M:ℝˢ)] G.v ∧ 1 ≺ₐ[(c.S:ℝˢ)] (c.M:ℝˢ) := by
  constructor
  · trop [c.N_trigger]
  · apply two_gap <;> xrtrop +cash

@[scoped trop_trigger hnatCast]
theorem Clock.S_trigger :
    1 ≺ₐ[(c.S:ℝˢ)] G.v ∧ 1 ≺ₐ[(c.q:ℝˢ)] (c.S:ℝˢ) := by
  constructor
  · trop [c.M_trigger]
  · apply two_gap <;> xrtrop +cash

@[scoped trop_trigger hnatCast]
theorem Clock.q_trigger :
    1 ≺ₐ[(c.q:ℝˢ)] G.v ∧ 1 ≺ (c.q:ℝˢ) := by
  constructor
  · trop [c.S_trigger]
  · trop [c.L_trigger]

@[scoped trop_trigger hnatCast]
theorem Clock.t_trigger : (c.t:ℝˢ) = (c.L:ℝˢ)*c.g := hnatCast_mul _ _

/-- Polynomial rate in residue notation. -/
@[trop_unfold] def Clock.d : G.R := G.res c.q

/-! Use `open scoped Clock` to enable the triggers. -/
open scoped Clock

example : 1 ≺ c.d := by rtrop

example : G.Mod (((c.q*c.t:ℕˢ):ℝˢ) + c.t) := by xrtrop +cash

example : 1 ≺ₐ[c.d] (G.res c.M) := by rtrop

theorem Clock.testable {A : Obj} [HFinite A] {n : ℕˢ}
    (h : hcard A ≤ 2^n) (w : (n:ℝˢ) ≼ (c.q:ℝˢ)^10) : Testable A := by
  have hp : (hcard A:ℝˢ) ≤ ((2^n:ℕˢ):ℝˢ) := hnatCast_le.mpr h
  have r : ((2^(c.q^10):ℕˢ):ℝˢ) ≤ horizonH := hnatCast_le.mpr c.room
  rw [testable_iff_card]
  trop [two_mod n (c.q^10) (by rwa [hnatCast_pow])]

theorem Clock.depth [c.Fast] (n : ℕˢ) (w : (n:ℝˢ) ≼ (c.t:ℝˢ)^2) :
    G.Mod ((2^n:ℕˢ):ℝˢ) := by
  trop [two_mod n (c.t^2) (by rwa [hnatCast_pow]), Fast.gossip (c:=c)]

end OAI.NumberTheory.EllipticRank.SAM
