module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.WithTopBot

/-!
# Parameters for the restriction argument

One round `r` per outer parameter `N`; `Stage r` the finite lottery of stages (uniform).
Accessors:
* `r : Round ι`: `N,W,tint,k,D,ε,L`, center grid indexed by `r.Bin` × `r.Cell`.
* `s : Stage r`: `depth,h,ℓ,v,V,m,σ,Λ,Δ,T,K`.
See `Round.Ok` for numerical bounds.
This file defines parameters; further files construct a canonical sequence
and prove estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real Filter Finset
open scoped BigOperators

/-- Real is rational. -/
def InRat (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

/-- Finite lottery per large-parameter index. -/
structure Round (ι : Type) where
  N : ℕ
  W : ℝ
  tint : ℝ
  k : ℕ
  three : 3 ≤ k

variable {ι : Type} (r : Round ι)

lemma Round.k_pos : 0 < r.k := lt_of_lt_of_le (by decide) r.three

def Round.turns : ℕ := r.k ^ (r.k + 6)
instance : NeZero r.turns := ⟨pow_ne_zero _ r.k_pos.ne'⟩
abbrev Round.Face := Fin r.turns

/-- Stages of one round. Lottery is uniform on these. -/
@[ext]
structure Stage where
  face : WithBot ι → r.Face

def Stage.equiv : Stage r ≃ (WithBot ι → r.Face) :=
  ⟨fun s ↦ s.face, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance [Fintype ι] : Fintype (Stage r) := by
  classical
  exact Fintype.ofEquiv _ (Stage.equiv r).symm

instance : Nonempty (Stage r) := ⟨⟨Classical.ofNonempty⟩⟩

namespace Round

def L : ℝ := log r.N

def D (_r : Round ι) : ℕ := Nat.card ι + 1

def ε : ℝ := 1 / r.k

/-- Target list size on each axis. -/
def A (i : WithBot ι) : ℕ := r.N ^ (200 * r.D + WithBot.recBotCoe 4 (fun _ ↦ 1) i)

abbrev Band := Fin (r.A ⊥)

/-- Band label nominal **midpoint**. -/
def nominal (a : r.Band) : ℝ :=
  -((r.N : ℝ) ^ (500 * r.D)) + 2 + (a : ℕ)

abbrev Bin := Fin r.k

-- Keep some parameters abstract to avoid expensive accidental defeq testing.
opaque mData : { f : Round ι → ℕ // ∀ r, f r = max 1 (⌈r.L^13⌉₊ * r.N ^ (200 * r.D)) } :=
  ⟨_, fun _ => rfl⟩

/-- Number of centers per bin. -/
def M : ℕ := mData.val r

lemma M_def : r.M = max 1 (⌈r.L^13⌉₊ * r.N ^ (200 * r.D)) := mData.property r

abbrev Cell := Fin r.M

/-- Bin pitch. -/
def pitch : ℝ := (1 - r.ε) / r.k

/-- Bin midpoint. -/
def mid (b : r.Bin) : ℝ := ((b : ℝ) + 1/2) * r.pitch - (1 - r.ε) / 2

/-- Center spacing. -/
def spacing : ℝ := r.pitch / r.M

/-- Center offset in normalized width units. -/
def center (b : r.Bin) (c : r.Cell) : ℝ :=
  r.mid b - r.pitch / 2 + ((c : ℝ) + 1/2) * r.spacing

lemma M_pos : 0 < r.M := by
  rw [r.M_def]
  exact lt_of_lt_of_le (by decide) (le_max_left 1 _)

lemma ε_pos : 0 < r.ε := one_div_pos.mpr (by exact_mod_cast r.k_pos)

lemma ε_le : r.ε ≤ 1/3 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast r.three)

lemma ε_lt : r.ε < 1 := r.ε_le.trans_lt (by norm_num)

instance : NeZero r.k := ⟨r.k_pos.ne'⟩

instance : NeZero r.M := ⟨r.M_pos.ne'⟩

def scale (x : ℕ) : ℝ := (r.k : ℝ) ^ (3*x+4)

def den : ℝ := ↑(max r.N 1)
def pad : ℝ := (⌈r.L⌉₊ : ℝ) + 1
def ratio : ℝ := (⌈√(√r.N)⌉₊ : ℝ) + 1

opaque depthData :
    { f : Round ι → WithBot ι → ℕ → ℝ //
      ∀ r i x, f r i x = WithBot.recBotCoe
        (r.scale x * r.pad / (r.den^2 * r.ratio))
        (fun _ ↦ r.scale x / r.den) i } :=
  ⟨_, fun _ _ _ => rfl⟩

opaque sweepData :
    { f : Round ι → ℕ → ℝ //
      ∀ r x, f r x = r.scale x * r.pad * r.ratio / r.den^2 } :=
  ⟨_, fun _ _ => rfl⟩

/-- Age depths; also used for probes at earlier scales. -/
def depth : WithBot ι → ℕ → ℝ := depthData.val r

/-- Band width. -/
def sweep : ℕ → ℝ := sweepData.val r

lemma scale_pos (x) : 0 < r.scale x :=
  pow_pos (by exact_mod_cast r.k_pos) _

lemma pad_pos : 0 < r.pad := by unfold pad; positivity

lemma den_pos : 0 < r.den := by
  apply lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
  unfold den
  exact_mod_cast le_max_right _ _

lemma ratio_pos : 0 < r.ratio := by unfold ratio; positivity

lemma depth_bot (x) :
    r.depth ⊥ x = r.scale x * r.pad / (r.den^2 * r.ratio) :=
  depthData.property r ⊥ x

lemma depth_coe (i : ι) (x) : r.depth i x = r.scale x / r.den :=
  depthData.property r i x

lemma sweep_def (x) : r.sweep x = r.scale x * r.pad * r.ratio / r.den^2 :=
  sweepData.property r x

lemma depth_pos (i x) : 0 < r.depth i x := by
  cases i with
  | bot =>
    rw [r.depth_bot]
    exact div_pos (mul_pos (r.scale_pos x) r.pad_pos)
      (mul_pos (pow_pos r.den_pos _) r.ratio_pos)
  | coe => rw [r.depth_coe]; exact div_pos (r.scale_pos x) r.den_pos

lemma sweep_pos (x) : 0 < r.sweep x := by
  rw [r.sweep_def]
  exact div_pos (mul_pos (mul_pos (r.scale_pos x) r.pad_pos) r.ratio_pos) (pow_pos r.den_pos _)

end Round

namespace Stage

variable {r} (s : Stage r)

def turn (i : WithBot ι) := (s.face i).val + 1

def depth (i : WithBot ι) : ℝ := r.depth i (s.turn i)

def h : ℝ := s.depth ⊥

def ℓ : ℝ := r.sweep (s.turn ⊥)

lemma turn_le (i) : s.turn i ≤ r.turns := (s.face i).isLt

lemma depth_pos (i) : 0 < s.depth i := r.depth_pos _ _

lemma h_pos : 0 < s.h := s.depth_pos _

lemma ℓ_pos : 0 < s.ℓ := r.sweep_pos _

/-- Rectangle mass fraction on this axis. -/
def v : WithBot ι → ℝ :=
  WithBot.recBotCoe (s.h * s.ℓ / r.W * r.tint) (fun i ↦ s.depth i)

lemma v_bot : s.v ⊥ = s.h * s.ℓ / r.W * r.tint := rfl

lemma v_coe (i : ι) : s.v i = s.depth i := rfl

variable [Fintype ι]

def V : ℝ := ∏ i, s.v i

def m : ℝ := s.V / (r.D + 1).factorial

def σ : ℝ := √(2 * s.m / (r.D + 2))

opaque zoomData : {f : Stage r → ℝ // ∀ s, f s = (r.N:ℝ)^(100*r.D) * s.m / s.σ} :=
  ⟨_, fun _ => rfl⟩

def Λ : ℝ := zoomData.val s

lemma Λ_def : s.Λ = (r.N:ℝ)^(100*r.D) * s.m / s.σ := zoomData.property s

def Δ : ℝ := √r.W * s.Λ

def T : ℝ := s.Λ * s.σ / s.m

def K (i : WithBot ι) : ℝ := s.T * s.Λ / (s.σ * s.v i)

end Stage

namespace Round

/-- Conditions used for large indices; see also consequences below. -/
structure Ok [Fintype ι] : Prop where
  k_L : (r.k : ℝ) ≤ r.L
  L_N : r.L^100 ≤ (r.N : ℝ)
  W_lo : 1/r.L ≤ r.W
  W_hi : r.W ≤ r.L
  D_lo : 1 ≤ r.D
  D_up : (r.D : ℝ) + 2 ≤ r.L
  fact : ((r.D + 1).factorial : ℝ) ≤ r.L
  tint_lo : 1/r.L ≤ r.tint
  tint_hi : r.tint ≤ 1
  span : r.scale r.turns ≤ r.L
  kD : r.D + 2 ≤ r.k

namespace Ok
variable [Fintype ι]

variable {r} (hr : r.Ok)
include hr

lemma L_ge : 3 ≤ r.L := le_trans (by exact_mod_cast r.three) hr.k_L

lemma L_pos : 0 < r.L := lt_of_lt_of_le (by norm_num) hr.L_ge

lemma N_pos : (0:ℝ) < r.N := (pow_pos hr.L_pos 100).trans_le hr.L_N

lemma W_pos : 0 < r.W := (one_div_pos.mpr hr.L_pos).trans_le hr.W_lo

lemma tint_pos : 0 < r.tint := (one_div_pos.mpr hr.L_pos).trans_le hr.tint_lo

lemma A_pos (i : WithBot ι) : 0 < r.A i := pow_pos (by exact_mod_cast hr.N_pos) _

variable (s : Stage r)

lemma v_pos (i : WithBot ι) : 0 < s.v i := by
  cases i with
  | bot =>
    exact mul_pos (div_pos (mul_pos s.h_pos s.ℓ_pos) hr.W_pos) hr.tint_pos
  | coe i => exact s.depth_pos _

lemma V_pos : 0 < s.V := prod_pos (fun i _ ↦ hr.v_pos s i)

lemma m_pos : 0 < s.m := div_pos (hr.V_pos s) (by exact_mod_cast Nat.factorial_pos _)

lemma σ_pos : 0 < s.σ :=
  sqrt_pos_of_pos (div_pos (mul_pos (by norm_num) (hr.m_pos s)) (by positivity))

lemma σ_sq : s.σ ^ 2 = 2 * s.m / (r.D + 2) :=
  sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (hr.m_pos s).le) (by positivity))

lemma Λ_pos : 0 < s.Λ := by
  rw [s.Λ_def]
  exact div_pos (mul_pos (pow_pos hr.N_pos _) (hr.m_pos s)) (hr.σ_pos s)

lemma Δ_pos : 0 < s.Δ :=
  mul_pos (sqrt_pos_of_pos hr.W_pos) (hr.Λ_pos s)

lemma T_pos : 0 < s.T := div_pos (mul_pos (hr.Λ_pos s) (hr.σ_pos s)) (hr.m_pos s)

lemma K_pos (i : WithBot ι) : 0 < s.K i :=
  div_pos (mul_pos (hr.T_pos s) (hr.Λ_pos s)) (mul_pos (hr.σ_pos s) (hr.v_pos s i))

end Ok
end Round

-- Avoid expensive accidental defeq tests. Use explicit unfolding by rw.
attribute [irreducible] Stage.Λ Stage.Δ Round.turns
attribute [irreducible] Stage.V Stage.m Stage.σ Stage.T Stage.K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
