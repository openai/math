module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlaneAv
public import OAI.Analysis.AsymptoticField.StandardScale.Param
public import OAI.Analysis.AsymptoticField.StandardScale.Definition


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set
open scoped FastNormed FastCol FastAv

variable [Scale]

section

def d (x : Plane) := x.1 + (x.2 - 1) ^ 2
def j (x : Plane) := (d x - 1) * (d x - 9)

def e (x : Plane) := (x.2 - 2) * ((x.2 - 1) ^ 2 - 9)
def b (x : Plane) := (x.2 - 1) * (x.1 + (e x) ^ 2)

/-- Proximity scale for the slow vertices (not necessarily Euclidean distance).
At an axis/arc intersection other than the origin, `j`, `e` and `a` vanish.
At either arc tip, `j` and `z-1` vanish. -/
def ρ (x : Plane) := rad (j x, b x)
def square (x : Plane) := (j x) ^ 2 + (b x) ^ 2
def weight (x : Plane) := (square x) ^ 4

def normer := (16 * weight 0)⁻¹

/-- Base polynomial, with the normalization `Pz 0 = 1`. -/
def P (x : Plane) := normer * j x * weight x

variable (x : Plane)

lemma j_axis : j x = x.2 * e x + x.1 * (d x + (x.2 - 1) ^ 2 - 10) := by
  unfold j e d; ring

lemma ρ_nn : 0 ≤ ρ x := rad_nonneg _

lemma square_eq : square x = (ρ x) ^ 2 := (sq_rad (j x, b x)).symm

lemma weight_eq : weight x = (ρ x) ^ 8 := by
  rw [weight, square_eq, ← pow_mul]

lemma weight_zero : weight 0 = (16 ^ 2) ^ 8 := by
  norm_num [weight, square, j, d, b, e]

lemma normer_ok : 0 < normer ∧ 1 ≼ₐ normer ∧ Limited normer := by
  rw [normer, weight_zero]
  exact ⟨by positivity, by ctrop, by actrop⟩

lemma P_eq : P x = normer * j x * (ρ x) ^ 8 := by rw [P, weight_eq]

lemma P_zero : P 0 = 0 := by simp [P, j, d]

@[fun_prop] lemma av_d : AvReg d := by unfold d; fun_prop (disch := ptrop)
@[fun_prop] lemma av_j : AvReg j := by unfold j; fun_prop (disch := ptrop)
@[fun_prop] lemma av_e : AvReg e := by unfold e; fun_prop (disch := ptrop)
@[fun_prop] lemma av_b : AvReg b := by unfold b; fun_prop (disch := ptrop)
@[fun_prop] lemma av_square : AvReg square := by unfold square; fun_prop
@[fun_prop] lemma av_weight : AvReg weight := by unfold weight; fun_prop
@[fun_prop] lemma av_P : AvReg P := by unfold P; fun_prop (disch := exact normer_ok.2.2)

@[fun_prop] lemma regular_d : Regular d := by unfold d; fun_prop
@[fun_prop] lemma regular_j : Regular j := by unfold j; fun_prop
@[fun_prop] lemma regular_e : Regular e := by unfold e; fun_prop
@[fun_prop] lemma regular_b : Regular b := by unfold b; fun_prop
@[fun_prop] lemma regular_square : Regular square := by unfold square; fun_prop
@[fun_prop] lemma regular_weight : Regular weight := by unfold weight; fun_prop
@[fun_prop] lemma regular_P : Regular P := by unfold P; fun_prop

@[fun_prop] lemma ni_d : NearlyInternal d := regular_d.ni
@[fun_prop] lemma ni_P : NearlyInternal P := regular_P.ni
@[fun_prop] lemma ni_ρ : NearlyInternal ρ := ni_rad.after (regular_j.ni.prod regular_b.ni)

lemma limited_ρ {x} (hx : Limited x) : Limited (ρ x) := by
  unfold ρ
  ptrop [(av_j hx).limited, (av_b hx).limited]

lemma lip {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [ModelNorm Y (fun _ => Y₀)] [FiniteDimensional ℝ Y₀]
    {f : Plane → Y} (hf : AvReg f) {x y : Plane} (hx : Limited x) (hy : Limited y) :
    cmag (f x - f y) ≼ₐ cmag (x - y) := by
  by_cases h : x ≈ₛ y
  · obtain ⟨_, hu, _, _, hl⟩ := (hf hy).map.lipschitz
    actrop [hl x (h.mem hu) y ((ANear.refl y).mem hu)]
  · actrop [h, (hf hx).limited, (hf hy).limited]

lemma lip_ρ {x y} (hx : Limited x) (hy : Limited y) : ρ x - ρ y ≼ₐ cmag (x - y) := by
  unfold ρ
  ptrop [lip (av_j.prod av_b) hx hy, abs_rad_sub_rad_le (j x, b x) (j y, b y)]

/-! ## Derivative estimates

Write `∇P` as `lead ∇j + tail ∇b`. Lead coefficient on scale `ρ^8`, tail coefficient
bounded at the same scale but suppressed as `j/ρ` becomes small.
-/

def Pa := dirDerivWithin univ (1, 0) P
def Pz := dirDerivWithin univ (0, 1) P

lemma av_Pz : AvReg Pz := av_P.cd (by ptrop)
@[fun_prop] lemma ni_Pa : NearlyInternal Pa := (regular_P.cd uniqueDiffOn_univ _).ni
@[fun_prop] lemma ni_Pz : NearlyInternal Pz := (regular_P.cd uniqueDiffOn_univ _).ni

def lead (x : Plane) := normer * (weight x + 8 * (j x) ^ 2 * (square x) ^ 3)
def tail (x : Plane) := normer * (8 * j x * b x * (square x) ^ 3)

lemma dirDerivWithin_P (v) : dirDerivWithin univ v P x =
    lead x * dirDerivWithin univ v j x + tail x * dirDerivWithin univ v b x := by
  have hs : HasRegularDerivAlongAt x v square
    (2 * j x * dirDerivWithin univ v j x + 2 * b x * dirDerivWithin univ v b x) := by
    unfold square
    jets [(regular_j.regAt (x := x) Filter.univ_mem).cdat,
      (regular_b.regAt (x := x) Filter.univ_mem).cdat]
    ring
  unfold P weight
  chain_cd [regular_j.regAt (x := x) Filter.univ_mem]
  unfold lead tail weight
  ring

lemma dirDerivWithin_j (v) : dirDerivWithin univ v j x =
    (2 * d x - 10) * (v.1 + 2 * (x.2 - 1) * v.2) := by
  have hd : HasRegularDerivAlongAt x v d (v.1 + 2 * (x.2 - 1) * v.2) := by unfold d; jets; ring
  unfold j
  chain_cd; ring

lemma dBa : dirDerivWithin univ (1, 0) b x = x.2 - 1 := by
  have he : HasRegularDerivAlongAt x (1, 0) e 0 := by unfold e; jets; ring
  unfold b
  chain_cd; ring

lemma dBz : dirDerivWithin univ (0, 1) b x = x.1 + (e x) ^ 2 +
    2 * (x.2 - 1) * e x * dirDerivWithin univ (0, 1) e x := by
  unfold b
  chain_cd [regular_e.regAt (x := x) Filter.univ_mem]
  ring

lemma Pa_eq : Pa x = lead x * (2 * d x - 10) + tail x * (x.2 - 1) := by
  rw [Pa, dirDerivWithin_P, dirDerivWithin_j, dBa]
  simp

lemma Pz_eq :
    Pz x = lead x * ((2 * d x - 10) * (2 * (x.2 - 1))) + tail x * dirDerivWithin univ (0, 1) b x := by
  rw [Pz, dirDerivWithin_P, dirDerivWithin_j]
  simp

lemma Pz_zero : Pz 0 = 1 := by
  rw [Pz_eq, lead, tail, normer]
  norm_num [weight_zero, j, d]

lemma Pz_rate {x} (hx : Limited x) : Pz x - 1 ≼ₐ cmag x := by
  have h := lip av_Pz hx limited_zero
  rw [Pz_zero, sub_zero] at h
  actrop [h]

lemma parts_ρ :
    j x ≼ₐ ρ x ∧ b x ≼ₐ ρ x ∧ ρ x ≼ₐ |j x| + |b x| := by
  unfold ρ
  exact ⟨by ptrop, by ptrop, by ptrop⟩

lemma lead_ok :
    (ρ x) ^ 8 ≼ₐ lead x ∧ 0 ≤ lead x ∧ lead x ≼ₐ (ρ x) ^ 8 := by
  rw [lead, weight_eq, square_eq]
  have hv := ρ_nn x
  have hn : Limited normer := normer_ok.2.2
  exact ⟨by ctrop [hv, normer_ok.2.1], mul_nonneg normer_ok.1.le (by positivity),
    by ctrop [limited_real.mp hn, (parts_ρ x).1]⟩

lemma tail_hit : tail x ≼ₐ j x * (ρ x) ^ 7 := by
  rw [tail, square_eq]
  ctrop [limited_real.mp normer_ok.2.2, (parts_ρ x).2.1]

lemma tail_ok : tail x ≼ₐ (ρ x) ^ 8 := by
  ctrop [tail_hit x, (parts_ρ x).1]

variable {x : Plane}

/-! ## Regions and scales -/

def Zone (x : Plane) : Prop := 0 ≤ x.1 ∧ d x ≤ 16

lemma strip (y : 𝓡) : y ^ 2 ≤ 16 ↔ |y| ≤ 4 := by
  simpa only [sq_abs, show (4 : 𝓡) ^ 2 = 16 by norm_num] using
    (sq_le_sq₀ (abs_nonneg y) (by norm_num : (0 : 𝓡) ≤ 4))

lemma Zone.strip (h : Zone x) : |x.2 - 1| ≤ 4 :=
  (Neck.strip _).mp ((le_add_of_nonneg_left h.1).trans h.2)

lemma Zone.bound (h : Zone x) : cmag x ≤ 16 := by
  rw [cmag_prod, cmag_real, cmag_real, abs_of_nonneg h.1]
  refine max_le ((le_add_of_nonneg_right (sq_nonneg _)).trans h.2) ?_
  calc
    |x.2| ≤ |x.2 - 1| + |1| := by simpa using abs_add_le (x.2 - 1) 1
    _ ≤ 4 + |1| := add_le_add_left h.strip _
    _ ≤ 16 := by norm_num

lemma Zone.lim (h : Zone x) : Limited x := by actrop [h.bound]

def χ := crpow clogN (-1 / 6)

lemma χpos : 0 < χ := crpow_pos clogN_pos.ne' _
lemma χinf : χ ≺ₐ 1 := by unfold χ; ctrop
lemma χpoly : 1 ≼ₚ χ := by unfold χ; ctrop

/-- Trajectories of interest stay here: bounded and not too close to slow vertices. -/
def Safe (x : Plane) : Prop := Zone x ∧ χ ≤ ρ x

lemma Safe.lim (h : Safe x) : Limited x := h.1.lim
lemma Safe.rho_pos (h : Safe x) : 0 < ρ x := χpos.trans_le h.2
lemma Safe.rho (h : Safe x) : 1 ≼ₚ ρ x := by ctrop [χpoly, χpos, h.2]

/-! ## Static samples -/

/-- Sample from the effective divided stream: value `k`, then partials `a`
(w.r.t. the coordinate a) and `h` (w.r.t. z). `H` is energy, `g` vertical velocity,
and `U` acts on weighted variations to read out the variation in energy. -/
abbrev Sample := 𝓡 × Plane

namespace Sample
variable (s : Sample)
def k := s.1
def a := s.2.1
def h := s.2.2
def H (x : Plane) := x.1 * s.k
def g (x : Plane) := s.k + x.1 * s.a
def U (x : Plane) : Plane := (s.g x, s.h)
end Sample

/-- Tolerance at values and derivatives. -/
def tol (n : ℕ) (x : Plane) := (ρ x) ^ n * cmag x + χ ^ 9

def Close (r : 𝓡) (x : Plane) (s : Sample) : Prop :=
  |s.k - P x| ≤ r * tol 9 x ∧
  |s.a - Pa x| ≤ r * tol 8 x ∧
  |s.h - Pz x| ≤ r * tol 8 x

variable {r : 𝓡} {s : Sample}

lemma tol_pos (n : ℕ) (x : Plane) : 0 < tol n x :=
  add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg (ρ_nn x) _) (cmag_nonneg _)) (pow_pos χpos _)

lemma tol9 (hx : Safe x) : tol 9 x ≼ₐ (ρ x) ^ 9 := by
  unfold tol; ctrop [hx.2, χpos, show cmag x ≼ₐ 1 from hx.lim]

lemma tol8 (hx : Safe x) : tol 8 x ≼ₐ (ρ x) ^ 8 := by
  unfold tol; ctrop [hx.2, χpos, χinf, show cmag x ≼ₐ 1 from hx.lim]

lemma Close.k (h : Close r x s) (hr : r ≼ₐ 1) (hx : Safe x) : s.k ≼ₐ (ρ x) ^ 9 := by
  have hk : P x ≼ₐ (ρ x) ^ 9 := by
    rw [P_eq]
    ctrop [(parts_ρ x).1, limited_real.mp normer_ok.2.2]
  ctrop [hk, h.1, hr, tol9 hx]

lemma Close.a (h : Close r x s) (hr : r ≼ₐ 1) (hx : Safe x) : s.a ≼ₐ (ρ x) ^ 8 := by
  have hk : Pa x ≼ₐ (ρ x) ^ 8 := by
    rw [Pa_eq]
    ctrop [limited_real.mp hx.lim.snd, limited_real.mp (av_d hx.lim).limited,
      (lead_ok x).2.2, tail_ok x]
  ctrop [hk, h.2.1, hr, tol8 hx]

lemma Close.h (h : Close r x s) (hr : r ≼ₐ 1) (hx : Safe x) : s.h ≼ₐ (ρ x) ^ 8 := by
  have hv : Limited ((0, 1) : Plane) := limited_zero.prod limited_one
  have hk : Pz x ≼ₐ (ρ x) ^ 8 := by
    rw [Pz_eq]
    ctrop [limited_real.mp hx.lim.snd, limited_real.mp (av_d hx.lim).limited,
      (lead_ok x).2.2, tail_ok x, limited_real.mp (av_b.cd hv hx.lim).limited]
  ctrop [hk, h.2.2, hr, tol8 hx]

end

/-! ## Static tests

Pointwise conditions on samples, with strict conclusions. Thus once verified at
infinitesimal radii of the short loop, they hold at sufficiently small fat radii.
-/

/-- Tests in `Safe` at acceptable closeness to the base polynomial.
Short-loop radius `r`. -/
@[mk_iff]
structure Tests (r : 𝓡) (x : Plane) (s : Sample) : Prop where
  regular : |s.H x| ≤ r → 1 ≼ₚ cmag (s.U x)
  ring4 : d x = 4 → s.k < -r
  ring16 : d x = 16 → r < s.k
  barrier : x.2 = 1 → s.H x ≺ₚ 1 → 0 < s.g x
  upper : r * (s.h - 1) < x.1 + |s.k| + χ ^ 9
  saddle : x.1 ≺ₚ 1 → s.k ≺ₚ 1 → |x.2| < χ ∧ 1 / 2 < s.h
  aim : d x ≤ 4 → s.k ≺ₚ 1 →
    s.g x < χ ^ 9 ∧ (x.2 ≤ 1 - r / 4 → s.g x + r ^ 12 * (1 - s.h) < χ ^ 9)

/-- Close to a point on the short loop. -/
def Round (r : 𝓡) (x u : Plane) : Prop :=
  rsq u = 1 ∧ cmag (x - ((1, 1) + r • u)) ≤ r ^ 2

/-- Close to its label derivative. -/
def Slope (r : 𝓡) (u v : Plane) : Prop :=
  cmag (v - (-r * (2 * cpi)) • perp u) ≤ r ^ 2

def Places (x : Plane) : Prop :=
  1 / 2 < x.1 ∧ d x < 4 ∧ 2 * χ < ρ x

/-- Weighting of a variation (see `Variation`). -/
def weightAt (x v : Plane) : Plane := (v.1, x.1 * v.2)

/-- Starting energies, including transversality of the crossing of interest
(that's the lower crossing). -/
@[mk_iff]
structure Start (r : 𝓡) (x : Plane) (s : Sample) (u v : Plane) : Prop where
  low : |s.H x| < r / 2
  sign : 1 / 2 ≤ u.1 → s.H x < -(r ^ 10)
  opp : u.1 ≤ -(1 / 2) → r ^ 10 < s.H x
  crossing : Slope r u v → s.H x ≺ₚ 1 →
    (0 < u.2 ∧ 1 < x.2) ∨
    (u.2 < 0 ∧ x.2 < 1 - r / 2 ∧ r ^ 10 < dot (s.U x) (weightAt x v))

lemma Places.safe {x} (hp : Places x) : Safe x :=
  ⟨⟨le_trans (by norm_num : (0 : 𝓡) ≤ 1 / 2) hp.1.le,
    hp.2.1.le.trans (by norm_num)⟩, (le_mul_of_one_le_left χpos.le
      (by norm_num : (1 : 𝓡) ≤ 2)).trans hp.2.2.le⟩

lemma Round.lim {r x u} (hp : Round r x u) : Limited u := by
  rw [limited_iff_rsq, hp.1]; ctrop

/-- Good fat short-loop radius. -/
structure Radius (r : 𝓡) : Prop where
  pos : 0 < r
  lt : r < 1
  fat : 1 ≼ₐ r
  places {x u} : Limited x → Round r x u → Places x
  tests {x s} : Safe x → Limited s → Close r x s → Tests r x s
  start {x s u v} : Limited x → Round r x u → Limited s → Close r x s →
    Limited v → Start r x s u v

lemma Radius.lim {r} (h : Radius r) : r ≼ₐ 1 := by ctrop [h.pos, h.lt]

structure Little (r : 𝓡) : Prop where
  lo : csqrt χ ≤ r
  inf : r ≺ₐ 1

lemma Little.pos {r} (h : Little r) : 0 < r := by ctrop [h.lo, χpos]
lemma Little.lim {r} (h : Little r) : r ≼ₐ 1 := by ctrop [h.inf]

def Ready (r : 𝓡) (x : Plane) (s : Sample) (u v : Plane) : Prop :=
  (Safe x → Close r x s → Tests r x s) ∧
  (Round r x u → Places x ∧ (Close r x s → Start r x s u v))

end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
