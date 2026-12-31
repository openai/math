module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.House
import OAI.Tactic.TinyLinarith.SmallLinearGoals


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture.Inlay

open Analysis.AsymptoticField MemoryGeometry Set

abbrev Trine := Fin 3 → ℝ
abbrev Node := Fin 3 → Fin 4

variable (x : Root)

/-- Normal depth at the outer edge of a core box. -/
def depth : ℝ := x.Q⁻¹ * x.H⁻¹

/-- Lower bound on normal depth. -/
def gap : ℝ := x.Q⁻¹ * (x.H ^ 85)⁻¹

/-- Macro-grid spacing. -/
def pitch : ℝ := x.Q⁻¹ * (x.H ^ 105)⁻¹

/-- Interpolation node spacing. -/
def span : ℝ := x.V ^ (-0.665 : ℝ)

/-- Tolerance for placement at that node. -/
def tolerance : ℝ := x.V ^ (-0.666 : ℝ)

def step : Trine := ![span x, span x, -span x]

def node (u : Trine) (q : Node) : Trine := u + fun j => step x j * (q j).val

/-- Outer box for grid points / actual markers (`sign` = 1 for mics, −1 for signs). -/
def Box (sign : ℝ) (u : Trine) : Prop :=
  ‖u‖ ≤ 2 * x.w ∧ sign * u 1 ∈ Icc (gap x) (2 * depth x)

/-- Region to cover densely (not the much thinner `MaterialKernel.Aperture.core`). -/
def Core (sign : ℝ) (u : Trine) : Prop :=
  ‖u‖ < x.w ∧ sign * u 1 ∈ Ioo (2 * gap x) (depth x)

/-- Aperture label coordinates of site. -/
def mark (s : R3) : Trine := ![s 0, x.Q⁻¹ * s 2, -(s 1)]

/-- A candidate grid. -/
structure Plan where
  size : ℕ
  [ne : NeZero size]
  loc : Fin size → Trine

attribute [instance] Plan.ne

structure Valid (sign : ℝ) (p : Plan) : Prop where
  box a : Box x sign (p.loc a)
  sep {a b} : a ≠ b → pitch x ≤ ‖p.loc a - p.loc b‖
  cover u : Core x sign u → ∃ a, ‖p.loc a - u‖ ≤ pitch x

/-- The markers fit. In particular at each stencil node off each grid point,
all three types (`tag`s) are represented. -/
structure Ok (sign : ℝ) {I : Type} (site : I → R3) (tag : I → Fin 3) (p : Plan) : Prop
    extends Valid x sign p where
  all i : Box x sign (mark x (site i))
  pick q t a : ∃ i, tag i = t ∧ ‖mark x (site i) - node x (p.loc a) q‖ ≤ tolerance x

def residue (k : ℤ) : Fin 3 := Fin.ofNat 3 ((k % 3).toNat)

/-- The mics fit by scan residue; the sign emitters, by lane. -/
structure Fit {d : Dim} (m : Micro d) : Prop where
  rx : ∃ p, Ok x 1 m.mic (fun i => residue (m.y.site i 0)) p
  tx : ∃ p, Ok x (-1) (Function.uncurry m.sign) Prod.fst p

/-- The plank has our layout at typical scales. -/
class Covered [Scale] [Params] [Width] [Plank] : Prop where
  fit : Ev i, Fit (Root.system i) (Plank.micro i)

end StableCascade.SensingAperture.Inlay

end

noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField MemoryGeometry

namespace Inlay

open Set LocalizedVorticity.Book

/-!
## Packing marker cells into rectangular books

Arithmetic for §CA.1: parameters of the bit blocks representing
the coarse and interpolation grids. We find disjoint bit ranges
leaving room at the bottom for an extra low block. Also compute the
number of pages and some cell-placement allowances.

The main unit here is *aperture* coordinates, but axes are in slot
order and orientation. In particular depth is component 2. A unit
change in the integer site coordinate changes the corresponding
aperture coordinate by `hop`.
-/

section

variable (x : Root)

/-- Lengths of coarse grid. -/
def size : Trine := fun k => if k = 2 then depth x else 2 * x.w

/-- Factor from aperture units to site parameters. -/
def z : Trine := fun k => if k = 2 then x.Q else 1

def hop : Trine := fun k => x.coarse x.Em / x.diag k / z x k

/-- Bit widths of grid indices; starting bits of both blocks. -/
structure Ruler where
  width : Axis → ℕ
  outer : Axis → ℕ
  inner : Axis → ℕ
  count (k) : pitch x * 2 ^ width k = size x k
  macro_step (k) : hop x k * 2 ^ outer k = pitch x
  node_step (k) : hop x k * 2 ^ inner k = span x

variable [x.Tuned]

theorem margins :
    0 < tolerance x ∧ tolerance x ≤ span x ∧
    8 * span x ≤ pitch x ∧ pitch x ≤ gap x ∧
    8 * gap x ≤ depth x ∧ depth x ≤ x.w := by
  unfold tolerance span pitch gap depth
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> weave []

theorem pitch_pos : 0 < pitch x := by tiny_linarith only [margins x]

theorem depth_limits :
    x.H ^ (-86 : ℝ) ≤ x.Q * gap x ∧
    x.Q * (2 * depth x) ≤ x.H ^ (-0.9 : ℝ) := by
  unfold gap depth
  constructor <;> weave []

omit [x.Tuned] in
theorem coarse_pos : 0 < x.coarse x.Em := by weave []

theorem Q_one : 1 ≤ x.Q := by weave []

theorem z_one (k) : 1 ≤ z x k := by
  unfold z
  split
  · exact Q_one x
  · exact le_rfl

omit [x.Tuned] in
theorem diag_form (k) :
    x.diag k = if k = 0 then x.ρ * (x.n ^ 3) ^ 2 * x.Q⁻¹ else x.ρ * (x.n ^ 3)⁻¹ := by
  fin_cases k <;> rfl

theorem diag_min (k) : x.Q⁻¹ ^ 2 ≤ x.diag k := by
  rw [diag_form]
  split <;> weave []

theorem z_pos (k) : 0 < z x k := zero_lt_one.trans_le (z_one x k)

theorem hop_pos (k) : 0 < hop x k :=
  div_pos (div_pos (coarse_pos x) (x.diag_pos k)) (z_pos x k)

theorem hop_tiny (k) : 8 * hop x k ≤ tolerance x := by
  unfold hop tolerance
  weave [diag_min x k, z_one x k]

/-- Lane offset as fraction of coarse pitch. -/
def lane (t : Fin 3) := x.h x.Em * (128 * x.N) * ((t.val + 1 : ℕ) : ℝ) / x.coarse x.Em

theorem lane_ok (t : Fin 3) : lane x t ∈ Icc (0 : ℝ) 1 := by
  have hl := Nat.cast_nonneg (α := ℝ) (t.val + 1)
  have hu : ((t.val + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast t.isLt
  unfold lane
  constructor
  · weave [hl]
  · weave [hu]

theorem bits_of_dyad {a b : ℝ} (ha : Dyad a) (hb : Dyad b)
    (pos : 0 < a) (le : a ≤ b) : ∃ n : ℕ, a * 2 ^ n = b :=
  let ⟨n, hn⟩ := (hb.div ha).bits ((one_le_div pos).mpr le)
  ⟨n, (mul_comm ..).trans ((div_eq_iff_mul_eq pos.ne').mp hn)⟩

theorem ruler_exists [x.Grain] : Nonempty (Ruler x) := by
  have hp : Dyad (pitch x) := by unfold pitch; grain
  have hh (k) : Dyad (hop x k) := by
    refine Dyad.div (Dyad.div ?_ ?_) ?_
    · grain
    · rw [diag_form]
      split <;> grain
    · unfold z; split <;> grain
  have hwidth (k) : ∃ n : ℕ, pitch x * 2 ^ n = size x k := by
    apply bits_of_dyad hp _ (pitch_pos x)
    · unfold size; split <;> tiny_linarith only [margins x]
    · unfold size depth; split <;> grain
  have houter (k) := bits_of_dyad (hh k) hp (hop_pos x k)
    (by tiny_linarith only [margins x, hop_tiny x k])
  have hinner (k) := bits_of_dyad (hh k) (show Dyad (span x) by unfold span; grain)
    (hop_pos x k) (by tiny_linarith only [margins x, hop_tiny x k])
  choose w hw using hwidth
  choose d hd using houter
  choose b hb using hinner
  exact ⟨⟨w, d, b, hw, hd, hb⟩⟩

namespace Ruler
variable {x} (r : Ruler x)

abbrev Grid := Block.Page r.width

/-- Book pages: grid index, node index (both in slot axes), low block. -/
abbrev Page (m : ℕ) := r.Grid × Node × Fin (2 ^ m)

theorem outer_sep (k) : r.inner k + 2 ≤ r.outer k := by
  apply (pow_le_pow_iff_right₀ (show (1 : ℝ) < 2 from one_lt_two)).mp
  apply (mul_le_mul_iff_right₀ (hop_pos x k)).mp
  rw [pow_add, ← mul_assoc, r.node_step, r.macro_step]
  norm_num
  tiny_linarith only [margins x]

theorem inner_sep (k) : 2 ≤ r.inner k := by
  apply (pow_le_pow_iff_right₀ (show (1 : ℝ) < 2 from one_lt_two)).mp
  apply (mul_le_mul_iff_right₀ (hop_pos x k)).mp
  rw [r.node_step]
  norm_num
  tiny_linarith only [margins x, hop_tiny x k]

/-- Blocks: three axes each for grid and node, one extra block. -/
abbrev Chunk := Axis ⊕ Axis ⊕ Unit

def bitAxis : Chunk → Axis := Sum.elim id (Sum.elim id (fun _ => 0))

def widths (m : ℕ) : Chunk → ℕ := Sum.elim r.width (Sum.elim (fun _ => 2) (fun _ => m))
def bits : Chunk → ℕ := Sum.elim r.outer (Sum.elim r.inner (fun _ => 0))

theorem separated {m : ℕ} (hm : m ≤ 2) :
    Block.Separated (r.widths m) bitAxis r.bits := by
  have lm (k) := hm.trans (r.inner_sep k)
  have lo (k) := (lm k).trans ((Nat.le_add_right ..).trans (r.outer_sep k))
  rintro (i | i | _) (j | j | _) ne e
  · rw [show i = j from e] at ne
    exact (ne rfl).elim
  · have hij : i = j := e
    subst j
    exact .inr (r.outer_sep i)
  · exact .inr ((zero_add m).trans_le (lo i))
  · have hij : i = j := e
    subst j
    exact .inl (r.outer_sep i)
  · rw [show i = j from e] at ne
    exact (ne rfl).elim
  · exact .inr ((zero_add m).trans_le (lm i))
  · exact .inl ((zero_add m).trans_le (lo j))
  · exact .inl ((zero_add m).trans_le (lm j))
  · exact (ne rfl).elim

def encode (m : ℕ) : r.Page m ≃ Block.Page (r.widths m) :=
  Equiv.symm <| (Equiv.sumPiEquivProdPi _).trans <| Equiv.prodCongr (.refl _) <|
    (Equiv.sumPiEquivProdPi _).trans <|
      Equiv.prodCongr (.refl _) (Equiv.funUnique Unit (Fin (2 ^ m)))

variable {m : ℕ}

/-- Low block contributing to coordinate zero. -/
def extra (t : Fin (2 ^ m)) (k : Axis) : ℤ := if 0 = k then t.val else 0

/-- Site prescription. -/
def index (base : Site) (p : r.Page m) : Site := fun k =>
  base k + 2 ^ r.outer k * (p.1 k).val + 2 ^ r.inner k * (p.2.1 k).val + extra p.2.2 k

set_option backward.isDefEq.respectTransparency false in
theorem addressed {I : Type} (e : I ≃ r.Page m) (base : Site) (hm : m ≤ 2) :
    ∃ a : Addr I, Map.Placed ⟨a, fun i => r.index base (e i)⟩ := by
  let b := e.trans (r.encode m)
  refine ⟨Block.addr b, ?_⟩
  unfold Map.Placed
  refine Eq.mpr (congrArg (@Rect I (Block.addr b)) ?_) (Block.rect b base (r.separated hm))
  funext i
  apply congrArg (Place.mk 0)
  funext k
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [bitAxis, bits, ← add_assoc]
  rfl

omit [x.Tuned] in
theorem pages {d : Dim} (hp : x.Pins d) (m : ℕ) :
    Fintype.card (r.Page m) = 2 ^ m * d.j := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card Node = 64 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl]
  rw [mul_comm 64, mul_left_comm]
  congr 1
  rw [Fintype.card_pi, Fin.prod_univ_three]
  simp only [Fintype.card_fin]
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [hp.j]
  have c0 : pitch x * 2 ^ r.width 0 = 2 * x.w := r.count 0
  have c1 : pitch x * 2 ^ r.width 1 = 2 * x.w := r.count 1
  have c2 : pitch x * 2 ^ r.width 2 = depth x := r.count 2
  unfold pitch depth at *
  weave [c0, c1, c2]

end Ruler
end

/-!
## Placing marker cells

Finite-scale geometry for IV §CA.1. A rectangular array in aperture
units gives each side's grid (`plan`). A mic or sign's page address
then specifies a target interpolation node. Actual placements fit
these targets within the requested tolerance while having *exactly*
the packet departure positions specified by integer page address
and lane.
-/

section

/-- From slot axes to aperture label axes. -/
def rot (u : Trine) : Trine := ![u 0, u 2, -u 1]

theorem rot_surj : Function.Surjective rot := by
  intro u
  refine ⟨![u 0, -u 2, u 1], ?_⟩
  funext k
  fin_cases k
  · rfl
  · rfl
  · exact neg_neg _

theorem norm_rot (u : Trine) : ‖rot u‖ = ‖u‖ := by
  have box (w : Trine) (b : ℝ) : ‖w‖ ≤ b ↔ ‖w 0‖ ≤ b ∧ ‖w 1‖ ≤ b ∧ ‖w 2‖ ≤ b := by
    rw [pi_norm_le_iff_of_nonempty, Fin.forall_fin_succ, Fin.forall_fin_two]
    rfl
  refine eq_of_forall_ge_iff fun b => ?_
  rw [box, box, show rot u 2 = -(u 1) from rfl, norm_neg]
  exact and_congr Iff.rfl and_comm

theorem dist_rot (u v : Trine) : ‖rot u - rot v‖ = ‖u - v‖ := by
  rw [← norm_rot (u - v)]
  congr 1
  funext k
  fin_cases k
  · rfl
  · rfl
  · change - (u 1) - - (v 1) = -(u 1 - v 1)
    rw [neg_sub_neg, neg_sub]

inductive Face
  | mic | sign

def Face.polarity : Face → ℝ
  | .mic => 1
  | .sign => -1

def Face.car : Face → Fin 3
  | .mic => 0
  | .sign => 1

variable (x : Root) (f : Face)

/-- Slot-coordinate origin (in aperture units). -/
def origin : Trine := fun k =>
  if k = 2 then match f with
    | .mic => 2 * gap x
    | .sign => -(2 * gap x) - depth x
  else -x.w

/-! ## Inner/outer buffers for the grid box -/

variable [x.Tuned]

theorem inside {u : Trine} (hu : Core x f.polarity (rot u)) (k) :
    0 ≤ u k - origin x f k ∧ u k - origin x f k < size x k := by
  obtain ⟨hn, hlo, hhi⟩ := hu
  change _ < _ * u 2 at hlo
  change _ * u 2 < _ at hhi
  rw [norm_rot] at hn
  unfold origin size
  split
  · subst k
    cases f <;> simp only [Face.polarity, one_mul, neg_mul] at hlo hhi ⊢ <;>
      constructor <;> tiny_linarith only [hlo, hhi, margins x]
  · have hk : |u k| < x.w := (norm_le_pi_norm u k).trans_lt hn
    constructor <;> tiny_linarith only [abs_lt.mp hk]

theorem abs_of_polarity {d : ℝ} (h : 0 ≤ f.polarity * d) :
    |d| = f.polarity * d := by
  rw [← abs_of_nonneg h, abs_mul, show |f.polarity| = 1 by cases f <;> simp [Face.polarity],
    one_mul]

theorem in_box {u : Trine}
    (h : ∀ k, -pitch x ≤ u k - origin x f k ∧ u k - origin x f k ≤ size x k + pitch x) :
    Box x f.polarity (rot u) := by
  have hd : f.polarity * u 2 ∈ Icc (gap x) (2 * depth x) := by
    have hk := h 2
    cases f <;>
      simp only [origin, size, ↓reduceIte, Face.polarity, neg_mul, one_mul] at hk ⊢ <;>
      constructor <;> tiny_linarith only [margins x, hk]
  refine ⟨?_, hd⟩
  rw [norm_rot, pi_norm_le_iff_of_nonempty]
  intro k
  change |u k| ≤ _
  by_cases hk : k = 2
  · rw [hk, abs_of_polarity f (by tiny_linarith only [margins x, hd.1])]
    tiny_linarith only [margins x, hd.2]
  · have t := h k
    simp only [origin, size, ite_eq_right hk] at t
    rw [abs_le]
    constructor <;> tiny_linarith only [margins x, t]

/-! ## The coarse grid -/

theorem snap {p : ℝ} (hp : 0 < p) (a : ℝ) :
    |p * (⌊a / p⌋ : ℝ) - a| ≤ p := by
  rw [mul_comm, abs_sub_comm, abs_of_nonneg (Int.sub_floor_div_mul_nonneg a hp)]
  exact (Int.sub_floor_div_mul_lt a hp).le

theorem snap_to_fin {p a : ℝ} {n : ℕ} (hp : 0 < p) (ha : 0 ≤ a) (hn : a < p * n) :
    ∃ i : Fin n, |p * (i.val : ℝ) - a| ≤ p := by
  have h := div_nonneg ha hp.le
  refine ⟨⟨⌊a / p⌋₊, (Nat.floor_lt h).mpr ((div_lt_iff₀' hp).mpr hn)⟩, ?_⟩
  simpa only [← Int.natCast_floor_eq_floor h, Int.cast_natCast] using snap hp a

theorem snap_separate {p : ℝ} {i j : ℕ} (hp : 0 < p)
    (h : |p * i - p * j| < p) : i = j := by
  rw [← mul_sub, abs_mul, abs_of_pos hp, mul_lt_iff_lt_one_right hp] at h
  have z : |(i : ℤ) - j| < 1 := by exact_mod_cast h
  rw [abs_lt] at z
  omega

namespace Ruler

variable {x} {f} (r : Ruler x)

def center (f : Face) (g : r.Grid) : Trine :=
  fun k => origin x f k + pitch x * (g k).val

def decode : Fin (Fintype.card r.Grid) ≃ r.Grid := (Fintype.equivFin _).symm

def plan (f : Face) : Plan := ⟨_, fun a => rot (r.center f (r.decode a))⟩

theorem close_box {u : Trine} {g : r.Grid}
    (h : ∀ k, |u k - r.center f g k| ≤ pitch x) :
    Box x f.polarity (rot u) := by
  apply in_box
  intro k
  have lo := mul_nonneg (pitch_pos x).le (Nat.cast_nonneg (g k).val)
  have hi : pitch x * (g k).val ≤ size x k := by
    rw [← r.count]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (g k).isLt.le) (pitch_pos x).le
  have hk := abs_le.mp (h k)
  unfold center at hk
  constructor <;> tiny_linarith

theorem valid (f : Face) : Valid x f.polarity (r.plan f) where
  box a := r.close_box (g := r.decode a) (by intro; rw [sub_self, abs_zero]; exact (pitch_pos x).le)
  sep {a b} ne := by
    change pitch x ≤ ‖rot (r.center f (r.decode a)) - rot (r.center f (r.decode b))‖
    rw [dist_rot]
    refine not_lt.mp fun lt => ne <| r.decode.injective <| funext fun k => Fin.ext ?_
    have hk := (norm_le_pi_norm _ k).trans_lt lt
    rw [Pi.sub_apply, Real.norm_eq_abs] at hk
    unfold center at hk
    rw [add_sub_add_left_eq_sub] at hk
    exact snap_separate (pitch_pos x) hk
  cover v hv := by
    obtain ⟨u, rfl⟩ := rot_surj v
    have pick (k) := snap_to_fin (n := 2 ^ r.width k) (pitch_pos x) (inside x f hv k).1
      (by rw [Nat.cast_pow, Nat.cast_ofNat, r.count]; exact (inside x f hv k).2)
    choose g hg using pick
    refine ⟨r.decode.symm g, ?_⟩
    change ‖rot (r.center f (r.decode _)) - rot u‖ ≤ _
    rw [dist_rot, Equiv.apply_symm_apply, pi_norm_le_iff_of_nonempty]
    intro k
    change |origin x f k + pitch x * (g k).val - u k| ≤ _
    rw [add_comm, ← sub_sub_eq_add_sub]
    exact hg k

end Ruler

/-! ## Deploying in the loom -/

/-- From aperture units to slot site parameters. -/
def deploy (u : Trine) : R3 :=
  WithLp.toLp 2 fun k => z x k * u k

theorem label_deploy (u : Trine) : mark x (deploy x u) = rot u := by
  funext k
  fin_cases k
  · exact one_mul _
  · exact inv_mul_cancel_left₀ (zero_lt_one.trans_le (Q_one x)).ne' _
  · exact congrArg Neg.neg (one_mul _)

omit [x.Tuned] in
theorem axis_second : x.axis f.car 1 = 0 := by
  cases f <;> simp [Face.car, Root.axis, unitVec]

theorem side_deploy {u : Trine} (h : Box x f.polarity (rot u)) :
    x.Side f.car (deploy x u) := by
  obtain ⟨hn, hlo, hhi⟩ := h
  rw [norm_rot] at hn
  change _ ≤ f.polarity * u 2 at hlo
  change f.polarity * u 2 ≤ _ at hhi
  have pos : 0 < f.polarity * u 2 := by tiny_linarith only [margins x, hlo]
  have hQ := zero_le_one.trans (Q_one x)
  have low : x.H ^ (-86 : ℝ) ≤ f.polarity * (x.Q * u 2) := by
    rw [mul_left_comm]
    exact (depth_limits x).1.trans (mul_le_mul_of_nonneg_left hlo hQ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change |1 * u 0| ≤ _
    rw [one_mul]
    exact (norm_le_pi_norm u 0).trans hn
  · rw [axis_second, sub_zero]
    change |1 * u 1| ≤ _
    rw [one_mul]
    exact (norm_le_pi_norm u 1).trans hn
  · change |x.Q * u 2| ≤ _
    rw [abs_mul, abs_of_nonneg hQ, abs_of_polarity f pos.le]
    exact (mul_le_mul_of_nonneg_left hhi hQ).trans (depth_limits x).2
  · cases f
    · exact fun _ => low.trans_eq (one_mul _)
    · intro; contradiction
  · cases f
    · intro; contradiction
    · exact fun _ => low.trans_eq (neg_one_mul _)
  · cases f <;> intro <;> contradiction

def axis : Trine := fun k => x.axis f.car k / z x k

/-- Book site approximating the grid origin. -/
def base : Site := fun k =>
  ⌊(origin x f k - axis x f k) / hop x k⌋

/-- Label (slot axes) giving the exact displacement for book site `b`
and lane offset `η` in coarse pitch units. -/
def coords (b : Site) (η : ℝ) : Trine := fun k =>
  axis x f k + hop x k * (b k + η)

theorem content_deploy (b : Site) (η : ℝ) (k) :
    x.content f.car (deploy x (coords x f b η)) k =
      x.coarse x.Em * (b k + η) := by
  change x.diag k * (z x k * coords x f b η k - _) = _
  unfold coords axis hop
  rw [mul_add, mul_div_cancel₀ _ (z_pos x k).ne', add_sub_cancel_left,
    ← mul_assoc (z x k), mul_div_cancel₀ _ (z_pos x k).ne',
    ← mul_assoc, mul_div_cancel₀ _ (x.diag_pos k).ne']

namespace Ruler
variable {x} (r : Ruler x) {m : ℕ}

/-- Ideal node in the cluster. -/
def target (p : r.Page m) (f : Face) : Trine :=
  fun k => r.center f p.1 k + span x * (p.2.1 k).val

theorem extra_small (hm : m ≤ 2) (t : Fin (2 ^ m)) (k) :
    (extra t k : ℝ) ∈ Icc 0 4 := by
  unfold extra
  split
  · refine ⟨by positivity, ?_⟩
    exact_mod_cast t.isLt.le.trans (Nat.pow_le_pow_right (by decide) hm)
  · rw [Int.cast_zero]
    exact ⟨le_rfl, by norm_num⟩

theorem tolerance_met (hm : m ≤ 2) (p : r.Page m)
    {η : ℝ} (hη : η ∈ Icc 0 1) (k) :
    |coords x f (r.index (base x f) p) η k - r.target p f k| ≤ tolerance x := by
  have b : |hop x k * (base x f k : ℝ) - (origin x f k - axis x f k)| ≤ hop x k :=
    snap (hop_pos x k) _
  obtain ⟨l, u⟩ := extra_small hm p.2.2 k
  have lo : 0 ≤ hop x k * ((extra p.2.2 k : ℝ) + η) :=
    mul_nonneg (hop_pos x k).le (add_nonneg l hη.1)
  have hi := mul_le_mul_of_nonneg_left (add_le_add u hη.2) (hop_pos x k).le
  unfold coords index target center
  push_cast
  rw [add_assoc _ _ η, mul_add, mul_add, mul_add,
    ← mul_assoc, ← mul_assoc (hop x k) ((2 : ℝ) ^ r.inner k), r.node_step, r.macro_step]
  norm_num at hi
  rw [abs_le]
  constructor <;> tiny_linarith only [lo, hi, abs_le.mp b, hop_tiny x k, hop_pos x k]

/-- Travel site for a page; `content` gives departure displacement. -/
def send (p : r.Page m) (η : ℝ) : R3 :=
  deploy x (coords x f (r.index (base x f) p) η)

theorem content (p : r.Page m) (η : ℝ) (k) :
    x.content f.car (r.send f p η) k = x.coarse x.Em * (r.index (base x f) p k + η) :=
  content_deploy ..

theorem safe (hm : m ≤ 2) (p : r.Page m) {η : ℝ} (hη : η ∈ Icc 0 1) :
    x.Side f.car (r.send f p η) ∧ Box x f.polarity (mark x (r.send f p η)) := by
  rw [send, label_deploy]
  refine (fun h => ⟨side_deploy _ _ h, h⟩) (r.close_box (g := p.1) ?_)
  intro k
  have t := abs_le.mp (r.tolerance_met f hm p hη k)
  unfold target at t
  have hs : 0 ≤ span x := by tiny_linarith only [margins x]
  have lo := mul_nonneg hs (Nat.cast_nonneg (p.2.1 k).val)
  have hi := mul_le_mul_of_nonneg_left (show ((p.2.1 k).val : ℝ) ≤ 4 by
    exact_mod_cast (p.2.1 k).isLt.le) hs
  rw [abs_le]
  constructor <;> tiny_linarith only [t, lo, hi, margins x]

/-- Page at an interpolation node. -/
def atNode (a : Fin (r.plan f).size) (q : Node) (t : Fin (2 ^ m)) : r.Page m :=
  (r.decode a, ![q 0, q 2, q 1], t)

theorem close (hm : m ≤ 2) (a : Fin (r.plan f).size) (q : Node)
    (t : Fin (2 ^ m)) {η : ℝ} (hη : η ∈ Icc 0 1) :
    ‖mark x (r.send f (r.atNode f a q t) η) - node x ((r.plan f).loc a) q‖ ≤ tolerance x := by
  have e : node x ((r.plan f).loc a) q = rot (r.target (r.atNode f a q t) f) := by
    funext k
    fin_cases k
    · rfl
    · rfl
    · change -(r.center f (r.decode a) 1) + -span x * (q 2).val =
        -(r.center f (r.decode a) 1 + span x * (q 2).val)
      rw [neg_mul, neg_add]
  rw [e, send, label_deploy, dist_rot, pi_norm_le_iff_of_nonempty]
  exact r.tolerance_met f hm _ hη

/-! ## The ready micro-layout

Mic pages use a two-bit low block so that we can choose the scan
residue at each node. Sign pages need no extra bits: the three
lanes give each node's triple.
-/

theorem residue_choose (b : ℤ) (i : Fin 3) :
    ∃ t : Fin (2 ^ 2), residue (b + t.val) = i := by
  let t := ((i.val : ℤ) - b) % 3
  refine ⟨⟨t.toNat, ?_⟩, ?_⟩
  · unfold t
    omega
  · apply Fin.ext
    change ((b + (t.toNat : ℤ)) % 3).toNat % 3 = i.val
    unfold t
    omega

omit [x.Tuned] in
theorem mic_choose (a : Fin (r.plan .mic).size) (q : Node) (i : Fin 3) :
    ∃ t : Fin (2 ^ 2), residue (r.index (base x .mic) (r.atNode .mic a q t) 0) = i :=
  residue_choose (base x .mic 0 + 2 ^ r.outer 0 * (r.decode a 0).val +
    2 ^ r.inner 0 * (q 0).val) i

end Ruler

/-- Building the books at one scale. -/
theorem make [x.Grain] {d : Dim} (hp : x.Pins d) (hy : d.y = 4 * d.j) :
    ∃ m : Micro d, Micro.Ready x m ∧ Fit x m := by
  obtain ⟨r⟩ := ruler_exists x
  let u : d.Y ≃ r.Page 2 := Fintype.equivOfCardEq (by rw [r.pages hp, Fintype.card_fin, hy]; rfl)
  let v : d.J ≃ r.Page 0 := Fintype.equivOfCardEq
    (by rw [r.pages hp, Fintype.card_fin, pow_zero, one_mul])
  obtain ⟨ay, hay⟩ := r.addressed u (base x .mic) le_rfl
  obtain ⟨aj, haj⟩ := r.addressed v (base x .sign) (by decide)
  let m : Micro d :=
    { y := ⟨ay, fun i => r.index (base x .mic) (u i)⟩
      j := ⟨aj, fun i => r.index (base x .sign) (v i)⟩
      mic i := r.send .mic (u i) 0
      sign t i := r.send .sign (v i) (lane x t) }
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm i := r.safe .mic le_rfl (u i) h0
  have hs t i := r.safe .sign (by decide) (v i) (lane_ok x t)
  refine ⟨m, ?_, ?_, ?_⟩
  · refine ⟨hay, haj, fun i => (hm i).1, fun t i => (hs t i).1, ?_, ?_⟩
    · intro i k
      exact (r.content .mic (u i) 0 k).trans (by rw [add_zero])
    · intro t i k
      exact (r.content .sign (v i) (lane x t) k).trans (by
        rw [mul_add, lane, mul_div_cancel₀ _ (coarse_pos x).ne']
        rfl)
  · refine ⟨r.plan .mic, r.valid .mic, fun i => (hm i).2, ?_⟩
    intro q i a
    obtain ⟨t, ht⟩ := r.mic_choose a q i
    obtain ⟨j, e⟩ := u.surjective (r.atNode .mic a q t)
    have c := r.close .mic le_rfl a q t h0
    rw [← e] at ht c
    exact ⟨j, ht, c⟩
  · refine ⟨r.plan .sign, r.valid .sign, fun i => (hs i.1 i.2).2, ?_⟩
    intro q i a
    obtain ⟨j, e⟩ := v.surjective (r.atNode .sign a q 0)
    have c := r.close .sign (m := 0) (by decide) a q 0 (lane_ok x i)
    rw [← e] at c
    exact ⟨(i, j), rfl, c⟩

end
end Inlay

open Inlay

public theorem Layout.micro :
    WStep (Root.TunedTable Root.GrainTable Width.Sized) (Plank Plank.Law : Covered) := by
  filter_upwards with p
  intros
  have ex : Ev i, ∃ m : Micro (Width.table i),
      Micro.Ready (Root.system i) m ∧ Fit (Root.system i) m := by
    filter_upwards [Root.TunedTable.tuned, Root.GrainTable.grain, Width.Sized.pins]
      with i ht hg hp
    exact Inlay.make _ hp (Width.Sized.y i)
  have ne (i) : Nonempty (Micro (Width.table i)) :=
    let a := Dim.addresses i
    ⟨⟨⟨a.y, 0⟩, ⟨a.j, 0⟩, 0, 0⟩⟩
  obtain ⟨m, hm⟩ := holds_exists_dep.mp ex
  let plank : Plank := ⟨m⟩
  exact ⟨plank, ⟨hm.mono fun _ h => h.1⟩, ⟨hm.mono fun _ h => h.2⟩⟩

end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
