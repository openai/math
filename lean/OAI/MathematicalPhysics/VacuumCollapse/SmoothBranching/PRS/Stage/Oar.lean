module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Path of static placements and the final taper

PRS I.D. To place the paced pair we need also to choose placement charts
for all the stationary pairs being followed. An oar is the radial data
for both charts; as in `Box`, we control chamber geometry via first-order
inequalities on these scalar radial functions.

Crucially, on reaching the final vacuum pair we can still continue the
path of charts at this pair, ending up with a *constant metric* in
Cartesian coordinates, as needed for a center of spacetime. In the
vacuum case we pass to Minkowski placement variables T,Z (time, radial,
in scale-free chamber units), interpolating just one at a time; the geometric
conditions, including the overlap relations, then allow affine interpolation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DecArith RealArith

open Set Filter Sphere Mirror
open Real (exp log)
open scoped Topology ContDiff FastInstances

structure Oar where
  /-- EF height y at chamber radius r -/
  y : Bool → ℝ → ℝ
  /-- EF lag there -/
  L : Bool → ℝ → ℝ
  /-- Minkowski coordinates near axis (time −A, radius B*r),
  in chamber units -/
  A : Bool → ℝ
  B : Bool → ℝ

namespace Oar
variable (o : Oar)

/-- Geometric conditions for placement (to be supplemented by
`Tip` near the axis). The EF time is chamber time minus `L`. -/
structure Valid (p : Pair) (R : ℝ) : Prop where
  pair : p.Valid
  y : ∀ i, ∀ r ∈ Ioo 0 R, ContDiffAt ℝ ∞ (o.y i) r
  L : ∀ i, ∀ r ∈ Ioo 0 R, ContDiffAt ℝ ∞ (o.L i) r
  A : ∀ i, 0 < o.A i
  B : ∀ i, 0 < o.B i
  top : ∀ i, ∀ r ∈ Ioo 0 R, o.y i r < p.Y - p.c (!i)
  high : ∀ i, ∀ r ∈ Ioo 0 R, 0.104 ≤ r → p.c i < o.y i r
  dy : ∀ i, ∀ r ∈ Ioo 0 R, 0 < deriv (o.y i) r
  dL : ∀ i, ∀ r ∈ Ioo 0 R, 0 < deriv (o.L i) r
  slope : ∀ i, ∀ r ∈ Ioo 0 R, 0 < deriv (o.y i) r + (p.rad i).q (o.y i r) * deriv (o.L i) r
  rim : ∀ i, o.y i 0.125 = p.m i
  lag : ∀ i, o.L i 0.125 = log (p.offset i)
  cross_y : ∀ i, ∀ r ∈ Ioo 0 R, dual r < R →
    o.y (!i) (dual r) = p.Y - o.y i r
  cross_L : ∀ i, ∀ r ∈ Ioo 0 R, dual r < R →
    p.w i (o.y i r) + o.L i r - o.L (!i) (dual r) = shift (clock r)

def Tip (i : Bool) (r : ℝ) : Prop :=
  o.y i r * (o.B i * r) = -(o.A i + o.B i * r) ∧
    exp (o.L i r) = o.A i + o.B i * r

def row : Set ℝ := Ioo 0 0.141

/-- Smooth path of placements. -/
structure Stroke (P : ℝ → Pair) (F : ℝ → Oar) : Prop where
  valid : ∀ t, (F t).Valid (P t) 0.141
  y : ∀ i t, ∀ r ∈ row, ContDiffAt ℝ ∞ (fun u => (F u.1).y i u.2) (t, r)
  L : ∀ i t, ∀ r ∈ row, ContDiffAt ℝ ∞ (fun u => (F u.1).L i u.2) (t, r)
  A : ∀ i, ContDiff ℝ ∞ (fun t => (F t).A i)
  B : ∀ i, ContDiff ℝ ∞ (fun t => (F t).B i)
  tip : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t i, (F t).Tip i r

lemma rim_mem : (0.125 : ℝ) ∈ row := ⟨by norm_num, by norm_num⟩

variable {p : Pair} {r R : ℝ}

lemma overlap (hr : 0 < r) (u : dual r < 0.142) : 0.104 ≤ r :=
  dual_rear.le.trans ((dual_anti.antitoneOn (dual_pos _) (by norm_num)
    (u.le.trans (by norm_num))).trans_eq (dual_dual hr))

/-! ## From a box -/

def fromBox (S : Box) : Oar where
  y := S.height
  L i r := S.lag i (S.height i r)
  A := S.C
  B i := S.C i / Box.speed

namespace Boxed
variable {S : Box} (h : S.Dry)
include h

lemma top (i) (l : 0 < r) (u : r < 0.142) : S.height i r < S.top i :=
  h.zone (by rw [h.radius_height i l]; exact u.le)

lemma high (i) (l : 0.104 ≤ r) : S.p.c i < S.height i r := by
  rw [← h.height_c]
  exact h.height_mono i (by norm_num)
    (show 0 < r by darith [l]) (by darith [l])

lemma across (i) (l : 0 < r) :
    S.height (!i) (dual r) = S.p.Y - S.height i r := by
  have e := h.radius_match i (S.height i r)
  rw [h.radius_height i l] at e
  rw [← e, h.height_radius]

lemma slopes (i) (l : 0 < r) (u : r < 0.142) :
    0 < deriv ((fromBox S).L i) r ∧
    0 < deriv (S.height i) r + S.q i (S.height i r) * deriv ((fromBox S).L i) r := by
  have e : deriv ((fromBox S).L i) r =
      deriv (S.lag i) (S.height i r) * deriv (S.height i) r :=
    (((h.lag_cd i (top h i l u)).differentiableAt (by simp)).hasDerivAt.comp r
      ((h.height_cd i l).differentiableAt (by simp)).hasDerivAt).deriv
  rw [e]
  have b := h.lag_deriv i (y := S.height i r) (by rw [h.radius_height i l]; exact u.le)
  have d := h.height_deriv i l
  exact ⟨mul_pos b.1 d, by rarith [mul_pos b.2 d]⟩

lemma valid (u : R ≤ 0.142) : (fromBox S).Valid S.p R where
  pair := h.pair
  y _ _ m := h.height_cd _ m.1
  top i _ m := top h i m.1 (m.2.trans_le u)
  L i _ m := link (h.height_cd i m.1) (h.lag_cd i (top h i m.1 (m.2.trans_le u)))
  A := h.C_pos
  B i := div_pos (h.C_pos i) Box.speed_pos
  high i _ _ := high h i
  dy i _ m := h.height_deriv i m.1
  dL i _ m := (slopes h i m.1 (m.2.trans_le u)).1
  slope i _ m := (slopes h i m.1 (m.2.trans_le u)).2
  rim := h.height_mid
  lag i := by simp only [fromBox, h.height_mid, h.lag_mid]; rfl
  cross_y i _ m _ := across h i m.1
  cross_L i r m d := by
    simp only [fromBox, across h i m.1]
    rw [h.lag_match i (high h _ (overlap m.1 (d.trans_le u))) (top h _ m.1 (m.2.trans_le u)),
      Box.zoom, h.radius_height i m.1]

lemma tip (i) (l : 0 < r) (u : r < Box.speed / 4) :
    (fromBox S).Tip i r := by
  have v : S.height i r ≤ -3.7 := by
    rw [← h.le_radius i l, h.radius_core i le_rfl]
    exact u.le.trans (div_le_div_of_nonneg_left Box.speed_pos.le (by norm_num) (by norm_num))
  dsimp only [fromBox, Tip]
  generalize e : S.height i r = y at *
  have k := h.radius_core i v
  have a := h.lag_core i v
  rw [show S.radius i y = r by rw [← e, h.radius_height i l]] at k
  rw [k, ← a]
  have := Box.speed_pos
  have n : 0 < -1 - y := by darith [v]
  have z : y ≠ 0 := (show y < 0 by darith [v]).ne
  constructor <;> field_simp <;> rarith

end Boxed

lemma stroke {B : Pair → Box} (m : Box.Maker B) {P} (h : Route P) :
    Stroke P (fun t => fromBox (B (P t))) := by
  have d t := (m.valid (h.valid t)).toDry
  have c := m.smooth h.valid h.smooth
  have a (i) : ContDiff ℝ ∞ (fun t => (B (P t)).C i) :=
    contDiff_iff_contDiffAt.mpr fun t => (c t).C i
  refine ⟨?_, fun i t _ b => (c t).height i b.1, ?_, a, fun i => (a i).div_const _, ?_⟩
  · intro t
    simpa only [m.pair] using Boxed.valid (d t) (by norm_num : (0.141 : ℝ) ≤ 0.142)
  · intro i t r b
    exact link (contDiffAt_fst.prodMk ((c t).height i b.1))
      ((c t).lag i (Boxed.top (d t) i b.1 (b.2.trans (by norm_num))))
  · have pos : 0 < Box.speed / 4 := by have := Box.speed_pos; positivity
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT pos)).mono fun _ b t i => Boxed.tip (d t) i b.1 b.2

end Oar

/-! ## Minkowski placement variables

T and Z are Minkowski time and radius in chamber units, in the side's
own time orientation. Thus on passing to the opposite chamber they
acquire a common scale factor and T changes sign.

`y = T/Z - 1`, `exp L = Z-T`.

The derivative conditions become:

* y' > 0 iff T' Z − Z' T > 0
* L' > 0 iff Z' > T'
* y' + q L' > 0 iff Z' + T' > 0
-/

/-- Time or radius profile, with the coefficient for use near the axis. -/
structure Profile where
  fn : Bool → ℝ → ℝ
  coeff : Bool → ℝ

/-- Geometric conditions in Minkowski variables. -/
structure Form (R : ℝ) (t z : Profile) : Prop where
  A : ∀ i, 0 < t.coeff i
  B : ∀ i, 0 < z.coeff i
  T : ∀ i, ∀ r ∈ Ioo 0 R, ContDiffAt ℝ ∞ (t.fn i) r
  Z : ∀ i, ∀ r ∈ Ioo 0 R, ContDiffAt ℝ ∞ (z.fn i) r
  pos : ∀ i, ∀ r ∈ Ioo 0 R, 0 < z.fn i r
  gap : ∀ i, ∀ r ∈ Ioo 0 R, t.fn i r < z.fn i r
  high : ∀ i, ∀ r ∈ Ioo 0 R, 0.104 ≤ r → -t.fn i r < z.fn i r
  det : ∀ i, ∀ r ∈ Ioo 0 R,
    t.fn i r * deriv (z.fn i) r < deriv (t.fn i) r * z.fn i r
  d : ∀ i, ∀ r ∈ Ioo 0 R, |deriv (t.fn i) r| < deriv (z.fn i) r
  rim_t : ∀ i, t.fn i 0.125 = 0
  rim_z : ∀ i, z.fn i 0.125 = 1
  turn_t : ∀ i, ∀ r ∈ Ioo 0 R, dual r < R →
    exp (shift (clock r)) * t.fn (!i) (dual r) = -t.fn i r
  turn_z : ∀ i, ∀ r ∈ Ioo 0 R, dual r < R →
    exp (shift (clock r)) * z.fn (!i) (dual r) = z.fn i r

def Endcap (t z : Profile) (i : Bool) (r : ℝ) : Prop :=
  t.fn i r = -t.coeff i ∧ z.fn i r = z.coeff i * r

structure Vac (p : Pair) : Prop where
  valid : p.Valid
  vac : ¬p.Live

namespace Vac

variable {p : Pair} (v : Vac p)
include v

lemma c (i) : p.c i = -2 := (v.valid.vacuum v.vac i).1
lemma m (i) : p.m i = -1 := (v.valid.vacuum v.vac i).2.1
lemma Y : p.Y = -2 := by simp [Pair.Y, v.m]; norm_num
lemma top (i) : p.Y - p.c i = 0 := by rw [v.Y, v.c, sub_self]
lemma core (i) {y} (l : y < 0) : (p.rad i).CoreAt y :=
  (v.valid.vacuum v.vac i).2.2 y (by rw [v.top]; exact l)
lemma offset (i) : p.offset i = 1 := by
  rw [Pair.offset, v.m, (v.core i (by norm_num : (-1 : ℝ) < 0)).R, neg_neg]

lemma match_w (i) {y} (l : -2 < y) (u : y < 0) :
    -(p.Y - y) = exp (p.w i y) * (-y) := by
  have k := (v.valid.matching i y (by rw [v.c]; exact l) (by rw [v.top]; exact u)).R
  rwa [(v.core i u).R, (v.core (!i) (by rw [v.Y]; exact sub_neg.mpr l)).R] at k

end Vac

namespace Oar

structure Point (y L t z : ℝ) : Prop where
  neg : y < 0
  pos : 0 < z
  y_eq : t = (y + 1) * z
  L_eq : exp L = -y * z

variable {p : Pair} {i : Bool} {R : ℝ}

namespace Point

variable {y L t z : ℝ} (h : Point y L t z)
include h

lemma diff : z - t = exp L := by rarith [h.y_eq, h.L_eq]
lemma gap : t < z := sub_pos.mp (h.diff.trans_gt (Real.exp_pos _))

lemma high : -2 < y ↔ -t < z := by
  rw [← mul_lt_mul_iff_left₀ h.pos]
  constructor <;> intro k <;> rarith [h.y_eq, k]

lemma rim : (y = -1 ∧ L = 0) ↔ (t = 0 ∧ z = 1) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp [h.y_eq], by simpa using h.L_eq.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by rarith [h.y_eq], Real.exp_injective (by rw [← h.diff]; simp)⟩

lemma tip (a b) :
    (y * b = -(a + b) ∧ exp L = a + b) ↔ (t = -a ∧ z = b) := by
  constructor
  · rintro ⟨e, f⟩
    have k : z = b := mul_left_cancel₀ h.neg.ne (by rarith [e, f, h.L_eq])
    subst b
    exact ⟨by rarith [e, h.y_eq], rfl⟩
  · rintro ⟨e, rfl⟩
    constructor <;> rarith [e, h.y_eq, h.L_eq]

lemma turn {y' L' t' z' d} (k : Point y' L' t' z')
    (v : Vac p) (i) (hy : -2 < y) :
    (y' = p.Y - y ∧ p.w i y + L - L' = d) ↔
    (exp d * t' = -t ∧ exp d * z' = z) := by
  have lag (e : y' = p.Y - y) : p.w i y + L - L' = d ↔ exp d * z' = z := by
    have j := v.match_w i hy h.neg
    rw [← e] at j
    rw [sub_eq_iff_eq_add, ← Real.exp_injective.eq_iff, Real.exp_add, Real.exp_add,
      h.L_eq, k.L_eq, ← mul_assoc, ← j, mul_left_comm (exp d),
      mul_right_inj' (neg_ne_zero.mpr k.neg.ne), eq_comm]
  have ty (e : exp d * z' = z) : exp d * t' = -t ↔ y' = p.Y - y := by
    rw [k.y_eq, mul_left_comm, e, h.y_eq, ← neg_mul, mul_left_inj' h.pos.ne', v.Y]
    constructor <;> intro l <;> rarith [l]
  exact ⟨fun ⟨a, b⟩ =>
      let e := (lag a).mp b
      ⟨(ty e).mpr a, e⟩,
    fun ⟨a, b⟩ =>
      let e := (ty b).mp a
      ⟨e, (lag e).mpr b⟩⟩

lemma derivative (y' L' t' z')
    (a : t' = y' * z + (y + 1) * z') (b : z' - t' = exp L * L') (v : Vac p) (i) :
    (0 < y' ∧ 0 < L' ∧ 0 < y' + (p.rad i).q y * L') ↔
    (t * z' < t' * z ∧ |t'| < z') := by
  have e₁ : y' * z ^ 2 = t' * z - t * z' := by rw [a, h.y_eq]; rarith
  have e₂ : (y' + (p.rad i).q y * L') * z = (-y / 2) * (z' + t') := by
    rw [(v.core i h.neg).q]
    rw [h.L_eq] at b
    have c := congrArg (fun r => y * r) b
    rarith [a, b, c]
  have e₃ := congrArg (fun r => 0 < r) e₂
  rw [mul_pos_iff_of_pos_right h.pos,
    mul_pos_iff_of_pos_left (show 0 < -y / 2 by rarith [h.neg])] at e₃
  rw [abs_lt, @and_comm (-z' < t'), ← sub_pos (a := z'), b,
    mul_pos_iff_of_pos_left (Real.exp_pos _), ← sub_pos (a := t' * z), ← e₁,
    mul_pos_iff_of_pos_right (pow_pos h.pos 2), e₃,
    show -z' < t' ↔ 0 < z' + t' by constructor <;> intro l <;> rarith [l]]

end Point

/-- Simultaneous descriptions in EF and Minkowski variables. -/
structure Both (o : Oar) (t z : Profile) (R : ℝ) : Prop where
  a : o.A = t.coeff
  b : o.B = z.coeff
  y : ∀ i, ∀ r ∈ Ioo 0 R, ContDiffAt ℝ ∞ (o.y i) r
  L : ∀ i, ∀ r ∈ Ioo 0 R, ContDiffAt ℝ ∞ (o.L i) r
  T : ∀ i, ∀ r ∈ Ioo 0 R, ContDiffAt ℝ ∞ (t.fn i) r
  Z : ∀ i, ∀ r ∈ Ioo 0 R, ContDiffAt ℝ ∞ (z.fn i) r
  at_r : ∀ i, ∀ r ∈ Ioo 0 R, Point (o.y i r) (o.L i r) (t.fn i r) (z.fn i r)

variable {o : Oar} {t z : Profile}

namespace Both

variable (h : Both o t z R) (v : Vac p)
include h

lemma tip (i) {r} (m : r ∈ Ioo 0 R) :
    o.Tip i r ↔ Endcap t z i r := by
  rw [Tip, h.a, h.b]
  exact (h.at_r i r m).tip ..

include v
lemma derivative (i r) (m : r ∈ Ioo 0 R) :
    (0 < deriv (o.y i) r ∧ 0 < deriv (o.L i) r ∧
      0 < deriv (o.y i) r + (p.rad i).q (o.y i r) * deriv (o.L i) r) ↔
    (t.fn i r * deriv (z.fn i) r < deriv (t.fn i) r * z.fn i r ∧
      |deriv (t.fn i) r| < deriv (z.fn i) r) := by
  have t' := ((h.T i r m).differentiableAt (by simp)).hasDerivAt
  have z' := ((h.Z i r m).differentiableAt (by simp)).hasDerivAt
  have y' := ((h.y i r m).differentiableAt (by simp)).hasDerivAt
  have L' := ((h.L i r m).differentiableAt (by simp)).hasDerivAt
  have a := (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds m)).mono (h.at_r i)
  exact (h.at_r i r m).derivative _ _ _ _
    (t'.unique (((y'.add_const 1).mul z').congr_of_eventuallyEq (a.mono fun _ b => b.y_eq)))
    ((z'.sub t').unique (L'.exp.congr_of_eventuallyEq (a.mono fun _ b => b.diff)))
    v i

/-- Geometric conditions match when using both sets of variables. -/
lemma iff (l : 0.125 < R) (u : R ≤ 0.142) : o.Valid p R ↔ Form R t z := by
  have mid : (0.125 : ℝ) ∈ Ioo 0 R := ⟨by norm_num, l⟩
  have rim (i) :
      (o.y i 0.125 = p.m i ∧ o.L i 0.125 = log (p.offset i)) ↔
      t.fn i 0.125 = 0 ∧ z.fn i 0.125 = 1 := by
    rw [v.m, v.offset, Real.log_one]; exact (h.at_r i _ mid).rim
  have high (i r) (m : r ∈ Ioo 0 R) := (h.at_r i r m).high
  constructor
  · intro g
    have d (i r m) := (h.derivative v i r m).mp ⟨g.dy i r m, g.dL i r m, g.slope i r m⟩
    have b (i r m a) : -2 < o.y i r := (v.c i) ▸ g.high i r m a
    have rim' i := (rim i).mp ⟨g.rim i, g.lag i⟩
    have turn (i r m) (e : dual r < R) :=
      ((h.at_r i r m).turn (h.at_r (!i) _ ⟨dual_pos _, e⟩) v i
        (b i r m (overlap m.1 (e.trans_le u)))).mp
        ⟨g.cross_y i r m e, g.cross_L i r m e⟩
    exact ⟨h.a ▸ g.A, h.b ▸ g.B, h.T, h.Z,
      fun i r m => (h.at_r i r m).pos, fun i r m => (h.at_r i r m).gap,
      fun i r m a => (high i r m).mp (b i r m a),
      fun i r m => (d i r m).1, fun i r m => (d i r m).2,
      fun i => (rim' i).1, fun i => (rim' i).2,
      fun i r m e => (turn i r m e).1, fun i r m e => (turn i r m e).2⟩
  · intro g
    have d (i r m) := (h.derivative v i r m).mpr ⟨g.det i r m, g.d i r m⟩
    have b (i r m a) := (high i r m).mpr (g.high i r m a)
    have rim' i := (rim i).mpr ⟨g.rim_t i, g.rim_z i⟩
    have turn (i r m) (e : dual r < R) :=
      ((h.at_r i r m).turn (h.at_r (!i) _ ⟨dual_pos _, e⟩) v i
        (b i r m (overlap m.1 (e.trans_le u)))).mpr
        ⟨g.turn_t i r m e, g.turn_z i r m e⟩
    exact ⟨v.valid, h.y, h.L, h.a.symm ▸ g.A, h.b.symm ▸ g.B,
      fun i r m => (v.top _).symm ▸ (h.at_r i r m).neg,
      fun i r m a => (v.c i).symm ▸ b i r m a,
      fun i r m => (d i r m).1, fun i r m => (d i r m).2.1, fun i r m => (d i r m).2.2,
      fun i => (rim' i).1, fun i => (rim' i).2,
      fun i r m e => (turn i r m e).1, fun i r m e => (turn i r m e).2⟩

end Both

def radius (o : Oar) : Profile :=
  ⟨fun i r => exp (o.L i r) / -o.y i r, o.B⟩

def time (o : Oar) : Profile :=
  ⟨fun i r => (o.y i r + 1) * o.radius.fn i r, o.A⟩

lemma Valid.both (h : o.Valid p R) (v : Vac p) : o.Both o.time o.radius R := by
  have n (i r m) := neg_pos.mpr ((h.top i r m).trans_eq (v.top _))
  have c i r (m : r ∈ Ioo 0 R) : ContDiffAt ℝ ∞ (o.radius.fn i) r :=
    (h.L i r m).exp.div (h.y i r m).neg (n i r m).ne'
  refine ⟨rfl, rfl, h.y, h.L, fun i r m =>
    ((h.y i r m).add contDiffAt_const).mul (c i r m), c, ?_⟩
  intro i r m
  have p := n i r m
  exact ⟨neg_pos.mp p, div_pos (Real.exp_pos _) p, rfl, (mul_div_cancel₀ _ p.ne').symm⟩

/-- Return from profiles to EF variables. -/
def mold (t z : Profile) : Oar where
  y i r := t.fn i r / z.fn i r - 1
  L i r := log (z.fn i r - t.fn i r)
  A := t.coeff
  B := z.coeff

lemma mold_both (g : Form R t z) : (mold t z).Both t z R := by
  refine ⟨rfl, rfl, fun i r m =>
      ((g.T i r m).div (g.Z i r m) (g.pos i r m).ne').sub contDiffAt_const,
    fun i r m => ((g.Z i r m).sub (g.T i r m)).log (sub_pos.mpr (g.gap i r m)).ne',
    g.T, g.Z, ?_⟩
  intro i r m
  dsimp only [mold]
  have p := g.pos i r m
  have e := g.gap i r m
  exact ⟨sub_neg.mpr ((div_lt_one p).mpr e), p,
    by rw [sub_add_cancel, div_mul_cancel₀ _ p.ne'],
    by rw [Real.exp_log (sub_pos.mpr e), neg_sub, sub_mul, div_mul_cancel₀ _ p.ne', one_mul]⟩

lemma Both.eq (h : o.Both t z R) (i) {r} (m : r ∈ Ioo 0 R) :
    o.y i r = (mold t z).y i r ∧ o.L i r = (mold t z).L i r := by
  have a := h.at_r i r m
  dsimp only [mold]
  exact ⟨eq_sub_of_add_eq ((eq_div_iff a.pos.ne').mpr a.y_eq.symm),
    by rw [a.diff, Real.log_exp]⟩

end Oar

/-! ### Interpolation of one profile at a time -/

def mix (a x y : ℝ) := (1 - a) * x + a * y

lemma mix_zero (x y) : mix 0 x y = x := by simp [mix]
lemma mix_one (x y) : mix 1 x y = y := by simp [mix]
lemma mix_same (a x) : mix a x x = x := by unfold mix; rarith
lemma mix_neg (a x y) : mix a (-x) (-y) = -mix a x y := by unfold mix; rarith

namespace Profile

def blend (a : ℝ) (p q : Profile) : Profile where
  fn i r := mix a (p.fn i r) (q.fn i r)
  coeff i := mix a (p.coeff i) (q.coeff i)

lemma zero (p q) : blend 0 p q = p := by simp only [blend, mix_zero]
lemma one (p q) : blend 1 p q = q := by simp only [blend, mix_one]
lemma same (p a) : blend a p p = p := by simp only [blend, mix_same]

end Profile

namespace Form

variable {a : ℝ}

private lemma lt (b : a ∈ Icc 0 1) {x y x' y'} (l : x < x') (m : y < y') :
    mix a x y < mix a x' y' := by
  rcases b.1.eq_or_lt with e|e
  · rwa [← e, mix_zero, mix_zero]
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left l.le (sub_nonneg.mpr b.2)) (mul_lt_mul_of_pos_left m e)

private lemma positive (b : a ∈ Icc 0 1) {x y} (l : 0 < x) (m : 0 < y) :
    0 < mix a x y :=
  (mix_same a 0).symm.trans_lt (lt b l m)

private lemma mul {x y v w : ℝ} (e : x = y ∨ v = w) :
    mix a x y * mix a v w = mix a (x * v) (y * w) := by
  rcases e with rfl|rfl <;> rw [mix_same] <;> unfold mix <;> rarith

private lemma factor (x y z : ℝ) : x * mix a y z = mix a (x * y) (x * z) := by
  unfold mix; rarith

variable {R : ℝ} {t u z w : Profile}

open Profile

private lemma dm (a : ℝ) {i r}
    (h : ContDiffAt ℝ ∞ (t.fn i) r) (k : ContDiffAt ℝ ∞ (u.fn i) r) :
    deriv ((blend a t u).fn i) r = mix a (deriv (t.fn i) r) (deriv (u.fn i) r) :=
  (((h.differentiableAt (by simp)).hasDerivAt.const_mul _).add
    ((k.differentiableAt (by simp)).hasDerivAt.const_mul _)).deriv

/-- Separate convexity of the Minkowski conditions. -/
lemma interp (h : Form R t z) (k : Form R u w) (e : t = u ∨ z = w)
    (b : a ∈ Icc 0 1) :
    Form R (blend a t u) (blend a z w) where
  A i := positive b (h.A i) (k.A i)
  B i := positive b (h.B i) (k.B i)
  T i r m := (contDiffAt_const.mul (h.T i r m)).add (contDiffAt_const.mul (k.T i r m))
  Z i r m := (contDiffAt_const.mul (h.Z i r m)).add (contDiffAt_const.mul (k.Z i r m))
  pos i r m := positive b (h.pos i r m) (k.pos i r m)
  gap i r m := lt b (h.gap i r m) (k.gap i r m)
  high i r m l :=
    (mix_neg ..).symm.trans_lt (lt b (h.high i r m l) (k.high i r m l))
  det i r m := by
    rw [dm a (h.T i r m) (k.T i r m), dm a (h.Z i r m) (k.Z i r m)]
    dsimp only [blend]
    rw [mul (e.imp (congrArg (fun p => p.fn i r)) (congrArg (fun p => deriv (p.fn i) r))),
      mul (e.imp (congrArg (fun p => deriv (p.fn i) r)) (congrArg (fun p => p.fn i r)))]
    exact lt b (h.det i r m) (k.det i r m)
  d i r m := by
    rw [dm a (h.T i r m) (k.T i r m), dm a (h.Z i r m) (k.Z i r m), abs_lt, ← mix_neg]
    have f := abs_lt.mp (h.d i r m)
    have g := abs_lt.mp (k.d i r m)
    exact ⟨lt b f.1 g.1, lt b f.2 g.2⟩
  rim_t i := by simp only [blend, h.rim_t, k.rim_t, mix_same]
  rim_z i := by simp only [blend, h.rim_z, k.rim_z, mix_same]
  turn_t i r m c := by simp only [blend, factor, h.turn_t i r m c, k.turn_t i r m c, mix_neg]
  turn_z i r m c := by simp only [blend, factor, h.turn_z i r m c, k.turn_z i r m c]

lemma down {R'} (h : Form R t z) (l : R' ≤ R) : Form R' t z :=
  have s := Ioo_subset_Ioo (le_refl 0) l
  ⟨h.A, h.B, fun i r m => h.T i r (s m), fun i r m => h.Z i r (s m),
   fun i r m => h.pos i r (s m), fun i r m => h.gap i r (s m),
   fun i r m => h.high i r (s m), fun i r m => h.det i r (s m),
   fun i r m => h.d i r (s m), h.rim_t, h.rim_z,
   fun i r m e => h.turn_t i r (s m) (e.trans_le l),
   fun i r m e => h.turn_z i r (s m) (e.trans_le l)⟩

end Form

/-! ## The linear endpoint

We use the two radial chamber charts to parametrize Cartesian space.
The final Minkowski placement map should be simply a linear rescaling:
time factor ε, space factor 8. We show that, taking ε sufficiently
small, the corresponding T profile is also suitable for the *initial* Z
profile; in fact for any fixed space profile (see `Space.fits`).

For the determinant condition we check for `r` up to the seam radius
using that T is nonpositive nondecreasing, and with positive derivative
at the seam. Across the seam use the mirror rule.
-/

namespace Taper
open Cyl World

def Q (r : ℝ) := qI (clock r)

def T (ε : ℝ) : Profile := ⟨fun _ r => ε * Q r, fun _ => ε⟩

def Z : Profile :=
  ⟨fun i r => if i then exp (shift (clock r)) * (8 * dual r) else 8 * r, fun _ => 8⟩

structure Space (z : Profile) : Prop where
  B : ∀ i, 0 < z.coeff i
  cd : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 0.142, ContDiffAt ℝ ∞ (z.fn i) r
  pos : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 0.142, 0 < z.fn i r
  d : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 0.142, 0 < deriv (z.fn i) r
  rim : ∀ i, z.fn i 0.125 = 1
  turn : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 0.142, dual r < 0.142 →
    exp (shift (clock r)) * z.fn (!i) (dual r) = z.fn i r

lemma of_form {t z} (h : Form 0.142 t z) : Space z :=
  ⟨h.B, h.Z, h.pos, fun i r m => (abs_nonneg _).trans_lt (h.d i r m), h.rim_z, h.turn_z⟩

variable {r : ℝ}

lemma cd_clock (l : 0 < r) : ContDiffAt ℝ ∞ clock r :=
  contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).log (by
    exact (mul_pos (by norm_num : (0 : ℝ) < 8) l).ne'))

lemma d_clock (l : 0 < r) : HasDerivAt clock (100 / r) r := by
  have h := (((hasDerivAt_id' r).const_mul (8 : ℝ)).log
    (mul_pos (by norm_num) l).ne').const_mul 100
  exact h.congr_deriv (by field_simp)

lemma clock_mid : clock 0.125 = 0 := by norm_num [clock]
lemma clock_dual (r) : clock (dual r) = swap (clock r) := clock_radiusAt _

lemma cd_Q (l : 0 < r) : ContDiffAt ℝ ∞ Q r :=
  link (cd_clock l) contDiff_qI.contDiffAt

lemma Q_mid : Q 0.125 = 0 := by rw [Q, clock_mid, qI, blend_zero]; norm_num

lemma Q_turn (r) : exp (shift (clock r)) * Q (dual r) = -Q r := by
  rw [Q, clock_dual, q_swap]; rfl

lemma Q_good (l : 0 < r) (u : r ≤ 0.125) :
    Q r ≤ 0 ∧ 0 ≤ deriv Q r ∧ (Q r < 0 ∨ 0 < deriv Q r) := by
  let s := clock r
  have hs : s ≤ 0 := by
    unfold s
    rw [← clock_mid, ← radiusAt_strictMono.le_iff_le, radiusAt_clock l,
      radiusAt_clock (by norm_num)]
    exact u
  have b := (contDiff_blend.differentiable (by simp) s).hasDerivAt
  have d : HasDerivAt qI (deriv blend s * (exp s + 1) + blend s * exp s) s :=
    ((b.mul (Real.hasDerivAt_exp s)).sub (b.const_sub 1)).congr_deriv (by rarith)
  have d' : deriv Q r = _ := (d.comp r (d_clock l)).deriv
  rw [d']
  change blend s * exp s - (1 - blend s) ≤ 0 ∧ _
  have bp := blend_nonneg s
  have ep := Real.exp_pos s
  have w := mul_nonneg (monotone_blend.deriv_nonneg (x := s)) (by positivity : 0 ≤ exp s + 1)
  have j : 0 < 100 / r := by positivity
  refine ⟨by rarith [(monotone_blend hs).trans_eq blend_zero,
    mul_le_of_le_one_right bp (Real.exp_le_one_iff.mpr hs)],
    mul_nonneg (add_nonneg w (mul_nonneg bp ep.le)) j.le, ?_⟩
  rcases bp.eq_or_lt with e|p
  · left
    change qI s < 0
    rw [qI, ← e]
    norm_num
  · exact Or.inr (mul_pos (add_pos_of_nonneg_of_pos w (mul_pos p ep)) j)

lemma eight (l : 0 < r) : 8 * r = exp (clock r / 100) := by
  rw [clock, mul_div_cancel_left₀ _ (by norm_num), Real.exp_log (by positivity)]

private lemma Z_true (m : r ∈ Ioo 0 0.142) :
    Z.fn true r = exp ((-99 / 100) * clock (dual r)) := by
  have u : clock r ≤ 14 := by
    have h : clock r ≤ clock 0.142 := by
      rw [← radiusAt_strictMono.le_iff_le, radiusAt_clock m.1, radiusAt_clock (by norm_num)]
      exact m.2.le
    exact h.trans (clock_collar (by constructor <;> norm_num)).2
  change exp _ * (8 * dual r) = _
  rw [shift_left u, eight (dual_pos r), clock_dual, ← Real.exp_add]
  congr 1
  rarith

private lemma around (m : r ∈ Ioo 0 0.142) :
    Z.fn true =ᶠ[𝓝 r] fun v => exp ((-99 / 100) * clock (dual v)) :=
  (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds m)).mono fun _ b => Z_true b

lemma euclidean : Space Z where
  B _ := by dsimp [Z]; norm_num
  cd i r m := by
    cases i
    · exact contDiffAt_const.mul contDiffAt_id
    · exact (contDiffAt_const.mul
        (link (cd_dual m.1) (cd_clock (dual_pos _)))).exp.congr_of_eventuallyEq (around m)
  pos i r m := by
    cases i
    · exact mul_pos (by norm_num) m.1
    rw [Z_true m]; positivity
  d i r m := by
    cases i
    · erw [((hasDerivAt_id' r).const_mul 8).deriv]; norm_num
    have d := (d_clock (dual_pos r)).comp r
      ((cd_dual m.1).differentiableAt (by simp)).hasDerivAt
    rw [(((d.const_mul _).exp).congr_of_eventuallyEq (around m)).deriv]
    exact mul_pos (Real.exp_pos _) (mul_pos_of_neg_of_neg (by norm_num)
      (mul_neg_of_pos_of_neg (div_pos (by norm_num) (dual_pos r)) (dual_deriv_neg m.1)))
  rim i := by
    cases i
    · norm_num [Z]
    rw [Z_true (by constructor <;> norm_num), dual_rim, clock_mid, mul_zero, Real.exp_zero]
  turn i r m _ := by
    cases i
    · change exp _ * (exp _ * (8 * dual (dual r))) = 8 * r
      rw [dual_dual m.1, clock_dual, shift_swap, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    · rfl

lemma cap (ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, Endcap (T ε) Z i r := by
  let w := min (-1 / 2) (swap 61)
  filter_upwards [Ioo_mem_nhdsGT (radiusAt_pos w)] with r m i
  have l : clock r ≤ w := radiusAt_strictMono.le_iff_le.mp ((radiusAt_clock m.1).trans_le m.2.le)
  refine ⟨?_, ?_⟩
  · simp [T, Q, qI_left (le_min_iff.mp l).1]
  cases i
  · rfl
  change exp _ * (8 * dual r) = 8 * r
  rw [eight (dual_pos _), eight m.1, ← Real.exp_add, clock_dual]
  have k := stretch_left (le_min_iff.mp l).2
  unfold stretch at k
  exact congrArg exp (by rarith [k])

namespace Space

variable {z : Profile} (h : Space z)
include h

private lemma low (i) (m : r ∈ Ioo 0 0.142) (l : r ≤ 0.125) :
    Q r * deriv (z.fn i) r < deriv Q r * z.fn i r := by
  obtain ⟨u, v, s⟩ := Q_good m.1 l
  have p := h.pos i r m
  have d := h.d i r m
  rcases s with s|s
  · exact (mul_neg_of_neg_of_pos s d).trans_le (mul_nonneg v p.le)
  · exact (mul_nonpos_of_nonpos_of_nonneg u d.le).trans_lt (mul_pos s p)

private lemma det (i) (m : r ∈ Ioo 0 0.142) :
    Q r * deriv (z.fn i) r < deriv Q r * z.fn i r := by
  rcases le_total r 0.125 with l|l
  · exact h.low i m l
  have b : dual r ≤ 0.125 :=
    (dual_anti.antitoneOn (by norm_num) m.1 l).trans_eq dual_rim
  have a : dual r ∈ Ioo 0 0.142 := ⟨dual_pos _, b.trans_lt (by norm_num)⟩
  let f i r := Q r / z.fn i r
  have d (j y) (u : y ∈ Ioo 0 0.142) :
      HasDerivAt (f j) ((deriv Q y * z.fn j y - Q y * deriv (z.fn j) y) / z.fn j y ^ 2) y :=
    ((cd_Q u.1).differentiableAt (by simp)).hasDerivAt.div
      ((h.cd j y u).differentiableAt (by simp)).hasDerivAt (h.pos j y u).ne'
  have cd := cd_dual m.1
  have e : f i =ᶠ[𝓝 r] -(f (!i) ∘ dual) := by
    filter_upwards [isOpen_Ioo.mem_nhds m,
      cd.continuousAt.eventually (isOpen_Ioo.mem_nhds a)] with y hy hd
    dsimp only [Pi.neg_apply, Function.comp_apply, f]
    rw [← mul_div_mul_left (Q (dual y)) _ (Real.exp_pos (shift (clock y))).ne',
      Q_turn, h.turn i y hy hd.2, neg_div, neg_neg]
  have k := ((d (!i) _ a).comp r
    (cd.differentiableAt (by simp)).hasDerivAt).neg.congr_of_eventuallyEq e
  rw [← sub_pos, ← div_pos_iff_of_pos_right (pow_pos (h.pos i r m) 2),
    (d i _ m).unique k, neg_pos]
  exact mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr (h.low _ a b)) (pow_pos (h.pos _ _ a) _))
    (dual_deriv_neg m.1)

end Space
end Taper

lemma around_compact {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {K : Set F} {x : E} {P : E → F → Prop} (c : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (x, y), P z.1 z.2) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ K, P u y := by
  have s : {x} ×ˢ K ⊆ interior {z | P z.1 z.2} := by
    rintro ⟨u, v⟩ ⟨(rfl : u = x), m⟩
    exact mem_interior_iff_mem_nhds.mpr (h _ m)
  obtain ⟨a, b, o, -, e, f, g⟩ := generalized_tube_lemma isCompact_singleton c isOpen_interior s
  filter_upwards [o.mem_nhds (e rfl)]
  exact fun u hu y m => (g.trans interior_subset) (a := (u, y)) ⟨hu, f m⟩

namespace Taper.Space

variable {z : Profile} (h : Space z)

include h

private lemma small (i) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r ∈ Oar.row,
    ε * Q r < z.fn i r ∧
    (0.104 ≤ r → -(ε * Q r) < z.fn i r) ∧
    |ε * deriv Q r| < deriv (z.fn i) r := by
  obtain ⟨a, l, b⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((Taper.cap 1).and (eventually_mem_set.mpr
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 0.104))))
  have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ r ∈ Icc a 0.141,
      |ε * Q r| < z.fn i r ∧ |ε * deriv Q r| < deriv (z.fn i) r := by
    apply around_compact isCompact_Icc
    intro r m
    have u : r ∈ Ioo (0 : ℝ) 0.142 :=
      ⟨l.trans_le m.1, m.2.trans_lt (by norm_num)⟩
    have c := h.cd i r u
    have d := Taper.cd_Q u.1
    have s : ContinuousAt Prod.snd ((0 : ℝ), r) := continuousAt_snd
    apply Eventually.and
    · exact (continuousAt_fst.mul (d.continuousAt.comp s)).abs.eventually_lt
        (c.continuousAt.comp s) (by simpa using h.pos i r u)
    · have aux {f : ℝ → ℝ} (c : ContDiffAt ℝ ∞ f r) : ContinuousAt (deriv f) r :=
        (c.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
      exact (continuousAt_fst.mul ((aux d).comp s)).abs.eventually_lt
        ((aux c).comp s) (by simpa using h.d i r u)
  filter_upwards [self_mem_nhdsWithin, ev.filter_mono nhdsWithin_le_nhds] with ε p e r m
  rcases lt_or_ge r a with s|s
  · have q : Q =ᶠ[𝓝 r] fun _ => -1 := by
      filter_upwards [Ioo_mem_nhds m.1 s] with y hy
      simpa [T] using ((b hy).1 i).1
    have u := And.intro m.1 (m.2.trans (by norm_num : (0.141 : ℝ) < 0.142))
    rw [q.self_of_nhds, q.deriv_eq, deriv_const, mul_zero, abs_zero, mul_neg_one]
    exact ⟨(neg_neg_of_pos p).trans (h.pos i r u),
      fun g => ((b (a := r) ⟨m.1, s⟩).2.2.not_ge g).elim, h.d i r u⟩
  · obtain ⟨w, d⟩ := e r ⟨s, m.2.le⟩
    exact ⟨(le_abs_self _).trans_lt w, fun _ => (neg_le_abs _).trans_lt w, d⟩

lemma fits : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Form 0.141 (T ε) z := by
  have s : (0.141 : ℝ) ≤ 0.142 := by norm_num
  have j := Ioo_subset_Ioo (le_refl (0 : ℝ)) s
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr h.small] with ε p e
  have d (i) (r) (m : r ∈ Oar.row) : deriv ((T ε).fn i) r = ε * deriv Q r :=
    (((cd_Q m.1).differentiableAt (by simp)).hasDerivAt.const_mul ε).deriv
  refine ⟨fun _ => p, h.B, fun _ _ m => contDiffAt_const.mul (cd_Q m.1),
    fun i r m => h.cd i r (j m), fun i r m => h.pos i r (j m),
    fun i r m => (e i r m).1, fun i r m => (e i r m).2.1,
    ?_, ?_, fun i => by simp [T, Q_mid], h.rim, ?_,
    fun i r m c => h.turn i r (j m) (c.trans_le s)⟩
  · intro i r m
    rw [d i r m]; dsimp [T]
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left (h.det i (j m)) p
  · intro i r m
    rw [d i r m]
    exact (e i r m).2.2
  · intro i r _ _
    dsimp [T]
    rw [mul_left_comm, Q_turn, mul_neg]

end Taper.Space

/-! ## Joining -/

namespace Taper

open Oar Profile
open Real (smoothTransition)

structure Path (g : ℝ → Profile) : Prop where
  fn : ∀ i s, ∀ r ∈ row, ContDiffAt ℝ ∞ (fun v => (g v.1).fn i v.2) (s, r)
  coeff : ∀ i, ContDiff ℝ ∞ (fun s => (g s).coeff i)

lemma path {p q : Profile} {a : ℝ → ℝ} (c : ContDiff ℝ ∞ a)
    (u : ∀ i, ∀ r ∈ row, ContDiffAt ℝ ∞ (p.fn i) r)
    (v : ∀ i, ∀ r ∈ row, ContDiffAt ℝ ∞ (q.fn i) r) :
    Path (fun s => blend (a s) p q) where
  fn i s r m := by
    have l := (c.comp contDiff_fst).contDiffAt (x := (s, r))
    exact ((contDiffAt_const.sub l).mul (link (x := (s, r)) contDiffAt_snd (u i _ m))).add
      (l.mul (link (x := (s, r)) contDiffAt_snd (v i _ m)))
  coeff i := ((contDiff_const.sub c).mul contDiff_const).add (c.mul contDiff_const)

variable {p : Pair}

lemma path_mold (v : Vac p) {t z} (ht : Path t) (hz : Path z)
    (f : ∀ s, Form 0.141 (t s) (z s))
    (cap : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s i, Endcap (t s) (z s) i r) :
    Stroke (fun _ => p) (fun s => mold (t s) (z s)) where
  valid s := ((mold_both (f s)).iff v (by norm_num) (by norm_num)).mpr (f s)
  y i s r m := ((ht.fn i s r m).div (hz.fn i s r m) ((f s).pos i r m).ne').sub contDiffAt_const
  L i s r m := ((hz.fn i s r m).sub (ht.fn i s r m)).log
    (sub_pos.mpr ((f s).gap i r m)).ne'
  A := ht.coeff
  B := hz.coeff
  tip := by
    have e : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ row := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [e, cap] with r m k s i
    exact ((mold_both (f s)).tip i m).mpr (k s i)

lemma blend_cap {t z t' z' i r} (h : Endcap t z i r) (k : Endcap t' z' i r) (a b) :
    Endcap (blend a t t') (blend b z z') i r := by
  constructor <;> simp only [blend, h.1, h.2, k.1, k.2, mix] <;> rarith

/-- Corresponds to the linear Minkowski placement. -/
def Final (o : Oar) := ∃ ε, 0 < ε ∧ o.Both (T ε) Z 0.141

/-- First move time to the target (choosing ε), then space. -/
lemma taper {t z} (v : Vac p) (f : Form 0.142 t z)
    (c : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, Endcap t z i r) :
    ∃ g, Stroke (fun _ => p) g ∧ (∀ s ≤ 0.5, g s = mold t z) ∧ Final (g 1) := by
  obtain ⟨ε, h, k⟩ := ((of_form f).fits.and euclidean.fits).exists
  have f := f.down (by norm_num : (0.141 : ℝ) ≤ 0.142)
  let a (n s : ℝ) := smoothTransition (4 * s - n)
  have d (n) : ContDiff ℝ ∞ (a n) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have m (n s) : a n s ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have lo (n s) (l : 4 * s - n ≤ 0) : a n s = 0 :=
    Real.smoothTransition.zero_of_nonpos l
  have hi (n s) (l : 1 ≤ 4 * s - n) : a n s = 1 :=
    Real.smoothTransition.one_of_one_le l
  refine ⟨_, path_mold v (path (d 2) f.T k.T) (path (d 3) f.Z k.Z) ?_ ?_, ?_, ?_⟩
  · intro s
    rcases le_total (4 * s) 3 with l|l
    · rw [lo 3 s (by rarith [l]), zero]
      simpa only [same] using f.interp h (.inr rfl) (m 2 s)
    · rw [hi 2 s (by rarith [l]), one]
      simpa only [same] using h.interp k (.inl rfl) (m 3 s)
  · filter_upwards [c, cap ε] with r h k s i
    exact blend_cap (h i) (k i) _ _
  · intro s l
    rw [lo 2 s (by darith [l]), lo 3 s (by darith [l]), zero, zero]
  · rw [hi 2 1 (by norm_num), hi 3 1 (by norm_num), one, one]
    exact ⟨ε, h.A false, mold_both k⟩

end Taper

namespace Oar

structure Agree (o g : Oar) : Prop where
  a : o.A = g.A
  b : o.B = g.B
  y : ∀ i, ∀ r ∈ row, o.y i r = g.y i r
  L : ∀ i, ∀ r ∈ row, o.L i r = g.L i r

lemma agree_self (o) : Agree o o := ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def splice (F G : ℝ → Oar) (s : ℝ) := if s < 0.4 then F s else G s

lemma Stroke.splice {P Q F G} (h : Stroke P F) (k : Stroke Q G)
    (same : ∀ s, 0.3 < s → P s = Q s)
    (eq : ∀ s, 0.3 < s → s < 0.5 → Agree (F s) (G s)) :
    Stroke P (Oar.splice F G) := by
  have local_eq (s : ℝ) : ∃ R H, Stroke R H ∧
      ∀ᶠ u in 𝓝 s, Agree (Oar.splice F G u) (H u) := by
    rcases lt_or_ge s 0.4 with l|l
    · refine ⟨_, _, h, ?_⟩
      filter_upwards [gt_mem_nhds l] with u b
      rw [Oar.splice, ite_eq_left b]; exact agree_self _
    · refine ⟨_, _, k, ?_⟩
      filter_upwards [lt_mem_nhds (show 0.3 < s by darith [l])] with u b
      unfold Oar.splice
      split
      · next m => exact eq u b (m.trans (by norm_num))
      · exact agree_self _
  constructor
  · intro s
    unfold Oar.splice
    split
    · exact h.valid s
    · next b =>
        rw [same s ((show (0.3 : ℝ) < 0.4 by norm_num).trans_le (le_of_not_gt b))]
        exact k.valid s
  · intro i t r m
    obtain ⟨_, _, v, e⟩ := local_eq t
    apply (v.y i t r m).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := (t, r))).eventually e,
      (isOpen_Ioo.preimage continuous_snd).mem_nhds (x := (t, r)) m] with u a b
    exact a.y _ _ b
  · intro i t r m
    obtain ⟨_, _, v, e⟩ := local_eq t
    apply (v.L i t r m).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := (t, r))).eventually e,
      (isOpen_Ioo.preimage continuous_snd).mem_nhds (x := (t, r)) m] with u a b
    exact a.L _ _ b
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro t
    obtain ⟨_, _, v, e⟩ := local_eq t
    exact (v.A i).contDiffAt.congr_of_eventuallyEq (e.mono fun _ a => congrFun a.a i)
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro t
    obtain ⟨_, _, v, e⟩ := local_eq t
    exact (v.B i).contDiffAt.congr_of_eventuallyEq (e.mono fun _ a => congrFun a.b i)
  · filter_upwards [h.tip, k.tip] with r u v s i
    unfold Oar.splice
    split
    · exact u s i
    · exact v s i

lemma taper {p} {o : Oar} (v : Vac p) (h : o.Valid p 0.142)
    (c : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, o.Tip i r) :
    ∃ g, Stroke (fun _ => p) g ∧ (∀ s ≤ 0.5, Agree o (g s)) ∧ Taper.Final (g 1) := by
  have k := h.both v
  have f := (k.iff v (by norm_num) le_rfl).mp h
  obtain ⟨g, d, l, u⟩ := Taper.taper v f (by
    filter_upwards [c, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 0.142)] with r tip m i
    exact (k.tip i m).mp (tip i))
  refine ⟨g, d, fun s b => ?_, u⟩
  rw [l s b]
  have e : row ⊆ Ioo (0 : ℝ) 0.142 := Ioo_subset_Ioo le_rfl (by norm_num)
  exact ⟨rfl, rfl, fun i _ m => (k.eq i (e m)).1, fun i _ m => (k.eq i (e m)).2⟩

end Oar

/-- Placement plan: via boxes at the start and for nonvacuum pairs,
linear Minkowski placement at the end. -/
structure Voyage (B : Pair → Box) (P : ℝ → Pair) (F : ℝ → Oar) : Prop where
  maker : Box.Maker B
  route : Route P
  stroke : Oar.Stroke P F
  static (s : ℝ) : F s = Oar.fromBox (B (P s)) ∨ Vac (P s)
  start : F 0 = Oar.fromBox (B (P 0))
  vac : Vac (P 1)
  last : Taper.Final (F 1)

/-- Build the placement plan: follow the route from `t` to 0,
then continue at vacuum while tapering. -/
lemma voyage {B : Pair → Box} {G} (b : Box.Maker B) (h : Route G) (v : Vac (G 0)) (t : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f 0 = t ∧ f 1 = 0 ∧ ∃ F, Voyage B (G ∘ f) F := by
  let f (s : ℝ) := t * Real.smoothTransition (1 - 4 * s)
  have c : ContDiff ℝ ∞ f :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have z (s) (l : 0.3 < s) : f s = 0 := by
    unfold f
    rw [Real.smoothTransition.zero_of_nonpos (by darith [l]), mul_zero]
  have r := h.comp c
  have k := (b.valid v.valid).toDry
  have a := Oar.Boxed.valid k le_rfl
  rw [b.pair] at a
  obtain ⟨g, n, l, d⟩ := Oar.taper v a (by
    have w : 0 < Box.speed / 4 := div_pos Box.speed_pos (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT w] with y m i
    exact Oar.Boxed.tip k i m.1 m.2)
  have e (s) (u : 0.3 < s) : (G ∘ f) s = G 0 := congrArg G (z s u)
  refine ⟨f, c, by simp [f], z _ (by norm_num), _, b, r,
    (Oar.stroke b r).splice n e (fun s u w => by rw [e s u]; exact l s w.le),
    ?_, ?_, by rw [e 1 (by norm_num)]; exact v, ?_⟩
  · intro s
    unfold Oar.splice
    split
    · exact Or.inl rfl
    · next w =>
        rw [e s (by darith [le_of_not_gt w])]
        exact Or.inr v
  · rw [Oar.splice, ite_eq_left (by norm_num)]
  · rw [Oar.splice, ite_eq_right (by norm_num)]
    exact d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage
