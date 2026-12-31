module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Ribbon
public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# The ideal arc; an axial pulse from two transverse turns

Here's the RO.w2 construction in the field 𝓡. Our compactification uses

* u on the line, s = u/(1+√(1+u²)) on I = [-1,1];
* the columns H,Y, scaled by h = 1/√(1+u²);
* j(s) ds = h² du.

In particular our `seed` is scaled (1, u+i). Now J in each shear
has integrand j/|Z|² (Z the scaled tangent). At both endpoints!
No improper integrals or expansions at infinity.

`ideal c d` uses the two transverse turns and an extra *clearing* turn:

1. shear (a,strength) = (0,c)
2. shear (1,d)
3. shear (0, 1-c-d). This one, along Y itself, doesn't change Y.
   It clears the curl. It also adds exactly the correction term
   B ∫ |Y|⁻² in RO.w2 (unscaled variables) to Re(H/Y), so the latter
   after clearing is precisely the profile P built on the first two.

* Axial: fix c=-1; tune d ∈ [0,2] to kill P at the right end
  (`tune`, `key`). Thus a pulse, decaying cubically; ∫ P² on long
  intervals stabilizes with norm one (`pulse_decay`, `compare`, `weight`).
* Mixed: c=d=0. Step with nonzero height (`step_neg`, `step_pos`).

All quantitative statements are in 𝓡 or its ultrametric norm.
This is for sufficiency (our synthesis), not the separate claim of
minimality in the toy model.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open scoped Rates
namespace Profile

/-! ### Semicircle coordinates, clock j -/

abbrev I : Set 𝓡 := Icc (-1) 1

theorem left : (-1 : 𝓡) ∈ I := left_mem_Icc.mpr (by norm_num)

theorem right : (1 : 𝓡) ∈ I := right_mem_Icc.mpr (by norm_num)

variable {s t : 𝓡}

theorem bound (hs : s ∈ I) : ‖s‖ ≤ 1 := by
  simpa using norm_le_of_abs_le (abs_le.mpr hs)

def q (s : 𝓡) := 1 + s ^ 2

theorem qp (s) : 0 < q s := by unfold q; positivity

theorem qnorm (hs : s ∈ I) : ‖q s‖ = 1 := by
  rw [q, norm_add_of_nonneg zero_le_one (sq_nonneg _)]
  trop [bound hs]

def h (s) := (1 - s ^ 2) / q s
def l (s) := 2 * s / q s
def j (s) := 2 / q s

theorem circle (s) : l s ^ 2 + h s ^ 2 = 1 := by
  rw [l, h]; field_simp [(qp s).ne']; unfold q; ring

theorem jpos (s) : 0 < j s := div_pos (by norm_num) (qp s)
theorem jone (hs : s ∈ I) : 1 ≤ j s := by
  rw [j, le_div_iff₀ (qp s), one_mul, q]
  have e := sq_le_sq' hs.1 hs.2
  exact (add_le_add le_rfl e).trans_eq (by norm_num)

theorem hn (hs : s ∈ I) : ‖h s‖ ≤ 1 := by unfold h; trop [qnorm hs, bound hs]
theorem ln (hs : s ∈ I) : ‖l s‖ ≤ 1 := by unfold l; trop [qnorm hs, bound hs]
theorem jn (hs : s ∈ I) : ‖j s‖ = 1 := by unfold j; trop [qnorm hs]

variable {U : Set 𝓡}

theorem qni : NearlyInternalOn q U := (NearlyInternalOn.const 1).add (NearlyInternalOn.id.pow 2)

theorem hni : NearlyInternalOn h U :=
  ((NearlyInternalOn.const 1).sub (NearlyInternalOn.id.pow 2)).div qni (fun _ _ => (qp _).ne')

theorem lni : NearlyInternalOn l U :=
  ((NearlyInternalOn.const 2).mul NearlyInternalOn.id).div qni (fun _ _ => (qp _).ne')

theorem jni : NearlyInternalOn j U :=
  (NearlyInternalOn.const 2).div qni (fun _ _ => (qp _).ne')

theorem qd (s) : HasDerivAt q (2 * s) s :=
  ((hasDerivAt_pow 2 s).const_add 1).congr_deriv (by norm_num)

theorem hd (s) : HasDerivAt h (-j s * l s) s :=
  (((hasDerivAt_pow 2 s).const_sub 1).div (qd s) (qp s).ne').congr_deriv (by
    norm_num; rw [j, l]; field_simp [qp]; rw [q]; ring)

theorem ld (s) : HasDerivAt l (j s * h s) s :=
  (((hasDerivAt_id' s).const_mul 2).div (qd s) (qp s).ne').congr_deriv (by
    rw [j, h]; field_simp [qp]; rw [q]; ring)

@[simp] theorem hl : h (-1) = 0 := by norm_num [h, q]
@[simp] theorem hr : h 1 = 0 := by norm_num [h, q]
@[simp] theorem ll : l (-1) = -1 := by norm_num [l, q]
@[simp] theorem lr : l 1 = 1 := by norm_num [l, q]

theorem factor (s) : h s = (s - -1) * (1 - s) / q s := by unfold h; ring

theorem neg (hs : s ∈ I) (hs' : s ≤ 0) :
    ‖s - -1‖ = ‖h s‖ := by
  have d := norm_mono (show (0 : 𝓡) ≤ 1 by norm_num) (show 1 ≤ 1 - s by linarith)
  rw [factor]
  trop [qnorm hs, bound hs, d]

theorem pos (hs : s ∈ I) (hs' : 0 ≤ s) :
    ‖s - 1‖ = ‖h s‖ := by
  have d := norm_mono (show (0 : 𝓡) ≤ 1 by norm_num) (show 1 ≤ s - -1 by linarith)
  rw [factor, norm_sub_rev]
  trop [qnorm hs, bound hs, d]

/-- Proximity to one of the ends. -/
theorem endpt (hs : s ∈ I) : ∃ a ∈ I, (a = -1 ∨ a = 1) ∧ ‖s - a‖ = ‖h s‖ := by
  rcases le_total s 0 with hs' | hs'
  · exact ⟨_, left, Or.inl rfl, neg hs hs'⟩
  · exact ⟨_, right, Or.inr rfl, pos hs hs'⟩

def root (u) := csqrt (q u)

theorem rp (u) : 0 < root u := csqrt_pos.mpr (qp u)
theorem rsq (u) : root u ^ 2 = 1 + u ^ 2 := sq_csqrt (qp u).le

/-- Compact angle parameter. -/
def pack (u) := u / (1 + root u)

private theorem room (u) : 0 < 1 + root u := add_pos zero_lt_one (rp u)

theorem pack_mem (u) : pack u ∈ I := by
  have e : |u| ≤ root u := by
    rw [← sq_le_sq₀ (abs_nonneg u) (rp u).le, sq_abs, rsq]
    exact le_add_of_nonneg_left zero_le_one
  change -1 ≤ pack u ∧ pack u ≤ 1
  rw [← abs_le, pack, abs_div, abs_of_pos (room u), div_le_one (room u)]
  exact e.trans (le_add_of_nonneg_left zero_le_one)

theorem pack_neg {u} (hu : u ≤ 0) : pack u ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg hu (room _).le

theorem pack_pos {u} (hu : 0 ≤ u) : 0 ≤ pack u := div_nonneg hu (room _).le

theorem pack_ni : NearlyInternalOn pack U :=
  NearlyInternalOn.id.div ((NearlyInternalOn.const 1).add qni.csqrt) (fun _ _ => (room _).ne')

private theorem pack_q (u) : q (pack u) = 2 * root u / (1 + root u) := by
  rw [q, pack]
  field_simp [(room u).ne']
  linear_combination -rsq u

theorem pack_h (u) : h (pack u) = 1 / root u := by
  rw [h, pack_q, pack]
  field_simp [(room u).ne', (rp u).ne']
  linear_combination rsq u

theorem pack_l (u) : l (pack u) = u * h (pack u) := by
  rw [l, pack_q, pack_h, pack]
  field_simp [(room u).ne']

theorem norm_root (u) : ‖root u‖ = max 1 ‖u‖ := by
  have d := congrArg (‖·‖) (rsq u)
  rw [norm_add_of_nonneg zero_le_one (sq_nonneg _)] at d
  trop [d]

theorem norm_h (u) : ‖h (pack u)‖ = (max 1 ‖u‖)⁻¹ := by
  rw [pack_h]
  trop [norm_root u]

theorem pack_diff {u v} (e : 0 ≤ u * v) :
    ‖pack u - pack v‖ = ‖u - v‖ * ‖h (pack u)‖ * ‖h (pack v)‖ := by
  have p : 0 ≤ pack u * pack v := by
    rw [pack, pack, div_mul_div_comm]
    exact div_nonneg e (mul_pos (room u) (room v)).le
  have i (s t) : l s * h t - l t * h s =
      2 * (s - t) * (1 + s * t) / (q s * q t) := by
    rw [l, l, h, h]; ring
  have d := i (pack u) (pack v)
  rw [pack_l, pack_l, mul_right_comm v, ← sub_mul, ← sub_mul] at d
  have m := norm_add_of_nonneg zero_le_one p
  trop [congrArg (‖·‖) d, m, bound (pack_mem u), bound (pack_mem v),
    qnorm (pack_mem u), qnorm (pack_mem v)]

theorem root_deriv (u) : HasDerivAt root (u / root u) u :=
  ((hasDerivAt_csqrt (qp u)).comp u (qd u)).congr_deriv (by
    rw [← root]; field_simp)

theorem pack_deriv (u) : HasDerivAt pack (h (pack u) ^ 2 / j (pack u)) u :=
  ((hasDerivAt_id' u).div ((root_deriv u).const_add 1) (room _).ne').congr_deriv (by
    rw [pack_h, j, pack_q]
    field_simp [(room u).ne', (rp u).ne']
    linear_combination rsq u)

/-! ### The ideal beat and seed -/

def beat : Beat := ⟨-1, j⟩

/-- Scaled (1, u+i), extended to the endpoints. -/
def seed : Ribbon := fun s => ((h s, 0), (l s, h s))

/-- Ideal line with kicks (0,c), (1,d), (0,1-c-d). -/
def ideal (c d : 𝓡) : Line := ⟨beat, seed, 1, c, d, 1 - c - d⟩

theorem arch (hs : s ∈ I) (ht : t ∈ I) :
    ‖intervalIntegral s t beat.j‖ ≤ ‖t - s‖ :=
  (norm_intervalIntegral_le jni (fun _ hx => (jn (uIcc_subset_Icc hs ht hx)).le)).trans_eq (mul_one _)

theorem good : beat.Good I where
  ord := ordConnected_Icc
  start := left
  ni := jni
  nonneg s _ := (jpos s).le
  bound hs ht := (arch hs ht).trans (by trop [bound hs, bound ht])

theorem calm : Calm I seed where
  ni := (hni.prod (.const 0)).prod (lni.prod hni)
  bound s hs := by rw [seed]; trop [hn hs, ln hs]

theorem round (s) : sqr (seed s).2 = 1 := by
  simpa only [sqr, inner2, seed, sq] using circle s

theorem first : Taut I seed 0 := by
  intro s hs; rw [tangent_zero]
  trop [congrArg (‖·‖) (round s)]

def seed' : Ribbon :=
  fun s => ((-j s * l s, 0), (j s * h s, -j s * l s))

theorem move (s) : HasDerivAt seed (seed' s) s :=
  ((hd s).prodMk (hasDerivAt_const _ 0)).prodMk ((ld s).prodMk (hd s))

theorem speed (hs : s ∈ I) : ‖seed' s‖ ≤ 1 := by rw [seed']; trop [hn hs, ln hs, jn hs]

/-! ### The area and rotation identities -/

/-- B of RO.w2 times j, evaluated on (position, velocity). -/
def curlPair (x v : Duo) := inner2 x.1 v.2 - inner2 v.1 x.2

def kickDelta (a μ r : 𝓡) (x v : Duo) : Pt :=
  μ • tangent a v + r • tangent a x

def kickVel (a μ r : 𝓡) (x v : Duo) : Duo :=
  let b := kickDelta a μ r x v
  (v.1 + b, v.2 - a • b)

theorem curlJump (a μ r x v) :
    curlPair (jump a μ x) (kickVel a μ r x v) =
      curlPair x v - r * sqr (tangent a x) := by
  simp only [curlPair, jump, kickVel, kickDelta, tangent, sqr, inner2,
    Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
    Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
  ring

section
variable {𝕜 E F : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {S : Set 𝕜} {x : 𝕜}
  {w : 𝕜 → E × F} {v : E × F} (hw : HasDerivWithinAt w v S x)
include hw
omit [Scale]

theorem d₁ : HasDerivWithinAt (fun t => (w t).1) v.1 S x :=
  hw.hasFDerivWithinAt.fst

theorem d₂ : HasDerivWithinAt (fun t => (w t).2) v.2 S x :=
  hw.hasFDerivWithinAt.snd

end

theorem jumpVel (a) {w : Ribbon} {v : Duo} {μ : 𝓡 → 𝓡} {r : 𝓡}
    (hw : HasDerivWithinAt w v I s) (hm : HasDerivWithinAt μ r I s) :
    HasDerivWithinAt (fun t => jump a (μ t) (w t)) (kickVel a (μ s) r (w s) v) I s :=
  let d := hm.smul ((d₂ hw).add ((d₁ hw).const_smul a))
  ((d₁ hw).add d).prodMk ((d₂ hw).sub (d.const_smul a))

theorem innerVel {f g : 𝓡 → Pt} {x y : Pt}
    (hf : HasDerivWithinAt f x I s) (hg : HasDerivWithinAt g y I s) :
    HasDerivWithinAt (fun t => inner2 (f t) (g t))
      (inner2 x (g s) + inner2 (f s) y) I s :=
  (((d₁ hf).mul (d₁ hg)).add ((d₂ hf).mul (d₂ hg))).congr_deriv (by
    rw [inner2, inner2]; ring)

/-- Derivative of P when curl vanishes. The ROangle identity in scaled
variables. In particular the wedge of the columns here is h². -/
theorem angle {w : Ribbon} {v : Duo} (hw : HasDerivWithinAt w v I s)
    (hy : sqr (w s).2 ≠ 0) (hc : curlPair (w s) v = 0) :
    HasDerivWithinAt (fun t => phi (w t))
      (-2 * wedge (w s).2 v.2 * wedge (w s).1 (w s).2 / sqr (w s).2 ^ 2) I s := by
  apply ((innerVel (d₁ hw) (d₂ hw)).div (innerVel (d₂ hw) (d₂ hw)) hy).congr_deriv
  unfold sqr
  apply congrArg (· / _)
  simp only [inner2, wedge, curlPair] at hc ⊢
  linear_combination - ((w s).2.1 ^ 2 + (w s).2.2 ^ 2) * hc

structure Runs (w : Ribbon) (c s : 𝓡) (v : Duo) : Prop where
  deriv : HasDerivWithinAt w v I s
  speed : ‖v‖ ≤ 1
  curl : curlPair (w s) v = c * j s
  /-- For nonvanishing, keep track of Y starting with a genuine turn. -/
  start : ‖s - -1‖ < 1 → ‖v.2.2‖ = 1

/-- Invariants through the kicks, with `c` equal to the remaining B.
Each kick subtracts its strength from `c` (`curlJump`, `RibbonMotion.kick`). -/
structure RibbonMotion (w : Ribbon) (c : 𝓡) : Prop where
  calm : Calm I w
  starts : w (-1) = ((0, 0), (-1, 0))
  area : ∀ s, wedge (w s).1 (w s).2 = h s ^ 2
  run : ∃ v : Ribbon, ∀ s ∈ I, Runs w c s (v s)

theorem begins : RibbonMotion seed 1 where
  calm := calm
  starts := by simp [seed]
  area s := by simp [seed, wedge, sq]
  run := by
    refine ⟨seed', fun s hs => ⟨(move s).hasDerivWithinAt, speed hs, ?_, ?_⟩⟩
    · simp only [seed, curlPair, seed', inner2]
      linear_combination j s * circle s
    · intro t
      change ‖-j s * l s‖ = _
      rw [l]
      trop [t, jn hs, qnorm hs]

variable {w : Ribbon} {a c d : 𝓡}

namespace RibbonMotion
variable (m : RibbonMotion w c)
include m

theorem step (hs : s ∈ I) (ht : t ∈ I) :
    ‖w t - w s‖ ≤ ‖t - s‖ := by
  obtain ⟨_, hv⟩ := m.run
  have sub := uIcc_subset_Icc hs ht
  exact ((m.calm.ni.mono sub).norm_sub_le' (fun x hx => (hv x (sub hx)).deriv.mono sub)
    (fun x hx => (hv x (sub hx)).speed)).trans_eq (mul_one _)

theorem near (hs : s ∈ I) :
    ‖(w s).1.2‖ ≤ ‖s - -1‖ ∧ ‖(w s).2.1 - -1‖ ≤ ‖s - -1‖ ∧
      ‖(w s).2.2‖ ≤ ‖s - -1‖ := by
  have e := m.step left hs
  rw [m.starts, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.norm_def, Prod.norm_def] at e
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, max_le_iff] at e
  exact ⟨e.1.2, e.2⟩

/-- To check each denominator it suffices to check the right end.
At left we know it, and away from the ends we have area. -/
theorem taut (ha : ‖a‖ ≤ 1) (e : 1 ≤ ‖(tangent a (w 1)).1‖) :
    Taut I w a := by
  intro s hs
  have f := m.calm.bound s hs
  have g := tangent_bound f ha
  rcases lt_or_ge ‖h s‖ 1 with d | d
  · obtain ⟨t, ht, x, u⟩ := endpt hs
    have p : 1 ≤ ‖tangent a (w t)‖ := by
      rcases x with rfl | rfl
      · rw [m.starts, tangent]; simp
      · trop [e]
    have r := tangent_close d (m.calm.bound _ ht) ha ((m.step ht hs).trans_eq u)
      (show ‖a - a‖ ≤ ‖h s‖ by simp)
    trop [p, g, d, r]
  · have i : wedge (w s).1 (tangent a (w s)) = h s ^ 2 := by
      rw [← m.area]
      simp only [tangent, wedge, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    trop [d, f, g, congrArg (‖·‖) i]

theorem jump (hs : s ∈ I) (ha : ‖a‖ ≤ 1)
    {μ : 𝓡 → 𝓡} {r : 𝓡} {v : Duo} (hv : Runs w c s v)
    (deriv : HasDerivWithinAt μ r I s)
    (hm : ‖μ s‖ ≤ ‖s - -1‖) (hr : ‖r‖ ≤ 1)
    (change : r * sqr (tangent a (w s)) = d * j s) :
    Runs (fun t => jump a (μ t) (w t)) (c - d) s (kickVel a (μ s) r (w s) v) := by
  have tv := tangent_bound hv.speed ha
  refine ⟨jumpVel _ hv.deriv deriv, ?_, ?_, ?_⟩
  · rw [kickVel, kickDelta]
    trop [tv, tangent_bound (m.calm.bound _ hs) ha, hv.speed, hr, hm, bound hs, ha]
  · rw [curlJump, hv.curl, change, sub_mul]
  · simp only [kickVel, kickDelta, Prod.snd_sub, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    have e : ‖(tangent a (w s)).2‖ ≤ ‖s - -1‖ := by
      rw [tangent, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      trop [ha, (m.near hs).1, (m.near hs).2.2]
    intro t
    trop [hv.start t, t, ha, e, tv, hr, hm]

theorem kick (ht : Taut I w a) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    RibbonMotion (beat.kick w a d) (c - d) where
  calm := m.calm.kick good ht ha hd
  starts := by
    rw [Beat.kick, Beat.J, show beat.start = -1 from rfl,
      intervalIntegral_same, mul_zero, jump_zero, m.starts]
  area s := by rw [Beat.kick, wedge_jump, m.area]
  run := by
    obtain ⟨v, hv⟩ := m.run
    refine ⟨fun s => kickVel a (d * beat.J w a s)
      (d * (j s * (sqr (tangent a (w s)))⁻¹)) (w s) (v s), ?_⟩
    intro s hs
    apply m.jump hs ha (hv _ hs)
    · exact (hasDerivWithinAt_intervalIntegral good.ord (jni.mul (ht.invSq m.calm.ni))
        left hs).const_mul _
    · have e : ‖beat.J w a s‖ ≤ ‖s - -1‖ :=
        (m.calm.J_early good ht hs).trans (arch left hs)
      trop [hd, e]
    · trop [hd, jn hs, ht s hs]
    · have e : sqr (tangent a (w s)) ≠ 0 := norm_pos_iff.mp (by trop [ht s hs])
      field_simp

/-- Second column turning genuinely near -1, even after kicks:
it starts with unit imaginary velocity, and there the kick can
affect velocity to leading order only along the real axis. -/
theorem turn (hs : s ∈ I) {v : Duo} (hv : Runs w c s v) (tiny : ‖s - -1‖ < 1) :
    ‖wedge (w s).2 v.2‖ = 1 := by
  unfold wedge
  trop [(m.near hs).2.1, (m.near hs).2.2, hv.speed, hv.start tiny, tiny]

end RibbonMotion

/-! ### The cleared profile near the ends -/

/-- The axial-response profile P. -/
def profile (c d s) := phi ((ideal c d).out s)

theorem motion (g : (ideal c d).Good I) :
    RibbonMotion (ideal c d).out 0 := by
  have u : RibbonMotion (ideal c d).one (1 - c) := begins.kick g.first (by simp) g.c
  have v : RibbonMotion (ideal c d).two (1 - c - d) := u.kick g.second g.a g.d
  rw [← sub_self (1 - c - d)]
  exact v.kick g.third (by simp) g.e

section
variable (g : (ideal c d).Good I)
include g

theorem profile_left : profile c d (-1) = 0 := by simp [profile, (motion g).starts, phi, inner2]

theorem profile_ni : NearlyInternalOn (profile c d) I := g.ni_phi

/-- Profile derivative costs h² by the angle identity; this
is sharp near -1 by the genuine turn there. We use the latter
instead of opposite limiting directions to get nonvanishing. -/
theorem slope : ∃ v : 𝓡 → 𝓡, ∀ s ∈ I, HasDerivWithinAt (profile c d) (v s) I s ∧
    ‖v s‖ ≤ ‖h s‖ ^ 2 ∧ (‖s - -1‖ < 1 → ‖v s‖ = ‖s - -1‖ ^ 2) := by
  have m := motion g
  obtain ⟨v, hv⟩ := m.run
  let y := fun s => ((ideal c d).out s).2
  refine ⟨fun s => -2 * wedge (y s) (v s).2 * h s ^ 2 / sqr (y s) ^ 2, ?_⟩
  intro s hs
  dsimp only
  have a : ‖y s‖ = 1 := g.snd hs
  refine ⟨?_, by trop [a, (hv s hs).speed], ?_⟩
  · rw [← m.area]
    exact angle (hv s hs).deriv (norm_pos_iff.mp (by trop [g.snd hs]))
      (by rw [(hv s hs).curl, zero_mul])
  · intro tiny
    have e : ‖wedge (y s) (v s).2‖ = 1 := m.turn hs (hv s hs) tiny
    rw [factor, show 1 - s = 2 - (s - -1) by ring]
    trop [a, e, qnorm hs, tiny]

theorem lip (hs : s ∈ I) (ht : t ∈ I) : ‖profile c d t - profile c d s‖ ≤ ‖t - s‖ := by
  obtain ⟨v, hv⟩ := slope g
  have sub := uIcc_subset_Icc hs ht
  rw [← mul_one ‖t - s‖]
  exact ((profile_ni g).mono sub).norm_sub_le'
    (fun t ht => (hv t (sub ht)).1.mono sub)
    (fun t ht => by trop [(hv t (sub ht)).2.1, hn (sub ht)])

theorem decay (zero : profile c d 1 = 0) (hs : s ∈ I) :
    ‖profile c d s‖ ≤ ‖h s‖ ^ 3 := by
  obtain ⟨v, hv⟩ := slope g
  obtain ⟨a, ha, o, e⟩ := endpt hs
  have z : profile c d a = 0 := by
    rcases o with rfl | rfl
    · exact profile_left g
    · exact zero
  have sub := uIcc_subset_Icc ha hs
  rw [← e, show ‖s - a‖ ^ 3 = ‖s - a‖ * ‖s - a‖ ^ 2 by ring, ← sub_zero (profile c d s), ← z]
  apply ((profile_ni g).mono sub).norm_sub_le'
    (fun t ht => (hv t (sub ht)).1.mono sub)
  intro t ht
  apply (hv t (sub ht)).2.1.trans
  rw [factor]
  have p := col_step ht
  rcases o with rfl | rfl
  · trop [p, bound (sub ht), qnorm (sub ht)]
  · rw [norm_sub_rev] at p
    trop [p, bound (sub ht), qnorm (sub ht)]

theorem cubic (hs : s ∈ I) (tiny : ‖s - -1‖ < 1) :
    ‖profile c d s‖ = ‖s - -1‖ ^ 3 := by
  rcases hs.1.eq_or_lt with rfl | lt
  · simp [profile_left g]
  -- Interpolate by a cubic; derivatives match somewhere.
  let k := profile c d s / (s - -1) ^ 3
  let f := fun t => k * (t - -1) ^ 3
  have n : NearlyInternalOn f I := (NearlyInternalOn.const _).mul
    ((NearlyInternalOn.id.sub (.const _)).pow 3)
  obtain ⟨v, hv⟩ := slope g
  have df (t) : HasDerivAt f (k * (3 * (t - -1) ^ 2)) t :=
    ((((hasDerivAt_id' t).sub_const (-1)).pow 3).const_mul k).congr_deriv (by norm_num)
  have sub : Icc (-1) s ⊆ I := Icc_subset_Icc le_rfl hs.2
  obtain ⟨t, ht, e⟩ := (((profile_ni g).sub n).mono sub).exists_deriv_eq lt (fun t ht =>
    (((hv t (sub ⟨ht.1.le, ht.2.le⟩)).1.mono sub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub (df t))
  have endval : f s = profile c d s := div_mul_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr lt).ne')
  rw [profile_left g, endval, show f (-1) = 0 by simp [f], sub_self, sub_self, sub_zero,
    zero_div, sub_eq_zero] at e
  have turn := (hv t (sub ⟨ht.1.le, ht.2.le⟩)).2.2
    ((norm_mono (sub_nonneg.mpr ht.1.le) (sub_le_sub_right ht.2.le _)).trans_lt tiny)
  rw [e] at turn
  rw [← endval]
  unfold f
  trop [turn, norm_pos_iff.mpr (sub_pos.mpr ht.1).ne']

end

/-! ### Right endpoints and tuning -/

/-- Total (positive) angle swept by initial Y so far. -/
def ang (s) := intervalIntegral (-1) s j

theorem height : 2 ≤ ang 1 := by
  rw [show (2 : 𝓡) = (1 - -1) * 1 by ring]
  exact jni.intervalIntegral_lower left.2 (fun _ hx => jone hx)

theorem ang_norm : ‖ang 1‖ = 1 := by
  refine (good.bound left right).antisymm ?_
  change 1 ≤ ‖ang 1‖
  trop [norm_mono (by norm_num) height]

def kick1 (c) := beat.kick seed 0 c
def kick2 (c d) := beat.kick (kick1 c) 1 d

theorem kick1_eq (c s) :
    kick1 c s = ((seed s).1 + (c * ang s) • (seed s).2, (seed s).2) := by
  have e : beat.J seed 0 s = ang s := by
    simp [Beat.J, round, beat, ang]
  simp [kick1, Beat.kick, e, jump]

/-- J of the second shear (after first strength -1). -/
def K := beat.J (kick1 (-1)) 1

theorem tangent_end :
    tangent 1 (kick1 (-1) 1) = (1 - ang 1, 0) := by
  ext <;> simp [tangent, kick1_eq, seed, sub_eq_add_neg]

theorem ax_one : RibbonMotion (kick1 (-1)) (1 - -1) :=
  begins.kick first (by simp) (by simp)

theorem ax_second : Taut I (kick1 (-1)) 1 := by
  apply ax_one.taut (by simp)
  rw [tangent_end]
  change 1 ≤ ‖1 - ang 1‖
  rw [norm_sub_rev]
  simpa using norm_mono zero_le_one (show 1 ≤ ang 1 - 1 by linarith [height])

theorem K_end : 0 ≤ K 1 := by
  apply intervalIntegral_nonneg left.2 (good.ni.mul (ax_second.invSq ax_one.calm.ni))
  intro s hs
  exact mul_nonneg (good.nonneg s hs)
    (inv_nonneg.mpr (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

def bend (d) := d * K 1 * (ang 1 - 1)

theorem bend_nonneg (hd : 0 ≤ d) : 0 ≤ bend d :=
  mul_nonneg (mul_nonneg hd K_end) (by linarith [height])

/-- The signs from RO.w2 before clearing (bend ≥ 0 for d ≥ 0). -/
theorem ax_two_end (d) :
    kick2 (-1) d 1 = ((-ang 1 - bend d, 0), (1 + bend d, 0)) := by
  rw [kick2, Beat.kick, ← K, jump, tangent_end, kick1_eq]
  ext <;> simp [bend, seed] <;> ring

abbrev rangeD : Set 𝓡 := Icc 0 2

theorem switch (hd : d ∈ rangeD) : ‖d‖ ≤ 1 := by trop [norm_mono hd.1 hd.2]

theorem ax_third (hd : d ∈ rangeD) : Taut I (kick2 (-1) d) 0 := by
  have m : RibbonMotion (kick2 (-1) d) _ := ax_one.kick ax_second (by simp) (switch hd)
  apply m.taut (by simp)
  rw [tangent_zero, ax_two_end]
  exact (norm_one (α := 𝓡)) ▸ norm_mono zero_le_one (le_add_of_nonneg_right (bend_nonneg hd.1))

theorem axial (hd : d ∈ rangeD) : (ideal (-1) d).Good I :=
  ⟨good, calm, by simp [ideal], by simp [ideal], switch hd,
    by change ‖1 - -1 - d‖ ≤ 1; trop [switch hd],
    first, ax_second, ax_third hd⟩

def endAng (d) := beat.J (kick2 (-1) d) 0 1

/-- Real part of first column at right end after clearing.
Signs at d=0,2 below. Tune by NI intermediate values. -/
def miss (d) :=
  -ang 1 - bend d + ((1 - -1 - d) * endAng d) * (1 + bend d)

theorem miss_zero (hm : miss d = 0) : profile (-1) d 1 = 0 := by
  have e : ((ideal (-1) d).out 1).1 = ((0, 0) : Pt) := by
    change (beat.kick (kick2 (-1) d) 0 (1 - -1 - d) 1).1 = _
    rw [Beat.kick, ← endAng, ax_two_end, jump, tangent_zero]
    exact Prod.ext hm (by simp)
  simp [profile, phi, e, inner2]

theorem kicker_zero (c) : kick2 c 0 = kick1 c := by
  funext s; simp [kick2, Beat.kick]

theorem endAng_zero : endAng 0 = ang 1 := by
  simp only [endAng, kicker_zero, Beat.J, tangent_zero, kick1_eq, round, inv_one, mul_one]
  rfl

theorem high : 0 ≤ miss 0 := by
  simp only [miss, bend, zero_mul, endAng_zero]
  linarith [height]

theorem low : miss 2 ≤ 0 := by
  unfold miss
  linarith [bend_nonneg (d := 2) (by norm_num), height]

theorem endAng_ni : NearlyInternalOn endAng rangeD := by
  have n : NearlyInternalOn (fun p => kick2 (-1) p.1 p.2) (rangeD ×ˢ I) :=
    ni_jump (.const _)
      (NearlyInternalOn.id.fst.mul (ax_one.calm.ni_J good ax_second).liftRight)
      ax_one.calm.ni.liftRight
  unfold endAng Beat.J
  apply NearlyInternalOn.ci _ (.const _) (.const _)
  apply (good.ni.liftRight.mul
    ((ni_sqr (ni_tangent (.const _) n)).inv
      (fun p hp => norm_pos_iff.mp (by trop [ax_third hp.1 p.2 hp.2])))).mono
  exact fun _ hp => ⟨hp.1, uIcc_subset_Icc left right hp.2⟩

theorem miss_ni : NearlyInternalOn miss rangeD :=
  let n : NearlyInternalOn bend rangeD := (NearlyInternalOn.id.mul (.const _)).mul (.const _)
  ((NearlyInternalOn.const _).sub n).add
    ((((NearlyInternalOn.const _).sub .id).mul endAng_ni).mul ((NearlyInternalOn.const _).add n))

theorem tune : ∃ d ∈ rangeD, profile (-1) d 1 = 0 := by
  have e : rangeD = uIcc 2 0 := (uIcc_of_ge (by norm_num)).symm
  have n : NearlyInternalOn miss (uIcc 2 0) := e ▸ miss_ni
  obtain ⟨d, hd, hm, -⟩ := n.hit low high
  exact ⟨d, e.symm ▸ hd, miss_zero hm⟩

/-! ### Mixed step -/

theorem kick_zero : kick1 0 = seed := by funext s; simp [kick1, Beat.kick]

theorem mixed : (ideal 0 0).Good I where
  beat := good
  seed := calm
  a := by simp [ideal]
  c := by simp [ideal]
  d := by simp [ideal]
  e := by simp [ideal]
  first := first
  second := by
    change Taut I (kick1 0) 1
    rw [kick_zero]
    exact begins.taut (by simp) (by simp [tangent, seed])
  third := by
    change Taut I (kick2 0 0) 0
    rw [kicker_zero, kick_zero]
    exact first

theorem cold : (ideal 0 0).out = kick1 1 := by
  change beat.kick (kick2 0 0) 0 (1 - 0 - 0) = _
  rw [kicker_zero, kick_zero, sub_zero, sub_zero]
  rfl

theorem cold_dose (s) :
    phi ((ideal 0 0).out s) / sqr ((ideal 0 0).out s).2 = h s * l s + ang s := by
  simp only [cold, kick1_eq, round, phi, div_one, dot_add_left, dot_smul_left]
  rw [← sqr, round]
  simp [seed, inner2]

/-- Mixed jump height. -/
def M := (1 / 2 : 𝓡) * ang 1 ^ 2

theorem M_norm : ‖M‖ = 1 := by unfold M; trop [ang_norm]

theorem gain : (ideal 0 0).step 1 = M := by
  let f := fun s => (1 / 2 : 𝓡) * (ang s ^ 2 - h s ^ 2)
  have n : NearlyInternalOn f I :=
    (NearlyInternalOn.const _).mul
      (((jni.intervalIntegral_right good.ord good.start).pow 2).sub (hni.pow 2))
  have sub := uIcc_subset_Icc left right
  simp only [Line.step, cold_dose]
  change intervalIntegral (-1) 1 (fun s => j s * (h s * l s + ang s)) = _
  rw [intervalIntegral_eq_sub (n.mono sub)]
  · have a : ang (-1) = 0 := intervalIntegral_same ..
    simp [f, a, M]
  intro s hs
  have d : HasDerivWithinAt ang (j s) I s :=
    hasDerivWithinAt_intervalIntegral good.ord jni left (sub hs)
  exact ((((d.pow 2).sub ((hd s).hasDerivWithinAt.pow 2)).const_mul
    (1 / 2 : 𝓡)).mono sub).congr_deriv (by norm_num; ring)

theorem step_neg {u} (hu : u ≤ 0) :
    ‖(ideal 0 0).step (pack u)‖ ≤ ‖h (pack u)‖ := by
  have e := mixed.step_diff left (pack_mem u)
  rw [show (ideal 0 0).step (-1) = 0 from intervalIntegral_same .., sub_zero] at e
  rw [← neg (pack_mem _) (pack_neg hu)]
  exact e.trans (arch left (pack_mem u))

theorem step_pos {u} (hu : 0 ≤ u) :
    ‖(ideal 0 0).step (pack u) - M‖ ≤ ‖h (pack u)‖ := by
  rw [← pos (pack_mem _) (pack_pos hu), ← gain]
  exact (mixed.step_diff right (pack_mem _)).trans (arch right (pack_mem u))

/-! ### Axial pulse mass on a long interval -/

/-- Second shear strength for axial response. -/
def key := tune.choose

theorem tune_mem : key ∈ rangeD := tune.choose_spec.1
theorem tuned : (ideal (-1) key).Good I := axial tune_mem

/-- Cancelling profile on the line. -/
def pulse (u) := profile (-1) key (pack u)

theorem pulse_decay (u) : ‖pulse u‖ ≤ ‖h (pack u)‖ ^ 3 :=
  decay tuned tune.choose_spec.2 (pack_mem _)

theorem pulse_ni : NearlyInternalOn pulse U :=
  (profile_ni tuned).comp pack_ni (fun _ _ => pack_mem _)

/-- Pulse mass on a (signed) interval. -/
def mass (a b) := intervalIntegral a b (fun u => pulse u ^ 2)

theorem mass_nonneg {a b} (e : a ≤ b) : 0 ≤ mass a b :=
  intervalIntegral_nonneg e (pulse_ni.pow _) (fun _ _ => sq_nonneg _)

theorem stitch (a b c) : mass a b + mass b c = mass a c :=
  intervalIntegral_add_adjacent (pulse_ni.pow _) (pulse_ni.pow _)

theorem tail {a b} {R : ℝ} (hR : 0 < R)
    (e : ∀ x ∈ uIcc a b, R ≤ max 1 ‖x‖) :
    ‖mass a b‖ ≤ R⁻¹ := by
  apply norm_intervalIntegral_le_of_center (pulse_ni.pow _) 0
  intro x hx
  trop [pulse_decay x, norm_h x, hR, e x hx]

theorem compare {a b L} {R : ℝ} (hR : 0 < R) (hl : 0 < L) (hn : R ≤ ‖L‖)
    (ha : a ≤ 0) (ha' : R ≤ ‖a‖) (hb : 0 ≤ b) (hb' : R ≤ ‖b‖) :
    ‖mass a b - mass (-L) L‖ ≤ R⁻¹ := by
  have x : ‖mass a (-L)‖ ≤ R⁻¹ := by
    apply tail hR
    intro t ht
    rcases mem_uIcc.mp ht with e | e
    · trop [hn, norm_mono hl.le (le_neg.mpr e.2)]
    · trop [ha', norm_mono (neg_nonneg.mpr ha) (neg_le_neg e.2)]
  have y : ‖mass L b‖ ≤ R⁻¹ := by
    apply tail hR
    intro t ht
    rcases mem_uIcc.mp ht with e | e
    · trop [hn, norm_mono hl.le e.1]
    · trop [hb', norm_mono hb e.1]
  rw [← stitch a (-L) b, ← stitch (-L) L b, add_sub_assoc, add_sub_cancel_left]
  trop [x, y]

/-- Detect the cubic profile at a large negative scale. -/
theorem test {a} (ha : a ≤ 0) (hn : 1 < ‖a‖) (x : 𝓡) (hx : x ∈ Icc (a + a) a) :
    ‖a‖⁻¹ ^ 6 ≤ ‖pulse x ^ 2‖ := by
  have p := hx.2.trans ha
  have e : ‖x‖ = ‖a‖ := by
    trop [norm_mono (neg_nonneg.mpr ha) (neg_le_neg hx.2),
      norm_mono (neg_nonneg.mpr p) (neg_le_neg hx.1)]
  have t := neg (pack_mem _) (pack_neg p)
  have u : ‖pulse x‖ = ‖pack x - -1‖ ^ 3 :=
    cubic tuned (pack_mem _) (by trop [t, norm_h x, e, hn])
  trop [u, t, norm_h x, e, hn]

open Filter Topology in
/-- Mass has norm one. By sharpness near -1 the contribution
from [2a,a] already has norm ≥ x⁻⁵ for a negative with ‖a‖ = x > 1;
now send x down to one. -/
theorem weight {L} (hl : 0 < L) (hn : 1 < ‖L‖) :
    ‖mass (-L) L‖ = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using tail (a := -L) (b := L) zero_lt_one (fun _ _ => le_max_left ..)
  have t : Tendsto (fun x : ℝ => x⁻¹ ^ 5) (𝓝[>] 1) (𝓝 1) := by
    have c : ContinuousAt (fun x : ℝ => x⁻¹ ^ 5) 1 :=
      (continuousAt_id.inv₀ (by norm_num)).pow 5
    simpa [ContinuousWithinAt] using c.continuousWithinAt (s := Ioi 1)
  apply le_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT hn] with x hx
  obtain ⟨z, hz⟩ := exists_norm_col_eq (zero_lt_one.trans hx.1)
  let a := -|z|
  have p : a ≤ 0 := neg_nonpos.mpr (abs_nonneg z)
  have e : ‖a‖ = x := by rw [show a = -|z| from rfl, norm_neg, norm_abs_eq_norm, hz]
  have b : -L ≤ a + a := neg_le.mpr (col_lt hl.le (by trop [e, hx.2])).le
  have d := (pulse_ni.pow 2).norm_intervalIntegral_rect (fun _ _ => sq_nonneg _) b (by linarith)
    (p.trans hl.le) (test p (e.symm ▸ hx.1))
  rw [show a - (a + a) = -a by ring] at d
  exact le_trans (by trop [e, hx.1]) d

end Profile

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
