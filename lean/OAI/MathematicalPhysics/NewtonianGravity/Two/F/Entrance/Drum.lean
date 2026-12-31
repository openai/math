module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade

import OAI.MathematicalPhysics.NewtonianGravity.Two.Path
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor
import OAI.MathematicalPhysics.NewtonianGravity.Taylor
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance

open Ul Pair Filter
open scoped Gauge Close Topology ContDiff FastNormed

/-! ## Changing units of a twisted ellipse -/

namespace Change

variable (e : Ellipse) (s : ℝ)

/-- Multiply centers by s (return to physical units).
We also adjust the coordinate in the normal form. -/
def data : Ellipse where
  leg u := (e.leg u).rescale s
  X u v := s • e.X u (s⁻¹ • v)
  E u v := e.E u (s⁻¹ • v)
  θ := e.θ
  φ := e.φ
  a u := s⁻¹^2 * e.a u
  b u := s⁻¹^2 * e.b u

lemma gen : (data e s).gen = fun u => s⁻¹^2 • e.gen u := by
  funext u
  simp only [Ellipse.gen, data, smul_add, mul_smul]

variable {e s}

lemma scale (hs : s ≠ 0) (x : Pair) :
    portScale (d := 3) s⁻¹ ((s • x, 0), 0) = ((x, 0), 0) := by
  unfold portScale
  vector [hs]

lemma plane (hs : s ≠ 0) (u : ℝ) (x : Pair) :
    (data e s).plane u (s • x) = s • e.plane u x := by
  simp only [Ellipse.plane, data, Cross.rescale, scale hs]; rfl

lemma error (hs : s ≠ 0) {u : ℝ} {v : Pair}
    (h : DifferentiableAt ℝ (e.leg u) ((e.X u (s⁻¹ • v), 0), 0)) :
    (data e s).normalError u v = e.normalError u (s⁻¹ • v) := by
  have r : Ellipse.rad (s⁻¹ • v) = Ellipse.rad v * s⁻¹^2 := by
    unfold Ellipse.rad
    vector
  unfold Ellipse.normalError Ellipse.normal
  rw [gen, r, mul_smul, map_smul]
  dsimp only [data]
  rw [Cross.block_rescale hs (by rwa [scale hs]), scale hs]

lemma valid (he : e.Valid) (hs : s ≠ 0)
    (hd : ∀ᶠ z : ℝ × Pair in 𝓝 (1, 0),
      DifferentiableAt ℝ (e.leg z.1) ((e.X z.1 z.2, 0), 0)) :
    (data e s).Valid := by
  have ht : Tendsto (fun z : ℝ × Pair => (z.1, s⁻¹ • z.2)) (𝓝 (1, 0)) (𝓝 (1, 0)) := by
    have h : ContDiffAt ℝ ∞ (fun z : ℝ × Pair => (z.1, s⁻¹ • z.2)) (1, 0) := by cd
    simpa only [smul_zero] using h.continuousAt.tendsto
  refine ⟨?_, ?_, ?_, ?_, he.angle, he.phase, ?_, he.spin,
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs)) he.twist, ?_, ?_⟩
  · filter_upwards [ht.eventually he.chart] with z h
    dsimp only [data]; cd [h]
  · filter_upwards [ht.eventually he.frame] with z h
    dsimp only [data]; cd [h]
  · convert he.detX using 1
    congr 1
    refine ContinuousLinearMap.ext fun v => ?_
    dsimp only [data]
    fd [he.chart.self_of_nhds]
    · vector [hs]
    · rw [smul_zero]
  · simpa only [data, smul_zero] using he.detE
  · rw [gen]
    exact he.coef.mono fun _ h => by cd [h]
  · filter_upwards [he.planar] with u h y
    refine ((h (s⁻¹ • y)).const_smul_left s).congr (fun t => ?_) (fun _ => rfl)
    rw [Pi.smul_apply, smul_comm t, smul_sub, map_smul, ← plane hs]
    rfl
  · rw [nhds_prod_eq] at hd
    filter_upwards [he.normal, hd.curry] with u h hu y
    refine (h (s⁻¹ • y)).congr' ?_ (EventuallyEq.refl ..)
    have ht' : Tendsto (fun t : ℝ => s⁻¹ • t • y) (𝓝 0) (𝓝 0) := by
      have h : ContDiffAt ℝ ∞ (fun t : ℝ => s⁻¹ • t • y) 0 := by cd
      simpa only [zero_smul, smul_zero] using h.continuousAt.tendsto
    exact (ht'.eventually hu).mono fun t ht => by dsimp only; rw [smul_comm t, error hs ht]

theorem physical {T : Setup} (h : Twisted T) :
    ∃ e : Ellipse, e.Valid ∧ T.Realizes e.leg (𝓝 (1, (e.X 1 0, 0), 0)) ∧ ‖e.X 1 0‖ < T.r := by
  obtain ⟨e, he, h, hb⟩ := h
  have hc : ContDiffAt ℝ ∞ (fun z : ℝ × Pair =>
      ((z.1, (e.X z.1 z.2, 0), 0) : ℝ × Dock)) (1, 0) := by cd [he.chart.self_of_nhds]
  refine ⟨data e T.σ, valid he h.ne ((hc.continuousAt.tendsto.eventually h.eventually).mono
    fun _ hz => hz.passes.diff), ?_, ?_⟩
  · have eq : portScale (d := 3) T.σ ((e.X 1 0, 0), 0) = ((T.σ • e.X 1 0, 0), 0) := by
      unfold portScale; vector
    simpa only [data, smul_zero, eq] using h.physical
  · simpa only [data, smul_zero]

end Change

/-! ## Setup of the repetition -/

@[expose] public section

abbrev Stage := ℝ × Dock

variable [World]

@[ultra] def num : Ul (ℕ → ℝ) := std Nat.cast

/-- Setup. The Clock gives a large K and we use its gauge at height log K.
The scale `step`, denoted δ, has size K^(-1/16). We arrange N = δ^(-4)
iterations exactly. Mesh parameters η have orders δ^24, δ^36.
The twisted constituent e has been converted to physical units. -/
structure Drum where
  T : Setup
  ok : T.Good
  e : Ellipse
  fine : e.Valid
  physical : T.Realizes e.leg (𝓝 (1, (e.X 1 0, 0), 0))
  inside : ‖e.X 1 0‖ < T.r
  c : Clock
  step : Ul ℝ
  size : step ≍⟦c.l⟧ c.sl (1/16)
  N : Ul ℕ
  count : num N = (step^4)⁻¹
  η : Ul Pair
  mesh : UMesh η
  norm : un η ≼⟦c.l⟧ c.sl 1.5
  fst : η.fst ≍⟦c.l⟧ c.sl 1.5
  snd : η.snd ≍⟦c.l⟧ c.sl (1.5 * 1.5)

namespace Drum

theorem setup {T : Setup} (hT : T.Good) (h : Twisted T) (c : Clock) :
    ∃ d : Drum, d.T = T ∧ d.c = c := by
  obtain ⟨e, he, hp, hb⟩ := Change.physical h
  obtain ⟨η, hm, hu, hf, hs⟩ := mesh_at c.sl_small (q := 1.5) (by norm_num)
  let l := c.sl (-1/16)
  obtain ⟨n, hn⟩ : ∃ n, |num n - l| ≤ 1 := by
    transfer [show 0 < l from c.sl.pos _]
    intro h
    rename_i i
    refine ⟨⌈l.rep i⌉₊, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil _))]
    exact sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one h.le).le
  have hmagn : num n ≍⟦c.l⟧ c.sl (-1/16) := by
    have he : num n - l ≼⟦c.l⟧ 1 := c.l.of_abs_le (by rwa [abs_one])
    vgrade c.sl_small [he] unfolding [l]
  refine ⟨⟨T, hT, e, he, hp, hb, c, (num n)⁻¹, ?_, n^4, ?_, η, hm, hu, hf, hs⟩, rfl, rfl⟩
  · vgrade c.sl_small [hmagn]
  · transfer; rw [Nat.cast_pow, inv_pow, inv_inv]

/-! ## The fixed constituent passage and the normal form -/

scoped infixr:73 " ⋆ " => uclm

variable (d : Drum)

local notation "g" => d.c.l
local notation "δ" => d.step
local notation "ν" => (δ^4 : Ul ℝ)
local notation "ρ" => (δ^3 : Ul ℝ)
local notation "ζ" => (δ^9 : Ul ℝ)
local notation "β" => (δ^20 : Ul ℝ)

/-- The crossed passage to be repeated. -/
@[ultra] def ride := std (fun z : Stage => d.e.leg z.1 z.2)

@[ultra] def X := std (fun z : ℝ × Pair => d.e.X z.1 z.2)

@[ultra] def E := std (fun z : ℝ × Pair => d.e.E z.1 z.2)

@[ultra] def gen := std d.e.gen

/-- The fixed planar point of the constituent. -/
@[ultra] def star := std (d.e.X 1 0)

/-- Reference argument of the constituent. -/
@[ultra] def pier := Leg.atZero (1 : Ul ℝ) d.star

/-- Reference argument for X and E. -/
@[ultra] def pole : Ul (ℝ × Pair) := pair 1 0

@[ultra] def C := std (fderiv ℝ (d.e.X 1) 0)

@[ultra] def D := std (d.e.E 1 0)

@[ultra] def G := std (d.e.gen 1)

/-- Partial of X in spin. -/
@[ultra] def sway := std (fderiv ℝ (fun z : ℝ × Pair => d.e.X z.1 z.2) (1, 0) (1, 0))

@[ultra] def rad (v : Ul Pair) := uarea v (std J ⋆ v)

lemma constant_bounds :
    un d.star ≼⟦g⟧ 1 ∧ un d.C ≼⟦g⟧ 1 ∧ un d.D ≼⟦g⟧ 1 ∧
    un (uadj d.C) ≼⟦g⟧ 1 ∧ un (uadj d.D) ≼⟦g⟧ 1 ∧
    un d.G ≼⟦g⟧ 1 ∧ un d.sway ≼⟦g⟧ 1 := by
  vgrade [] unfolding [star, C, D, G, sway, uadj]

/-- Grade at the power scale; recognize fixed constants automatically. -/
scoped syntax "weigh " term:max " [" term,* "]" (" [" ident,* "]")? : tactic

macro_rules
| `(tactic| weigh $d [$hs,*] $[[$fs,*]]?) => do
  let hs := hs.getElems
  let fs := (fs.getD {}).getElems
  `(tactic| vgrade (($d).c.sl_small) [(($d).size), (($d).constant_bounds), $[$hs],*]
      unfolding [$[$fs],*])

lemma posN : 0 < d.N := by
  have h : num d.N ≠ 0 := by weigh d [d.count]
  transfer [h]
  exact fun h => Nat.pos_of_ne_zero (fun e => h (e ▸ Nat.cast_zero))

lemma num_bound {i} (hi : i ≤ d.N) : num i ≼⟦g⟧ ν⁻¹ := by
  rw [← d.count]
  exact (g).of_le (by transfer; exact Nat.cast_nonneg _) (by transfer [hi]; exact Nat.cast_le.mpr)

lemma detC : udet d.C = 1 := by transfer; exact d.fine.detX

lemma detD : udet d.D = 1 := by transfer; exact d.fine.detE

lemma Xpole : d.X pole = d.star := by transfer; rfl

lemma Epole : d.E pole = d.D := by transfer; rfl

lemma std_pole : pole = std (1, 0) := by transfer; rfl

lemma std_pier : d.pier = std (1, (d.e.X 1 0, 0), 0) := by transfer; rfl

lemma goodX : Good g ⊤ d.X pole 1 := by
  rw [std_pole]
  exact Good.std d.fine.chart.self_of_nhds

lemma goodE : Good g ⊤ d.E pole 1 := by
  rw [std_pole]
  exact Good.std d.fine.frame.self_of_nhds

lemma goodG : Good g ⊤ d.gen 1 1 := by
  exact Good.std d.fine.coef.self_of_nhds

lemma goodRide : Good g ⊤ d.ride d.pier 1 := by
  rw [d.std_pier]
  exact Good.std d.physical.contDiffAt

lemma dx (t) (v) :
    ud d.X pole (pair t v) = t • d.sway + d.C ⋆ v := by
  transfer
  fd rhs [d.fine.chart.self_of_nhds]
  vector

@[ultra] def block (u : Ul ℝ) (x : Ul Pair) := std d.e.normal u x

lemma planarity {u x} (h : Leg.atZero u x ≈⟦g⟧ d.pier) :
    (d.ride (Leg.atZero u x)).fst.snd = 0 := by
  rw [d.std_pier] at h
  transfer [lift_near h d.physical.eventually]
  exact fun r => r.passes.planar_iff.mp rfl

lemma dnormal {u x} (h : Leg.atZero u x ≈⟦g⟧ d.pier) (k : Ul Pair) :
    (ud d.ride (Leg.atZero u x) (pair 0 (pair (pair 0 k) 0))).fst.snd =
      d.block u x ⋆ k := by
  transfer [(d.goodRide h).cont 1 le_top]
  intro hs
  rename_i i
  change _ = ((d.e.leg (u.rep i)).block _ (0, k.rep i)).2
  rw [Cross.block_apply]
  fd rhs [hs]

/-! ## Cubic estimates from the Taylor normal form -/

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {err : ℝ → Pair → V}

/-- Little-oh of second order along each line tells us the order-two Taylor polynomial
on the line vanishes. Transfer this identity, then use coarse Taylor. -/
private lemma cubic
    (he : ContDiffAt ℝ ∞ (Function.uncurry err) (1, 0))
    (ho : ∀ᶠ u in 𝓝 1, ∀ v, (fun t : ℝ => err u (t • v)) =o[𝓝 0] (fun t => t^2))
    {u v} (hu : u ≈⟦g⟧ 1) (hv : un v ≼⟦g⟧ 1)
    {y} (hy : y = std (Function.uncurry err) (pair u (ρ • v))) :
    un y ≼⟦g⟧ ζ := by
  rw [hy]
  have herr : Good g ⊤ (std (Function.uncurry err)) pole 1 := by
    rw [std_pole]; exact Good.std he
  have hj : Good g ⊤ (fun t : Ul ℝ => std (Function.uncurry err) (pair u (t • v))) 0 1 := by
    ujet! [herr] <;> vgrade [hu, hv] unfolding [pole]
  have hol := lift_near (a := (1 : ℝ)) hu ho
  have hz : utaylor 2 (fun t : Ul ℝ => std (Function.uncurry err) (pair u (t • v))) 0 ρ = 0 := by
    transfer [hj.ucont.cont 2 le_top, hol]
    intro hc h
    refine congrFun ((taylor_eq_iff hc IsPoly.zero).mpr ?_) _
    rename_i i
    simpa only [Function.uncurry, zero_add, Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
      using h (v.rep i)
  have h := hj.taylor (v := ρ) 2 le_top (by weigh d [])
  rw [hz, sub_zero, zero_add, show 2 + 1 = (3 : ℕ) from rfl] at h
  exact h.trans (by weigh d [])
end

@[ultra] def Rone (u : Ul ℝ) := std rot (std d.e.θ u)
@[ultra] def Sone (u : Ul ℝ) := std rot (std d.e.φ u)

lemma plane_error {u v} (hu : u ≈⟦g⟧ 1) (hv : un v ≼⟦g⟧ 1) :
    un ((d.ride (Leg.atZero u (d.X (pair u (ρ • v))))).fst.fst -
      d.X (pair u (d.Rone u ⋆ (ρ • v)))) ≼⟦g⟧ ζ := by
  let err (u : ℝ) (v : Pair) :=
    d.e.plane u (d.e.X u v) - d.e.X u (rot (d.e.θ u) v)
  have he : ContDiffAt ℝ ∞ (Function.uncurry err) (1, 0) := by
    unfold err Ellipse.plane
    cd [d.physical.contDiffAt, d.fine.chart.self_of_nhds, d.fine.angle.self_of_nhds,
      contDiff_rot (n := ∞)]
    rw [map_zero]
  exact cubic d he d.fine.planar hu hv (by transfer; rfl)

lemma block_error {u v} (hu : u ≈⟦g⟧ 1) (hv : un v ≼⟦g⟧ 1) :
    un (d.block u (d.X (pair u (ρ • v))) * d.E (pair u (ρ • v)) -
      d.E (pair u (d.Rone u ⋆ (ρ • v))) *
        (d.Sone u * (1 + rad (ρ • v) • d.gen u))) ≼⟦g⟧ ζ := by
  have he : ContDiffAt ℝ ∞ (Function.uncurry d.e.normalError) (1, 0) := by
    unfold Ellipse.normalError Ellipse.normal Ellipse.rad
    have hb := Cross.contDiffAt_block_joint (m := ∞) d.physical.contDiffAt (by decide)
    cd [hb, d.fine.chart.self_of_nhds, d.fine.angle.self_of_nhds,
      d.fine.frame.self_of_nhds, d.fine.phase.self_of_nhds, d.fine.coef.self_of_nhds,
      contDiff_rot (n := ∞)]
    rw [map_zero]
  exact cubic d he d.fine.normal hu hv (by transfer; rfl)

/-! ## Rotations over the iteration -/

/-- Spin at rescaled argument. -/
@[ultra] def u (t : Ul ℝ) := 1 + ν*t

@[ultra] def turn (a : ℝ → ℝ) (i : Ul ℕ) (t : Ul ℝ) :=
  std rot (num i * std a (d.u t))

/-- Rotation after i steps, planar and normal. -/
@[ultra] def R := d.turn d.e.θ
@[ultra] def S := d.turn d.e.φ

lemma goodU : Good g ⊤ d.u 0 1 := by
  unfold u; ujet! <;> weigh d []

lemma nearU {t : Ul ℝ} (ht : t ≼⟦g⟧ 1) : d.u t ≈⟦g⟧ 1 := by
  weigh d [ht] [u]

private lemma turn_zero (a t) : d.turn a 0 t = 1 := by
  transfer; rw [Nat.cast_zero, zero_mul, rot_zero]

lemma Rzero (t) : d.R 0 t = 1 := d.turn_zero ..

lemma Szero (t) : d.S 0 t = 1 := d.turn_zero ..

private lemma turn_succ (a i t) :
    d.turn a (i+1) t = std rot (std a (d.u t)) * d.turn a i t := by
  transfer; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, rot_add]

lemma Rsucc (i t) : d.R (i+1) t = d.Rone (d.u t) * d.R i t := d.turn_succ ..

lemma Ssucc (i t) : d.S (i+1) t = d.Sone (d.u t) * d.S i t := d.turn_succ ..

private lemma rot_bound (v : Ul ℝ) : un (std rot v) ≼⟦⊥⟧ 1 := by
  have hh : un (std rot v) ≤ 2 := by transfer; exact norm_rot_le _
  trop [hh]

lemma sc_bounds (i t) :
    un (d.R i t) ≼⟦⊥⟧ 1 ∧ un (d.S i t) ≼⟦⊥⟧ 1 := ⟨rot_bound _, rot_bound _⟩

lemma bdR (i t) : un (d.R i t) ≼⟦g⟧ 1 := (d.sc_bounds i t).1.mono bot_le

lemma bdS (i t) : un (d.S i t) ≼⟦g⟧ 1 := (d.sc_bounds i t).2.mono bot_le

lemma detR (i t) : udet (d.R i t) = 1 := udet_rot _

lemma detS (i t) : udet (d.S i t) = 1 := udet_rot _

lemma comm (i t) :
    d.gen (d.u t) * d.S i t = d.S i t * d.gen (d.u t) := by
  transfer
  unfold Ellipse.gen
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, J_rot_comm]

lemma radial (i t v) : rad (ρ • (d.R i t ⋆ v)) = ρ^2 * rad v := by
  transfer
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_apply_pair, J_rot_comm, mul_apply_pair, area_map, det_rot, one_mul, sq, mul_assoc]

/-- The spin was zoomed in by N, so the varying part of the accumulated
rotation angle is a unit-bounded jet (by smooth interpolation). -/
private lemma good_turn {a : ℝ → ℝ} (ha : ContDiffAt ℝ ∞ a 1) {i} (hi : i ≤ d.N) :
    Good g ⊤ (d.turn a i) 0 1 := by
  have h : Good g ⊤ (std a) 1 1 := Good.std ha
  have hj : Good g ⊤ (fun t => std a (d.u t) - std a 1) 0 1 := by
    ujet! [d.goodU, h]
    · vgrade [] unfolding [u]
    · exact h.jets.val
  have hs : Good g ⊤ (fun t => std a (d.u t) - std a 1) 0 ν := by
    refine hj.improve d.c.sl_small (-1) (by weigh d []) (fun t ht => ?_)
    exact (h.lip le_top (d.nearU (by vgrade [ht]))).trans (by weigh d [ht] [u])
  let shift (t) := num i * (std a (d.u t) - std a 1)
  have hs' : Good g ⊤ shift 0 1 :=
    ((Good.const _).mul hs).mono (by weigh d [d.num_bound hi])
  let A := std rot (num i * std a 1)
  have hA : un A ≼⟦g⟧ 1 := (rot_bound _).mono bot_le
  have hr : Good g ⊤ (std rot) (shift 0) 1 := by
    simp only [shift, u, mul_zero, add_zero, sub_self]
    exact Good.std (a := 0) contDiff_rot.contDiffAt
  have e : d.turn a i = fun t =>
      (std (ContinuousLinearMap.mul ℝ End) ⋆ A) ⋆ std rot (shift t) := by
    funext t
    have hsum : num i * std a (d.u t) = num i * std a 1 + shift t := by
      vgrade [] unfolding [shift]
    rw [turn, hsum]
    unfold A
    transfer
    exact rot_add ..
  rw [e]
  ujet! [hr, hs']
  vgrade [hA]

lemma goodR {i} (hi : i ≤ d.N) : Good g ⊤ (d.R i) 0 1 :=
  d.good_turn d.fine.angle.self_of_nhds hi

lemma goodS {i} (hi : i ≤ d.N) : Good g ⊤ (d.S i) 0 1 :=
  d.good_turn d.fine.phase.self_of_nhds hi

lemma dR :
    ud (d.R d.N) 0 1 =
      std (deriv d.e.θ 1) • (d.R d.N 0 * std J) := by
  have h : num d.N * ν = 1 := by weigh d [d.count]
  transfer [h]
  intro h
  have hd := (d.fine.angle.self_of_nhds.differentiableAt (by decide)).hasDerivAt
  fd lhs [hasDerivAt_rot, hd] <;> vector [h]

/-!
## One-step trajectory formulas

At time i (before leg i when i<N), use the rotating chart
`place` with state y, the pair of planar and normal chart arguments.
Bindings and deviations in spin and state are tiny; the one-step
estimates here already apply with rescaled arguments under unit bounds
at the power gauge.
-/

abbrev State := Pair × Pair

@[ultra] def point (i : Ul ℕ) (t : Ul ℝ) (y : Ul State) :=
  pair (d.u t) (ρ • (d.R i t ⋆ y.fst))

/-- The physical center. -/
@[ultra] def place (i : Ul ℕ) (t : Ul ℝ) (y : Ul State) : Ul State :=
  pair (d.X (d.point i t y))
    (ζ • (d.E (d.point i t y) ⋆ (d.S i t ⋆ y.snd)))

/-- Argument of the i-th constituent. -/
@[ultra] def embark (i : Ul ℕ) (t : Ul ℝ) (y : Ul State) (b : Ul Pair) : Ul Stage :=
  pair (d.u t) (pair (d.place i t y) (β • b))

/-- Entrance center sought. -/
@[ultra] def start (h : Ul State) :=
  pair (d.star + ρ • (d.C ⋆ h.fst)) (ζ • (d.D ⋆ h.snd))

section
variable (i : Ul ℕ) {t : Ul ℝ} {y : Ul State}
  (ht : t ≼⟦d.c.l⟧ 1) (hy : un y ≼⟦d.c.l⟧ 1)

include ht hy

private lemma dist_point : un (d.point i t y - pole) ≼⟦g⟧ ρ := by
  weigh d [ht, hy, d.bdR i t] [point, pole, u]

lemma near_point : d.point i t y ≈⟦g⟧ pole :=
  (d.dist_point i ht hy).trans_lt (by weigh d [])

private lemma E_point :
    un (d.E (d.point i t y) - d.D) ≼⟦g⟧ ρ := by
  rw [← d.Epole]
  exact (d.goodE.lip le_top (d.near_point i ht hy)).trans (by
    simpa only [one_mul] using d.dist_point i ht hy)

/-- Reading the chart, including the chart sway as spin varies. -/
lemma reading :
    un ((d.place i t y).fst -
        (d.star + ρ • (d.C ⋆ d.R i t ⋆ y.fst) + (ν*t) • d.sway)) ≼⟦g⟧ ρ^2 ∧
    un ((d.place i t y).snd - ζ • (d.D ⋆ d.S i t ⋆ y.snd)) ≼⟦g⟧ ζ*ρ := by
  constructor
  · have e : d.point i t y - pole = pair (ν*t) (ρ • (d.R i t ⋆ y.fst)) := by
      vgrade [] unfolding [point, u, pole]
    have hx := d.goodX.taylor_one_sub le_top (d.near_point i ht hy)
    rw [d.Xpole, e, d.dx] at hx
    unfold place
    rw [fst_pair]
    weigh d [hx, hy, ht, d.bdR i t]
  · weigh d [d.E_point i ht hy, hy, d.bdS i t] [place]

/-- Effect of a state update. -/
private lemma advance {w : Ul State} (hw : un w ≼⟦g⟧ 1) :
    un ((d.place i t (y + ν • w)).fst -
        ((d.place i t y).fst + (ν*ρ) • (d.C ⋆ d.R i t ⋆ w.fst))) ≼⟦g⟧ δ^10 ∧
    un ((d.place i t (y + ν • w)).snd -
        ((d.place i t y).snd + (ν*ζ) • (d.D ⋆ d.S i t ⋆ w.snd))) ≼⟦g⟧ δ^16 := by
  have p := d.near_point i ht hy
  have e : d.point i t (y + ν • w) - d.point i t y =
      pair 0 ((ν*ρ) • (d.R i t ⋆ w.fst)) := by
    vgrade [] unfolding [point]
  have near : d.point i t (y + ν • w) ≈⟦g⟧ d.point i t y := by
    rw [e]; weigh d [hw, d.bdR i t]
  simp only [place, fst_pair, snd_pair]
  constructor
  · have hx := (d.goodX.shift p).taylor_one_sub le_top near
    rw [e] at hx
    have hd := (d.goodX.fderiv (m := ⊤) le_top).lip le_top p
    have dx := d.dx 0 (d.R i t ⋆ w.fst)
    unfold ud at dx
    weigh d [hw, d.bdR i t, d.dist_point i ht hy, hd, hx, dx] [ud]
  · have he := (d.goodE.shift p).lip le_top near
    rw [e] at he
    weigh d [d.E_point i ht hy, d.bdR i t, d.bdS i t, he, hy, hw]

private lemma place_size :
    (d.place i t y).fst ≈⟦g⟧ d.star ∧ un (d.place i t y).snd ≼⟦g⟧ ζ := by
  weigh d [d.reading i ht hy, ht, hy, d.bdR i t, d.bdS i t]

variable {b : Ul Pair} (hb : un b ≼⟦d.c.l⟧ 1)

include hb

lemma near_embark : d.embark i t y b ≈⟦g⟧ d.pier := by
  unfold embark
  rw [← pair_fst_snd (d.place i t y)]
  weigh d [d.place_size i ht hy, d.nearU ht, hb] [pier, Leg.atZero]

/-- Compare to the purely planar output and normal linearization. -/
private lemma spatial :
    let x := (d.place i t y).fst
    let p := Leg.atZero (d.u t) x
    let out := (d.ride (d.embark i t y b)).fst
    un (out.fst - (d.ride p).fst.fst) ≼⟦g⟧ ζ ∧
    un (out.snd - d.block (d.u t) x ⋆ (d.place i t y).snd) ≼⟦g⟧ ζ^2 := by
  intro x p
  have ps := d.place_size i ht hy
  have pn : p ≈⟦g⟧ d.pier := by
    weigh d [d.nearU ht, ps] [p, x, Leg.atZero, pier]
  have qn := d.near_embark i ht hy hb
  have e : d.embark i t y b - p = pair 0 (pair (pair 0 (d.place i t y).snd) (β • b)) := by
    vgrade [] unfolding [embark, p, x, place, Leg.atZero]
  have h := d.goodRide.shift pn
  have hr := h.taylor_one_sub le_top (qn.ntrans pn.nsymm)
  rw [e] at hr
  have hz : (d.ride p).fst.snd = 0 := d.planarity pn
  have he :
      (ud d.ride p (pair 0 (pair (pair 0 (d.place i t y).snd) 0))).fst.snd =
        d.block (d.u t) x ⋆ (d.place i t y).snd := d.dnormal pn _
  unfold ud at he
  intro out
  weigh d [hr, h.jets.fderiv_le le_top, ps, hb, hz, he] [out, ud]

/-- One-step defect with state fixed. The normal defect has a leading radial term. -/
private lemma turn_step :
    let out := (d.ride (d.embark i t y b)).fst
    un (out.fst - (d.place (i+1) t y).fst) ≼⟦g⟧ ζ ∧
    un (out.snd - ((d.place (i+1) t y).snd +
      (ζ*ρ^2 * rad y.fst) • (d.D ⋆ d.S (i+1) t ⋆ d.G ⋆ y.snd))) ≼⟦g⟧ ζ^2 := by
  have vu := d.nearU ht
  have hv : un (d.R i t ⋆ y.fst) ≼⟦g⟧ 1 := by weigh d [hy, d.bdR i t]
  have er :
      pair (d.u t) (d.Rone (d.u t) ⋆ (ρ • (d.R i t ⋆ y.fst))) = d.point (i+1) t y := by
    vgrade [d.Rsucc i t] unfolding [point]
  have hs := d.spatial i ht hy hb
  constructor
  · apply hs.1.ntrans
    have h := d.plane_error vu hv
    rw [er] at h
    simpa only [place, point, fst_pair] using h
  apply hs.2.ntrans
  have hb := d.block_error vu hv
  rw [er, d.radial, ← point] at hb
  simp only [place, fst_pair, snd_pair]
  have hg : un (d.gen (d.u t) - d.G) ≼⟦g⟧ ν := by
    rw [show d.G = d.gen 1 from by transfer; rfl]
    exact (d.goodG.lip le_top vu).trans (by weigh d [ht] [u])
  have bg : un (d.gen (d.u t)) ≼⟦g⟧ 1 := by weigh d [hg]
  weigh d [hb, hy, d.bdS i t, d.bdS (i+1) t, d.E_point (i+1) ht hy,
    bg, hg.nsymm, d.comm i t, (d.Ssucc i t).symm] [rad, uarea]

end

/-!
## Local residual for the boundary problem

At each i we match the center chart to a prescribed value (entrance at
i=0, previous step output at i+1), by the variation of the state update
unknown w. We formulate as `w = adjust ... w ...`, by scaling the matching
defect by the inverse of the leading linear effect of w.
-/

@[ultra] def gain (i : Ul ℕ) : Ul ℝ :=
  if i = 0 then ζ⁻¹ else (ν * ζ)⁻¹

/-- The argument r is prescribed minus chart (physical centers). -/
@[ultra] def adjust (i : Ul ℕ) (t : Ul ℝ) (w r : Ul State) : Ul State :=
  w + d.gain i • pair
    (δ^6 • (uadj (d.R i t) ⋆ uadj d.C ⋆ r.fst))
    (uadj (d.S i t) ⋆ uadj d.D ⋆ r.snd)

lemma match_of_adjust {i t w} {a b : Ul State} (he : w = d.adjust i t w (a-b)) :
    a = b := by
  have hm : d.gain i ≠ 0 := by unfold gain; split <;> weigh d []
  have h : pair
      (δ^6 • (uadj (d.R i t) ⋆ uadj d.C ⋆ (a-b).fst))
      (uadj (d.S i t) ⋆ uadj d.D ⋆ (a-b).snd) = 0 := by
    exact (smul_eq_zero_iff_right hm).mp (add_eq_left.mp he.symm)
  let readBack (p : Ul State) := pair
    ((δ^6)⁻¹ • (d.C ⋆ d.R i t ⋆ p.fst)) (d.D ⋆ d.S i t ⋆ p.snd)
  refine sub_eq_zero.mp ?_
  refine ((Eq.trans ?_ (congrArg readBack h)).trans (by weigh d [] [readBack]))
  apply upair_ext <;>
    weigh d [umul_adj_cancel d.detC, umul_adj_cancel d.detD,
      umul_adj_cancel (d.detR i t), umul_adj_cancel (d.detS i t)] [readBack]

/-- Leading signature of the entrance update. -/
@[ultra] def shift (t : Ul ℝ) :=
  (-(δ*t)) • (uadj d.C ⋆ d.sway)

/-- Leading signature of the normal update. -/
@[ultra] def twist (y : Ul State) :=
  (δ^2 * rad y.fst) • (d.G ⋆ y.snd)

lemma adjust_zero {t h w}
    (ht : t ≼⟦g⟧ 1) (hh : un h ≼⟦g⟧ 1) (hw : un w ≼⟦g⟧ 1) :
    let v := d.adjust 0 t w (d.start h - d.place 0 t (h+w))
    un (v.fst - d.shift t) ≼⟦g⟧ ρ ∧ un v.snd ≼⟦g⟧ ρ := by
  have hr := d.reading 0 ht (y := h+w) (by weigh d [hh, hw])
  simp only [adjust, d.Rzero, d.Szero, uadj_one, gain, ite_true]
  weigh d [hr, d.Rzero t, d.Szero t, uadj_mul_cancel d.detC, uadj_mul_cancel d.detD] [start, shift]

lemma adjust_step (i) {t y b w} (ht : t ≼⟦g⟧ 1) (hy : un y ≼⟦g⟧ 1)
    (hb : un b ≼⟦g⟧ 1) (hw : un w ≼⟦g⟧ 1) :
    let v := d.adjust (i+1) t w
      ((d.ride (d.embark i t y b)).fst - d.place (i+1) t (y + ν • w))
    un v.fst ≼⟦g⟧ δ^2 ∧ un (v.snd - d.twist y) ≼⟦g⟧ ρ := by
  have hs := d.turn_step i ht hy hb
  dsimp only at hs
  have hr := d.advance (i+1) ht hy hw
  have m : d.gain (i+1) = (ν * ζ)⁻¹ :=
    ite_eq_right (show i+1 ≠ 0 from by transfer; exact Nat.succ_ne_zero _)
  have ba :
      un (uadj (d.R (i+1) t)) ≼⟦g⟧ 1 ∧ un (uadj (d.S (i+1) t)) ≼⟦g⟧ 1 := by
    vgrade [d.bdR (i+1) t, d.bdS (i+1) t] unfolding [uadj]
  intro v
  weigh d [hs, hr, m, ba, uadj_mul_cancel d.detC, uadj_mul_cancel d.detD,
    uadj_mul_cancel (d.detR (i+1) t), uadj_mul_cancel (d.detS (i+1) t)] [v, adjust, twist]

/-! ## Smoothness in scaled arguments -/

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x : Ul V} {i : Ul ℕ} {t : Ul V → Ul ℝ} {y : Ul V → Ul State}

lemma good_start (hy : Good g ⊤ y x 1) :
    Good g ⊤ (fun z => d.start (y z)) x 1 := by
  unfold start; ujet! [hy] <;> weigh d []

lemma good_place (hi : i ≤ d.N) (ht : Good g ⊤ t x 1) (ht0 : t x = 0)
    (hy : Good g ⊤ y x 1) :
    Good g ⊤ (fun z => d.place i (t z) (y z)) x 1 := by
  have hp : Good g ⊤ (fun z => d.point i (t z) (y z)) x 1 := by
    unfold point
    ujet! [d.goodU, d.goodR hi, ht, hy] <;> weigh d [ht0]
  have np := d.near_point i ht.val.nreal hy.val
  unfold place
  ujet! [hp, d.goodX.shift np, d.goodE.shift np, d.goodS hi, ht, hy] <;> weigh d [ht0]

lemma rough_adjust (hi : i ≤ d.N) (ht : Good g ⊤ t x 1) (ht0 : t x = 0)
    (hy : Good g ⊤ y x 1) {r : Ul V → Ul State} (hr : Good g ⊤ r x 1) :
    Good g ⊤ (fun z => d.adjust i (t z) (y z) (r z)) x β⁻¹ := by
  unfold adjust
  refine (hy.mono (by weigh d [])).add
    (((Good.const _).smul (v := 1) ?_).mono ?_)
  · unfold uadj
    ujet! [d.goodR hi, d.goodS hi, ht, hr] <;> weigh d [ht0]
  · unfold gain
    split <;> weigh d []

end

end Drum
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance
