module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct.Register
public import OAI.NumberTheory.Langlands.TailTest
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pulse

/-!
# Alphabet activation in a physical system

For `mixed:activate`, including necessity, even at sector evaluations
and restrictions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith EN Meters Digit

/-- Companion to a suffix certificate, for testing the band length.

* `x l`: initial state on band length `l` in [0,b]
* `y u`: target tail
* `d t`: diagonal anchor line
* `a`, `b`: log sizes of two letters
-/
structure Bearings {X : Type*} [MetricSpace X] (x y d : ℝ → X) (h w a b : ℝ) : Prop where
  head (l) : l ∈ Set.Icc 0 b → ∀ t, dist (x l) (d t) ^ 2 =
    dist (x l) (d 0) ^ 2 + (t^2 * w * (a + b) - 2 * t * w * h * l)
  tail (u t : ℝ) : dist (y u) (d t) ^ 2 = (h - t)^2 * (w * a) + (u - t)^2 * (w * b)

namespace Bearings
variable {X : Type*} [MetricSpace X] {x y d r : ℝ → X} {h w a b : ℝ} (g : Bearings x y d h w a b)

include g

theorem map {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Isometry f) :
    Bearings (f ∘ x) (f ∘ y) (f ∘ d) h w a b where
  head := by simpa [hf.dist_eq] using g.head
  tail := by simpa [hf.dist_eq] using g.tail

omit g in
private theorem slope {m c : ℝ} (h : ∀ t, m * t ≤ c) : m = 0 := by
  by_contra hm
  have k := h ((c + 1) / m)
  rw [mul_div_cancel₀ _ hm] at k
  linarith

/-- Necessity: the length-coordinate computation of the paper,
via the distances to the diagonal anchor line. -/
theorem necessary [CAT0 X] [CompleteSpace X] (s : Suffix r y (x a) h (w * b) 0)
    (hh : 0 < h) (hw : 0 < w) {l : ℝ} (hl : l ∈ Set.Icc 0 b)
    (heat : (titsEnd r).ray (x l) h = y h) :
    l = a := by
  have hp : 0 ≤ h := hh.le
  have ht := le_add_of_nonneg_right (a := h) hp
  have e : (titsEnd r).ray (x l) (h+h) = y (h+h) := by
    rw [← Tits.ray_ray _ _ hp hp, heat, ← s.heat hp le_rfl,
      Tits.ray_ray _ _ hp hp, s.heat (hp.trans ht) ht]
  have i := ((titsEnd r).isGeoRay (x l)).interp_zero hp ht
  rw [Tits.ray_zero, heat, e, show h / (h+h) = 1/2 by field_simp; ring] at i
  have m : IsComparisonPoint (x l) (y (h+h)) (1/2) (y h) :=
    i ▸ comparison_interp _ _ (by norm_num) (by norm_num)
  have z : (w * h) * (l-a) = 0 := by
    apply slope (c := dist (x l) (d 0) ^ 2 / 2 + w * h^2 * (b - a/2) -
      dist (x l) (y (h+h)) ^ 2 / 4)
    intro t
    have k := m (d t)
    rw [g.head _ hl, g.tail, g.tail] at k
    linear_combination k
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_pos hw hh).ne')

end Bearings

namespace Horizon
variable {K : LabelKit} {R : Arith} [HaveSys] {u v : R.Place}
  {F : Regs K.groupoid R} (D : Horizon u F) {A : Lab K}

structure BearingsTest (x y d : ℝ → State D.loc A) (h w a b : ℝ) : Prop where
  reg_x (l) : D.reg (x l)
  reg_y (t) : D.reg (y t)
  reg_d (t) : D.reg (d t)
  loc : Bearings x y d h w a b
  fiber (e) : Bearings (D.eval e ∘ x) (D.eval e ∘ y) (D.eval e ∘ d) h w a b

namespace BearingsTest
variable {D} {x y d : ℝ → State D.loc A} {h w a b : ℝ} (g : D.BearingsTest x y d h w a b)
include g

theorem rep : Bearings (D.rep.app ∘ x) (D.rep.app ∘ y) (D.rep.app ∘ d) h w a b :=
  g.loc.map (isometry_iff_dist_eq.mpr fun _ _ => by simp [Print.dist_eq])

theorem image (e) :
    Bearings ((D.image e).app ∘ D.eval e ∘ x) ((D.image e).app ∘ D.eval e ∘ y)
      ((D.image e).app ∘ D.eval e ∘ d) h w a b :=
  (g.fiber e).map (isometry_iff_dist_eq.mpr fun _ _ => by simp [Print.dist_eq])

theorem sector [GroupingEval R] [SystemGrouping R] (f : v.SectorOf u) (hD : D.Valid) :
    Bearings (D.part v ∘ x) (D.part v ∘ y) (D.part v ∘ d) h w a b := by
  have avg {z z' : State D.loc A} (hz : D.reg z) (hz' : D.reg z') :
      LMS.Average v.law (dist (D.part v z) (D.part v z') ^ 2)
        (fun e => dist (D.eval (e.expand u) z) (D.eval (e.expand u) z') ^ 2) := by
    simpa [hD.layer hz,hD.layer hz'] using hD.dist_sector f z z'
  constructor
  · intro l hl t
    exact (avg (g.reg_x _) (g.reg_d _)).eq
      ((avg (g.reg_x _) (g.reg_d 0)).add (.const _))
      (Filter.Eventually.of_forall fun _ => (g.fiber _).head l hl t)
  · intro z t
    exact (avg (g.reg_y _) (g.reg_d _)).eq (.const _)
      (Filter.Eventually.of_forall fun _ => (g.fiber _).tail z t)

end BearingsTest
end Horizon

namespace Portable.Correct
variable {p : Nat.Primes}

private theorem rate_prime {G : Geo finiteKit} {w : ℝ} (hw : HasRate G w) :
    rate G (primeLab p).lab = w * logP p := by
  rw [hw]
  change w * Real.log (Nat.card (ZMod p)) = _
  rw [Nat.card_eq_fintype_card,ZMod.card]

variable [PeriodAPI]

private theorem bearings_of_valid {G : Geo finiteKit} {w : ℝ}
    {M : PhysicalModel p G} (m : M.Valid w) (L : Lab finiteKit)
    (f : L → ZMod p) (x h : ℝ) :
    Bearings
      (fun l => push (back L (primeLab p) f)
        (0 ⊗ₑ M.read (primeLab p) (pulse p x l h)))
      (fun t => anchor _ L h ⊗ₑ anchor _ (primeLab p).lab t)
      (anchor _ _)
      h w (Real.log (Nat.card L)) (logP p) where
  head l hl t := by
    let : PPower p (primeLab p) := (inferInstance : PPower p (ZMod p))
    have v : (physical p (ZMod p)).valid (pulse p x l h) := pulse_valid hl.1 hl.2
    have c := pulse_cost (x := x) (h := h) hl.1 hl.2
    rw [anchor_zero,dist_anchor_sq,lon_push,lon_tens,lon_zero,
      (m.laws (primeLab p)).lon v,rate_prod,rate_prime m.hasRate,m.hasRate]
    erw [c]
    ring
  tail u t := by
    rw [anchor_prod,dist_tens_sq,dist_anchor,dist_anchor]
    simp only [mul_pow,Real.sq_sqrt (rate_nonneg ..),sq_abs]
    rw [rate_prime m.hasRate,m.hasRate]

variable {B : Base} [HaveSun] [Full B.R] [EvalRank] {T : PlaceTower}
    {P : Portable B T}

/-- Activation (and bearings for checking necessity of band length)
in the arithmetic metric spaces. Use `SuffixTest` and `BearingsTest`
methods: rep (integrated), image (evaluated), sector (on any
one component place of the prime). -/
theorem activation (ok : P.Correct) (w : PosReal) (L : Lab finiteKit) (hL : 2 ≤ Nat.card L)
    (f : L → ZMod p) (hf : Function.Injective f)
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    let a := Real.log (Nat.card L)
    let D := P.states w p
    let z l := push (back L (primeLab p) f)
      (0 ⊗ₑ (P.model w p).read (primeLab p) (pulse p x l h))
    let y t := anchor D.loc L h ⊗ₑ anchor _ (primeLab p).lab t
    D.SuffixTest (fun _ => True) (fun t => 0 ⊗ₑ anchor _ (primeLab p).lab t)
      y (z a) h (w * logP p) 0 ∧
    D.BearingsTest z y (anchor _ _) h w a (logP p) := by
  have H := ok.states w p
  have g := H.good
  have m := ok.digits w p
  constructor
  · refine .snd H (g.reg_push _ (g.reg_tens (g.reg_zero _) (m.regular ..)))
      (g.reg_warm _ (g.reg_zero _)) (g.reg_zero _) ?_
    intro e _
    rw [g.eval_zero,lon_zero,g.eval_push _ _ (g.reg_tens (g.reg_zero _) (m.regular ..)),
      g.eval_tens _ (g.reg_zero _) (m.regular ..),anchor,g.eval_warm _ _ (g.reg_zero _),
      g.eval_zero,m.eval]
    exact ⟨rate_prime (m.modelAt e).hasRate,rfl,fun t ht => ok.activates_at w e L hL f hf x h t hh ht⟩
  · refine ⟨fun _ => g.reg_push _ (g.reg_tens (g.reg_zero _) (m.regular ..)),
      fun _ => g.reg_tens (g.reg_warm _ (g.reg_zero _)) (g.reg_warm _ (g.reg_zero _)),
      fun _ => g.reg_warm _ (g.reg_zero _),
      bearings_of_valid m.model L f x h, fun e => ?_⟩
    simp only [Function.comp_def,anchor,
      g.eval_push e _ (g.reg_tens (g.reg_zero _) (m.regular ..)),
      g.eval_tens e (g.reg_zero _) (m.regular ..),m.eval,
      g.eval_tens e (g.reg_warm _ (g.reg_zero _)) (g.reg_warm _ (g.reg_zero _)),
      g.eval_warm e _ (g.reg_zero _),g.eval_zero]
    exact bearings_of_valid (m.modelAt e) L f x h

end Portable.Correct
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence

