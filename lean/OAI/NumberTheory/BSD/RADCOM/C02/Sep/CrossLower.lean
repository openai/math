module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Routes
public import OAI.NumberTheory.HeckeWeil.Prism.Wire
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Opposite pairs lower bound

Interpolate a crossing pair with a change of orientation of one
wire, so that at midpoint that wire is routed identically on the
two branches. Up to bounded costs (tag bookkeeping), the midpoint
thus reduces to the remaining wire, and the other endpoint to a
wire of squared alphabet size. Wire API gives both values up to
lower order.

Here work with any routes with the prescribed views.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open OAI.NumberTheory.HeckeWeil T
open Prism (WireAPI)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Real Filter Topology
open MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section

variable (f : Fare)

/-- First route transverse, second center. -/
@[expose] public def dest (i : Bool) : Plane := if i then 0 else f.z

private def single (A : Type) [Finite A] : Gen ℚ A :=
  Gen.concat ∅ (fun i => Gen.wire ℚ A (f.dest i))

private lemma halfGauss (a : ℝ) (ha : 0 ≤ a) :
    (∫ z : ℝ, (a * z)⁺ ∂gaussianReal 0 1) = a * (√(2 * π))⁻¹ := by
  have h : (∫ z in Set.Ioi (0 : ℝ), z * exp (-(2:ℝ)⁻¹ * z ^ 2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    rw [integral_mul_cexp_neg_mul_sq (by norm_num)]
    norm_num
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc
    _ = ∫ z : ℝ, (Set.Ioi (0:ℝ)).indicator
        (fun z => a * (√(2 * π))⁻¹ * (z * exp (-(2:ℝ)⁻¹ * z ^ 2))) z := by
          congr 1
          funext z
          by_cases hz : z ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hz, posPart_of_nonneg (mul_nonneg ha (le_of_lt hz))]
            simp [gaussianPDFReal]
            ring_nf
          · rw [Set.indicator_of_notMem hz,
              posPart_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hz)), smul_zero]
    _ = _ := by rw [integral_indicator measurableSet_Ioi, integral_const_mul, h, mul_one]

private lemma wire [WireAPI] :
    ∃ C : ℝ, ∀ (A : Type) [Finite A] [Nonempty A],
      |f.law.vol 1 (f.single A) -
        f.h * √(log (Nat.card A)) * (√(2 * π))⁻¹| ≤ C * log (2 + log (Nat.card A)) := by
  obtain ⟨C,_,h⟩ := Prism.WireAPI.vol_sub_call
  refine ⟨C * f.h, fun A _ _ => ?_⟩
  have hs : (fun i : Bool => if i then (Gen.wire ℚ A 0).shift (-0)
      else Gen.wire ℚ A f.z) = (fun i => Gen.wire ℚ A (f.dest i)) := by
    funext i
    cases i <;> simp [Gen.shift, Gen.wire, dest]
  specialize h A (t := Tariff.cold ℚ) not_false f.price one_pos f.z 0 0
  dsimp only at h
  simp only [hs, one_mul, mul_one, dist_zero_right, sub_zero, norm_zero, add_zero] at h
  rw [halfGauss _ (by positivity)] at h
  exact h

variable (A : Type) [Finite A]

private def one : Routes (f.single A) where
  x i a := ⟨i,a⟩
  col _ a b := by change (1 : Matrix A A ℚ) a b = _; exact Matrix.one_apply
  cover := by rintro _ ⟨i,a⟩ _; exact ⟨_,_,rfl⟩
  tag := ⟨0, fun _ _ _ _ h => (h (.inl rfl)).choose.symm⟩

private lemma oneView (i : Bool) :
    (f.one A).view i = View.atom (f.dest i) A :=
  View.ext fun _ _ _ => Gen.rel_sumView _ _ _ _ _ _

private lemma oneFlat : (f.one A).Flat := fun _ _ => rfl

private def half : Plane := (2:ℝ)⁻¹ • f.z

private def cloudSet : Finset Plane := {f.z, f.half}

private lemma mem_dest (i : Bool) : f.dest i ∈ insert 0 f.cloudSet := by
  cases i <;> simp [cloudSet, dest]

private lemma oneIn : (f.single A).In f.cloudSet :=
  Gen.in_concat (fun i => Gen.in_wire (f.mem_dest i)) (Finset.empty_subset _)

/-- Straight, crossed and midway routing as placements on one diagram. -/
private def path (b : Bool → Plane) : (Bool ⊕ Bool) → Plane :=
  Sum.elim f.dest b

private def mapView (A : Type) (i : Bool) : View (Bool ⊕ Bool) (A × A) :=
  (View.atom (.inl i) A).prod (View.atom (.inr i) A)

private lemma sepMV (A : Type) (i : Bool) : (mapView A i).Separates :=
  fun _ _ h => Prod.ext ((h (.inl i)).1 rfl) ((h (.inr i)).2 rfl)

private lemma tracksView (b : Bool → Plane) (i : Bool) :
    (Sketch.tracks (sepMV A) (f.path b)).view i =
      (View.atom (f.dest i) A).prod (View.atom (b i) A) := by
  rw [Sketch.view_tracks, mapView, View.map_prod, View.map_atom, View.map_atom]
  rfl

private lemma pathIn (b : Bool → Plane) (h : ∀ i, b i ∈ insert 0 f.cloudSet) :
    (Sketch.draw (sepMV A) (f.path b)).In f.cloudSet :=
  Sketch.in_draw _ (Sum.rec f.mem_dest h)

private lemma cross_compare [Law.VolRules] [Gen.GetsRules] [Nonempty A]
    {g : Gen ℚ (A × A)} (hg : g.In {f.z})
    (r : Routes g) (hr : r.Flat)
    (he : ∀ i, r.view i = (View.atom (f.dest i) A).prod (View.atom (f.dest (!i)) A)) :
    2 * f.law.vol 1 (f.single A) - f.law.vol 1 (f.single (A × A)) -
      4 * Routes.noise f.cloudSet ≤ f.law.vol 1 g := by
  have h1 := Routes.compare f (f.pathIn A (fun i => f.dest (!i)) (fun _ => f.mem_dest _))
    (hg.mono (by simp [cloudSet])) (Sketch.tracks _ _) r (fun _ _ => rfl) hr
    (by intro i; simp only [tracksView, he])
  have h2 := Routes.compare f (f.pathIn A f.dest f.mem_dest) (f.oneIn _)
    (Sketch.tracks _ _) _ (fun _ _ => rfl) (f.oneFlat _)
    (by intro i; rw [tracksView, oneView]; ext p ⟨a,b⟩ ⟨c,d⟩; simp [imp_and])
  have hm : f.half ∈ insert 0 f.cloudSet := by simp [cloudSet]
  have h3 := Routes.compare f ((f.oneIn _).prod (Gen.in_wire hm))
    (f.pathIn A (fun _ => f.half) (fun _ => hm))
    _ (Sketch.tracks _ _) ((f.oneFlat _).prodWire _ _) (fun _ _ => rfl)
    (by intro i; simp only [Routes.view_prodWire, oneView, tracksView])
  rw [Law.vol_prod _ _ (f.one A).full (Gen.full_wire ..), Law.vol_wire, add_zero] at h3
  have h4 := Sketch.midpoint (sepMV A) f (f.path (fun i => f.dest (!i)))
    (f.path f.dest) (f.path (fun _ => f.half)) (by
      rintro (i|i)
      · simp [path, ← add_smul]
        norm_num
      · cases i <;> simp [path, dest, half])
  linarith

private lemma log_lim (b : ℝ) (hb : 0 < b) :
    Tendsto (fun t => log (2 + b * t) / √t) atTop (𝓝 0) := by
  have h : Tendsto (fun t => log t / √t) atTop (𝓝 0) := by
    simp_rw [sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h' : Tendsto (fun t => log (2 / t + b) / √t) atTop (𝓝 0) :=
    (((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).log
      (by simpa using hb.ne')).div_atTop tendsto_sqrt_atTop
  rw [← add_zero (0:ℝ)]
  refine (h'.add h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← add_div, ← log_mul (by positivity) ht.ne', add_mul, div_mul_cancel₀ _ ht.ne']

private lemma slope : 0.22 < (2 - √2) * (√(2 * π))⁻¹ := by
  have h1 : √2 ≤ 1.42 := (sqrt_le_iff).mpr (by norm_num)
  have h2 : √(2 * π) ≤ 2.6 := (sqrt_le_iff).mpr (by constructor; norm_num; linarith [pi_lt_d2])
  rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  linarith

/-- Lower bound for large opposite wirings. -/
public lemma cross_lower [Law.VolRules] [Gen.GetsRules] [WireAPI] :
    ∀ᶠ t : ℝ in atTop, ∀ {R : Type} [Finite R] [Nonempty R], log (Nat.card R) = t →
    ∀ {g : Gen ℚ (R × R)}, g.In {f.z} →
    ∀ r : Routes g, r.Flat →
    (∀ i, r.view i = (View.atom (f.dest i) R).prod (View.atom (f.dest (!i)) R)) →
    0.22 * f.h * √t ≤ f.law.vol 1 g := by
  obtain ⟨C,hC⟩ := f.wire
  have h : Tendsto (fun t =>
      (2*C * log (2+t) + C * log (2+2*t) + 4 * Routes.noise f.cloudSet) / √t)
      atTop (𝓝 0) := by
    have h1 := log_lim 1 one_pos
    simp only [one_mul] at h1
    have h2 := log_lim 2 two_pos
    simp_rw [add_div, mul_div_assoc]
    simpa using ((h1.const_mul (2*C)).add (h2.const_mul C)).add
      (((tendsto_const_nhds (x := Routes.noise f.cloudSet)).div_atTop
        tendsto_sqrt_atTop).const_mul 4)
  filter_upwards [h.eventually (gt_mem_nhds
    (mul_pos f.pos (sub_pos.mpr slope))), eventually_gt_atTop 0]
    with t ht ht' R _ _ he g hg r hr hv
  refine le_trans ?_ (f.cross_compare R hg r hr hv)
  have hc : 0 < (Nat.card R : ℝ) := by exact_mod_cast Nat.card_pos
  have h1 := (abs_le.mp (hC R)).1
  have h2 := (abs_le.mp (hC (R × R))).2
  rw [he] at h1
  rw [Nat.card_prod, Nat.cast_mul, log_mul hc.ne' hc.ne', he, ← two_mul, sqrt_mul two_pos.le] at h2
  rw [div_lt_iff₀ (by positivity)] at ht
  linear_combination ht.le + 2*h1 + h2

end
end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
