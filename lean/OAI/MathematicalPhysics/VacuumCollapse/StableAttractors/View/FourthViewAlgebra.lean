module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.SubMul
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Algebra in powers

Parallel APIs:

* `Low`: operations at fixed order.
* `Band`: operations on all-orders estimates with slope and reserve.
* `Cap`: similarly with only slope given.
* `Null`: also with no slope given, but negligible.

The simple product rules (e.g., `Band.mul_left`) give the weight to
the right factor; the left lives on the bare view. See `SubMul` and
the bilinear lemmas for the more general rule. Also sets up
`est` (output argument: the growth exponent; thus e.g. the domain
should be given).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

open scoped Accelerate FastAdditive

public section

set_option autoImplicit false

open scoped Est
open Filter Topology

attribute [estimate f +d -b] Bd
attribute [estimate f +d +n -b] Low
attribute [estimate f +d +n +x -b] Band
attribute [estimate f +d +x] Cap
attribute [estimate f +d] Null
attribute [est_weaken] Bd.weaken Low.weaken Band.weaken Cap.weaken Null.restrict

variable {K : Scale}
variable {E F G H ι : Type} {d l r : View K E}
variable {n : ℕ} {x b c : ℝ} {f g : ℋ (E → F)}

lemma sub_all_of_bare (h : d.bare = d) : d.Sub (all K E) := by
  rw [← h]
  exact bare_sub_all

meta section
open Lean Lean.Elab.Tactic

/-- Fail quickly unless we have a `View.Sub` side condition without
metavariables. -/
scoped elab &"guard_view_sub" : tactic => do
  let t ← getMainTarget
  unless t.getAppFn.isConstOf ``Sub && !t.hasExprMVar do failure

macro_rules
  | `(tactic| est_side) =>
    `(tactic| (guard_view_sub; first | exact Sub.refl | exact sub_all_of_bare rfl))

end

lemma SubMul.left : d.SubMul d.bare d := /-impl-/
  fun _ hy => ⟨hy, hy, by simp only [bare, weigh, one_mul]; exact .refl⟩

lemma SubMul.flip (h : d.SubMul l r) : d.SubMul r l := /-impl-/ by
  intro y hy
  obtain ⟨hl, hr, h⟩ := h y hy
  exact ⟨hr, hl, h.congr (Ev.all (mul_comm ..))⟩

lemma SubMul.right : d.SubMul d d.bare := /-impl-/
  SubMul.left.flip

/-! ## Changing slope with order

`pitch n x m`: loss per derivative in a test up to order `m`, paying
only above order `n`, but averaged over the total order. Gives an exact
description of `Band`, by convexity. Useful for product and composition
estimates directly via the symbol calculus; recovers derivative reserves
without interpolation hypotheses.
-/

@[expose] noncomputable def pitch (n : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (((m - n : ℕ) : ℝ) / m) * max x 0

lemma pitch_nonneg (n : ℕ) (x : ℝ) (m : ℕ) : 0 ≤ pitch n x m := /-impl-/
  mul_nonneg (by positivity) (le_max_right ..)

lemma pitch_le (n : ℕ) (x : ℝ) (m : ℕ) : pitch n x m ≤ max x 0 := /-impl-/ by
  refine mul_le_of_le_one_left (le_max_right ..) ?_
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Nat.sub_le m n

-- begin internal

private lemma bill_pitch (m : ℕ) :
    m * pitch n x m = ((m - n : ℕ) : ℝ) * max x 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [pitch, ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hm)]

private lemma le_pitch {k m : ℕ} (h : k ≤ m) :
    ((k - n : ℕ) : ℝ) * max x 0 ≤ k * pitch n x m := by
  rcases le_or_gt k n with hk | hk
  · rw [Nat.sub_eq_zero_of_le hk, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (pitch_nonneg ..)
  unfold pitch
  rw [← mul_assoc, ← mul_div_assoc, Nat.cast_sub hk.le,
    Nat.cast_sub (hk.le.trans h)]
  refine mul_le_mul_of_nonneg_right ?_ (le_max_right ..)
  rw [le_div_iff₀ (by exact_mod_cast show 0 < m from by omega)]
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h) (Nat.cast_nonneg n)]

-- end internal

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Exact characterization by pointwise symbols with order-dependent pitch. -/
lemma band_iff_pitch :
    d.Band n x b f ↔
      ∀ (m : ℕ) (y : ℋ E), d.has y →
        K.g.Sym m f y (fun _ => K.val ^ pitch n x m) (d.w y * K.val ^ b) := /-impl-/ by
  refine ⟨fun h m => sym_iff_jet.mpr ⟨(h m).uc, fun w hw => ?_⟩,
    fun h => Band.intro ?_ ?_⟩
  · exact (h.jet w).mono (add_le_add le_rfl (le_pitch (by exact_mod_cast hw)))
  · intro y hy i _
    exact (h i y hy).uc i le_rfl
  · intro w
    simpa only [bill_pitch] using (sym_iff_jet.mp (h _)).2 w le_rfl

lemma Band.pitch_sym (h : d.Band n x b f) (m : ℕ) (y : ℋ E) (hy : d.has y) :
    K.g.Sym m f y (fun _ => K.val ^ pitch n x m) (d.w y * K.val ^ b) := /-impl-/
  band_iff_pitch.mp h m y hy

/-! ## Low -/

lemma Low.germ (h : d.Low n b f)
    (he : ∀ y : ℋ E, d.has y → Ev (f =ᶠ[𝓝 y] g)) :
    d.Low n b g := /-impl-/
  fun y hy => (h y hy).congr ((he y hy).mono fun e => e.symm)

lemma Low.congr (h : d.Low n b f) (he : Ev (f = g)) : d.Low n b g := /-impl-/
  h.germ fun _ _ => he.mono fun h => Filter.EventuallyEq.of_eq h

lemma Low.zero : d.Low n b (fun _ => (0 : F)) := /-impl-/
  fun _ _ => .zero

lemma Low.add (h : d.Low n b f) (h' : d.Low n b g) : d.Low n b (fun y => f y + g y) := /-impl-/
  fun y hy => (h y hy).add (h' y hy)

@[est] lemma Low.neg (h : d.Low n b f) : d.Low n b (fun y => -f y) := /-impl-/
  fun y hy => (h y hy).neg

lemma Low.sub (h : d.Low n b f) (h' : d.Low n b g) : d.Low n b (fun y => f y - g y) := /-impl-/
  fun y hy => (h y hy).sub (h' y hy)

@[est] lemma Low.sum {I : Type*} (s : Finset I) {a : ℋ (I → E → F)}
    (h : ∀ i ∈ s, d.Low n b (a i)) : d.Low n b (fun y => ∑ i ∈ s, a i y) := /-impl-/ by
  rw [← sum_fn₂]
  exact Finset.sum_induction _ (d.Low n b) (fun _ _ => Low.add) Low.zero h

@[est high] lemma Low.map (h : d.Low n b f) (L : F →L[ℝ] G) :
    d.Low n b (fun y => L (f y)) := /-impl-/
  fun y hy => (h y hy).clm L

lemma Low.prod {a : ℋ (E → G)} (h : d.Low n b f) (ha : d.Low n b a) :
    d.Low n b (fun y => (f y, a y)) := /-impl-/
  fun y hy => (h y hy).prodMk (ha y hy)

@[est] lemma Low.fst {a : ℋ (E → F × G)} (h : d.Low n b a) :
    d.Low n b (fun y => (a y).1) := /-impl-/
  h.map (.fst ℝ F G)

@[est] lemma Low.snd {a : ℋ (E → F × G)} (h : d.Low n b a) :
    d.Low n b (fun y => (a y).2) := /-impl-/
  h.map (.snd ℝ F G)

@[est low] lemma Low.eval {I : Type} [Fintype I] {a : ℋ (E → I → F)}
    (h : d.Low n b a) (i : ℋ I) : d.Low n b (fun y => a y i) := /-impl-/ by
  obtain ⟨j, hj⟩ := Ev.exists_const i
  refine (h.map (.proj j)).congr ?_
  evt [hj]
  rw [hj]
  rfl

@[est low] lemma Low.pi {I : Type} [Fintype I] {a : ℋ (I → E → F)}
    (h : ∀ i : I, d.Low n b (a i)) : d.Low n b (fun y i => a i y) := /-impl-/
  fun y hy => .pi fun i => h i y hy

@[est] lemma Low.star [StarAddMonoid F] [StarModule ℝ F] [NormedStarGroup F]
    (h : d.Low n b f) : d.Low n b (fun y => star (f y)) := /-impl-/
  h.map (starL' ℝ).toContinuousLinearMap

@[est] lemma Low.conj {a : ℋ (E → ℂ)} (h : d.Low n b a) :
    d.Low n b (fun y => (starRingEnd ℂ) (a y)) := /-impl-/
  h.star

@[est] lemma Low.re {a : ℋ (E → ℂ)} (h : d.Low n b a) :
    d.Low n b (fun y => (a y).re) := /-impl-/
  h.map Complex.reCLM

@[est] lemma Low.im {a : ℋ (E → ℂ)} (h : d.Low n b a) :
    d.Low n b (fun y => (a y).im) := /-impl-/
  h.map Complex.imCLM

@[est] lemma Low.complex {a : ℋ (E → ℝ)} (h : d.Low n b a) :
    d.Low n b (fun y => (a y : ℂ)) := /-impl-/
  h.map Complex.ofRealCLM

@[est] lemma Low.add_max (h : d.Low n b f) (h' : d.Low n c g) :
    d.Low n (max b c) (fun y => f y + g y) := /-impl-/
  (h.grow (le_max_left ..)).add (h'.grow (le_max_right ..))

@[est] lemma Low.sub_max (h : d.Low n b f) (h' : d.Low n c g) :
    d.Low n (max b c) (fun y => f y - g y) := /-impl-/
  (h.grow (le_max_left ..)).sub (h'.grow (le_max_right ..))

@[est] lemma Low.prod_max {a : ℋ (E → G)} (h : d.Low n b f) (ha : d.Low n c a) :
    d.Low n (max b c) (fun y => (f y, a y)) := /-impl-/
  (h.grow (le_max_left ..)).prod (ha.grow (le_max_right ..))

@[est 90] lemma Low.const {z : ℋ F} (hz : K.Bd c z) :
    (all K E).Low n c (fun _ => z) := /-impl-/
  low_all.mpr fun _ => .const hz.dom

-- begin internal

private lemma receipts {u v w : ℋ ℝ} (h : K.g.Dom (u * v) w) :
    K.g.Dom (u * K.val ^ b * (v * K.val ^ c)) (w * K.val ^ (b+c)) := by
  refine (h.mul_right _).congr ?_
  evt []
  rw [Real.rpow_add K.pos, mul_mul_mul_comm]

-- end internal

lemma Low.bilin (hf : l.Low n b f) {a : ℋ (E → G)}
    (ha : r.Low n c a) (L : F →L[ℝ] G →L[ℝ] H) (hd : d.SubMul l r) :
    d.Low n (b + c) (fun y => L (f y) (a y)) := /-impl-/ by
  intro y hy
  obtain ⟨hl, hr, h⟩ := hd y hy
  exact ((hf y hl).bilinear (ha y hr) L).mono (receipts h)

@[est] lemma Low.mul_left {a v : ℋ (E → A)}
    (hv : d.Low n c v) (ha : d.bare.Low n b a) :
    d.Low n (b + c) (fun y => a y * v y) := /-impl-/
  ha.bilin hv (.mul ℝ A) .left

lemma Low.mul_right {a v : ℋ (E → A)}
    (ha : d.Low n b a) (hv : d.bare.Low n c v) :
    d.Low n (b + c) (fun y => a y * v y) := /-impl-/
  ha.bilin hv (.mul ℝ A) .right

@[est] lemma Low.smul_left [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (hf : d.Low n c f) {a : ℋ (E → A)} (ha : d.bare.Low n b a) :
    d.Low n (b + c) (fun y => a y • f y) := /-impl-/
  ha.bilin hf (.lsmul ℝ A) .left

lemma Low.smul_right [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {a : ℋ (E → A)} (ha : d.Low n b a) (hf : d.bare.Low n c f) :
    d.Low n (b + c) (fun y => a y • f y) := /-impl-/
  ha.bilin hf (.lsmul ℝ A) .right

@[est low] lemma Low.apply (hf : d.Low n c f) {a : ℋ (E → F →L[ℝ] G)}
    (ha : d.bare.Low n b a) :
    d.Low n (b + c) (fun y => a y (f y)) := /-impl-/
  ha.bilin hf (.id ..) .left

lemma Low.const_smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (h : d.Low n b f) {z : ℋ A} (hz : K.Bd c z) :
    d.Low n (c + b) (fun y => z • f y) := /-impl-/
  h.smul_left (.restrict (.const hz) bare_sub_all)

lemma Low.const_mul {a : ℋ (E → A)} (h : d.Low n b a) {z : ℋ A}
    (hz : K.Bd c z) :
    d.Low n (c + b) (fun y => z * a y) := /-impl-/
  h.mul_left (.restrict (.const hz) bare_sub_all)

lemma Low.mul_const {a : ℋ (E → A)} (h : d.Low n b a) {z : ℋ A}
    (hz : K.Bd c z) :
    d.Low n (b + c) (fun y => a y * z) := /-impl-/
  h.mul_right (.restrict (.const hz) bare_sub_all)

@[est] lemma Low.map_var (h : d.Low n b f) {L : ℋ (F →L[ℝ] G)}
    (hl : K.Bd c L) : d.Low n (c + b) (fun y => L (f y)) := /-impl-/
  h.apply (.restrict (.const hl) bare_sub_all)

@[est low] lemma Low.hsum {I : Type*} {s : ℋ (Finset I)}
    (hs : K.Bd c (Nat.cast (R := ℝ) s.card)) {a : ℋ (I → E → F)}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → d.Low n b (a i)) :
    d.Low n (b + c) (fun y => ∑ i ∈ s, a i y) := /-impl-/ by
  have hu (y : ℋ E) (hy : d.has y) (k : ℕ) (hk : (k : ℕ∞) ≤ n) :
      Ev (∀ i ∈ s, CAt k (a i) y) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).uc y hy k hk
  rw [add_comm]
  refine Low.intro (fun y hy k hk => (hu y hy k hk).mono fun h => ContDiffAt.sum h)
    fun w hw y hy => ?_
  have e : Ev (∑ i ∈ s, pds w (a i) y = pds w (fun y => ∑ i ∈ s, a i y) y) := by
    -- Like pds_sum, but the index set is universe-polymorphic.
    evt [hu y hy _ (by exact_mod_cast hw)] with ok
    rw [← Finset.sum_fn]
    exact (map_sum_on (fun z => CAt w.length z y) (fun z => pds w z y)
      ContDiffAt.add contDiffAt_const (pds_add w) ok).symm
  refine ((Gauge.Dom.hsum_card (fun i hi => (h i hi).jet w hw y hy)).congr e).trans ?_
  refine (hs.dom.mul_right _).congr_right ?_
  evt []
  rw [Real.rpow_add K.pos, mul_left_comm]

@[est] lemma Low.pd (hf : d.Low (n+1) b f) (i : ι) : d.Low n b (pd i f) := /-impl-/ by
  intro y hy
  simpa using (hf y hy).pd (l := n) i (by simp)

@[est] lemma Low.pds (w : List ι) (hf : d.Low (n+w.length) b f) :
    d.Low n b (pds w f) := /-impl-/ by
  intro y hy
  simpa using (hf y hy).pds (l := n) w (by simp)

/-! ## Band -/

lemma Band.germ (h : d.Band n x b f)
    (he : ∀ y : ℋ E, d.has y → Ev (f =ᶠ[𝓝 y] g)) :
    d.Band n x b g := /-impl-/
  fun m => (h m).germ he

lemma Band.congr (h : d.Band n x b f) (he : Ev (f = g)) : d.Band n x b g := /-impl-/
  fun m => (h m).congr he

lemma Band.zero : d.Band n x b (fun _ => (0 : F)) := /-impl-/
  fun _ => .zero

lemma Band.add (h : d.Band n x b f) (h' : d.Band n x b g) :
    d.Band n x b (fun y => f y + g y) := /-impl-/
  fun m => (h m).add (h' m)

@[est] lemma Band.neg (h : d.Band n x b f) : d.Band n x b (fun y => -f y) := /-impl-/
  fun m => (h m).neg

lemma Band.sub (h : d.Band n x b f) (h' : d.Band n x b g) :
    d.Band n x b (fun y => f y - g y) := /-impl-/
  fun m => (h m).sub (h' m)

@[est] lemma Band.sum {I : Type*} (s : Finset I) {a : ℋ (I → E → F)}
    (h : ∀ i ∈ s, d.Band n x b (a i)) : d.Band n x b (fun y => ∑ i ∈ s, a i y) := /-impl-/
  fun m => .sum s (fun i hi => h i hi m)

@[est high] lemma Band.map (h : d.Band n x b f) (L : F →L[ℝ] G) :
    d.Band n x b (fun y => L (f y)) := /-impl-/
  fun m => (h m).map L

lemma Band.prod {a : ℋ (E → G)} (h : d.Band n x b f) (ha : d.Band n x b a) :
    d.Band n x b (fun y => (f y, a y)) := /-impl-/
  fun m => (h m).prod (ha m)

@[est] lemma Band.fst {a : ℋ (E → F × G)} (h : d.Band n x b a) :
    d.Band n x b (fun y => (a y).1) := /-impl-/
  fun m => (h m).fst

@[est] lemma Band.snd {a : ℋ (E → F × G)} (h : d.Band n x b a) :
    d.Band n x b (fun y => (a y).2) := /-impl-/
  fun m => (h m).snd

@[est low] lemma Band.eval {I : Type} [Fintype I] {a : ℋ (E → I → F)}
    (h : d.Band n x b a) (i : ℋ I) : d.Band n x b (fun y => a y i) := /-impl-/
  fun m => (h m).eval i

@[est low] lemma Band.pi {I : Type} [Fintype I] {a : ℋ (I → E → F)}
    (h : ∀ i : I, d.Band n x b (a i)) : d.Band n x b (fun y i => a i y) := /-impl-/
  fun m => .pi (fun i => h i m)

@[est] lemma Band.star [StarAddMonoid F] [StarModule ℝ F] [NormedStarGroup F]
    (h : d.Band n x b f) : d.Band n x b (fun y => star (f y)) := /-impl-/
  fun m => (h m).star

@[est] lemma Band.conj {a : ℋ (E → ℂ)} (h : d.Band n x b a) :
    d.Band n x b (fun y => (starRingEnd ℂ) (a y)) := /-impl-/
  fun m => (h m).conj

@[est] lemma Band.re {a : ℋ (E → ℂ)} (h : d.Band n x b a) :
    d.Band n x b (fun y => (a y).re) := /-impl-/
  fun m => (h m).re

@[est] lemma Band.im {a : ℋ (E → ℂ)} (h : d.Band n x b a) :
    d.Band n x b (fun y => (a y).im) := /-impl-/
  fun m => (h m).im

@[est] lemma Band.complex {a : ℋ (E → ℝ)} (h : d.Band n x b a) :
    d.Band n x b (fun y => (a y : ℂ)) := /-impl-/
  fun m => (h m).complex

@[est] lemma Band.add_max (h : d.Band n x b f) (h' : d.Band n x c g) :
    d.Band n x (max b c) (fun y => f y + g y) := /-impl-/
  (h.grow (le_max_left ..)).add (h'.grow (le_max_right ..))

@[est] lemma Band.sub_max (h : d.Band n x b f) (h' : d.Band n x c g) :
    d.Band n x (max b c) (fun y => f y - g y) := /-impl-/
  (h.grow (le_max_left ..)).sub (h'.grow (le_max_right ..))

@[est] lemma Band.prod_max {a : ℋ (E → G)} (h : d.Band n x b f) (ha : d.Band n x c a) :
    d.Band n x (max b c) (fun y => (f y, a y)) := /-impl-/
  (h.grow (le_max_left ..)).prod (ha.grow (le_max_right ..))

@[est 90] lemma Band.const {z : ℋ F} (hz : K.Bd c z) :
    (all K E).Band n x c (fun _ => z) := /-impl-/
  band_iff_pitch.mpr fun _ _ _ => .const <| hz.dom.congr_right (Ev.all (one_mul _).symm)

lemma Band.bilin (hf : l.Band n x b f) {a : ℋ (E → G)}
    (ha : r.Band n x c a) (L : F →L[ℝ] G →L[ℝ] H) (hd : d.SubMul l r) :
    d.Band n x (b + c) (fun y => L (f y) (a y)) := /-impl-/ by
  refine band_iff_pitch.mpr fun m y hy => ?_
  obtain ⟨hl, hr, h⟩ := hd y hy
  exact ((hf.pitch_sym m y hl).bilinear (ha.pitch_sym m y hr) L).mono (receipts h)

@[est] lemma Band.mul_left {a v : ℋ (E → A)}
    (hv : d.Band n x c v) (ha : d.bare.Band n x b a) :
    d.Band n x (b + c) (fun y => a y * v y) := /-impl-/
  ha.bilin hv (.mul ℝ A) .left

lemma Band.mul_right {a v : ℋ (E → A)}
    (ha : d.Band n x b a) (hv : d.bare.Band n x c v) :
    d.Band n x (b + c) (fun y => a y * v y) := /-impl-/
  ha.bilin hv (.mul ℝ A) .right

@[est] lemma Band.smul_left [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (hf : d.Band n x c f) {a : ℋ (E → A)} (ha : d.bare.Band n x b a) :
    d.Band n x (b + c) (fun y => a y • f y) := /-impl-/
  ha.bilin hf (.lsmul ℝ A) .left

lemma Band.smul_right [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {a : ℋ (E → A)} (ha : d.Band n x b a) (hf : d.bare.Band n x c f) :
    d.Band n x (b + c) (fun y => a y • f y) := /-impl-/
  ha.bilin hf (.lsmul ℝ A) .right

@[est low] lemma Band.apply (hf : d.Band n x c f) {a : ℋ (E → F →L[ℝ] G)}
    (ha : d.bare.Band n x b a) :
    d.Band n x (b + c) (fun y => a y (f y)) := /-impl-/
  ha.bilin hf (.id ..) .left

lemma Band.const_smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (h : d.Band n x b f) {z : ℋ A} (hz : K.Bd c z) :
    d.Band n x (c + b) (fun y => z • f y) := /-impl-/
  h.smul_left (.restrict (.const hz) bare_sub_all)

lemma Band.const_mul {a : ℋ (E → A)} (h : d.Band n x b a) {z : ℋ A}
    (hz : K.Bd c z) :
    d.Band n x (c + b) (fun y => z * a y) := /-impl-/
  h.mul_left (.restrict (.const hz) bare_sub_all)

lemma Band.mul_const {a : ℋ (E → A)} (h : d.Band n x b a) {z : ℋ A}
    (hz : K.Bd c z) :
    d.Band n x (b + c) (fun y => a y * z) := /-impl-/
  h.mul_right (.restrict (.const hz) bare_sub_all)

@[est] lemma Band.map_var (h : d.Band n x b f) {L : ℋ (F →L[ℝ] G)}
    (hl : K.Bd c L) : d.Band n x (c + b) (fun y => L (f y)) := /-impl-/
  h.apply (.restrict (.const hl) bare_sub_all)

@[est low] lemma Band.hsum {I : Type*} {s : ℋ (Finset I)}
    (hs : K.Bd c (Nat.cast (R := ℝ) s.card)) {a : ℋ (I → E → F)}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → d.Band n x b (a i)) :
    d.Band n x (b + c) (fun y => ∑ i ∈ s, a i y) := /-impl-/ by
  intro m
  rw [add_right_comm]
  exact .hsum hs (fun i hi => h i hi m)

lemma Band.pd_free (hf : d.Band (n+1) x b f) (i : ι) : d.Band n x b (StableAttractors.pd i f) := /-impl-/ by
  intro m
  simpa only [Nat.add_sub_add_right] using (hf _).pd (n := m) i

lemma Band.pds_free (w : List ι) (hf : d.Band (n+w.length) x b f) :
    d.Band n x b (StableAttractors.pds w f) := /-impl-/ by
  intro m
  simpa only [Nat.add_sub_add_right] using (hf _).pds (n := m) w

@[est] lemma Band.pd (hf : d.Band n x b f) (i : ι) :
    d.Band n x (b + max x 0) (StableAttractors.pd i f) := /-impl-/ by
  simpa only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul] using
    (hf.trade (n+1)).pd_free i

@[est] lemma Band.pds (hf : d.Band n x b f) (w : List ι) :
    d.Band n x (b + w.length * max x 0) (StableAttractors.pds w f) := /-impl-/ by
  simpa only [Nat.add_sub_cancel_left] using (hf.trade (n+w.length)).pds_free w

/-! ## Cap -/

lemma Cap.germ (h : d.Cap x f)
    (he : ∀ y : ℋ E, d.has y → Ev (f =ᶠ[𝓝 y] g)) :
    d.Cap x g := /-impl-/
  h.elim fun _ h => (h.germ he).cap

lemma Cap.congr (h : d.Cap x f) (he : Ev (f = g)) : d.Cap x g := /-impl-/
  h.elim fun _ h => (h.congr he).cap

@[est] lemma Cap.zero : d.Cap x (fun _ => (0 : F)) := /-impl-/
  ⟨0, .zero⟩

@[est] lemma Cap.add (h : d.Cap x f) (h' : d.Cap x g) : d.Cap x (fun y => f y + g y) := /-impl-/
  h.elim fun _ h => h'.elim fun _ h' => (h.add_max h').cap

@[est] lemma Cap.neg (h : d.Cap x f) : d.Cap x (fun y => -f y) := /-impl-/
  h.elim fun _ h => h.neg.cap

@[est] lemma Cap.sub (h : d.Cap x f) (h' : d.Cap x g) : d.Cap x (fun y => f y - g y) := /-impl-/
  h.elim fun _ h => h'.elim fun _ h' => (h.sub_max h').cap

@[est] lemma Cap.sum {I : Type*} (s : Finset I) {a : ℋ (I → E → F)}
    (h : ∀ i ∈ s, d.Cap x (a i)) : d.Cap x (fun y => ∑ i ∈ s, a i y) := /-impl-/ by
  rw [← sum_fn₂]
  exact Finset.sum_induction _ (d.Cap x) (fun _ _ => Cap.add) Cap.zero h

@[est high] lemma Cap.map (h : d.Cap x f) (L : F →L[ℝ] G) :
    d.Cap x (fun y => L (f y)) := /-impl-/
  h.elim fun _ h => (h.map L).cap

@[est] lemma Cap.prod {a : ℋ (E → G)} (h : d.Cap x f) (ha : d.Cap x a) :
    d.Cap x (fun y => (f y, a y)) := /-impl-/
  h.elim fun _ h => ha.elim fun _ h' => (h.prod_max h').cap

@[est] lemma Cap.fst {a : ℋ (E → F × G)} (h : d.Cap x a) :
    d.Cap x (fun y => (a y).1) := /-impl-/
  h.elim fun _ h => h.fst.cap

@[est] lemma Cap.snd {a : ℋ (E → F × G)} (h : d.Cap x a) :
    d.Cap x (fun y => (a y).2) := /-impl-/
  h.elim fun _ h => h.snd.cap

@[est low] lemma Cap.eval {I : Type} [Fintype I] {a : ℋ (E → I → F)}
    (h : d.Cap x a) (i : ℋ I) : d.Cap x (fun y => a y i) := /-impl-/
  h.elim fun _ h => (h.eval i).cap

@[est low] lemma Cap.pi {I : Type} [Fintype I] {a : ℋ (I → E → F)}
    (h : ∀ i : I, d.Cap x (a i)) : d.Cap x (fun y i => a i y) := /-impl-/ by
  choose b h using h
  obtain ⟨c, hc⟩ := (Set.finite_range b).bddAbove
  exact ⟨c, .pi (fun i => (h i).grow (hc (Set.mem_range_self i)))⟩

@[est] lemma Cap.star [StarAddMonoid F] [StarModule ℝ F] [NormedStarGroup F]
    (h : d.Cap x f) : d.Cap x (fun y => star (f y)) := /-impl-/
  h.elim fun _ h => h.star.cap

@[est] lemma Cap.conj {a : ℋ (E → ℂ)} (h : d.Cap x a) :
    d.Cap x (fun y => (starRingEnd ℂ) (a y)) := /-impl-/
  h.elim fun _ h => h.conj.cap

@[est] lemma Cap.re {a : ℋ (E → ℂ)} (h : d.Cap x a) :
    d.Cap x (fun y => (a y).re) := /-impl-/
  h.elim fun _ h => h.re.cap

@[est] lemma Cap.im {a : ℋ (E → ℂ)} (h : d.Cap x a) :
    d.Cap x (fun y => (a y).im) := /-impl-/
  h.elim fun _ h => h.im.cap

@[est] lemma Cap.complex {a : ℋ (E → ℝ)} (h : d.Cap x a) :
    d.Cap x (fun y => (a y : ℂ)) := /-impl-/
  h.elim fun _ h => h.complex.cap

@[est 90] lemma Cap.const {z : ℋ F} (hz : K.Modt z) :
    (all K E).Cap x (fun _ => z) := /-impl-/
  hz.elim fun c hz => ⟨c, .const hz⟩

lemma Cap.bilin (hf : l.Cap x f) {a : ℋ (E → G)}
    (ha : r.Cap x a) (L : F →L[ℝ] G →L[ℝ] H) (hd : d.SubMul l r) :
    d.Cap x (fun y => L (f y) (a y)) := /-impl-/
  hf.elim fun _ hf => ha.elim fun _ ha => (hf.bilin ha L hd).cap

@[est] lemma Cap.mul_left {a v : ℋ (E → A)}
    (hv : d.Cap x v) (ha : d.bare.Cap x a) :
    d.Cap x (fun y => a y * v y) := /-impl-/
  ha.bilin hv (.mul ℝ A) .left

lemma Cap.mul_right {a v : ℋ (E → A)}
    (ha : d.Cap x a) (hv : d.bare.Cap x v) :
    d.Cap x (fun y => a y * v y) := /-impl-/
  ha.bilin hv (.mul ℝ A) .right

@[est] lemma Cap.smul_left [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (hf : d.Cap x f) {a : ℋ (E → A)} (ha : d.bare.Cap x a) :
    d.Cap x (fun y => a y • f y) := /-impl-/
  ha.bilin hf (.lsmul ℝ A) .left

lemma Cap.smul_right [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {a : ℋ (E → A)} (ha : d.Cap x a) (hf : d.bare.Cap x f) :
    d.Cap x (fun y => a y • f y) := /-impl-/
  ha.bilin hf (.lsmul ℝ A) .right

@[est low] lemma Cap.apply (hf : d.Cap x f) {a : ℋ (E → F →L[ℝ] G)}
    (ha : d.bare.Cap x a) :
    d.Cap x (fun y => a y (f y)) := /-impl-/
  ha.bilin hf (.id ..) .left

lemma Cap.const_smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (h : d.Cap x f) {z : ℋ A} (hz : K.Modt z) :
    d.Cap x (fun y => z • f y) := /-impl-/
  h.smul_left (.restrict (.const hz) bare_sub_all)

lemma Cap.const_mul {a : ℋ (E → A)} (h : d.Cap x a) {z : ℋ A}
    (hz : K.Modt z) :
    d.Cap x (fun y => z * a y) := /-impl-/
  h.mul_left (.restrict (.const hz) bare_sub_all)

lemma Cap.mul_const {a : ℋ (E → A)} (h : d.Cap x a) {z : ℋ A}
    (hz : K.Modt z) :
    d.Cap x (fun y => a y * z) := /-impl-/
  h.mul_right (.restrict (.const hz) bare_sub_all)

@[est] lemma Cap.map_var (h : d.Cap x f) {L : ℋ (F →L[ℝ] G)}
    (hl : K.Modt L) : d.Cap x (fun y => L (f y)) := /-impl-/
  h.apply (.restrict (.const hl) bare_sub_all)

@[est] lemma Cap.pd (hf : d.Cap x f) (i : ι) : d.Cap x (pd i f) := /-impl-/
  hf.elim fun _ h => (h.pd i).cap

@[est] lemma Cap.pds (hf : d.Cap x f) (w : List ι) : d.Cap x (pds w f) := /-impl-/
  hf.elim fun _ h => (h.pds w).cap

/-! ## Null -/

lemma Null.germ (h : d.Null f)
    (he : ∀ y : ℋ E, d.has y → Ev (f =ᶠ[𝓝 y] g)) :
    d.Null g := /-impl-/
  fun m e => (h m e).germ he

lemma Null.congr (h : d.Null f) (he : Ev (f = g)) : d.Null g := /-impl-/
  fun m e => (h m e).congr he

@[est] lemma Null.zero : d.Null (fun _ => (0 : F)) := /-impl-/
  fun _ _ => .zero

@[est] lemma Null.add (h : d.Null f) (h' : d.Null g) : d.Null (fun y => f y + g y) := /-impl-/
  fun m e => (h m e).add (h' m e)

@[est] lemma Null.neg (h : d.Null f) : d.Null (fun y => -f y) := /-impl-/
  fun m e => (h m e).neg

@[est] lemma Null.sub (h : d.Null f) (h' : d.Null g) : d.Null (fun y => f y - g y) := /-impl-/
  fun m e => (h m e).sub (h' m e)

@[est] lemma Null.sum {I : Type*} (s : Finset I) {a : ℋ (I → E → F)}
    (h : ∀ i ∈ s, d.Null (a i)) : d.Null (fun y => ∑ i ∈ s, a i y) := /-impl-/
  fun m e => .sum s (fun i hi => h i hi m e)

@[est high] lemma Null.map (h : d.Null f) (L : F →L[ℝ] G) :
    d.Null (fun y => L (f y)) := /-impl-/
  fun m e => (h m e).map L

@[est] lemma Null.prod {a : ℋ (E → G)} (h : d.Null f) (ha : d.Null a) :
    d.Null (fun y => (f y, a y)) := /-impl-/
  fun m e => (h m e).prod (ha m e)

@[est] lemma Null.fst {a : ℋ (E → F × G)} (h : d.Null a) :
    d.Null (fun y => (a y).1) := /-impl-/
  fun m e => (h m e).fst

@[est] lemma Null.snd {a : ℋ (E → F × G)} (h : d.Null a) :
    d.Null (fun y => (a y).2) := /-impl-/
  fun m e => (h m e).snd

@[est low] lemma Null.eval {I : Type} [Fintype I] {a : ℋ (E → I → F)}
    (h : d.Null a) (i : ℋ I) : d.Null (fun y => a y i) := /-impl-/
  fun m e => (h m e).eval i

@[est low] lemma Null.pi {I : Type} [Fintype I] {a : ℋ (I → E → F)}
    (h : ∀ i : I, d.Null (a i)) : d.Null (fun y i => a i y) := /-impl-/
  fun m e => .pi (fun i => h i m e)

@[est] lemma Null.star [StarAddMonoid F] [StarModule ℝ F] [NormedStarGroup F]
    (h : d.Null f) : d.Null (fun y => star (f y)) := /-impl-/
  fun m e => (h m e).star

@[est] lemma Null.conj {a : ℋ (E → ℂ)} (h : d.Null a) :
    d.Null (fun y => (starRingEnd ℂ) (a y)) := /-impl-/
  fun m e => (h m e).conj

@[est] lemma Null.re {a : ℋ (E → ℂ)} (h : d.Null a) :
    d.Null (fun y => (a y).re) := /-impl-/
  fun m e => (h m e).re

@[est] lemma Null.im {a : ℋ (E → ℂ)} (h : d.Null a) :
    d.Null (fun y => (a y).im) := /-impl-/
  fun m e => (h m e).im

@[est] lemma Null.complex {a : ℋ (E → ℝ)} (h : d.Null a) :
    d.Null (fun y => (a y : ℂ)) := /-impl-/
  fun m e => (h m e).complex

@[est low] lemma Null.hsum {I : Type*} {s : ℋ (Finset I)}
    (hs : K.Modt (Nat.cast (R := ℝ) s.card)) {a : ℋ (I → E → F)}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → d.Null (a i)) :
    d.Null (fun y => ∑ i ∈ s, a i y) := /-impl-/ by
  obtain ⟨c, hc⟩ := hs
  intro n b
  simpa only [sub_add_cancel] using Low.hsum hc (fun i hi => h i hi n (b-c))

@[est] lemma Null.pd (hf : d.Null f) (i : ι) : d.Null (pd i f) := /-impl-/
  fun _ _ => (hf _ _).pd i

@[est] lemma Null.pds (hf : d.Null f) (w : List ι) : d.Null (pds w f) := /-impl-/
  fun _ _ => (hf _ _).pds w

lemma Null.bilin (hf : l.Null f) {a : ℋ (E → G)} (ha : r.Cap x a)
    (L : F →L[ℝ] G →L[ℝ] H) (hd : d.SubMul l r) :
    d.Null (fun y => L (f y) (a y)) := /-impl-/ by
  obtain ⟨c, ha⟩ := ha
  refine (null_iff_band 0 x).mpr fun b => ?_
  simpa only [sub_add_cancel] using (hf.band (b := b-c)).bilin ha L hd

lemma Null.mul_left {a v : ℋ (E → A)}
    (hv : d.Null v) (ha : d.bare.Cap x a) :
    d.Null (fun y => a y * v y) := /-impl-/
  hv.bilin ha (ContinuousLinearMap.mul ℝ A).flip .right

lemma Null.mul_right {a v : ℋ (E → A)}
    (ha : d.Null a) (hv : d.bare.Cap x v) :
    d.Null (fun y => a y * v y) := /-impl-/
  ha.bilin hv (.mul ℝ A) .right

lemma Null.smul_left [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (hf : d.Null f) {a : ℋ (E → A)} (ha : d.bare.Cap x a) :
    d.Null (fun y => a y • f y) := /-impl-/
  hf.bilin ha (ContinuousLinearMap.lsmul ℝ A).flip .right

lemma Null.smul_right [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {a : ℋ (E → A)} (ha : d.Null a) (hf : d.bare.Cap x f) :
    d.Null (fun y => a y • f y) := /-impl-/
  ha.bilin hf (.lsmul ℝ A) .right

lemma Null.const_smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (h : d.Null f) {z : ℋ A} (hz : K.Modt z) :
    d.Null (fun y => z • f y) := /-impl-/
  h.smul_left (x := 0) (.restrict (.const hz) bare_sub_all)

lemma Null.const_mul {a : ℋ (E → A)} (h : d.Null a) {z : ℋ A}
    (hz : K.Modt z) :
    d.Null (fun y => z * a y) := /-impl-/
  h.mul_left (x := 0) (.restrict (.const hz) bare_sub_all)

lemma Null.mul_const {a : ℋ (E → A)} (h : d.Null a) {z : ℋ A}
    (hz : K.Modt z) :
    d.Null (fun y => a y * z) := /-impl-/
  h.mul_right (x := 0) (.restrict (.const hz) bare_sub_all)

@[est] lemma Null.map_var (h : d.Null f) {L : ℋ (F →L[ℝ] G)}
    (hl : K.Modt L) : d.Null (fun y => L (f y)) := /-impl-/
  h.bilin ((Cap.const (x := 0) hl).restrict bare_sub_all)
    (ContinuousLinearMap.flip (.id ..)) .right

/-! ## Differences -/

lemma Low.sub_symm (h : d.Low n b (f - g)) : d.Low n b (g - f) := /-impl-/
  h.neg.congr (by evt []; ext; exact neg_sub ..)

lemma Low.sub_trans {t : ℋ (E → F)}
    (h : d.Low n b (f - g)) (k : d.Low n b (g - t)) : d.Low n b (f - t) := /-impl-/
  (h.add k).congr (by evt []; ext; exact sub_add_sub_cancel ..)

lemma Low.of_sub (h : d.Low n b f) (k : d.Low n b (g - f)) : d.Low n b g := /-impl-/
  (k.add h).congr (by evt []; ext; exact sub_add_cancel ..)

lemma Null.symm (h : d.Null (f - g)) : d.Null (g - f) := /-impl-/
  fun m e => (h m e).sub_symm

lemma Null.trans {t : ℋ (E → F)}
    (h : d.Null (f - g)) (h' : d.Null (g - t)) : d.Null (f - t) := /-impl-/
  fun m e => (h m e).sub_trans (h' m e)

lemma Band.add_null (h : d.Band n x b f) (h' : d.Null g) :
    d.Band n x b (f + g) := /-impl-/
  h.add h'.band

lemma Low.of_null (h : d.Low n b f) (h' : d.Null (f - g)) : d.Low n b g := /-impl-/
  h.of_sub (h'.symm _ _)

lemma Band.of_null (h : d.Band n x b f) (h' : d.Null (f - g)) : d.Band n x b g := /-impl-/
  fun m => (h m).of_null h'

lemma Cap.of_null (h : d.Cap x f) (h' : d.Null (f - g)) : d.Cap x g := /-impl-/
  h.elim fun _ h => (h.of_null h').cap

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
