module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane.APIPlaneDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# The plane kernel and singular integrals by cutoff

For the dilation analysis in ADS qpack we use a plane-wave realization
of its leading kernel (`Pack.Bessel`). The scalar formula with a radial
cutoff helps at the singularities as well as with the cusp, by enabling
Fourier analysis at the scale of the cutoff.

Here in the price field K we get an exact stationarity phenomenon:
integrate the plane term, pulled back by a linear submersion, against
a soft packet. Once the cutoff radius clears a quantitative threshold,
the result does not depend on the cutoff at all: the additional waves
would test the Fourier transform of the packet outside its support.

* `PlaneTheory`: the stationarity laws (`logCut_stable`, `fCut_stable`,
  `hSharp_stable`), scalar formulas, error bounds, and arc regularity.
* `PlaneSpinTheory`: submersion on broad planes, for separated phase.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## A quantitative surjectivity condition

For phase-plane projection estimates in ADS qpack we need linear maps
that "fill" the target without losing too much price. This can control,
for instance, the Fourier support of a density pushed forward, or a
sublevel integral even when the plane term is singular.

`Fills q f` expresses such a rank bound at cost q (not necessarily
positive). The bound is stable under sufficiently small perturbations.
-/

section

open ZoomCalc

variable [Zoom]

section Definitions

variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A]
  [AddCommGroup B] [Module K B] [Prices B]

/-- A linear map covering the unit ball using inputs of price −q. -/
structure Fills (q : ℝ) (f : A → B) : Prop where
  linear : IsLinearMap K f
  cover : ∀ y, Price 0 y → ∃ x, Price (-q) x ∧ f x = y

theorem Fills.mono {p q : ℝ} {f : A → B} (hf : Fills p f) (h : p ≤ q) :
    Fills q f where
  linear := hf.linear
  cover y hy := let ⟨x, hx, e⟩ := hf.cover y hy; ⟨x, hx.mono (neg_le_neg h), e⟩

end Definitions

namespace Fills

variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {f : A → B} {p q : ℝ}

/-- The solutions can be chosen linearly and obey a price-shift rule. -/
theorem right_inv (hf : Fills q f) :
    ∃ g : B →ₗ[K] A, Function.RightInverse g f ∧
      ∀ {r y}, Price r y → Price (r-q) (g y) := by
  let := Fintype.ofFinite (Cart.Index B)
  choose x h e using fun i => hf.cover _ (Cart.price_unit i)
  let g : B →ₗ[K] A :=
    { toFun y := ∑ i, Cart.coord y i • x i
      map_add' := fun u v => by
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [map_smul, Pi.smul_apply, smul_assoc, ← Finset.smul_sum, RingHom.id_apply] }
  refine ⟨g, ?_, ?_⟩
  · intro y
    let F := hf.linear.mk' f
    change F (∑ i, _) = y
    have e' (i) : F (x i) = Cart.unit i := e i
    simp only [map_sum, map_smul, e', Cart.sum_coord]
  · intro r y hy
    exact Price.sum fun i _ => (Cart.price_iff.mp hy i).smul (h i)

theorem exists_preimage (hf : Fills q f) {y : B} (hy : Price p y) :
    ∃ x, Price (p-q) x ∧ f x = y :=
  let ⟨_, e, h⟩ := hf.right_inv
  ⟨_, h hy, e y⟩

theorem surjective (hf : Fills q f) : Function.Surjective f :=
  let ⟨_, e, _⟩ := hf.right_inv
  e.surjective

omit [Arcs C] [Cart C] in
theorem comp {g : B → C} (hg : Fills p g) (hf : Fills q f) :
    Fills (p+q) (g ∘ f) where
  linear := ((hg.linear.mk' g).comp (hf.linear.mk' f)).isLinear
  cover z hz := by
    obtain ⟨y, hy, rfl⟩ := hg.cover z hz
    obtain ⟨x, hx, rfl⟩ := hf.exists_preimage hy
    exact ⟨x, by simpa only [neg_add, sub_eq_add_neg] using hx, rfl⟩

omit [Arcs C] [Cart C] [Arcs B] [Cart B] [Arcs A] [Cart A] in
/-- Filling via any section or restriction. -/
theorem of_comp (g : C → A)
    (hg : ∀ x, Price (-q) x → Price (-p) (g x))
    (hf : IsLinearMap K f)
    (h : Fills q (f ∘ g)) :
    Fills p f :=
  ⟨hf, fun y hy => let ⟨x, hx, e⟩ := h.cover y hy; ⟨g x, hg x hx, e⟩⟩

private theorem finite : FiniteDimensional K A :=
  .of_injective Cart.coord.toLinearMap Cart.coord.injective

/-- In equal dimensions a lower bound implies a rank bound. -/
theorem of_low (hd : Module.finrank K A = Module.finrank K B)
    (hf : IsLinearMap K f)
    (hl : ∀ x, ExactPrice 0 x → Low q (f x)) :
    Fills q f := by
  have aux {x : A} (hx : x ≠ 0) : f x ≠ 0 ∧ (Price 0 (f x) → Price (-q) x) := by
    obtain ⟨r, hr⟩ := exists_exact hx
    have h := hl (mon (-r) • x) (neg_add_cancel r ▸ (ExactPrice.mon (-r)).smul hr)
    rw [hf.map_smul] at h
    refine ⟨fun e => h.ne_zero (by rw [e, smul_zero]), ?_⟩
    intro hp
    have hh := ((ExactPrice.mon (-r)).price.smul hp).le h
    rw [add_zero, neg_le] at hh
    exact hr.price.mono hh
  have hs : Function.Surjective f :=
    letI : FiniteDimensional K A := finite
    letI : FiniteDimensional K B := finite
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := hf.mk' f) hd).mp
      ((injective_iff_map_eq_zero _).mpr (fun _ h => by_contra fun hn => (aux hn).1 h))
  refine ⟨hf, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  refine ⟨x, ?_, rfl⟩
  by_cases hx : x = 0
  · exact hx.symm ▸ Price.zero
  · exact (aux hx).2 hy

/-- Perturbation with no price loss. -/
theorem perturb {g : A → B} (hf : Fills q f)
    (hg : IsLinearMap K g)
    (h : ∀ x, Price 0 x → High q (g x - f x)) :
    Fills q g := by
  obtain ⟨k, hk, hp⟩ := hf.right_inv
  refine of_comp (q := 0) k ?_ hg ?_
  · intro _ hy
    simpa only [neg_zero, zero_sub] using hp hy
  refine of_low rfl ((hg.mk' g).comp k).isLinear ?_
  intro y hy hh
  let c := mon q
  have he := h (c • k y) (by
    simpa only [zero_sub, add_neg_cancel] using
      (ExactPrice.mon q).price.smul (hp hy.price))
  rw [hg.map_smul, hf.linear.map_smul, hk] at he
  have high : High q (c • g (k y)) := by
    simpa only [add_zero, Function.comp_apply] using (ExactPrice.mon q).price.smul_high hh
  have high' := high.sub he
  rw [sub_sub_cancel] at high'
  exact ((add_zero q) ▸ (ExactPrice.mon q).low.smul hy.low : Low q (c • y)) high'

omit [Arcs A] [Cart A] in
theorem div_two {g : A → KC} (h : Fills p g) : Fills p (fun x => g x / 2) where
  linear :=
    { map_add := fun x y => by rw [h.linear.map_add, add_div]
      map_smul := fun c x => by rw [h.linear.map_smul, smul_div_assoc] }
  cover y hy := by
    obtain ⟨x, hx, he⟩ := h.cover _ (hy.add hy)
    refine ⟨x, hx, ?_⟩
    rw [he, add_self_div_two]

end Fills

end

open ZoomCalc Plane
open scoped ComplexConjugate

/-! ## The scalar functions -/

namespace Plane

variable [Zoom]

theorem fWave_symm (r s : K) : fWave r s = fWave s r := by
  funext t
  rw [fWave, fWave, add_comm]

theorem fCut_symm (T r s : K) : fCut T r s = fCut T s r := by
  rw [fCut, fCut, fWave_symm]

theorem fWave_eq (r s t : K) :
    fWave r s t =
      4 * J (t*r) * hWave s t + 4 * J (t*s) * hWave r t := by
  rw [fWave, hWave, hWave]
  by_cases ht : t = 0
  · simp [ht]
  · field_simp
    ring

theorem J_neg (r : K) : J (-r) = J r := by
  simp only [J, neg_mul, K.cos_neg]

end Plane

-- Locally abbreviate quantification over Cartesian shapes

local macro "∀shape " A:ident R:ident ", " t:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
        [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $t)

class PlaneTheory : Prop where
  -- Bessel waves
  J_zero [Zoom] : J 0 = 1
  abs_J [Zoom] (x : K) : |J x| ≤ 1
  taylor_J [Zoom] (x : K) : |J x - 1 + x^2/4| ≤ x^4
  J_eq_exp [Zoom] (t : K) (x : KC) :
    (J (t*x.abs) : KC) =
      ∫ᶻ φ, KC.phase (t * (conj (KC.phase φ) * x).re) ∂circleZ
  iterZ_two_J [Zoom] (r : K) :
    iterZ 2 (fun t => J (t*r)) 0 1 = -(r^2) / 2

  -- Lifting
  lifts_J [Zoom] : Lifts J
  lifts_lWave [Zoom] : Lifts (Function.uncurry lWave)
  lifts_hWave [Zoom] : Lifts (Function.uncurry hWave)
  lifts_fWave [Zoom] : Lifts (fun x : K × K × K => fWave x.1 x.2.1 x.2.2)
  lifts_h [Zoom] : Lifts h
  liftsOn_lCut [Zoom] : LiftsOn (Function.uncurry lCut) {x | 0 < x.1}
  liftsOn_hCut [Zoom] : LiftsOn (Function.uncurry hCut) {x | 0 < x.1}
  lifts_fCut [Zoom] : Lifts (fun x : K × K × K => fCut x.1 x.2.1 x.2.2)
  reads_fCut [Zoom] {T r s : K} {T' r' s' : Ultra.Hy ℝ}
    (hT : Reads T T') (hr : Reads r r') (hs : Reads s s') :
    Reads (fCut T r s) (Bessel.fCut T' r' s')

  -- Scaling and arc widths
  lCut_mul [Zoom] {T c : K} (hT : 0 < T) (hc : 0 < c) (r : K) :
    lCut T (c*r) = lCut (c*T) r - K.log c
  hCut_mul [Zoom] {T c : K} (hT : 0 < T) (hc : 0 < c) (r : K) :
    hCut T (c*r) = c^2 * (hCut (c*T) r + r^2/4 * K.log c)
  fCut_mul [Zoom] (T : K) {c : K} (hc : 0 < c) (r s : K) :
    fCut T (c*r) (c*s) = c^2 * fCut (c*T) r s

  arc_J [Zoom] {p : ℝ} {x : K → KC} (hx : Arc x)
    (hp : ∀ t ∈ delta, Price p (x t - x 0)) {T : K} (hT : Price (-p) T) :
    Arc (fun t => J (T * (x t).abs))
  arc_lCut [Zoom] {p : ℝ} {x : K → KC} (hx : Arc x)
    (hp : ∀ t ∈ delta, Price p (x t - x 0)) {T : K} (hT : Price (-p) T) :
    Arc (fun t => lCut T (x t).abs)
  arc_hCut [Zoom] {p : ℝ} {x : K → KC} (hx : Arc x)
    (hp : ∀ t ∈ delta, Price p (x t - x 0)) {T : K} (hT : Price (-p) T) :
    Arc (fun t => hCut T (x t).abs)
  arc_fCut [Zoom] {p : ℝ} {x y : K → KC} (hx : Arc x) (hy : Arc y)
    (hp : ∀ t ∈ delta, Price p (x t - x 0)) (hq : ∀ t ∈ delta, Price p (y t - y 0))
    {T : K} (hT : Price (-p) T) :
    Arc (fun t => fCut T (x t).abs (y t).abs)

  -- Size, axial expansion, and pointwise errors
  price_lCut [Zoom] {T : K} (hT : 0 < T) (r : K) : Price 0 (lCut T r)
  price_hCut [Zoom] {p : ℝ} {T r : K} (hT : 0 < T) (hr : Price p r) :
    Price (2*p) (hCut T r)
  price_hCut_sub [Zoom] {p q : ℝ} {T r s : K} (hT : 0 < T)
    (hr : Price p r) (hs : Price p s) (hd : Price q (r - s)) :
    Price (p+q) (hCut T r - hCut T s)
  price_fCut [Zoom] {p : ℝ} {T r s : K} (hT : 0 < T)
    (hr : Price p r) (hs : Price p s) : Price (2*p) (fCut T r s)
  price_fCut_axial [Zoom] {p : ℝ} {T r : K} (hT : 0 < T)
    (hr : Price p r) (s : K) :
    Price (2*p) (fCut T r s - s^2 * lCut T r - 4 * hCut T s)
  price_lCut_hCut [Zoom] {p q : ℝ} {T r : K} (hT : 0 < T)
    (hl : Low q T) (hr : Price p r) :
    Price (min ((3*p-q)/2) (-2*q)) (r^2 * (lCut T r + 1) + 4 * hCut T r)
  lCut_error [Zoom] {T r : K} (hT : 0 < T) (hr : 0 < r) :
    |lCut T r - l r| ≤ 20 / K.sqrt (T*r)
  hCut_error [Zoom] {T : K} (hT : 0 < T) (r : K) :
    |hCut T r - h r| ≤ 1 / T^2
  fCut_error [Zoom] {T r s : K} (hT : 0 < T) (hr : 0 < r) (hs : 0 < s) :
    |fCut T r s - f r s| ≤
      s^2 * (20 / K.sqrt (T*r)) + r^2 * (20 / K.sqrt (T*s)) + 16 / T^2

  logCut_diff [Zoom] {T U : K} (hT : 0 < T) (hU : 0 < U) (r : K) :
    logCut T r - logCut U r = ∫ᶻ t in T..U, J (t*r) / t

  -- Cutoff stationarity
  logCut_stable : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {p q d : ℝ} {g : A → B} {x : A → KC}, PhaseBand p q g → Fills d x →
    ∀ {T U : K}, 0 < T → 0 < U → ¬ Price (-q-d) T → ¬ Price (-q-d) U →
      (∫ᶻ w, logCut T (x w).abs • g w) =
      (∫ᶻ w, logCut U (x w).abs • g w)
  hSharp_stable : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {p q d : ℝ} {g : A → B} {x : A → KC}, PhaseBand p q g → Fills d x →
    ∀ {T : K}, 0 < T → ¬ Price (-q-d) T →
      (∫ᶻ w, hSharp T (x w).abs • g w) =
      (∫ᶻ w, h (x w).abs • g w)
  fCut_stable : ∀ [Zoom], ∀shape A R, ∀shape B S,
    ∀ {p q d : ℝ} {g : A → B} {x y : A → KC},
    PhaseBand p q g → Fills d (fun w => (x w, y w)) →
    ∀ {T U : K}, 0 < T → 0 < U → ¬ Price (-q-d) T → ¬ Price (-q-d) U →
      (∫ᶻ w, fCut T (x w).abs (y w).abs • g w) =
      (∫ᶻ w, fCut U (x w).abs (y w).abs • g w)

namespace Plane
export PlaneTheory
  (J_zero abs_J taylor_J J_eq_exp iterZ_two_J
   lifts_J lifts_lWave lifts_hWave lifts_fWave lifts_h
   liftsOn_lCut liftsOn_hCut lifts_fCut reads_fCut
   lCut_mul hCut_mul fCut_mul arc_J arc_lCut arc_hCut arc_fCut
   price_lCut price_hCut price_hCut_sub price_fCut price_fCut_axial price_lCut_hCut
   logCut_diff
   lCut_error hCut_error fCut_error logCut_stable hSharp_stable fCut_stable)

variable [Zoom] [PlaneTheory]

theorem price_logCut {T : K} (hT : 0 < T) (r : K) : Price 0 (logCut T r) :=
  (Price.real _).sub (price_lCut hT r)

theorem logCut_mul {T c : K} (hT : 0 < T) (hc : 0 < c) (r : K) :
    logCut T (c*r) = logCut (c*T) r + K.log c := by
  rw [logCut, lCut_mul hT hc, logCut, sub_sub_eq_add_sub, add_sub_right_comm]

theorem liftsOn_logCut : LiftsOn (Function.uncurry logCut) {x | 0 < x.1} :=
  (LiftsOn.const _).sub liftsOn_lCut

theorem arc_logCut {p : ℝ} {x : K → KC} (hx : Arc x)
    (hp : ∀ t ∈ delta, Price p (x t - x 0)) {T : K} (hT : Price (-p) T) :
    Arc (fun t => logCut T (x t).abs) :=
  (Arc.const _).sub (arc_lCut hx hp hT)

theorem logCut_error {T r : K} (hT : 0 < T) (hr : 0 < r) :
    |logCut T r - K.log r| ≤ 20 / K.sqrt (T*r) := by
  rw [logCut, sub_right_comm, abs_sub_comm]
  exact lCut_error hT hr

theorem price_hSharp_error {T : K} {q : ℝ} (hT : 0 < T) (hl : Low q T) (r : K) :
    Price (-2*q) (hSharp T r - h r) := by
  have ht : Low (2*q) (T^2) := by rw [sq, two_mul]; exact hl.mul hl
  have h2 : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  rw [hSharp, sub_right_comm, neg_mul, ← zero_sub (2*q)]
  exact ((Price.one.div ht).of_abs_le ((hCut_error hT r).trans (le_abs_self _))).sub
    (Price.one.div ((zero_add (2*q)) ▸ h2.mul ht))

end Plane

/-- Broad rank for use with cutoff stationarity on packets. -/
class PlaneSpinTheory : Prop where
  fills_broad [Zoom] {p : ℝ} {q q' : K} {z : Sp}
    (hac : Across p q q') (hz : Low p z) :
    Fills (2*p) (fun w =>
      (twX (twBroad q z) (twBroad q' w),
       twY (twBroad q z) (twBroad q' w)))
  fills_spdet [Zoom] {p : ℝ} {z : Sp} (hz : Low p z) : Fills p (spdet z)

export PlaneSpinTheory (fills_broad fills_spdet)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
