module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFLine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Reel.PrincipalReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalFog

/-!
# Interface to the common optical field

Reflecting proof (ADS §hcell). Use the common field of the primary when making
the ordinary cells. Its polar profile (`Rim`) has a smoothed cusp at the equator.
Pull back to the body frame; near an inclined equator this yields a periodic
wedge-like shape in longitude (`E`).

Here is the contract used in stress analysis. Besides value estimates and a
variation bound, we give `Fog` bounds: discs in the sine of inclination
inherit analytic estimates at the **natural** inclination scale, from conormal
control of the cusp. The wedge error is power small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra WGeo

variable [Request] [Design] [Block]

namespace Tone

/-! ### A scale for corrections -/

/-- Intermediary price tick, matching the ordinary nonlinear solver. -/
abbrev flare : ℝ := a₁ * (c 19 : ℝ)

/-- Analytic after restricting the disc. -/
def After {E : Type} [Arcs E] (f : K → E) : Prop :=
  Arc (fun t => f (mon (50*flare) * t))

/-- A negligible error at order one (ordinary size).
Uses the *original* disc scale for the derivative, even for curves
only known to be analytic on a much smaller disc.
-/
structure Speck (f : K → K) : Prop where
  arc : After f
  val : f 0 ≺ₖ 1
  der : difZ f 0 1 ≺ₖ 1

end Tone

variable [Book] [Loom] [Prime]

/-- External field in body frame of a candidate ordinary membrane. -/
def Reel.bodyW (p : Reel) : KS2 → K :=
  Prime.stem.W ∘ KS2.rotate p.frm

namespace Tone

/-- Polar profile (extended past the poles when supplied with the profile law). -/
def F : K → K := Classical.epsilon Rim

/-- Opening, up to power error. -/
def Pstar : K := F 0 - F 1

/-- Restriction to an inclined equator with sine `s`. -/
def E (s φ : K) : K := F (s * K.cos φ)

class Cusp : Prop where
  rim : Rim F
  price : Price 0 Prime.stem.W
  price_kRderiv (i) : Price 0 (kRderiv i Prime.stem.W)
  body (p : Reel) : p.s^2 + p.c^2 = 1 → -1 < p.c →
    p.bodyW = fun n => F (p.s * n.1 0 + p.c * n.1 2)
  equator (p : Reel) : p.s^2 + p.c^2 = 1 → -1 < p.c →
    ∀ φ, p.bodyW (KS2.longitude φ 0) = E p.s φ
  P_pos : 0 < Pstar
  P_bound : Pstar ≤ K.real (100000*p₀)
  P_same : Pstar ≐ₖ 1
  P_near : Pstar - K.real (book.factor * book.jump) ≺ₖ 1
  wedge {z} : |z| ≤ 1 → Price (1/10) (F z - F 0 + Pstar * |z|)
  wedge_E {s} : |s| ≤ 1 → ∀ φ,
    Price (1/10) (E s φ - F 0 + Pstar * |s * K.cos φ|)
  value {s} : |s| ≤ 1 → ∀ φ, |E s φ| ≤ K.real (10000*p₀)
  slope {s} : |s| ≤ 1 → ∀ φ,
    |difZ (E s) φ 1| ≤ K.real (10000*p₀) * |s|
  ribbon {s} : |s| ≤ 1 → Ribbon (1-a₀) (E s)
  variation {s} : |s| ≤ 1 →
    (∫ᶻ φ, |iterZ 2 (E s) φ 1| ∂circleZ) ≤ K.real (20000*p₀) * |s|
  fog {s : K → K} : (∀ t ∈ delta, |s t| ≤ 1) → Fog haze 3 (|s 0|+plume) s →
    ∀ φ, Fog haze 3 (|s 0|+plume) (fun t => E (s t) φ - F 0)
  fog_slope {s : K → K} : (∀ t ∈ delta, |s t| ≤ 1) → Fog haze 3 (|s 0|+plume) s →
    ∀ φ, Fog haze 3 (|s 0|+plume) (fun t => difZ (E (s t)) φ 1)
  avg_abs_cos : (∫ᶻ φ, |K.cos φ| ∂circleZ) = 2 / K.pi

end Tone

end

/-! ## Calculus after a shrink -/

namespace Tone
open ZoomCalc Ultra

variable [Request] [Design]

theorem flare_pos : 0 < flare :=
  mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (c_pos (by decide))))
    (Nat.cast_pos.mpr (c_pos (by decide)))

theorem shrink_pos : 0 < 50*flare := mul_pos (by norm_num) flare_pos

variable [Block]

/-- Disc after shrinking to allow for losses in correction steps. -/
abbrev patch : Set K := disc (50*flare) 0

variable {t : K} {f g : K → K}

theorem mem_patch : t ∈ patch ↔ High (50*flare) t := by rw [patch, mem_disc, sub_zero]

theorem zero_mem_patch : 0 ∈ patch := mem_disc_self

theorem mul_mem_patch (ht : t ∈ delta) : mon (50*flare)*t ∈ patch :=
  mem_patch.mpr (by
    simpa only [add_zero] using (Price.mon (50*flare)).mul_high (mem_delta.mp ht))

theorem patch_subset : patch ⊆ delta :=
  fun _ ht => (mem_patch.mp ht).mono shrink_pos.le

namespace After

theorem arc {B : Type} [Arcs B] {f : K → B} (h : After f) :
    Arc (fun t => f (mon (50*flare)*t)) := h

theorem of_hol {B : Type} [Arcs B] {f : K → B} (h : Hol f patch) : After f :=
  h.arc ((Arc.const _).mul .id) (fun _ => mul_mem_patch)

theorem const (c : K) : After (fun _ => c) := Arc.const c

theorem congr (h : After f) (e : Set.EqOn f g patch) : After g :=
  h.arc.congr (fun _ ht => e (mul_mem_patch ht))

theorem add (h : After f) (j : After g) : After (fun t => f t + g t) := h.arc.add j.arc
theorem sub (h : After f) (j : After g) : After (fun t => f t - g t) := h.arc.sub j.arc
theorem neg (h : After f) : After (fun t => -f t) := h.arc.neg
theorem mul (h : After f) (j : After g) : After (fun t => f t * g t) := h.arc.mul j.arc

variable [ArcTheory] {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem of_arc {f : K → B} (h : Arc f) : After f :=
  of_hol (h.hol.mono patch_subset)

theorem hol {f : K → B} (h : After f) : Hol f patch := by
  intro x a d
  have a' := (Arc.const (mon (50*flare))⁻¹).mul a
  refine (h.arc.comp a' ?_).congr (fun t _ => ?_)
  · intro t ht
    apply mem_delta.mpr
    simpa only [neg_add_cancel] using
      (ExactPrice.mon (50*flare)).inv.price.mul_high (mem_patch.mp (d ht))
  · exact congrArg f (mul_inv_cancel_left₀ (mon_pos _).ne' (x t))

theorem holAt {f : K → B} (h : After f) : HolAt f 0 := ⟨_,h.hol⟩

theorem price_dif {f : K → B} (h : After f) {p}
    (hp : ∀ t ∈ patch, Price p (f t)) : Price (p - 50*flare) (difZ f 0 1) := by
  simpa only [add_zero] using h.hol.price_difZ_disc hp zero_mem_patch .one

end After

namespace Speck

theorem const {c : K} (h : c ≺ₖ 1) : Speck (fun _ => c) :=
  ⟨.const c, h, by rw [(HasDifZ.const _).difZ]; exact kstrict_zero_iff.mpr one_ne_zero⟩

theorem zero : Speck (fun _ => 0) := const (kstrict_zero_iff.mpr one_ne_zero)

theorem congr (h : Speck f) (e : Set.EqOn f g patch) : Speck g :=
  ⟨h.arc.congr e, by rw [← e zero_mem_patch]; exact h.val, by
    rw [← difZ_congr (f := f)]
    · exact h.der
    · filter_upwards [mem_nhdsZ.mpr (NearZ.disc (50*flare) 0)] using fun _ ht => e ht⟩

variable [ArcTheory]

theorem of_price (a : After f) {p} (lt : 50*flare < p)
    (hp : ∀ t ∈ patch, Price p (f t)) : Speck f := by
  have hi := (hp 0 zero_mem_patch).high (shrink_pos.trans lt)
  have d := (a.price_dif hp).high (sub_pos.mpr lt)
  exact ⟨a, by rw [← mon_zero]; exact (high_iff_kstrict.mp hi).down,
    (by simpa only [mon_zero] using (high_iff_kstrict.mp d).down)⟩

theorem add (h : Speck f) (j : Speck g) : Speck (fun t => f t + g t) :=
  ⟨h.arc.add j.arc, h.val.add j.val, by
    rw [h.arc.holAt.difZ_add j.arc.holAt]
    exact h.der.add j.der⟩

theorem neg (h : Speck f) : Speck (fun t => -f t) :=
  ⟨h.arc.neg, h.val.neg, by rw [h.arc.holAt.difZ_neg]; exact h.der.neg⟩

theorem sub (h : Speck f) (j : Speck g) : Speck (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]
  exact h.add j.neg

theorem sum {ι : Type*} {f : ι → K → K} {s : Finset ι} (h : ∀ i ∈ s, Speck (f i)) :
    Speck (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem mul_bounded (h : Speck f) (a : After g)
    (v : g 0 ≲ₖ 1) (d : difZ g 0 1 ≲ₖ 1) : Speck (fun t => f t * g t) :=
  ⟨h.arc.mul a,
    by simpa only [mul_one] using h.val.mul_bound v one_ne_zero, by
    rw [h.arc.holAt.difZ_mul a.holAt]
    simpa only [mul_one] using (h.der.mul_bound v one_ne_zero).add (h.val.mul_bound d one_ne_zero)⟩

theorem mul (h : Speck f) (j : Speck g) : Speck (fun t => f t * g t) :=
  h.mul_bounded j.arc j.val.bound j.der.bound

variable [GenericAPI.SizeTheory] {n : ℕ}

theorem of_fog {b : Budget} {M : K} (h : Fog b (n+1) M f) (lt : M ≺ₖ[b] 1) :
    Speck f :=
  ⟨.of_arc h.arc, (h.zero_val.trans_strict lt).down, by
    rw [← coeffZ_one]
    exact ((h.coef 1 (Nat.zero_lt_succ _)).trans_strict lt).down⟩

theorem mul_fog (h : Speck f) (j : Fog Budget.base (n+1) 1 g) :
    Speck (fun t => f t * g t) :=
  h.mul_bounded (.of_arc j.arc) j.zero_val
    (by rw [← coeffZ_one]; exact j.coef 1 (Nat.zero_lt_succ _))

end Speck
end Tone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
