module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Core

/-!
# Analytic widths through moves

Contract `FlowTheory` for manipulating pings. Main tools:

* `Ping.Mobile`: arc test of output, given input arc tests. Optional
  translation of integration variable, optional scalar factor.
* `Ping.RidesWell`: quantitative estimates for short rides. And the
  output is automatically analytic at some widths **along** the ride,
  without the need for input analyticity.
* `Ping.Radial`: when depths x are near 0 and the gap is short relative
  to chord length, use x-gap as integration variable instead. We're
  transverse here.
* `Boost`: preserving particular arc tests through short moves. The depth
  width is priced relative to depth itself (floored). The preservation
  works even with negative depths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom] {B : Type}

namespace Ping

/-- Test the output on an arc. It's enough to test inputs at children,
keeping the gap fixed (or translating it by an arc of high enough price).
Only need to do the test for children carrying weight *somewhere* on the arc.

There's a spectator type B (can vary arbitrarily); the inputs f can vary too.
May also factor out a scalar on both tests (e.g., remove a phase).
-/
structure Mobile (m : Ping) (chart : K4 → K4) (p : Stool) (ζ H : ℝ) (E : Move B) :
    Prop where
  arc_shift_mul {a : K → K4} {s : K → K} {f : K → K4 → KC} (b : K → B) (c : K → KC) :
    Arc a → Set.MapsTo a delta p.rows → Arc s → (∀ t ∈ delta, High (H+ζ) (s t)) →
    (∀ t ∈ delta, Lifts (f t)) →
    (∀ h, (∃ t ∈ delta, m.weight (a t) (h + s t) ≠ 0) →
      Arc (fun t => c t * f t (chart (m.child (a t) (h + s t))))) →
    Arc (fun t => c t * E (b t) (f t) (chart (a t)))

namespace Mobile

variable {m : Ping} {chart : K4 → K4} {p : Stool} {ζ H : ℝ} {E : Move B}
  {a : K → K4} {s : K → K} {f : K → K4 → KC}

theorem arc_shift (u : m.Mobile chart p ζ H E) (b : K → B)
    (ha : Arc a) (hm : Set.MapsTo a delta p.rows)
    (hs : Arc s) (hsh : ∀ t ∈ delta, High (H+ζ) (s t))
    (hf : ∀ t ∈ delta, Lifts (f t))
    (ht : ∀ h, (∃ t ∈ delta, m.weight (a t) (h + s t) ≠ 0) →
      Arc (fun t => f t (chart (m.child (a t) (h + s t))))) :
    Arc (fun t => E (b t) (f t) (chart (a t))) := by
  simpa only [one_mul] using u.arc_shift_mul b (fun _ => 1) ha hm hs hsh hf
    (by simpa only [one_mul] using ht)

theorem arc_mul (u : m.Mobile chart p ζ H E) (b : K → B) (c : K → KC)
    (ha : Arc a) (hm : Set.MapsTo a delta p.rows)
    (hf : ∀ t ∈ delta, Lifts (f t))
    (ht : ∀ h, (∃ t ∈ delta, m.weight (a t) h ≠ 0) →
      Arc (fun t => c t * f t (chart (m.child (a t) h)))) :
    Arc (fun t => c t * E (b t) (f t) (chart (a t))) := by
  refine u.arc_shift_mul b c ha hm (.const 0) (fun _ _ => .zero) hf ?_
  simpa only [add_zero] using ht

theorem arc (u : m.Mobile chart p ζ H E) (b : K → B)
    (ha : Arc a) (hm : Set.MapsTo a delta p.rows)
    (hf : ∀ t ∈ delta, Lifts (f t))
    (ht : ∀ h, (∃ t ∈ delta, m.weight (a t) h ≠ 0) →
      Arc (fun t => f t (chart (m.child (a t) h)))) :
    Arc (fun t => E (b t) (f t) (chart (a t))) := by
  refine u.arc_shift b ha hm (.const 0) (fun _ _ => .zero) hf ?_
  simpa only [add_zero] using ht

end Mobile

/-- Estimates for short rides, when awake. Here h costs at least ℓ. -/
structure RidesWell (m : Ping) (chart : K4 → K4) (p : Stool) (ζ H ℓ : ℝ) (E : Move B) :
    Prop where
  hol : Hol (Function.uncurry m.velocity) ((p.dress ζ ζ).rows ×ˢ disc ζ 0)
  velocity_price {a h} : a ∈ (p.dress ζ ζ).rows → Price ℓ h → Price 0 (m.velocity a h)
  velocity_x {a h} : a ∈ p.rows → Price ℓ h → Price ℓ (m.velocity a h 2)
  transverse {a h} : a ∈ p.rows → High (2*ℓ) (a 2) → High ℓ h →
    ExactPrice ℓ (m.velocity a h 2)
  step {a h k q} : a ∈ p.rows → Price ℓ h → ℓ ≤ q → High q (k - h) →
    High q (m.child a k - m.child a h) ∧ High (q+ℓ) (m.child a k 2 - m.child a h 2)
  /-- Fixed-gap variation estimate. `q` can be H. -/
  variation {a a' r s h q} : a ∈ p.rows → a' ∈ p.rows →
    High r (a' 2 - a 2) → High s (a' 3 - a 3) → ℓ ≤ q → Price q h →
    High (min r s + q - ζ) ((m.child a' h - a') - (m.child a h - a)) ∧
      High (min r (s+q)) (m.child a' h 2 - m.child a h 2)
  /-- Analytic output along the ride, even for non-analytic f. -/
  output (b) {a f q} : a ∈ p.rows → Lifts f → H + ζ ≤ q → p.s ≤ q → p.r ≤ q + ℓ →
    Hol (fun h => E b f (chart (m.child a h))) (disc q 0)

/-- Reparametrization of m by gap in depth. n is the new ping,
`angle` converts such a gap back to angular gap (when near).
-/
structure Radial (m : Ping) (chart : K4 → K4) (p : Stool) (ζ H ℓ : ℝ)
    (leg : K4 → K4 → Prop) (E : Move B) (n : Ping) (angle : K4 → K → K) : Prop where
  spec : n.Spec chart p ζ (H+ℓ) leg E
  link {a q} : a ∈ p.rows → n.weight a q ≠ 0 → m.weight a (angle a q) ≠ 0
  child {a q} : a ∈ p.rows → n.Near p ζ (H+ℓ) q → n.child a q = m.child a (angle a q)
  near {a q} : a ∈ p.rows → n.Near p ζ (H+ℓ) q → m.Near p ζ H (angle a q)
  x {a q} : a ∈ p.rows → n.Near p ζ (H+ℓ) q → n.child a q 2 = a 2 + q
  y {a q} : a ∈ p.rows → n.Near p ζ (H+ℓ) q → n.child a q 3 = a 3 + angle a q
  hol {q} : n.Near p ζ (H+ℓ) q →
    Hol (Function.uncurry angle) (p.rows ×ˢ disc (H+ℓ+ζ) q)
  variation {a a' q q' d} : a ∈ p.rows → a' ∈ p.rows → n.Near p ζ (H+ℓ) q →
    q' ∈ disc (H+ℓ+ζ) q →
    High (2*ℓ+d) (a' 2 - a 2) → High (ℓ+d) (a' 3 - a 3) → High (H+ℓ+d) (q' - q) →
    High (H+d) (angle a' q' - angle a q)

end Ping

/-- Booster arc. Common rate b; extra angular cost q;
also keep depth wide relative to floored absolute depth. W is the floor.
-/
structure Boost (W : K) (b q : ℝ) (a : K → K4) : Prop where
  arc : Arc a
  high : ∀ t ∈ delta, High b (a t - a 0)
  y : ∀ t ∈ delta, High (b+q) (a t 3 - a 0 3)
  x : ∀ t ∈ delta, High b ((a t 2 - a 0 2) / (W + |a 0 2|))

end

class FlowTheory : Prop where
  mobile : ∀ [Zoom] {B : Type} {m : Ping} {chart p ζ H leg} {E : Move B},
    m.Spec chart p ζ H leg E → m.Mobile chart p ζ H E
  rides : ∀ [Zoom] {B : Type} {m : Ping} {chart p ζ H ℓ D leg check} {E : Move B},
    m.Short chart p ζ H ℓ D leg check E → Rates p ζ ℓ → m.Awake p →
    m.RidesWell chart p ζ H ℓ E
  radial : ∀ [Zoom] {B : Type} {m : Ping} {chart p ζ H ℓ D leg check} {E : Move B},
    m.Short chart p ζ H ℓ D leg check E → Rates p ζ ℓ → High (2*ℓ) p.x → ℓ < H →
    ∃ n angle, m.Radial chart p ζ H ℓ leg E n angle
  /-- Transport boost tests through short moves, allowing negative depths.
  When q > H require nonnegative observation depths for moves carrying weight. -/
  boost : ∀ [Zoom] {B : Type} {m : Ping} {chart p ζ H ℓ D leg check} {E : Move B}
    {W b q a},
    m.Short chart p ζ H ℓ D leg check E → Rates p ζ ℓ → 0 < D → ExactPrice (2*ℓ) D →
    0 < W → ζ ≤ b → ℓ ≤ q →
    (H < q → ∀ z ∈ p.rows, ∀ h, m.weight z h ≠ 0 → 0 ≤ z 2) →
    Boost W b q a → Set.MapsTo a delta p.rows →
    ∃ s : K → K, Arc s ∧ (∀ t ∈ delta, High (H+ζ) (s t)) ∧
      ∀ h, (∃ t ∈ delta, m.weight (a t) (h + s t) ≠ 0) →
        Boost W b q (fun t => m.child (a t) (h + s t))

variable [Zoom] [FlowTheory] {B : Type}

/-- Arc test with boost widths, in an interface not mentioning a particular ping. -/
theorem Short.boost {chart : K4 → K4} {p : Stool} {ζ H ℓ : ℝ} {D : K}
    {leg check} {E : Move B} {W b q a} {f : K → K4 → KC}
    (hs : Short chart p ζ H ℓ D leg check E) (i : K → B)
    (rates : Rates p ζ ℓ) (hd : 0 < D) (hp : ExactPrice (2*ℓ) D)
    (hw : 0 < W) (hb : ζ ≤ b) (hq : ℓ ≤ q)
    (hl : H < q → ∀ z ∈ p.rows, ∀ y, leg z y → 0 ≤ z 2)
    (ha : Boost W b q a) (hm : Set.MapsTo a delta p.rows) (hf : ∀ t ∈ delta, Lifts (f t))
    (ht : ∀ v, Boost W b q v → (∃ t ∈ delta, leg (a t) (v t)) →
      Arc (fun t => f t (chart (v t)))) :
    Arc (fun t => E (i t) (f t) (chart (a t))) := by
  obtain ⟨m, h⟩ := hs
  obtain ⟨s, hs, hs', boost⟩ := FlowTheory.boost h rates hd hp hw hb hq
    (fun hq z hz _ h' => hl hq z hz _ (h.legal hz h')) ha hm
  apply (FlowTheory.mobile h.toSpec).arc_shift i ha.arc hm hs hs' hf
  intro k kh
  apply ht _ (boost k kh)
  obtain ⟨t, ht', hw⟩ := kh
  exact ⟨t, ht', h.legal (hm ht') hw⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo
