module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCanals

/-!
# Simple trail steps
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc AxK

variable [Zoom] {h : K} {U : Set (KV 4)} {x y : KV 4} {C : ℝ}

theorem Leg.raise (l : Leg h U x y C) {D : ℝ} (hD : C ≤ D) : Leg h U x y D := by
  have hh : K.real C ≤ K.real D := K.real_strictMono.monotone hD
  obtain ⟨p, f, x, y, g, q, l⟩ := l
  refine ⟨p.trans_le hD, f, x, y, g, q, fun s hs t ht => ?_⟩
  have b := mul_le_mul_of_nonneg_right hh (abs_nonneg (t-s))
  obtain ⟨u, v⟩ := l s hs t ht
  exact ⟨u.trans b, fun h1 h2 => (v h1 h2).trans
    (mul_le_mul_of_nonneg_right b (K.sqrt_nonneg _))⟩

theorem Trail.raise (l : Trail h U x y C) {D : ℝ} (hD : C ≤ D) : Trail h U x y D := by
  induction l generalizing D with
  | single l => exact .single (l.raise hD)
  | @trans _ _ _ _ E _ l a _ =>
    rw [← sub_add_cancel D E]
    exact .trans (a (le_sub_iff_add_le.mpr hD)) l

class StairTheory : Prop where
  /-- Slowdown helper: it suffices for hot crossings to occupy
  a short parameter interval. -/
  trail [Zoom] {h : K} {U : Set (KV 4)} {a b L : K} {C : ℝ} {f : K → KV 4} :
    h ∈ Set.Ioc 0 1 → 0 < C → 0 < L →
    LiftsOn f (Set.uIcc a b) →
    Set.MapsTo f (Set.uIcc a b) U →
    (∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b, Cart.size (f t - f s) ≤ L * |t - s|) →
    L * |b-a| ≤ K.real C / 3 →
    (∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b,
      Hot h (f s) → Hot h (f t) → L * |t-s| ≤ K.real C * K.sqrt (K.sqrt h) / 10) →
    Trail h U (f a) (f b) C

  trail_short [Zoom] {h : K} {U : Set (KV 4)} {x y : KV 4} {C : ℝ} :
    h ∈ Set.Ioc 0 1 → 0 < C →
    Cart.size (y - x) ≤ K.real C * K.sqrt (K.sqrt h) →
    (∀ t ∈ Set.Icc (0:K) 1, x + t • (y-x) ∈ U) →
    Trail h U x y C

  trail_radial [Zoom] {h : K} {U : Set (KV 4)} {a b t : K} {n : KV 3} :
    h ∈ Set.Ioc 0 0.0001 → a ∈ Set.Icc 1 5 → b ∈ Set.Icc 1 5 →
    n ⬝ᵥ n = 1 → (∀ r ∈ Set.uIcc a b, ktx t (r • n) ∈ U) →
    Trail h U (ktx t (a • n)) (ktx t (b • n)) 100

  trail_latitude [Zoom] {h : K} {U : Set (KV 4)} {a b t r z : K} :
    h ∈ Set.Ioc 0 0.0001 → r ∈ Set.Icc 1 5 →
    |a| ≤ K.pi/2 → |b| ≤ K.pi/2 →
    (∀ y ∈ Set.uIcc a b, polar (vec4 t z r y) ∈ U) →
    Trail h U (polar (vec4 t z r a)) (polar (vec4 t z r b)) 100

  trail_equator [Zoom] {h : K} {U : Set (KV 4)} {x : KV 4} :
    h ∈ Set.Ioc 0 0.0001 → srad x ∈ Set.Icc 1 5 → stack x ⊆ U →
    ∃ y : KV 4, y 3 = 0 ∧ srad y = srad x ∧ Trail h U x y 100

export StairTheory (trail trail_short trail_radial trail_latitude trail_equator)

/-! ## Trail smoothing -/

class PathTheory : Prop where
  /-- A trail can be realized up to any positive error by one differentiable
  path with lifting velocity. -/
  trail_path [Zoom] {h ε : K} {U : Set (KV 4)} {x y : KV 4} {C : ℝ} :
    Trail h U x y C → 0 < h → 0 < ε →
    ∃ f v : K → KV 4, f 0 = x ∧ f 1 = y ∧
      LiftsOn f Set.univ ∧ LiftsOn v Set.univ ∧
      ∀ t, HasDifZ f t 1 (v t) ∧ Cart.size (v t) ≤ 100 * K.real C ∧
        (|srad (f t) - 3| + |f t 3| ≤ 1.9 * K.sqrt h →
          Cart.size (v t) ≤ 100 * K.real C * K.sqrt (K.sqrt h)) ∧
        ∃ z ∈ U, Cart.size (f t - z) ≤ ε

export PathTheory (trail_path)

/-! ## Stars -/

/-- Shooting toward a center on the equator with angular clearance. -/
structure Star (ζ L : K) (S U Cup : Set (KV 4)) (x c : KV 4) : Prop where
  size : Cart.size (c - x) ≤ L
  equ : c 3 = 0
  heart : cube c ζ ⊆ Cup
  tip : ∀ y ∈ S, Cart.size (y - x) ≤ ζ → ∀ t ∈ Set.Ioc (0 : K) 1,
    cube (y + t • (c-x)) (t * ζ) ⊆ U

def Excellent (ζ L : K) (S U Cup : Set (KV 4)) : Prop :=
  ∀ x ∈ S, ∃ c, Star ζ L S U Cup x c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
