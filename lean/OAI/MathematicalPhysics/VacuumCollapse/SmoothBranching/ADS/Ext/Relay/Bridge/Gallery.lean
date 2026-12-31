module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle.API

/-!
# Moving criteria on a lantern

Add analytic width requirements to the geometry in `Lantern`. At a
bridge-top whose ruling segment stays in a certain band, we want certain
widths for motion of geodesics. See `Drizzle` for the method. Here:

* `ruler`: unscale labels. Preliminary conversions for motion profiles.
* `Weather`: requirements at warm poses.
* `PaidLantern`: the combined contract.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open DSL
open Silo Stave Stage
open scoped Matrix

namespace Lantern

variable [Zoom]

/-! ## The unwrapping ruler -/

def units (σ : K) (e : Bool) : Launch K :=
  vec3 (Wing.sign e * K.sqrt 27) (Wing.sign e) (K.sqrt 3 / σ)

lemma det_units (σ : K) (e : Bool) :
    (Matrix.diagonal (units σ e)).det = 9 / σ := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]
  change _ * _ * (K.sqrt 3 / σ) = _
  have h : K.sqrt 27 * K.sqrt 3 = 9 := by
    rw [← K.sqrt_mul (by norm_num), show (27:K)*3 = 9^2 by norm_num,
      K.sqrt_sq (by norm_num)]
  rw [← h]
  cases e <;> simp [units, Wing.sign, mul_div_assoc]

def ruler (σ : K) (e : Bool) : Launch K ≃ₗ[K] Launch K :=
  if h : σ ≠ 0 then (Matrix.diagonal (units σ e)).toLinearEquiv'
    (IsUnit.invertible <| by
      rw [Matrix.isUnit_iff_isUnit_det, det_units]
      exact (div_ne_zero (by norm_num) h).isUnit)
  else 1

variable {σ : K}

lemma ruler_linear (hs : σ ≠ 0) (e : Bool) :
    (ruler σ e).toLinearMap = Matrix.toLin' (Matrix.diagonal (units σ e)) := by
  rw [ruler, dite_eq_left hs]
  exact Matrix.toLinearEquiv'_apply ..

lemma ruler_det (hs : σ ≠ 0) (e : Bool) :
    σ * (ruler σ e).toLinearMap.det = 9 := by
  rw [ruler_linear hs, LinearMap.det_toLin', det_units, mul_div_cancel₀ _ hs]

lemma ruler_apply (hs : σ ≠ 0) (e : Bool) (l : Launch K) (i) :
    ruler σ e l i = units σ e i * l i := by
  change (ruler _ _).toLinearMap l i = _
  rw [ruler_linear hs, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

lemma ruler_dec (hs : σ ≠ 0) (e : Bool) (a : Coord K) (i : Fin 3) :
    ruler σ e a.1 i = dec σ e a i.castSucc := by
  rw [ruler_apply hs]
  fin_cases i
  · rfl
  · rfl
  · exact div_mul_eq_mul_div (K.sqrt 3) σ _

lemma ruler_enc (hs : σ ≠ 0) (e : Bool) (q : KV 4) (i : Fin 3) :
    ruler σ e (enc σ e q).1 i = q i.castSucc := by
  rw [ruler_dec hs, dec_enc hs]

lemma units_price {n} (hs : Low n σ) (hn : 0 ≤ n) (e : Bool) (i : Fin 3) :
    Price (-n) (units σ e i) := by
  have h : Price 0 (Wing.sign e : K) := by
    cases e
    · exact Price.one
    · exact Price.one.neg
  have l : -n ≤ 0 := neg_nonpos.mpr hn
  fin_cases i
  · exact (h.mul (Price.ofNat 27).sqrt).mono (by simpa)
  · exact h.mono l
  · exact ((Price.ofNat 3).sqrt.div hs).mono (by simp)

lemma ruler_high {n x} {l : Launch K} (hs : Low n σ) (hn : 0 ≤ n)
    (hl : High (x + n) l) (e : Bool) : High x (ruler σ e l) := by
  rw [high_pi_iff]
  intro i
  rw [ruler_apply hs.ne_zero]
  exact ((units_price hs hn e i).mul_high (hl.apply i)).mono (by rw [add_comm x, neg_add_cancel_left])

/-! ## Motion in slab labels

`Moves` is just `Profile.run` after encoding. Unwrapped labels
are given as spectator plus (time, longitude, launch scaled radius, affine).
-/

structure Moves (p : Drizzle.Profile) (v : K) (q : KV 4) (w : K) (q' : KV 4) : Prop where
  spectator : High p.J (w - v)
  time : High p.J (p.μ * (q' 0 - q 0))
  turn : High p.J (q' 1 - q 1)
  start : High p.T (q' 2 - q 2)
  aff : High p.T (q' 3 - q 3)

section

variable {p : Drizzle.Profile} {v w : K} {q q' : KV 4} {e : Bool}

lemma run_iff (hs : σ ≠ 0) {a b : Heel.Step} :
    p.run (ruler σ e) a b ↔ Moves p a.1 (dec σ e a.2) b.1 (dec σ e b.2) := by
  simp only [Drizzle.Profile.run, Heel.reaches, Drizzle.Profile.skid, map_sub, Pi.sub_apply]
  simp only [Heel.tag, ruler_dec hs]
  constructor
  · rintro ⟨⟨w, x, y, z⟩, s⟩
    exact ⟨w, x, y, z, s⟩
  · rintro ⟨w, x, y, z, s⟩
    exact ⟨⟨w, x, y, z⟩, s⟩

lemma run_enc (hs : σ ≠ 0) :
    p.run (ruler σ e) (v, enc σ e q) (w, enc σ e q') ↔ Moves p v q w q' := by
  rw [run_iff hs, dec_enc hs, dec_enc hs]

lemma run_from (hs : σ ≠ 0) {b : Heel.Step} :
    p.run (ruler σ e) (v, enc σ e q) b ↔ Moves p v q b.1 (dec σ e b.2) := by
  rw [run_iff hs, dec_enc hs]

lemma surge_location (hs : σ ≠ 0) {θ φ} {a b : Heel.Step}
    (h : p.Surge (ruler σ e) a b θ φ) :
    High p.T (dec σ e b.2 - shift θ φ (dec σ e a.2)) := by
  have h' (i : Fin 3) := h.lab.apply i
  simp only [map_sub, Pi.sub_apply, ruler_dec hs] at h'
  rw [high_pi_iff]
  intro i
  fin_cases i
  · rw [Pi.sub_apply]
    change High _ (_ - (_ + θ))
    rw [← sub_sub]
    exact h' 0
  · rw [Pi.sub_apply]
    change High _ (_ - (_ + φ))
    rw [← sub_sub]
    exact h' 1
  · have k : High p.T (dec σ e b.2 2 - dec σ e a.2 2 - 0) := h' 2
    rw [sub_zero] at k
    exact k
  · exact h.time

lemma enough (n h) (hs : Low n σ) (hn : 0 ≤ n) (le : p.T + n ≤ h) :
    p.Enough (ruler σ e) h :=
  ⟨le_trans (le_add_of_nonneg_right hn) le, fun hl =>
    ruler_high hs hn (hl.mono le) _⟩

end

/-! ## Warm poses -/

structure Ablaze (p : Drizzle.Profile) (n : Drizzle.Ruler) (f : K → Half K)
    (a : Heel.Step) : Prop where
  flies : p.Flies n (fun v => (f v).guide) a
  silk : Drizzle.Silk (fun v => (f v).fringe) (p.box n a)
  spry : Drizzle.Spry (fun v => (f v).shot) (p.box n a)

variable [Request] [Design] [Forecast] [Block] [Tube]

def warm (i : Stick) (b : Brochure) (e : Bool) (v : K) (q : KV 4) : Prop :=
  q ∈ i.plate.slab 0.0001 ∧ ∀ u ∈ Set.uIcc 0 (q 3),
    (bulb i b e v).run (Function.update q 3 u) 2 ∈ Set.Icc 0.08 0.272

def AblazeOn (i : Stick) (b : Brochure) (p : Drizzle.Profile) : Prop :=
  ∀ e v q, warm i b e v q →
    Ablaze p (ruler b.hall.s e) (fun w => (bulb i b e w).half.bare)
      (v, enc b.hall.s e q)

def sunbeam (dw : ℝ) (σ μ : K) : Drizzle.Profile :=
  .wind ⟨σ, feeSpace dw⟩ ⟨feeAngle dw, μ⟩

def daybreak (σ : K) : Drizzle.Profile :=
  .pace ⟨σ, T.sVal + s 267⟩

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]

/-- Improved metric conditions for the opening. -/
structure Fresh (b : Brochure) : Prop where
  age : b.slip.age = 0
  dw : Calendar.dw = 1
  blank (v : K) : (b.ledger v).graze = .blank
  dawn (x) : 0.04 ≤ b.hall.R x → ∀ v, Hol (Function.uncurry b.nom) (disc T.sVal (v, x))

structure Weather (p : Province) (i : Stick) : Prop where
  sunbeam {a : Stagebill} : a.OK p → sunny a →
    AblazeOn i a.b (sunbeam Calendar.dw a.b.hall.s Calendar.slow)
  daybreak {a : Stagebill} : a.OK p → Fresh a.b → AblazeOn i a.b (daybreak a.b.hall.s)

end Lantern

/-! ## The combined contract -/

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Grain] [Rider] [Tube]

class PaidLantern : Prop where
  ok [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → ∀ i : Stick, i.plate.Ready → Lantern.Tests p i
  wax [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → ∀ i : Stick, i.plate.Ready → Lantern.Weather p i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
