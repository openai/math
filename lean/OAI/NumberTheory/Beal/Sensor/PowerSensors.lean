module

public import OAI.NumberTheory.Beal.Sensor.TapList
public import OAI.NumberTheory.Beal.Sensor.Parts
public import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
public import OAI.NumberTheory.Beal.Bose.SeedBasic

/-!
# Sending the multiplexed windows

This file defines the power sensors, i.e. the `Rig` including the signal
and noise coefficients, and the weights for the formal variables.

-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux

open Cone Sensor NumberField
open scoped Classical

variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)

/-- The sector for each sensor. -/
def sector (i : D) : Sector := (P.win i).cut.I

/-- Pieces of the sector. -/
abbrev Piece (i : D) : Type := ↥(P.win i).cut.parts

/-- One signal and one noise per piece (signal shared across pieces), in
each slot (including terminal). -/
abbrev Term (i : D) : Type := Fin (N+1) × Option (P.Piece i)

/-- Noise variables, across all sensors. -/
abbrev Noise : Type := Σ i : D, Fin (N+1) × P.Piece i

/-- Assignments. `b` is the scale for seeds. -/
abbrev Assign (b : ℝ) : Type := (J → X) × (P.Noise → Seed b)

/-- Tap height for the noise symbol. -/
def level (h T : ℝ) (u : P.Noise) : ℝ :=
  let i := u.1
  let j := u.2.1
  let a := u.2.2
  if a.val = (P.win i).cut.J then
    (P.start i - j.val) * (h*T) + Fin.lastCases 0 (P.top i) j
  else ((N:ℝ) - j.val) * (h*T)

/-- Common sensor height. -/
def height (h T : ℝ) : ℝ := h*T^2

/-- Isolate a common factor of this score (valuation times zoom). -/
def floorScore (h T : ℝ) (i : D) : ℝ :=
  height h T * (P.base i).lo

/-- Score increment in a slot before the bounded perturbations. -/
def coeffScore (h T : ℝ) (i : D) (j : Fin (N+1)) : ℝ :=
  (bandAt (P.base i) j.val).lo / (1 - ratio (P.base i)) * (h*T)

/-- Full scores. Shift `δ` controls window tops; `β` controls baseline correction. -/
def score (h T : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) : ℝ :=
  P.floorScore h T i + (P.coeffScore h T i t.1 + β i t.1 - if t.2.isSome then 0 else δ i)

/-- Signal, disabled in a blank comparison. -/
def carrier (live : Bool) (i : D) (j : Fin (N+1)) (x : J → X) : 𝓞 K :=
  if live then Fin.lastCases 0 (fun k => (P.win i).x (x (P.page i k))) j else 0

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)

/-- Coefficient of a term over the algebraic closure. -/
def coefficient (live : Bool) (b : ℝ) (i : D) (t : P.Term i) (x : P.Assign b) : F :=
  match t.2 with
  | none => e (P.carrier live i t.1 x.1)
  | some a => e (P.win i).d * Seed.value F (x.2 ⟨i, t.1, a⟩)

section Rig

variable [Fintype J] [Fintype D]

def rigEnv (b : ℝ) : Env (P.Assign b) :=
  (Env.pi (fun _ => A)).prod (Env.pi (fun u => Env.atom u.2.2.val (Seed b)))

/-- Taps for shifted sheets and noise symbols, plus base at zero. -/
def rigTap (h T : ℝ) (live : Bool) (b : ℝ) : TapList (P.Assign b) :=
  TapList.ask id 0 +
    ((∑ s, ((if live then P.tap s else 0).raise (P.off s * (h*T))).pull (fun x => x.1 s)) +
     (∑ u, TapList.ask (fun x => x.2 u) (P.level h T u)))

/-- Realize as raw sensors; sites scaled by `h`; large parameter `T`; `live`
toggles the sheets' taps and signals; `b` determines seed alphabets. -/
def rig (h T : ℝ) (live : Bool) (b : ℝ) : PowerPrice.Rig F (P.Assign b) P.Term where
  env := P.rigEnv b
  tap := (P.rigTap h T live b).view
  top _ := height h T
  coeff := P.coefficient e live b
  tap_zero := by
    rw [rigTap, TapList.view_add, TapList.view_ask, up_zero]
    exact fun _ _ h => h.1 rfl
  integral := by
    have he (x : 𝓞 K) : IsIntegral ℤ (e (x : K)) := x.prop.map e.toIntAlgHom
    rintro i ⟨j, _|a⟩ x
    · exact he _
    · exact (he _).mul (Seed.value_integral ..)

theorem rig_typed (h T : ℝ) (live : Bool) (b : ℝ) :
    (P.rig e h T live b).Typed P.sector := by
  rintro i ⟨j, _|a⟩ x y hxy
  · suffices hh : P.carrier live i j x.1 = P.carrier live i j y.1 from
      congrArg (fun z : 𝓞 K => e z) hh
    unfold carrier
    split
    · cases j using Fin.lastCases with
      | last => simp
      | cast k =>
        simpa only [Fin.lastCases_castSucc] using ((P.win i).typed (hxy.1 (P.page i k)))
    · rfl
  · let u : P.Noise := ⟨i, j, a⟩
    have hh : x.2 u = y.2 u := hxy.2 u ((P.win i).cut.partition_parts.le a.property)
    exact congrArg (fun z => e (P.win i).d * Seed.value F z) hh

end Rig

section Scale
variable (g d : ℝ) (hd : 0 < d) (h T : ℝ)

theorem height_scale : height (g*h) T = g * height h T :=
  mul_assoc ..

theorem floorScore_scale (i : D) :
    (P.scale g d hd).floorScore (g*h) T i = (g*d) * P.floorScore h T i := by
  simp only [floorScore, base_scale, Band.lo_scale, height_scale]
  ring

theorem coeffScore_scale (i : D) (j : Fin (N+1)) :
    (P.scale g d hd).coeffScore (g*h) T i j = (g*d) * P.coeffScore h T i j := by
  simp only [coeffScore, base_scale, bandAt_scale, Band.lo_scale, ratio_scale]
  ring

theorem score_scale (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :
    (P.scale g d hd).score (g*h) T ((g*d) • δ) ((g*d) • β) i t =
      (g*d) * P.score h T δ β i t := by
  unfold score
  rw [floorScore_scale, coeffScore_scale]
  show _ + (_ + _ - if t.2.isSome then (0:ℝ) else _) = _
  simp only [Pi.smul_apply, smul_eq_mul]
  split <;> ring

theorem level_scale (u : P.Noise) :
    (P.scale g d hd).level (g*h) T u = g * P.level h T u := by
  rcases u with ⟨i, j, a⟩
  cases j using Fin.lastCases <;> simp [level] <;> split <;> ring

variable [Fintype J] [Fintype D] (live : Bool) (b : ℝ)

theorem rigTap_scale :
    (P.scale g d hd).rigTap (g*h) T live b = (P.rigTap h T live b).scale g := by
  simp only [rigTap, tap_scale, off_scale, map_add, map_sum, TapList.scale_ask, mul_zero,
    TapList.scale_pull, TapList.scale_raise, level_scale]
  have ht (a : ℝ) : a * (g*h*T) = g * (a*(h*T)) := by ring
  have hi (t : TapList X) :
      (if live then t.scale g else 0) = (if live then t else 0).scale g := by
    cases live <;> simp
  simp only [ht, hi]
  rfl

theorem rig_scale :
    (P.scale g d hd).rig e (g*h) T live b = (P.rig e h T live b).scale g := by
  apply PowerPrice.Rig.ext
  · rfl
  · dsimp only [rig, PowerPrice.Rig.scale]
    rw [rigTap_scale, TapList.view_scale]
  · exact funext fun _ => height_scale ..
  · funext i t x
    rcases t with ⟨j, _|a⟩ <;> rfl

end Scale

open Filter Topology

theorem tends_log_card [Finite X] [Nonempty X] [Finite J] [Finite D] :
    Tendsto (fun b => Real.log (Nat.card (P.Assign b)) / b) atTop (𝓝 0) := by
  let c : ℝ := Real.log (Nat.card (J → X))
  have h (b : ℝ) :
      Real.log (Nat.card (P.Assign b)) / b =
        c/b + Nat.card P.Noise * (Real.log (Nat.card (Seed b)) / b) := by
    unfold Assign
    rw [Nat.card_prod, Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      Nat.card_fun (α := P.Noise), Nat.cast_pow, Real.log_pow]
    simp [c, add_div, mul_div_assoc]
  simp_rw [h]
  have h' := Seed.tends_log_card.const_mul (Nat.card P.Noise : ℝ)
  rw [mul_zero] at h'
  have h'' := (tendsto_const_nhds (x := c) |>.div_atTop tendsto_id).add h'
  simpa using h''

theorem height_pos {h T : ℝ} (hh : 0 < h) (hT : 0 < T) : 0 < height h T :=
  mul_pos hh (pow_pos hT 2)

theorem floorScore_pos {h T : ℝ} (hh : 0 < h) (hT : 0 < T) (i : D) :
    0 < P.floorScore h T i :=
  mul_pos (height_pos hh hT) (P.base i).pos

theorem tendsto_coeffScore {h : ℝ} (hh : 0 < h) (i : D) (j : Fin (N+1)) :
    Tendsto (fun T => P.coeffScore h T i j) atTop atTop :=
  (tendsto_id.const_mul_atTop hh).const_mul_atTop
    (div_pos (bandAt _ _).pos (sub_pos.mpr (ratio_lt _)))

theorem eventually_floorScore_lt [Finite D] {h : ℝ} (hh : 0 < h)
    (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    ∀ᶠ T in atTop, ∀ i t, P.floorScore h T i < P.score h T δ β i t := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
  filter_upwards [(P.tendsto_coeffScore hh i t.1).eventually
    (eventually_gt_atTop ((if t.2.isSome then 0 else δ i) - β i t.1))] with T hT
  unfold score
  linarith

end OAI.NumberTheory.Beal.WindowPrice.Mux
