module

public import OAI.NumberTheory.BSD.C03.Lit.Budget
import OAI.NumberTheory.RankCircuits.Place.Complete

/-!
# Approximation with static budgets

The non-asymptotic input to literal matrix approximation. Use
`OAI.NumberTheory.RankCircuits.AdFrame.approx` over a fixed number field. Rounding scaled
finite-place budgets to the value group costs a bounded amount (paid at the
archimedean places).
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter
open scoped Classical Topology Kronecker

namespace OAI.NumberTheory.BSD.Lit.Budget

variable {F : Amb} {d e : Budget F}

/-- Actual value group at finite places. -/
def Fits (d : Budget F) : Prop :=
  ∀ w : World, w.base ≠ none → ∃ x : F, w.v x = Real.exp (d w)

theorem Fits.congr (h : d.Fits)
    (he : ∀ w : World, w.base ≠ none → e w = d w) :
    e.Fits :=
  fun w hw => (he w hw).symm ▸ h w hw

theorem Fits.zero : (0 : Budget F).Fits :=
  fun _ _ => ⟨1, by simp⟩

theorem Fits.add (h : d.Fits) (h' : e.Fits) : (d+e).Fits := by
  intro w hw
  obtain ⟨x,hx⟩ := h w hw
  obtain ⟨y,hy⟩ := h' w hw
  exact ⟨x*y, by simp [hx,hy,Real.exp_add]⟩

theorem Fits.neg (h : d.Fits) : (-d).Fits := by
  intro w hw
  obtain ⟨x,hx⟩ := h w hw
  exact ⟨x⁻¹, by simp [hx,Real.exp_neg]⟩

theorem Fits.arch (r : ℝ) : (r • rat none : Budget F).Fits :=
  zero.congr (fun w hw => by simp [hw])

theorem Fits.sup (h : d.Fits) (h' : e.Fits) : (d⊔e).Fits := by
  intro w hw
  rw [sup_apply]
  rcases le_total (d w) (e w) with hle|hle
  · rw [sup_eq_right.mpr hle]; exact h' w hw
  · rw [sup_eq_left.mpr hle]; exact h w hw

/-- Admissible targets for adelic approximation. -/
structure IsTarget (F : Amb) (b : World → ℂ) : Prop where
  mem : ∀ w, b w ∈ F
  onField : OnField F b
  fin : ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, b (.fin e) = 0

theorem IsTarget.zero : IsTarget F (fun _ => 0) where
  mem _ := zero_mem _
  onField := .const _
  fin := Eventually.of_forall fun _ _ => rfl

theorem IsTarget.mask (d : Budget F) {x : ℂ} (hx : x ∈ F) :
    IsTarget F (fun w => if d w = 0 then 0 else x) where
  mem _ := by split; exact zero_mem _; exact hx
  onField := d.onField.comp (fun r => if r = 0 then 0 else x)
  fin := by
    filter_upwards [d.fin] with p hp e using ite_eq_left (hp e)

def ApproxOK (d : Budget F) : Prop :=
  ∀ b : World → ℂ, IsTarget F b →
    ∃ x ∈ F, x ≠ 0 ∧ ∀ w, w.v (x - b w) ≤ Real.exp (d w)

theorem ApproxOK.zero (h : d.ApproxOK) :
    ∃ x ∈ F, x ≠ 0 ∧ ∀ w : World, w.v x ≤ Real.exp (d w) := by
  simpa only [sub_zero] using h _ .zero

theorem ApproxOK.mono (h : d.ApproxOK) (he : d ≤ e) :
    e.ApproxOK := by
  intro b hb
  obtain ⟨x,hx,hx0,h⟩ := h b hb
  exact ⟨x,hx,hx0,fun w => (h w).trans (Real.exp_le_exp.mpr (he w))⟩

theorem approx_cost (F : Amb) [NumberField F] :
    ∃ C ≥ 0, ∀ d : Budget F, d.Fits → C ≤ d.degree → d.ApproxOK := by
  refine ⟨max 0 (adelicCost F),le_max_left ..,?_⟩
  intro d hd hdeg b hb
  have compat {v w : Place F} (h : v.abs = w.abs) (x : F) :
      (liftWorld v).v x = (liftWorld w).v x := by
    rw [← place_abs, ← place_abs, place_liftWorld, place_liftWorld, h]
  let d' : Divisor F :=
    { val := fun v => d (liftWorld v)
      cofinite := d.wFinite.lift_cofinite d.onField.over
      consistent := fun h => d.onField (compat h)
      realized := fun v => by
        have hv : (liftWorld (.fin v)).base ≠ none := by
          have := place_liftWorld (.fin v)
          generalize liftWorld (.fin v) = w at *
          cases w
          · cases this
          · simp
        obtain ⟨x,hx⟩ := hd _ hv
        refine ⟨x,?_⟩
        rw [← place_abs, place_liftWorld] at hx
        exact hx }
  have hdeg' : adelicCost F ≤ d'.deg := (le_max_right ..).trans (hdeg.trans
    (asum_lift d.wFinite d.onField.over).le)
  let b' : Place F → F := fun v => ⟨b (liftWorld v), hb.mem _⟩
  have hb' : ∀ᶠ v in cofinite, b' v = 0 := by
    rw [cofinite_place_iff]
    filter_upwards [hb.fin] with p hp e
    exact Subtype.ext ((hb.onField.over.lift_place _).trans (hp e))
  obtain ⟨x,hx,h⟩ := AdFrame.approx d' hdeg' b' hb'
    (fun h => Subtype.ext (hb.onField (compat h)))
  refine ⟨x,x.property,fun h0 => hx (Subtype.ext h0),fun w => ?_⟩
  specialize h (place F w)
  rw [place_abs] at h
  change w.v ((x:ℂ) - b _) ≤ Real.exp (d _) at h
  rwa [hb.onField.over.lift_place, d.onField.over.lift_place] at h

/-! ## Rounding finite places -/

private def step : Option Nat.Primes → ℝ
  | none => 0
  | some p => Real.log p.val

private theorem step_pos (p : Nat.Primes) : 0 < step (some p) :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

private def lower : Option Nat.Primes → ℝ → ℝ
  | none, x => x
  | some p, x => ⌊x / step (some p)⌋ * step (some p)

private theorem lower_zero (p) : lower p 0 = 0 := by
  cases p <;> simp [lower]

private theorem lower_le (p) (x : ℝ) : lower p x ≤ x := by
  cases p
  · exact le_rfl
  · exact (le_div_iff₀ (step_pos _)).mp (Int.floor_le _)

private theorem le_lower_add (p) (x : ℝ) : x ≤ lower p x + step p := by
  cases p with
  | none => simp [lower,step]
  | some p =>
    rw [lower, ← add_one_mul, ← div_le_iff₀ (step_pos _)]
    exact (Int.lt_floor_add_one _).le

private theorem lower_fits (w : World) (hw : w.base ≠ none) (x : ℝ) :
    ∃ y : F, w.v y = Real.exp (lower w.base x) := by
  cases w with
  | inf => simp at hw
  | @fin p σ =>
    let n := ⌊x / step (some p)⌋
    refine ⟨((p.val : F)⁻¹)^n, ?_⟩
    have hp : ((World.fin σ).spot F).abs (p.val : F) = _ :=
      Spot.abs_prime (r := p) _
    rw [← World.spot_abs, map_zpow₀, map_inv₀, hp, inv_inv,
      World.base_fin, lower, step, ← Real.log_zpow, Real.exp_log
        (zpow_pos (by exact_mod_cast p.prop.pos) _)]
    rfl

variable [NumberField F]

/-- Round scalings to value group with a bounded loss. -/
theorem round_scalings (d : Budget F) :
    ∃ g : Budget F, 0 ≤ g ∧
      ∀ t : ℝ, ∃ e : Budget F, e.Fits ∧ e ≤ t • d ∧ t • d ≤ e + g := by
  let g : Budget F := of_av le_rfl (fun w => if d w = 0 then 0 else step w.base)
    (d.onField.comp₂ OnField.base (fun x p => if x = 0 then 0 else step p)) (by
      filter_upwards [d.fin] with p hp e using ite_eq_left (hp e))
  have g_eq (w) : g w = if d w = 0 then 0 else step w.base := rfl
  refine ⟨g,le_def.mpr (fun w => ?_),fun t => ?_⟩
  · rw [zero_apply,g_eq]
    split
    · exact le_rfl
    · cases w
      · exact le_rfl
      · exact (step_pos _).le
  · let e : Budget F := of_av le_rfl (fun w => lower w.base ((t • d) w))
      (OnField.base.comp₂ (t • d).onField lower) (by
        filter_upwards [(t • d).fin] with p hp σ
        rw [val_eq_coe] at hp
        rw [hp σ, lower_zero])
    refine ⟨e,fun w hw => lower_fits w hw _, fun _ => lower_le .., le_def.mpr (fun w => ?_)⟩
    rw [add_apply,g_eq]
    split
    · rename_i h
      change _ ≤ lower _ ((t • d) w) + 0
      simp [h,lower_zero]
    · exact le_lower_add ..

/-- For a fixed nonnegative-degree divisor, approximation works for
*all* nonnegative scalings and *all* admissible targets, with a fixed
additive error only at infinity. -/
theorem approx_scalings (hd : 0 ≤ d.degree) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), (t • d + C • rat none).ApproxOK := by
  obtain ⟨C,C0,hC⟩ := approx_cost F
  obtain ⟨g,g0,hg⟩ := d.round_scalings
  refine ⟨C+g.degree,add_nonneg C0 (degree_nonneg g0),fun t ht => ?_⟩
  obtain ⟨e,he,h₁,h₂⟩ := hg t
  refine (hC _ (he.add (.arch _)) ?_).mono (add_le_add_left h₁ _)
  rw [degree_add, degree_smul, degree_rat, mul_one]
  have h := degree_mono h₂
  rw [degree_add, degree_smul] at h
  linarith [mul_nonneg ht hd]

end OAI.NumberTheory.BSD.Lit.Budget

end
end
