module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Bearing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes.Score
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Four-test calibration set

Reflecting proof, ADS iprice. For the packet solution with pilot
(but no controls yet) we want known, transversal responses to shifting
tests. Here we construct a cheap right inverse to the kick. It's a
triangular linear system:

* clock: zonal test on primary;
* lateral rotations: mixed tests on primary;
* vertical rotation: mixed test on another site.

The clock test doesn't excite transverse kicks by axial symmetry;
even non-axisymmetric tests on primary don't excite vertical kick, by
phase Ward. The diagonal blocks are invertible by the reference
packet calculation, with room to spare.

These test responses don't depend on any satellite occupations.
We also get a nonzero reading on some mixed test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix

variable [Request] [Design] [Block] [Loom]

variable [Lit] [Tide] [FloodLaw]

def Reaches (b : ℝ) (v : Lever → K) : Prop :=
  ∃ β, Ink b β ∧ (∀ lam, hit lam Lit.x.X β = hit 1 Lit.x.X β) ∧
    ∀ lam, kick lam Lit.x.X β = v

class Mallet : Prop where
  all (j) : Reaches (-c 55 : ℝ) (pin j)
  mixed : ∃ β, Ink (-c 55 : ℝ) β ∧ (∀ i, Phosphor.Mixed (β i)) ∧
    ∀ lam, ExactPrice 0 (hit lam Lit.x.X β)

variable [Mallet]

def anchor (j : Lever) : Script := (Mallet.all j).choose

theorem anchor_ink (j) : Ink (-c 55 : ℝ) (anchor j) :=
  (Mallet.all j).choose_spec.1

theorem anchor_hit (j lam) :
    hit lam Lit.x.X (anchor j) = hit 1 Lit.x.X (anchor j) :=
  (Mallet.all j).choose_spec.2.1 _

theorem anchor_kick (j lam) : kick lam Lit.x.X (anchor j) = pin j :=
  (Mallet.all j).choose_spec.2.2 _

end
end

noncomputable section

open ZoomCalc Pack Screen Matrix Phosphor

variable [Request] [Design] [Block] [Loom]
  {b p : ℝ} {v w : Lever → K} {i : Site} {χ : Signal}

/-! ## Elementary linear algebra -/

omit [Loom] in
theorem det_close {A B : KMat 2 2} (ha : Price 0 A) (h : Price 1 (B - A))
    (hd : ExactPrice 0 A.det) : ExactPrice 0 B.det := by
  have f i j k l : Price 1 (B i j * B k l - A i j * A k l) := by
    have g i j : Price 1 (B i j - A i j) := h i j
    rw [← sub_add_sub_cancel _ (A i j * B k l), ← sub_mul, ← mul_sub]
    zprice [g i j, g k l, ha i j, ha k l]
  have sub : Price 1 (B.det - A.det) := by
    rw [det_fin_two, det_fin_two, sub_sub_sub_comm]
    exact (f ..).sub (f ..)
  zprice [hd, sub]

omit [Loom] in
theorem decode {A B : KMat 2 2} (ha : Price 0 A) (h : Price 1 (B - A))
    (hd : ExactPrice 0 A.det) {y : Fin 2 → K} (hy : Price p y) :
    ∃ s : Fin 2 → K, Price p s ∧ ∀ j, ∑ i, s i * B i j = y j := by
  have d := det_close ha h hd
  have hb : Price 0 B := by zprice [ha, h]
  have adj : Price 0 B.adjugate := by
    rw [adjugate_fin_two]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hb 1 1
    · exact (hb 0 1).neg
    · exact (hb 1 0).neg
    · exact hb 0 0
  have inv : Price 0 B⁻¹ := by
    rw [inv_def, Ring.inverse_eq_inv]
    zprice [adj, d]
  refine ⟨y ᵥ* B⁻¹, fun i => ?_, ?_⟩
  · change Price p (∑ j, y j * B⁻¹ j i)
    refine Price.sum fun j _ => ?_
    zprice [hy j, inv j i]
  · exact congrFun (show (y ᵥ* B⁻¹) ᵥ* B = y by
      rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d.ne_zero), vecMul_one])

/-! ## Zonal and mixed -/

omit [Loom] in
theorem zonal_rot (h : Zonal χ) (θ) : Tide.rot (KS3.az θ) χ = χ := by
  let R := (KS3.az θ).rotate
  have end_col (i) : R i 2 = if i = 2 then 1 else 0 := by
    rw [show R = _ from KS3.az_matrix θ]; fin_cases i <;> rfl
  funext t
  have e i j : (χ t).1 i j = if i = 2 then (if j = 2 then (χ t).1 2 2 else 0) else 0 := by
    split
    · split
      · subst i; subst j; rfl
      · exact not_ne_iff.mp fun g => by have := ((h t).2 _ _ g).2; contradiction
    · exact not_ne_iff.mp fun g => by have := ((h t).2 _ _ g).1; contradiction
  change Spectrum.observe Rᵀ (χ t) = χ t
  apply Prod.ext
  · ext i j
    change (Rᵀᵀ * (χ t).1 * Rᵀ) i j = _
    rw [transpose_transpose, mul_apply]
    conv_lhs =>
      arg 2
      ext k
      rw [mul_apply]
      arg 1
      arg 2
      ext l
      rw [e l k]
    rw [e i j]
    simp [end_col]
  · funext i j
    simp [Spectrum.observe, (h t).1]

omit [Loom] in
theorem mixed_tilt [ArcTheory] (h : Mixed χ) : Mixed (Tide.dTilt (pin 2) χ) := by
  let A := Lab.skewAxle (pin 2)
  have r (j) : A 2 j = 0 := by
    simp [A, Lab.skewAxle, cross3, arr3, pin]
  have d (i) : A i 2 = 0 := by
    fin_cases i <;> simp [A, Lab.skewAxle, cross3, arr3, pin]
  intro t
  rw [Tide.dTilt_apply, show χ t = ((χ t).1, 0) from Prod.ext rfl (h t).1,
    Spectrum.dObs_pair]
  refine ⟨rfl, fun i j g => ?_⟩
  by_contra hn
  apply g
  change (Aᵀ * (χ t).1 + (χ t).1 * A) i j = 0
  rw [Matrix.add_apply, mul_apply, mul_apply]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (zero_add 0)
  · apply Finset.sum_eq_zero
    intro k _
    rw [transpose_apply]
    by_cases e : (χ t).1 k j = 0
    · rw [e, mul_zero]
    · rw [((h t).2 _ _ e).1, r, zero_mul]
  · apply Finset.sum_eq_zero
    intro k _
    by_cases e : (χ t).1 i k = 0
    · rw [e, zero_mul]
    · rw [not_not.mp (fun hj => hn ⟨((h t).2 _ _ e).1, hj⟩), d, mul_zero]

/-! ## Building kicks -/

variable [Lit] [Tide] [FloodLaw]

theorem Reaches.zero : Reaches b 0 :=
  ⟨0, .zero, fun _ => by rw [LinearMap.map_zero, LinearMap.map_zero],
    fun _ => LinearMap.map_zero _⟩

theorem Reaches.add : Reaches b v → Reaches b w → Reaches b (v+w)
  | ⟨_, f, g, h⟩, ⟨_, f', g', h'⟩ =>
    ⟨_, f.add f', fun _ => by rw [map_add, map_add, g, g'],
      fun _ => by rw [map_add, h, h']⟩

theorem Reaches.sum {ι : Type} {s : Finset ι} {v : ι → Lever → K}
    (h : ∀ i ∈ s, Reaches b (v i)) : Reaches b (∑ i ∈ s, v i) :=
  Finset.sum_induction v _ (fun _ _ => Reaches.add) Reaches.zero h

theorem Reaches.mono (hv : Reaches b v) (hp : p ≤ b) : Reaches p v :=
  let ⟨_, f, g, h⟩ := hv
  ⟨_, f.mono hp, g, h⟩

theorem Reaches.smul (hv : Reaches b v) {a : K} (ha : Price p a) :
    Reaches (p+b) (a • v) :=
  let ⟨_, f, g, h⟩ := hv
  ⟨_, f.smul ha, fun _ => by rw [map_smul, map_smul, g],
    fun _ => by rw [map_smul, h]⟩

def solo (i : Site) (χ : Signal) : Script := fun j => spot i j • χ

omit [Lit] [Tide] [FloodLaw] in
theorem solo_ink (h : BroadAt 0 χ) (i) : Ink (-100) (solo i χ) := by
  refine ⟨fun _ => (h.test.mono (by unfold baseTier; zprice [])).smul _,
    ((LiftsOn.id.fst).post (lifts_spot i)).smul ((LiftsOn.id.snd).post h.reg.liftsOn), fun j => ?_⟩
  by_cases e : j = i
  · rw [solo, spot, ite_eq_left e, one_smul]; exact h.price
  · rw [solo, spot, ite_eq_right e, zero_smul]; exact .zero

-- Shared ambient data in internal proofs.

set_option linter.unusedSectionVars false

variable [Loft] [Vapor] [Beacon] [Quay] [FitTheory] [SiteTheory]
  [LoftLaws] [Degree.PairTheory] [ArcTheory] [KmanTheory] [TideDetail] [Phosphor]

def stroke (i : Site) (χ : Signal) := jab i 1 (Lit.x.X i) χ

theorem steady (hi : (Loft.tray i).flag 0 = 0) (m χ) :
    flash m (Lit.x.X i) χ = flash 1 (Lit.x.X i) χ := by
  rw [flash_integral, flash_integral]
  apply integralZ_congr
  intro w _
  dsimp only
  by_cases e : Lit.x.X i w = 0
  · rw [e, kip2_zero_left, KC.zero_re, mul_zero, mul_zero]
  have d : w 0 = 0 := not_ne_iff.mp fun g =>
    (((Quay.deck.fits.site i).shot e).1.uses g).2.1 hi
  rw [satDeg_eq_zero.mpr d, pow_zero, pow_zero]

theorem solo_hit (hi : (Loft.tray i).flag 0 = 0) (lam χ) :
    hit lam Lit.x.X (solo i χ) = flash 1 (Lit.x.X i) χ := by
  rw [hit_sum, siteZ_single i, solo, spot, ite_eq_left rfl, one_smul, steady hi]
  intro j hj
  rw [solo, spot, ite_eq_right hj, zero_smul, map_zero]

theorem basic (h : BroadAt 0 χ) : Tide.Test 1.1 χ := h.test.mono (by norm_num)

theorem strike_reaches (hi : (Loft.tray i).flag 0 = 0) (h : BroadAt 0 χ) :
    Reaches (-100) (stroke i χ) := by
  refine ⟨_, solo_ink h i, fun _ => by rw [solo_hit hi, solo_hit hi], ?_⟩
  intro lam; funext j
  have e := jab_flash (basic h) (lit_plain.site i)
  rw [kick_sum, siteZ_single i, solo, spot, ite_eq_left rfl, one_smul, stroke,
    e, e, steady hi]
  intro j hj
  rw [solo, spot, ite_eq_right hj, zero_smul, map_zero]; rfl

theorem cost (h : BroadAt 0 χ) (i) : Price (-c 42 : ℝ) (stroke i χ) :=
  (jab_price (basic h) h.price .one (lit_plain.site i) (lit_price i) i).mono (by zprice [])

theorem leading (h : BroadAt 0 χ) (i j) :
    Price 1 (stroke i χ j - spark i (nudge i χ j)) := by
  have d := jab_sub (basic h) h.price .one (lit_plain.site i) (loft_plain.site i)
    (lit_price i) (loft_price i) (Quay.close i) i j
  rw [Pi.sub_apply, jab_flash (basic h) (loft_plain.site i), flash_one] at d
  exact d.mono (by zprice [])

theorem exact_stroke (h : BroadAt 0 χ) (i j)
    (hs : ExactPrice 0 (spark i (nudge i χ j))) : ExactPrice 0 (stroke i χ j) := by
  zprice [leading h i j, hs]

/-! ## Triangularity -/

theorem stroke_z (h : BroadAt 0 χ) : stroke 0 χ (some 2) = 0 := by
  have e : pin (2 : Fin 3) = arr3 0 0 1 := by
    funext i
    fin_cases i <;> simp [pin, arr3]
  have d := (lit_plain.site 0).rotation.hasDifZ_az (Loft.wind 0)
  change HasDifZ (fun t => Sheaf.turn _ t _) _ _ _ at d
  simp only [Quay.fixed] at d
  have d0 := d.uniq (.const _)
  have hz := congrArg (budPair 1 (testCol χ (Lit.x.X 0))) d0
  rw [budPair_bilinear.add_right,
    budPair_rPhase_eq_zero (FloodLaw.tap (basic h) (lit_plain.site 0) 1),
    add_zero, budPair_bilinear.zero_right, ← e] at hz
  exact hz

theorem stroke_lat (h : BroadAt 0 χ) (hz : Zonal χ) (j : Fin 2) :
    stroke 0 χ (some j.castSucc) = 0 := by
  have e := FloodLaw.torque_az (basic h) (lit_plain.site 0)
    K.pi (K.pi • Loft.wind 0) 1
  have f := Quay.fixed K.pi
  rw [Sheaf.turn] at f
  have y : yaw K.pi = -1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [yaw]
  rw [zonal_rot hz, f, y, neg_mulVec, one_mulVec] at e
  exact neg_eq_self.mp (congrFun e.symm j)

theorem clock_reach (pv : Price p v) (hv : ∀ j, v (some j) = 0) : Reaches (p-100) v := by
  obtain ⟨χ, h, hz, hs⟩ := Phosphor.clock
  have e := exact_stroke h 0 none (by rw [nudge, ite_eq_left rfl]; exact hs)
  have eq : (v none / stroke 0 χ none) • stroke 0 χ = v := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    cases j with
    | none => exact div_mul_cancel₀ _ e.ne_zero
    | some j =>
      rw [hv]
      refine mul_eq_zero_of_right _ ?_
      exact Fin.lastCases (stroke_z h) (stroke_lat h hz) j
  rw [← eq]
  exact (strike_reaches LoftLaws.primary h).smul (p := p) (by zprice [e, pv none])

local notation "L" j => some (Fin.castSucc j)

theorem tilt_reach (pv : Price p v) (hv : v (some 2) = 0) : Reaches (p-c 44) v := by
  obtain ⟨χ, h, ha, hd⟩ := Phosphor.tilt
  let B := Matrix.of fun i j => stroke 0 (χ i) (L j)
  have d : Price 1 (B - turn χ) := fun i j => leading (h i).1 0 (L j)
  obtain ⟨s, ps, eq⟩ := decode ha d hd (y := fun j => v (L j)) (fun j => pv (L j))
  let w := ∑ i, s i • stroke 0 (χ i)
  have pw : Price (p-c 42) w :=
    Price.sum fun i _ => (ps i).smul (cost (h i).1 0)
  have rw₀ : Reaches (p-100) w :=
    Reaches.sum fun i _ => (strike_reaches LoftLaws.primary (h i).1).smul (ps i)
  have rem (j) : (v-w) (some j) = 0 := by
    unfold w
    rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero]
    refine Fin.lastCases ?_ (fun j => (eq j).symm) j
    rw [show (Fin.last 2) = 2 from rfl, hv]
    exact (Finset.sum_eq_zero fun i _ =>
      by rw [Pi.smul_apply, stroke_z (h i).1, smul_zero]).symm
  have rw₁ := clock_reach ((pv.mono (by zprice [])).sub pw) rem
  exact sub_add_cancel v w ▸ (rw₁.mono (by zprice [])).add (rw₀.mono (by zprice []))

theorem reach (pv : Price 0 v) : Reaches (-c 55 : ℝ) v := by
  obtain ⟨i, _, hi, χ, h, _, hs⟩ := Phosphor.azimuth
  have e := exact_stroke h i (some 2) hs
  let a := v (some 2) / stroke i χ (some 2)
  have pa : Price 0 a := by unfold a; zprice [pv (some 2), e]
  have pw := pa.smul (cost h i)
  have rem : (v - a • stroke i χ) (some 2) = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ e.ne_zero).symm
  have rw₁ := tilt_reach ((pv.mono (by zprice [])).sub pw) rem
  have rw₀ := (strike_reaches hi h).smul pa
  rw [← sub_add_cancel v (a • stroke i χ)]
  exact (rw₁.mono (by zprice [])).add (rw₀.mono (by zprice []))

set_option linter.unusedSectionVars true in
public theorem makeMallet : Mallet where
  all j := reach (pin_price j)
  mixed := by
    obtain ⟨i, _, hi, χ, h, hm, hs⟩ := Phosphor.azimuth
    have e := exact_stroke h i (some 2) hs
    rw [stroke, jab_flash (basic h) (lit_plain.site i), nudge] at e
    let ψ := Tide.dTilt (pin 2) χ
    have hp : BroadAt 0 ψ :=
      BroadAt.of_test (h.test.dTilt _) (by
        simpa only [ψ, zero_add] using tilt_price (pin_price 2) h.price)
    refine ⟨_, (solo_ink hp i).mono (by zprice []), fun j => ?_, fun lam => ?_⟩
    · rw [solo, spot]
      split
      · rw [one_smul]; exact mixed_tilt hm
      · rw [zero_smul]
        exact fun _ => ⟨rfl, fun _ _ g => (g rfl).elim⟩
    · rw [solo_hit hi]; exact e

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Chimes.makeMallet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes
