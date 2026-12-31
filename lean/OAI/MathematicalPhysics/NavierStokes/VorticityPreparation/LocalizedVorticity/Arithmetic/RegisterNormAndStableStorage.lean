module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.LimitingProfile
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PackingEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.DensityOfSmoothInputs
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Extract
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Register norm and stable storage

* Work in the split coordinates of `write:norm`, with the max norm.
  Show equivalence with the ambient weighted norm (`calibrated`).
* Derive the restoration conclusion `RegisterNormAndStableStorage` from cubic accuracy and
  holomorphy (`stability`).
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric

namespace VorticityPreparation.LocalizedVorticity.Arithmetic
open scoped FastVector

/-! ## Register norm

It's convenient to express it in linear tests, true also for arrays
by taking one test at one port at a time.
-/

section
variable {p : Cell} {f g : VF} {r : Register} {A C : ℝ} {ι : Type} {X Y : ι → VF}

def weight (x : R3) := (1 + ‖x‖) ^ 6

theorem one_le_weight (x : R3) : 1 ≤ weight x :=
  one_le_pow₀ (by simp)

def observe (x : R3) : VF →ₗ[ℂ] C3 :=
  (weight x : ℂ) • LinearMap.proj x

theorem observe_apply (x : R3) (f : VF) : observe x f = (weight x : ℂ) • f x := rfl

theorem norm_observe (x : R3) (f : VF) : ‖observe x f‖ = weight x * ‖f x‖ := by
  rw [observe_apply, norm_smul, Complex.norm_of_nonneg (zero_le_one.trans (one_le_weight x))]

theorem weightNorm_le (hf : ∀ x, ‖observe x f‖ ≤ A) : weightNorm f ≤ A :=
  ciSup_le fun x => (norm_observe x f).symm.le.trans (hf x)

theorem observe_le (hf : IsState p f) (x : R3) : ‖observe x f‖ ≤ weightNorm f := by
  have hc : Continuous (fun x => weight x * ‖f x‖) :=
    (by unfold weight; fun_prop : Continuous weight).mul hf.cont.norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) p.regRad).bddAbove_image hc.continuousOn
  rw [norm_observe]
  exact le_ciSup (f := fun y => weight y * ‖f y‖) ⟨max B 0, by
    rintro _ ⟨y, rfl⟩
    rcases le_or_gt ‖y‖ p.regRad with hy | hy
    · exact (hB ⟨y, mem_closedBall_zero_iff.mpr hy, rfl⟩).trans (le_max_left _ _)
    · dsimp only
      rw [hf.supp hy, norm_zero, mul_zero]
      exact le_max_right ..⟩ x

theorem sup_weight (hf : IsState p f) : SupLe f (weightNorm f) :=
  fun x => (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight x)).trans
    ((norm_observe x f).symm.le.trans (observe_le hf x))

theorem weight_le (hf : IsState p f) (hb : SupLe f A) :
    weightNorm f ≤ (1 + p.regRad) ^ 6 * A :=
  weightNorm_le fun x => by
    rw [norm_observe, weight]
    rcases le_or_gt ‖x‖ p.regRad with hx | hx
    · gcongr; exact hb x
    · rw [hf.supp hx, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) hb.nonneg

def written (r : Register) : ℂ →ₗ[ℂ] VF :=
  LinearMap.toSpanSingleton ℂ VF r.profile

theorem written_apply (r : Register) (z) : written r z = write r z := rfl

/-- Linear residual test. Together with the reading, determines the norm. -/
def test (r : Register) (x : R3) : VF →ₗ[ℂ] C3 :=
  observe x ∘ₗ (LinearMap.id - (written r) ∘ₗ r.read)

theorem test_apply (r : Register) (x) (f) :
    test r x f = observe x (f - write r (r.read f)) := rfl

theorem read_le (r : Register) (f : VF) : ‖r.read f‖ ≤ regNorm r f := le_max_left ..

theorem reg_nonneg (r : Register) (f : VF) : 0 ≤ regNorm r f :=
  (norm_nonneg _).trans (read_le r f)

theorem reg_le (h : ‖r.read f‖ ≤ A) (ht : ∀ x, ‖test r x f‖ ≤ A) :
    regNorm r f ≤ A :=
  max_le h (weightNorm_le ht)

@[simp] theorem reg_zero (r : Register) : regNorm r 0 = 0 :=
  le_antisymm (reg_le (by simp) (by simp)) (reg_nonneg ..)

theorem array_le (hA : 0 ≤ A) (h : ∀ i, regNorm r (X i) ≤ A) :
    arrayNorm r X ≤ A := by
  cases isEmpty_or_nonempty ι
  · simpa [arrayNorm]
  · exact ciSup_le h

section
variable [Finite ι]

theorem index_le (r : Register) (X : ι → VF) (i) : regNorm r (X i) ≤ arrayNorm r X :=
  le_ciSup (f := fun j => regNorm r (X j)) (finite_range _).bddAbove i

theorem array_nonneg (r : Register) (X : ι → VF) : 0 ≤ arrayNorm r X := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · simp [arrayNorm]
  · exact (reg_nonneg ..).trans (index_le r X i)

@[simp]
theorem array_zero (r : Register) : arrayNorm r (0 : ι → VF) = 0 :=
  le_antisymm (array_le le_rfl fun _ => (reg_zero _).le) (array_nonneg ..)
end

namespace Calibrated
variable (h : Calibrated p r C)
include h

theorem norm_sub_write (z z' : ℂ) :
    regNorm r (write r z - write r z') = ‖z - z'‖ := by
  rw [← written_apply, ← written_apply, ← map_sub, written_apply, h.norm]

theorem sup (hf : IsState p f) : SupLe f (C * regNorm r f) :=
  (sup_weight hf).mono (h.equiv f hf).2

theorem pos (hf : IsState p f) (hf0 : f ≠ 0) : 0 < regNorm r f :=
  (reg_nonneg ..).lt_of_ne fun he => hf0 <| funext fun x =>
    norm_le_zero_iff.mp ((h.sup hf x).trans (by rw [← he, mul_zero]))

theorem array_pos [Finite ι] (hX : X ∈ Arrays p ι) (hne : X ≠ 0) :
    0 < arrayNorm r X := by
  obtain ⟨i, hi⟩ : ∃ i, X i ≠ 0 := not_forall.mp (fun h' => hne (funext h'))
  exact (h.pos (hX i) hi).trans_le (index_le _ _ _)

theorem test_le (hf : IsState p f) (x) : ‖test r x f‖ ≤ regNorm r f :=
  (observe_le (hf.sub (h.state _)) x).trans (le_max_right ..)

theorem reg_add (hf : IsState p f) (hg : IsState p g) :
    regNorm r (f + g) ≤ regNorm r f + regNorm r g := by
  apply reg_le
  · rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (read_le ..) (read_le ..))
  · intro x; rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (h.test_le hf _) (h.test_le hg _))

theorem reg_smul (hf : IsState p f) (z : ℂ) :
    regNorm r (z • f) ≤ ‖z‖ * regNorm r f := by
  apply reg_le
  · rw [map_smul, norm_smul]
    gcongr; exact read_le ..
  · intro x; rw [map_smul, norm_smul]
    gcongr; exact h.test_le hf _

variable [Finite ι]

theorem add (hX : X ∈ Arrays p ι) (hY : Y ∈ Arrays p ι) :
    arrayNorm r (X + Y) ≤ arrayNorm r X + arrayNorm r Y :=
  array_le (add_nonneg (array_nonneg ..) (array_nonneg ..)) fun i =>
    (h.reg_add (hX i) (hY i)).trans (add_le_add (index_le ..) (index_le ..))

theorem smul (hX : X ∈ Arrays p ι) (z : ℂ) :
    arrayNorm r (z • X) ≤ ‖z‖ * arrayNorm r X :=
  array_le (mul_nonneg (norm_nonneg _) (array_nonneg ..)) fun i =>
    (h.reg_smul (hX i) z).trans (mul_le_mul_of_nonneg_left (index_le ..) (norm_nonneg _))

theorem sub (hX : X ∈ Arrays p ι) (hY : Y ∈ Arrays p ι) :
    arrayNorm r (X - Y) ≤ arrayNorm r X + arrayNorm r Y := by
  have hneg : (-1 : ℂ) • Y ∈ Arrays p ι := fun i => (hY i).smul _
  simpa [sub_eq_add_neg] using (h.add hX hneg).trans (add_le_add le_rfl (h.smul hY _))

end Calibrated

theorem add_arrays (hX : X ∈ Arrays p ι) (hY : Y ∈ Arrays p ι) :
    X + Y ∈ Arrays p ι := fun i => (hX i).add (hY i)

theorem sub_arrays (hX : X ∈ Arrays p ι) (hY : Y ∈ Arrays p ι) :
    X - Y ∈ Arrays p ι := fun i => (hX i).sub (hY i)

theorem smul_arrays (hX : X ∈ Arrays p ι) (z : ℂ) :
    z • X ∈ Arrays p ι := fun i => (hX i).smul z

end

/-! ## Uniform register norm equivalence

The profile in our coordinate split has bounded weighted norm: on
its support multiply the additive template error by at most a small
power; for the template itself use Gaussian decay. Thus the split
norm, convenient for exact estimates on the pure-profile direction,
is equivalent to the weighted one with absolute constants.
-/

section
def splitCost : ℝ := 10 ^ 15 * readCost

theorem one_le_splitCost : 1 ≤ splitCost := by
  unfold splitCost; pay [ten_le_readCost]

variable {r : Register} {p : Cell} (hr : r.Good (p.N / 128))
  (hn : 128 ≤ p.N)
include hr hn

theorem profile_isPacket : IsPacket p.regRad r.profile :=
  hr.toIsPacket.mono (by unfold Cell.regRad; pay [hn])

theorem profile_weight (x : R3) :
    ‖observe x r.profile‖ ≤ 10 ^ 12 := by
  rw [norm_observe, weight]
  rcases lt_or_ge ((p.N / 128) ^ (0.07 : ℝ)) ‖x‖ with hx | hx
  · rw [hr.supp hx, norm_zero, mul_zero]; positivity
  have ht := Real.pow_div_factorial_le_exp (‖x‖ ^ 2 / 8) (by positivity) 3
  norm_num [Nat.factorial] at ht
  have he := norm_le_norm_sub_add (r.profile x) (template x)
  pay [hn, hx, ht, he, template_tail x, hr.profile_close x,
    lin% (show 0 ≤ ‖x‖ ^ 2 by positivity)]

theorem calibrated : Calibrated p r splitCost := by
  have st (z : ℂ) : IsState p (write r z) :=
    IsPacket.weak ((profile_isPacket hr hn).smul _)
  have rd (z : ℂ) : r.read (write r z) = z := by
    rw [write, map_smul, hr.read_profile, smul_eq_mul, mul_one]
  refine ⟨hr, st, rd, fun z => ?_, fun f hf => ?_⟩
  · apply le_antisymm
    · exact reg_le (by rw [rd]) (fun x => by
        rw [test_apply, rd, sub_self, map_zero, norm_zero]; exact norm_nonneg _)
    · exact (congrArg norm (rd z)).symm.le.trans (read_le ..)
  · have h₁ := hr.read_bd (sup_weight hf)
    have h₂ (x) : ‖observe x (write r (r.read f))‖ ≤ ‖r.read f‖ * 10 ^ 12 := by
      rw [write, map_smul, norm_smul]
      gcongr; exact profile_weight hr hn x
    unfold splitCost
    constructor
    · refine reg_le (by pay [h₁, ten_le_readCost, (sup_weight hf).nonneg]) (fun x => ?_)
      rw [test_apply, map_sub]
      pay [observe_le hf x, h₂ x, h₁, ten_le_readCost]
    · apply weightNorm_le
      intro x
      have h₃ := (observe_le (hf.sub (st (r.read f))) x).trans
        (le_max_right .. : _ ≤ regNorm r f)
      rw [map_sub] at h₃
      apply (norm_le_norm_sub_add _ (observe x (write r (r.read f)))).trans
      change _ ≤ regNorm r f at h₃
      pay [h₃, h₂ x, read_le r f, ten_le_readCost]

end

/-! ## Stable restoration

Use the disk estimate directly on the small neighborhood of a sign,
testing the output difference in the two register coordinates. In
particular no factor depending on array size or support radius is lost.

Cf. Paper I, restoration by a cubic.
-/

section
def cubic (z : ℂ) := (3 * z - z ^ 3) / 2

theorem cubic_fix {z : ℂ} (hz : z = 0 ∨ z = 1 ∨ z = -1) : cubic z = z := by
  rcases hz with rfl | rfl | rfl <;> norm_num [cubic]

theorem cubic_near {z s : ℂ} (hs : s = 1 ∨ s = -1)
    (hz : ‖z - s‖ ≤ 6 / 100) : ‖cubic z - s‖ ≤ 8 / 1000 := by
  have eq : cubic z - s = - ((z - s) ^ 2 * (3 * s + (z - s))) / 2 := by
    rcases hs with rfl | rfl <;> unfold cubic <;> ring
  have hn : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hd : ‖3 * s + (z - s)‖ ≤ 4 :=
    (norm_add_le ..).trans ((add_le_add le_rfl hz).trans (by rw [norm_mul, hn]; norm_num))
  rw [eq, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_ofNat]
  exact (show _ ≤ (6 / 100 : ℝ) ^ 2 * 4 / 2 by gcongr).trans (by norm_num)

variable {p : Cell} {r : Register} {ι : Type} {C : ℝ}

namespace Calibrated

/-- Schwarz estimate in register norm. -/
theorem disk (h : Calibrated p r C) (hC : 0 ≤ C)
    {R M : ℝ} (hR : 0 < R) {f : ℂ → VF}
    (hf : ∀ z ∈ ball (0 : ℂ) R, IsState p (f z))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => f z x) (ball 0 R))
    (hb : ∀ z ∈ ball (0 : ℂ) R, regNorm r (f z) ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    regNorm r (f z - f 0) ≤ 2 * M / R * ‖z‖ := by
  have read : DifferentiableOn ℂ (fun z => r.read (f z)) (ball 0 R) :=
    hol_field_op r.read (fun _ _ _ _ => map_sub _ _ _) (fun _ _ _ => map_smul _ _ _)
      (fun _ _ _ => h.read_bd) isOpen_ball (fun w hw => (hf w hw).cont)
      (fun w hw => (h.sup (hf w hw)).mono
        (mul_le_mul_of_nonneg_left (hb w hw) hC)) hd
  apply reg_le
  · rw [map_sub, ← dist_eq_norm, ← dist_zero_right z]
    exact Holo.dist_le hR read (fun w hw => (read_le ..).trans (hb w hw)) hz
  · intro x
    have test : DifferentiableOn ℂ (fun z => test r x (f z)) (ball 0 R) :=
      ((hd x).sub (read.smul (differentiableOn_const (r.profile x)))).const_smul (weight x : ℂ)
    rw [map_sub, ← dist_eq_norm, ← dist_zero_right z]
    exact Holo.dist_le hR test (fun w hw => (h.test_le (hf w hw) x).trans (hb w hw)) hz

variable [Finite ι] (h : Calibrated p r C)
  {s : ι → ℂ} {X Y : ι → VF}
include h

omit [Finite ι] in
theorem center_mem (s : ι → ℂ) : center r s ∈ Arrays p ι := fun _ => h.state _

theorem center_ball (s : ι → ℂ) : center r s ∈ signBall p r s :=
  ⟨⟨h.center_mem s, fun i hi => by simp [center, write, hi]⟩,
    by rw [sub_self, array_zero]; unfold ballRadius; positivity⟩

theorem small (hs : alphabet s)
    (hX : X ∈ Arrays p ι) (hb : arrayNorm r (X - center r s) ≤ 6 / 100) :
    arrayNorm r X ≤ 2 := by
  have hc : arrayNorm r (center r s) ≤ 1 :=
    array_le zero_le_one fun i => by
      rw [center, h.norm]
      rcases hs i with eq | eq | eq <;> simp [eq]
  have := h.add (sub_arrays hX (h.center_mem s)) (h.center_mem s)
  rw [sub_add_cancel] at this
  exact this.trans ((add_le_add hb hc).trans (by norm_num))

theorem safe (hs : alphabet s) (hX : X ∈ signBall p r s) :
    arrayNorm r X ≤ 2 :=
  h.small hs hX.1.1 (hX.2.trans (by norm_num [ballRadius]))

end Calibrated

/-- Transfer law of a restoration instruction: cubic accuracy + holomorphy,
on the 2-ball about zero (even with rough input data). -/
structure Restores (p : Cell) (r : Register)
    (F : (ι → VF) → (ι → VF)) : Prop where
  blank (X) : X ∈ Arrays p ι → arrayNorm r X ≤ 2 → ∀ i, X i = 0 → F X i = 0
  point (X) : X ∈ Arrays p ι → arrayNorm r X ≤ 2 →
    ∀ i, Accurate p r (F X i) (cubic (r.read (X i)))
  hol {U : Set ℂ} {X : ℂ → ι → VF}
    (hU : IsOpen U) (hX : ∀ z ∈ U, X z ∈ Arrays p ι)
    (hb : ∀ z ∈ U, arrayNorm r (X z) ≤ 2)
    (hd : ∀ i x, DifferentiableOn ℂ (fun z => X z i x) U) :
    ∀ i x, DifferentiableOn ℂ (fun z => F (X z) i x) U

namespace Restores

variable [Finite ι] {F : (ι → VF) → (ι → VF)} (h : Restores p r F)
  (hr : Calibrated p r C) (ha : accuracy p ∈ Icc 0 (1 / 1000))
  {s : ι → ℂ} (hs : alphabet s)
  {X Y : ι → VF}
include h hr ha hs

theorem near (hX : X ∈ Arrays p ι) (hb : arrayNorm r (X - center r s) ≤ 6 / 100)
    (i) (hi : s i = 1 ∨ s i = -1) :
    regNorm r (F X i - write r (s i)) ≤ 1 / 100 := by
  have si : ‖r.read (X i) - s i‖ ≤ 6 / 100 := by
    have h' := (read_le ..).trans ((index_le r _ i).trans hb)
    rwa [Pi.sub_apply, center, map_sub, hr.read] at h'
  have hok := h.point X hX (hr.small hs hX hb) i
  let c := cubic (r.read (X i))
  have hd := hr.reg_add (hok.state.sub (hr.state c))
    ((hr.state c).sub (hr.state (s i)))
  rw [sub_add_sub_cancel, hr.norm_sub_write c] at hd
  exact hd.trans ((add_le_add (hok.error.trans ha.2)
    (cubic_near hi si)).trans (by norm_num))

omit ha in
theorem empty (hX : X ∈ signBall p r s) (i) (hi : s i = 0) :
    F X i = 0 :=
  h.blank X hX.1.1 (hr.safe hs hX) i (hX.1.2 i hi)

/-- Two points in the .01 ball define a complex disk staying
within .06 of the center, while the output (in a nonblank coordinate)
stays within .01 of the center. -/
theorem contracts (hC : 0 ≤ C)
    (hX : X ∈ signBall p r s) (hY : Y ∈ signBall p r s) :
    arrayNorm r (F X - F Y) ≤ arrayNorm r (X - Y) / 2 := by
  by_cases he : X = Y
  · subst X; simp
  have sub := sub_arrays hX.1.1 hY.1.1
  have d := hr.array_pos sub (sub_ne_zero.mpr he)
  have b := hr.sub (sub_arrays hX.1.1 (hr.center_mem s))
    (sub_arrays hY.1.1 (hr.center_mem s))
  rw [sub_sub_sub_cancel_right] at b
  let R := (5 / 100) / arrayNorm r (X - Y)
  have hR : 1 < R := (lt_div_iff₀ d).mpr (by
    rw [one_mul]
    exact (b.trans (add_le_add hX.2 hY.2)).trans_lt (by norm_num [ballRadius]))
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  let u (z : ℂ) := z • (X - Y) + Y
  have mem (z) : u z ∈ Arrays p ι :=
    add_arrays (smul_arrays sub z) hY.1.1
  have close (z) (hz : z ∈ ball (0 : ℂ) R) :
      arrayNorm r (u z - center r s) ≤ 6 / 100 := by
    rw [mem_ball, dist_zero_right, show R = _ / _ from rfl, lt_div_iff₀ d] at hz
    rw [show u z = _ + _ from rfl, add_sub_assoc]
    exact (hr.add (smul_arrays sub z)
      (sub_arrays hY.1.1 (hr.center_mem s))).trans
      ((add_le_add ((hr.smul sub z).trans hz.le) hY.2).trans
        (by norm_num [ballRadius]))
  have cap := fun z hz => hr.small hs (mem z) (close z hz)
  have hd := h.hol isOpen_ball (fun z _ => mem z) cap (fun i x => by
    simp only [u, Pi.add_apply, Pi.smul_apply]
    fun_prop)
  refine array_le (by positivity) (fun i => ?_)
  rcases hs i with blank | hi
  · rw [Pi.sub_apply, h.empty hr hs hX i blank, h.empty hr hs hY i blank,
      sub_zero, reg_zero]
    positivity
  have est := hr.disk (f := fun z => F (u z) i - write r (s i))
    hC (zero_lt_one.trans hR)
    (fun z hz => (h.point _ (mem z) (cap z hz) i).state.sub (hr.state _))
    (fun x => (hd i x).sub_const (write r (s i) x))
    (fun z hz => h.near hr ha hs (mem z) (close z hz) i hi) h1
  rw [sub_sub_sub_cancel_right, show u 1 = X by simp [u],
    show u 0 = Y by simp [u], norm_one, mul_one] at est
  exact est.trans (by dsimp [R]; rw [div_div_eq_mul_div]; linarith only [d])

theorem center_step :
    arrayNorm r (F (center r s) - center r s) ≤ accuracy p :=
  array_le ha.1 (fun i => by
    have ok := (h.point _ (hr.center_mem s)
      (hr.safe hs (hr.center_ball s)) i).error
    rw [show center r s i = write r (s i) from rfl, hr.read, cubic_fix (hs i)] at ok
    exact ok)

theorem step (hC : 0 ≤ C) (hX : X ∈ signBall p r s) (hY : Y ∈ arraysOn p s) :
    F X + Y ∈ arraysOn p s ∧
    arrayNorm r (F X + Y - center r s) ≤
      arrayNorm r (X - center r s) / 2 + accuracy p + arrayNorm r Y := by
  have ok : ∀ Z ∈ signBall p r s, F Z ∈ Arrays p ι :=
    fun Z hZ i => (h.point _ hZ.1.1 (hr.safe hs hZ) i).state
  refine ⟨⟨add_arrays (ok _ hX) hY.1, fun i hi => ?_⟩, ?_⟩
  · rw [Pi.add_apply, h.empty hr hs hX i hi, hY.2 i hi, add_zero]
  rw [add_sub_right_comm]
  refine (hr.add (sub_arrays (ok _ hX) (hr.center_mem s)) hY.1).trans
    (add_le_add ?_ le_rfl)
  have hc := hr.center_ball s
  have k := hr.add (sub_arrays (ok _ hX) (ok _ hc)) (sub_arrays (ok _ hc) hc.1.1)
  rw [sub_add_sub_cancel] at k
  exact k.trans (add_le_add (h.contracts hr ha hs hC hX hc) (h.center_step hr ha hs))

end Restores

theorem stability [Finite ι] {F : Env → (ι → VF) → (ι → VF)} {I B}
    (hr : Calibrated p r C) (hC : 0 ≤ C)
    (ha : accuracy p ∈ Icc 0 (1 / 1000)) (hB : 2 ≤ B)
    (h : ∀ e, Weather p B I e → Restores p r (F e)) :
    Stability p r B I F where
  safe s hs := ⟨hr.center_ball s, fun _ hX => (hr.safe hs hX).trans hB⟩
  contraction _ _ hs he _ hX _ hY := (h _ he).contracts hr ha hs hC hX hY
  restored s e err X ε hs he hε herr h0 heq k := by
    have hlo := ha.1
    have hn : 0 ≤ ε := (array_nonneg ..).trans (herr 0).2
    induction k with
    | zero =>
      rw [pow_zero, div_one]
      exact ⟨h0, h0.2.trans (by linarith only [hn, hlo])⟩
    | succ k ih =>
      rw [heq]
      have step := (h _ (he k)).step hr ha hs hC ih.1 (herr k).1
      refine ⟨⟨step.1, step.2.trans ?_⟩, step.2.trans ?_⟩
      · have hn := ih.1.2
        have := ha.2
        unfold ballRadius at hn hε ⊢
        linarith only [hn, hε, this, (herr k).2]
      · rw [pow_succ, ← div_div]
        linarith only [ih.2, (herr k).2]

end

end VorticityPreparation.LocalizedVorticity.Arithmetic

end

end OAI.MathematicalPhysics.NavierStokes
