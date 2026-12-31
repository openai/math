module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Inverse
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Calc
import OAI.MathematicalPhysics.NewtonianGravity.Bound

public section
noncomputable section

open Filter
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open NC (Late Cheap)

variable {κ ι : Type} {S : Late κ ι}

private theorem bar_L (S : Late κ ι) :
    ∀ᶠ i in S.l, scaleBar (S.L i) = S.L i :=
  S.eventually_two_le_L.mono fun i hi => by
    rw [scaleBar, abs_of_pos (S.L_pos i), max_eq_left hi]

section
variable {E : Type} [SeminormedAddCommGroup E] {x y : ι → E}

/-- Late bounds are the special case with the precision scale. -/
theorem late_moderate_iff : S.Moderate x ↔ Moderate S.l S.L x := by
  rw [moderate_iff]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨n, hn⟩ := exists_nat_ge d
    exact ⟨n, (hd.and (bar_L S)).mono fun i ⟨hi, hb⟩ => by
      rw [hb, ← Real.rpow_natCast]; exact hi.trans (S.pow_mono i hn)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (hn.and (bar_L S)).mono fun i ⟨hi, hb⟩ => by
      rw [Real.rpow_natCast, ← hb]
      exact hi⟩

theorem late_tiny_iff : S.Tiny x ↔ Tiny S.l S.L x := by
  rw [tiny_iff]
  constructor
  · exact fun h n => ((h (-n)).and (bar_L S)).mono fun i ⟨hi, hb⟩ => by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_neg (S.L_pos _).le]; exact hi
  · intro h d
    obtain ⟨n, hn⟩ := exists_nat_ge (-d)
    exact ((h n).and (bar_L S)).mono fun i ⟨hi, hb⟩ => by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_neg (S.L_pos _).le] at hi
      exact hi.trans (S.pow_mono i (neg_le.mp hn))

theorem late_near_iff : S.Near x y ↔ Tiny S.l S.L (fun i => x i - y i) := by
  simp only [← late_tiny_iff, NC.Late.Tiny, NC.Late.Near, dist_eq_norm]
  exact ⟨fun h d => by simpa only [neg_neg] using h (-d), fun h d => h _⟩

end

/-- Positive with moderate inverse. -/
@[expose] def ModSafe {α : Type*} (l : Filter α) (a r : α → ℝ) : Prop :=
  (∀ᶠ i in l, 0 < r i) ∧ Moderate l a (fun i => (r i)⁻¹)

theorem late_safe_iff {r : ι → ℝ} : S.Safe r ↔ ModSafe S.l S.L r := by
  constructor
  · exact fun h => ⟨h.pos, late_moderate_iff.mp h.moderate_inv⟩
  · rintro ⟨hp, hr⟩
    have := (late_moderate_iff.mpr hr).safe_inv (hp.mono fun _ hi => inv_pos.mpr hi)
    simpa only [inv_inv] using this

namespace LateGrowth

open Growth
open scoped Gauge

@[growth_iff] theorem modSafe_ultra {α : Type*} {l : Filter α} {a r : α → ℝ} :
    ModSafe l a r ↔ ∀ u : Ultrafilter α, (u : Filter α) ≤ l →
      0 < val u r ∧ mag u (fun i => (r i)⁻¹) ≼⟦Gauge.generated (val u a)⟧ 1 := by
  simp only [ModSafe, moderate_ultra, forall_and]
  refine and_congr (eventually_ultra.trans ?_) Iff.rfl
  exact forall_congr' fun _ => imp_congr_right fun _ => (val_lt (f := fun _ => 0)).symm

variable {E : Type} [SeminormedAddCommGroup E] {x y : ι → E} {r : ι → ℝ}
  {β : Type*} {m : Filter β} {p : β → ι}

@[growth_comp] theorem modSafe_comp {α : Type*} {l : Filter α} {a r : α → ℝ} {p : β → α}
    (h : ModSafe l a r) (hp : Tendsto p m l) : ModSafe m (a ∘ p) (r ∘ p) :=
  ⟨hp.eventually h.1, h.2.comp_tendsto hp⟩

@[growth_iff] theorem trans_moderate : S.Moderate x ↔
    ∀ u : Ultrafilter ι, (u : Filter ι) ≤ S.l →
      mag u x ≼⟦Gauge.generated (val u S.L)⟧ 1 :=
  late_moderate_iff.trans moderate_ultra

@[growth_comp] theorem comp_moderate (h : S.Moderate x) (hp : Tendsto p m S.l) :
    Moderate m (S.L ∘ p) (x ∘ p) :=
  (late_moderate_iff.mp h).comp_tendsto hp

@[growth_iff] theorem trans_tiny : S.Tiny x ↔
    ∀ u : Ultrafilter ι, (u : Filter ι) ≤ S.l →
      mag u x ≺⟦Gauge.generated (val u S.L)⟧ 1 :=
  late_tiny_iff.trans tiny_ultra

@[growth_comp] theorem comp_tiny (h : S.Tiny x) (hp : Tendsto p m S.l) :
    Tiny m (S.L ∘ p) (x ∘ p) :=
  (late_tiny_iff.mp h).comp_tendsto hp

@[growth_iff] theorem trans_near : S.Near x y ↔
    ∀ u : Ultrafilter ι, (u : Filter ι) ≤ S.l →
      mag u (fun i => x i - y i) ≺⟦Gauge.generated (val u S.L)⟧ 1 :=
  late_near_iff.trans tiny_ultra

@[growth_comp] theorem comp_near (h : S.Near x y) (hp : Tendsto p m S.l) :
    Tiny m (S.L ∘ p) (fun i => x (p i) - y (p i)) :=
  (late_near_iff.mp h).comp_tendsto hp

@[growth_iff] theorem trans_safe : S.Safe r ↔
    ∀ u : Ultrafilter ι, (u : Filter ι) ≤ S.l →
      0 < val u r ∧ mag u (fun i => (r i)⁻¹) ≼⟦Gauge.generated (val u S.L)⟧ 1 :=
  late_safe_iff.trans modSafe_ultra

@[growth_comp] theorem comp_safe (h : S.Safe r) (hp : Tendsto p m S.l) :
    ModSafe m (S.L ∘ p) (r ∘ p) :=
  modSafe_comp (late_safe_iff.mp h) hp

end LateGrowth

/-! ## Power windows -/

/-- An error width `w`: between two negative powers of the prediction scale,
tiny on the auxiliary scale `a`. Such a width allows moderate losses on scale
`a` to be absorbed by *any* positive power of the prediction scale, useful
for iterative solves to power accuracy. -/
structure PowerWindow (S : Late κ ι) (a w : ι → ℝ) : Prop where
  tiny : Tiny S.l a w
  safe : S.Safe w
  wins : Subscale S.l S.L (fun i => (w i)⁻¹)

variable {a w : ι → ℝ}

namespace PowerWindow

theorem pos (h : PowerWindow S a w) : ∀ᶠ i in S.l, 0 < w i := h.safe.pos

theorem separated (h : PowerWindow S a w) : Separated S.l a S.L := by
  growth [h.tiny, h.safe]

theorem subscale (h : PowerWindow S a w) : Subscale S.l a S.L :=
  h.separated.subscale

/-- Beat any fixed precision by a power of `w`. -/
theorem exists_pow (h : PowerWindow S a w) (d : ℝ) :
    ∃ n : ℕ, ∀ᶠ i in S.l, w i ^ n ≤ S.L i ^ d := by
  have hm := (show S.Safe (fun i => S.L i ^ d) from .rpow d).moderate_inv
  obtain ⟨n, hn⟩ := moderate_iff.mp ((late_moderate_iff.mp hm).scale h.wins)
  refine ⟨n, ?_⟩
  have hi : ∀ᶠ i in S.l, 2 ≤ (w i)⁻¹ := by growth [h.tiny, h.pos]
  filter_upwards [hn, hi, h.pos] with i hn hi hp
  rw [scaleBar, abs_of_pos (inv_pos.mpr hp), max_eq_left hi, inv_pow,
    Real.norm_of_nonneg (inv_pos.mpr (S.pow_pos i d)).le] at hn
  exact (inv_le_inv₀ (S.pow_pos i d) (pow_pos hp n)).mp hn

/-- Cost-oblivious limit rule using powers of the error width. -/
theorem cheap_of_approx (hw : PowerWindow S a w)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NC.Coord E] {x : ι → E}
    (h : ∀ n : ℕ, ∃ y, Cheap S y ∧
      ModLe S.l a (fun i => y i - x i) (fun i => w i ^ (n + 1))) :
    Cheap S x := by
  refine NC.Cheap.of_approx fun p => ?_
  obtain ⟨n, hn⟩ := hw.exists_pow (-p)
  obtain ⟨y, hy, hd⟩ := h n
  refine ⟨y, hy, ?_⟩
  simp only [pow_succ] at hd
  have hp : ∀ᶠ i in S.l, 0 ≤ w i ^ n :=
    hw.pos.mono fun _ hi => pow_nonneg hi.le _
  simp only [dist_comm (x _) (y _)]
  growth [hw.tiny, hd, hp, hn]

end PowerWindow

/-! ## Prediction of derivatives -/

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {x : ι → E} {f : ι → E → F} {k : ℕ}

/-- Tameness implies a `CEst` at some moderate scale. -/
theorem Tame.exists_cEst {l : Filter ι} (h : Tame k l a x f) :
    ∃ b : ι → ℝ, (∀ᶠ i in l, 1 ≤ b i) ∧ Moderate l a b ∧
      CEst k l x (fun i => (b i)⁻¹) f b := by
  obtain ⟨n, hn⟩ := h.bound_one
  let b i := scaleBar (a i) ^ n
  have hb (i) : 1 ≤ b i := one_le_pow₀ (one_le_scaleBar _)
  have hp (i) : 0 < b i := zero_lt_one.trans_le (hb i)
  refine ⟨b, Eventually.of_forall hb, moderate_scaleBar.pow n, ⟨
    Eventually.of_forall fun i => inv_pos.mpr (hp i), 1, one_pos, ?_⟩⟩
  refine eventually_near.mpr ⟨1, one_pos, hn.mono fun i hi y hy => ?_⟩
  rw [one_mul] at hy
  rw [one_mul, abs_of_pos (hp i)]
  refine (hi y (Metric.ball_subset_closedBall hy)).scaled ?_
  rw [abs_of_pos (inv_pos.mpr (hp i))]
  exact inv_le_one_of_one_le₀ (hb i)

variable [NC.Coord E] [NC.Coord F]

/-- Predict the derivative of a tame map. This form only requires
that `a` is at most the precision scale up to powers; the oracle
must cover a power neighborhood. -/
theorem Tame.cheap_fderiv_pow (h : Tame k S.l a x f)
    (ha : Subscale S.l a S.L) (hx : Cheap S x) (d : ℝ)
    (hf : ∀ y : ι → E, Cheap S y →
      (∀ᶠ i in S.l, dist (y i) (x i) ≤ S.L i ^ d) → Cheap S (fun i => f i (y i)))
    (hk : 2 ≤ k := by decide) :
    Cheap S (fun i => fderiv ℝ (f i) (x i)) := by
  obtain ⟨b, hb, hm, he⟩ := (h.of_le hk).exists_cEst
  have hb' := late_moderate_iff.mpr (hm.scale ha)
  exact hx.fderiv_cEst he
    (hb'.safe_inv (hb.mono fun _ hi => zero_lt_one.trans_le hi)) hb' d hf

/-- Predict the derivative given predictions on the window. -/
theorem Tame.cheap_fderiv (h : Tame k S.l a x f)
    (hw : PowerWindow S a w) (hx : Cheap S x)
    (hf : ∀ y : ι → E, Cheap S y → ModLe S.l a (fun i => y i - x i) w →
      Cheap S (fun i => f i (y i)))
    (hk : 2 ≤ k := by decide) :
    Cheap S (fun i => fderiv ℝ (f i) (x i)) := by
  obtain ⟨d, hd⟩ := hw.safe
  exact h.cheap_fderiv_pow hw.subscale hx d
    (fun y hy hb => hf y hy (by growth [hd, hb])) hk

/-! ## Inverse prediction -/

namespace TameIso

omit [NC.Coord E] [NC.Coord F] in
/-- Error after a single Newton step. -/
theorem newton {l : Filter ι} (h : TameIso k l a x f) {z : ι → E}
    (d : Tiny l a (fun i => z i - x i)) :
    ModLe l a
      (fun i => x i + (fderiv ℝ (f i) (x i)).inverse (f i (z i) - f i (x i)) - z i)
      (fun i => ‖z i - x i‖ ^ 2) := by
  let r i := f i (z i) - f i (x i) - fderiv ℝ (f i) (x i) (z i - x i)
  refine ModLe.trans (.of_bound ?_)
    ((h.regular.inverse.apply r).1.trans (h.tame.remainder d h.order))
  refine h.regular.invertible.mono fun i hi => ?_
  dsimp only [r]
  rw [map_sub _ (_ - _), hi.inverse_apply_self, sub_sub_eq_add_sub, add_comm]

/-- Solve cheaply: Newton iteration with a power gain per step.
Only needs oracle calls in the window; no derivative oracle needed. -/
theorem cheap_of_map (h : TameIso k S.l a x f)
    (hw : PowerWindow S a w) (hx : Cheap S x)
    (hf : ∀ y : ι → E, Cheap S y → ModLe S.l a (fun i => y i - x i) w →
      Cheap S (fun i => f i (y i)))
    {z : ι → E} (d : ModLe S.l a (fun i => z i - x i) w)
    (hz : Cheap S (fun i => f i (z i))) :
    Cheap S z := by
  have := NC.Coord.finiteDimensional E
  have := FiniteDimensional.complete ℝ E
  refine hw.cheap_of_approx fun n => ?_
  induction n with
  | zero => exact ⟨x, hx, by simpa only [zero_add, pow_one] using d.symm_sub⟩
  | succ n ih =>
    obtain ⟨y, hy, de⟩ := ih
    have dw : ModLe S.l a (fun i => y i - z i) w := by
      simp only [pow_succ] at de
      growth [de, hw.tiny.moderate.pow n]
    have dy := dw.trans_sub d
    have hi := h.move (hw.tiny.of_modLe dy)
    have hd := hi.tame.cheap_fderiv hw hy (fun u hu du => hf u hu (du.trans_sub dy)) h.order
    have hi' := hd.clm_inverse hi.regular.invertible
      (late_moderate_iff.mpr (hi.regular.moderate_inverse.scale hw.subscale))
    refine ⟨_, hy.add (hi'.clm_apply (hz.sub (hf y hy dy))), ?_⟩
    refine (hi.newton (hw.tiny.of_modLe dw.symm_sub)).trans ?_
    simp only [pow_succ] at de ⊢
    growth [dw.symm_sub, de.symm_sub]

/-- Predict the inverse on a power window. -/
theorem cheap (h : TameIso k S.l a x f) (hw : PowerWindow S a w) (hx : Cheap S x)
    (hf : ∀ y : ι → E, Cheap S y → ModLe S.l a (fun i => y i - x i) w →
      Cheap S (fun i => f i (y i)))
    {z : ι → F} (hz : Cheap S z)
    (d : ModLe S.l a (fun i => z i - f i (x i)) w) :
    Cheap S (fun i => inverseNear (f i) (x i) (z i)) := by
  have := NC.Coord.finiteDimensional E
  have := FiniteDimensional.complete ℝ E
  obtain ⟨hd, he⟩ := h.solve (hw.tiny.of_modLe d)
  refine h.cheap_of_map hw hx hf ((h.lips hd).2.trans ?_) (hz.congr (EventuallyEq.symm he))
  exact (ModLe.of_bound (he.mono fun i hi => by rw [hi])).trans d

end TameIso
end OAI.MathematicalPhysics.NewtonianGravity.One
