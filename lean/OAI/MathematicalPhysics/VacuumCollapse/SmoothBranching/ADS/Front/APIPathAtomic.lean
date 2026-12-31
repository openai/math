module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughHPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Elementary atomic interpolation

Used for ADS Xflat §§1–2.

* `atomicGauge` lemmas and `AtomicSpec`: elimination by paying one atom.
* `Xr` triangle inequality etc. (we write `X` for `Xr` with `R = 1`;
  lemmas apply directly).
* `Xr_elim`: typical application is a seminorm of an operator output;
  to bound in terms of X it suffices to bound with X replaced by Xatom.
  Use twice for bilinear interpolation.
* `Xr_interpolate`: linear map bounded L² → L² and graph → graph.
* `XdualR_le`, `XdualR_D_le`, `pair_le_Xr`: negative norm and form bound.
* `tendsto_Xr`, `Xr_elim_dense` and `Xr_elim_full`: density.
* `Xr_elim_budget`, `Xr_interpolate_budget`, `XdualR_le_unit_budget` etc:
  convenience lemmas for nonstandard inputs.
* `T` has the analogous elementary properties.

Here gauge validity of X does not require boundedness of D. (Bad D could
give a *smaller* norm than desired via junk costs off the graph domain.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM
open scoped Real

/-! ## Abstract atomic principle -/

section

variable {E : Type} [AddCommGroup E]
  {p : E → Prop} {c : E → ℝ} {x : E} {r : ℝ}

theorem atomicGauge_iff :
    atomicGauge p c x r ↔
      ∀ s > r, ∃ (ι : Type) (_ : Fintype ι) (y : ι → E),
        (∀ i, p (y i)) ∧ x = ∑ i, y i ∧ ∑ i, c (y i) ≤ s := by
  rw [atomicGauge]

theorem atomicGauge_single (hx : p x) : atomicGauge p c x (c x) :=
  atomicGauge_iff.mpr fun _ h =>
    ⟨Unit, inferInstance, fun _ => x, fun _ => hx, by simp, by simpa using h.le⟩

private theorem mul_slack {a r t : ℝ} (ha : 0 ≤ a) (ht : a * r < t) :
    ∃ s > r, a * s ≤ t := by
  obtain rfl | h := ha.eq_or_lt
  · exact ⟨_, lt_add_one _, by simpa using ht.le⟩
  · exact ⟨_, (lt_div_iff₀' h).mpr ht, (mul_div_cancel₀ _ h.ne').le⟩

/-- Transfer a scalar action through atomic decomposition. -/
theorem atomicGauge_smul {R : Type} [Monoid R] [DistribMulAction R E]
    (a : R) {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ y, p y → p (a • y))
    (hc : ∀ y, p y → c (a • y) ≤ A * c y)
    (hx : atomicGauge p c x r) : atomicGauge p c (a • x) (A * r) := by
  refine atomicGauge_iff.mpr fun t ht => ?_
  obtain ⟨s, hs, hst⟩ := mul_slack hA ht
  obtain ⟨ι, hι, y, hy, rfl, hys⟩ := atomicGauge_iff.mp hx s hs
  refine ⟨ι, hι, fun i => a • y i, fun _ => hp _ (hy _), Finset.smul_sum, ?_⟩
  apply (Finset.sum_le_sum fun _ _ => hc _ (hy _)).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hys hA).trans hst

variable [Module ℝ E]

structure AtomicSpec (p : E → Prop) (c : E → ℝ) : Prop where
  zero : p 0
  add : ∀ x y, p x → p y → p (x + y)
  smul : ∀ (a : ℝ) x, p x → p (a • x)
  nonneg : ∀ x, p x → 0 ≤ c x
  cost_smul : ∀ (a : ℝ) x, p x → c (a • x) ≤ |a| * c x

namespace AtomicSpec

variable (H : AtomicSpec p c)
include H

theorem valid : (atomicGauge p c).Valid where
  nonneg _ _ hx := le_of_forall_gt_imp_ge_of_dense fun s hs =>
    let ⟨_, _, _, hy, _, h⟩ := atomicGauge_iff.mp hx s hs
    (Finset.sum_nonneg fun _ _ => H.nonneg _ (hy _)).trans h
  mono _ _ _ hx h := atomicGauge_iff.mpr fun _ hs =>
    atomicGauge_iff.mp hx _ (h.trans_lt hs)
  closed _ _ h := atomicGauge_iff.mpr fun _ hs =>
    let ⟨_, ht, hts⟩ := exists_between hs
    atomicGauge_iff.mp (h _ ht) _ hts
  zero := atomicGauge_iff.mpr fun _ hs =>
    ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, by simp, by simpa using hs.le⟩
  add x y r s hx hy := by
    refine atomicGauge_iff.mpr fun t ht => ?_
    obtain ⟨a, ha, hat⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
    obtain ⟨ι, hι, u, hu, rfl, h₁⟩ := atomicGauge_iff.mp hx a ha
    obtain ⟨κ, hκ, v, hv, rfl, h₂⟩ := atomicGauge_iff.mp hy (t - a) (lt_sub_comm.mp hat)
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim u v, ?_, ?_, ?_⟩
    · rintro (i|j)
      · exact hu i
      · exact hv j
    · rw [Fintype.sum_sum_type]; rfl
    · rw [Fintype.sum_sum_type]
      exact (add_le_add h₁ h₂).trans (add_sub_cancel ..).le
  smul a _ _ hx := atomicGauge_smul a (abs_nonneg _) (H.smul a) (H.cost_smul a) hx

theorem sum_mem {ι : Type*} (s : Finset ι) (y : ι → E)
    (hy : ∀ i, p (y i)) : p (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact H.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact H.add _ _ (hy i) ih

theorem mem_iff : (atomicGauge p c).mem x ↔ p x := by
  refine ⟨?_, fun hx => ⟨_, atomicGauge_single hx⟩⟩
  rintro ⟨r, h⟩
  obtain ⟨_, _, _, hy, rfl, _⟩ := atomicGauge_iff.mp h _ (lt_add_one r)
  exact H.sum_mem _ _ hy

theorem cost_zero : c 0 = 0 :=
  le_antisymm (by simpa using H.cost_smul 0 0 H.zero) (H.nonneg _ H.zero)

/-- Bound by paying atoms. -/
theorem elim (f : E → ℝ)
    (add : ∀ u v, p u → p v → f (u + v) ≤ f u + f v)
    {A : ℝ} (hA : 0 ≤ A)
    (atom : ∀ u, p u → f u ≤ A * c u)
    (hx : p x) :
    f x ≤ A * (atomicGauge p c).norm x := by
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
  obtain ⟨s, hs, hst⟩ := mul_slack hA ht
  obtain ⟨ι, hι, y, hy, hxy, hys⟩ :=
    atomicGauge_iff.mp (H.valid.self (H.mem_iff.mpr hx)) _ hs
  rw [hxy]
  suffices h : ∀ S : Finset ι, f (∑ i ∈ S, y i) ≤ A * ∑ i ∈ S, c (y i) from
    (h _).trans ((mul_le_mul_of_nonneg_left hys hA).trans hst)
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simpa [H.cost_zero] using atom _ H.zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add]
    exact (add _ _ (hy i) (H.sum_mem _ _ hy)).trans (add_le_add (atom _ (hy i)) ih)

end AtomicSpec
end

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E}

private theorem junk {E : Type} (g : Gauge E) {x : E} (hx : ¬ g.mem x) :
    g.norm x = 0 := by
  have h : {r | g x r} = ∅ := Set.not_nonempty_iff_eq_empty.mp hx
  simp [Gauge.norm, h]

/-- With complex action (or other scalar field): scaling, even at junk inputs. -/
theorem gauge_norm_smul {𝕜 : Type} [NormedField 𝕜] [Module 𝕜 E] (h : g.Valid)
    (hs : ∀ (a : 𝕜) ⦃x r⦄, g x r → g (a • x) (‖a‖ * r))
    (a : 𝕜) (x : E) :
    g.norm (a • x) = ‖a‖ * g.norm x := by
  obtain rfl | ha := eq_or_ne a 0
  · simp [h.norm_zero]
  by_cases hy : g.mem (a • x)
  · have q := hs a⁻¹ (h.self hy)
    rw [inv_smul_smul₀ ha, norm_inv] at q
    exact le_antisymm (h.norm_le (hs a (h.self ⟨_, q⟩)))
      ((le_inv_mul_iff₀ (norm_pos_iff.mpr ha)).mp (h.norm_le q))
  · have hx : ¬ g.mem x := fun hx => hy ⟨_, hs a (h.self hx)⟩
    rw [junk g hy, junk g hx, mul_zero]

theorem gauge_norm_sum_le (h : g.Valid) {ι : Type*} {s : Finset ι} {f : ι → E}
    (hf : ∀ i ∈ s, g.mem (f i)) :
    g.norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g.norm (f i) :=
  h.norm_le (h.sum fun i hi => h.self (hf i hi))

end

/-! ## Cost algebra -/

theorem one_le_pathMass (R : ℝ) : 1 ≤ pathMass R := le_max_left _ _

theorem pathMass_pos (R : ℝ) : 0 < pathMass R := zero_lt_one.trans_le (one_le_pathMass R)

theorem pathMass_nonneg (R : ℝ) : 0 ≤ pathMass R := (pathMass_pos R).le

@[simp] theorem pathMass_one : pathMass 1 = 1 := by simp [pathMass]

theorem pathMass_of_small {R : ℝ} (h : 0 < R) (h' : R ≤ 1) :
    pathMass R = R⁻¹ :=
  max_eq_right ((one_le_inv₀ h).mpr h')

section

variable {a b c d A B : ℝ}

theorem geom_scale (hA : 0 ≤ A) : √((A * a) * (A * b)) = A * √(a * b) := by
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hA]

theorem geom_mono (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ A * c) (k : b ≤ B * d) :
    √(a * b) ≤ √(A * B) * √(c * d) := by
  rw [← Real.sqrt_mul (mul_nonneg hA hB), mul_mul_mul_comm A B]
  exact Real.sqrt_le_sqrt (mul_le_mul h k hb (ha.trans h))

theorem mass_geom_le (hA : 0 ≤ A) (ha : 0 ≤ a) (h : A * a ≤ b) :
    √A * a ≤ √(a * b) := by
  simpa [mul_left_comm a A, Real.sqrt_mul hA, Real.sqrt_mul_self ha] using
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)

theorem geom_le (hb : 0 ≤ b) (h : a ≤ b) : √(a * b) ≤ b :=
  (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hb)).trans (Real.sqrt_mul_self hb).le

theorem le_cross_geom {t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hab : 0 ≤ a * b)
    (h : t ≤ A * (a * d)) (k : t ≤ B * (b * c)) :
    t ≤ √(A * B) * √(a * b) * √(c * d) := by
  by_cases ht : 0 ≤ t
  · rw [mul_assoc, ← Real.sqrt_mul hab, ← Real.sqrt_mul (mul_nonneg hA hB)]
    have he : A * B * (a * b * (c * d)) = (A * (a * d)) * (B * (b * c)) := by ac_rfl
    rw [he]
    exact (Real.sqrt_mul_self ht).ge.trans
      (Real.sqrt_le_sqrt (mul_le_mul h k ht (ht.trans h)))
  exact le_trans (le_of_not_ge ht) (by positivity)

end

/-! ## X -/

section

private theorem wn_smul {I : Type} (w : Wt I) (a : ℂ) (x : Arr I) :
    wnorm w (a • x) = ‖a‖ * wnorm w x :=
  gauge_norm_smul (wg_valid w) (fun a _ _ hx => Ball.smul hx a) a x

variable {I J : Type}
  (D : MatOp (CIdx × I) (CIdx × I)) (R : ℝ)
  {x y : CField I}

theorem Xgraph_nonneg (x : CField I) : 0 ≤ Xgraph D R x :=
  add_nonneg (mul_nonneg (pathMass_nonneg _) (wnorm_nonneg _ _)) (wnorm_nonneg _ _)

theorem mass_wnorm_le_Xgraph (x : CField I) :
    pathMass R * wnorm 1 x ≤ Xgraph D R x :=
  le_add_of_nonneg_right (wnorm_nonneg _ _)

theorem wnorm_le_Xgraph (x : CField I) : wnorm 1 x ≤ Xgraph D R x :=
  (le_mul_of_one_le_left (wnorm_nonneg _ _) (one_le_pathMass _)).trans
    (mass_wnorm_le_Xgraph ..)

theorem D_le_Xgraph (x : CField I) : wnorm 1 (D x) ≤ Xgraph D R x :=
  le_add_of_nonneg_left (mul_nonneg (pathMass_nonneg _) (wnorm_nonneg _ _))

theorem Xgraph_smul (a : ℂ) (x : CField I) :
    Xgraph D R (a • x) = ‖a‖ * Xgraph D R x := by
  rw [Xgraph, Xgraph, map_smul, wn_smul, wn_smul, mul_add, mul_left_comm]

theorem Xatom_nonneg (x : CField I) : 0 ≤ Xatom D R x := Real.sqrt_nonneg _

theorem sqrtMass_wnorm_le_Xatom (x : CField I) :
    √(pathMass R) * wnorm 1 x ≤ Xatom D R x :=
  mass_geom_le (pathMass_nonneg _) (wnorm_nonneg _ _) (mass_wnorm_le_Xgraph ..)

theorem Xatom_le_graph (x : CField I) : Xatom D R x ≤ Xgraph D R x :=
  geom_le (Xgraph_nonneg ..) (wnorm_le_Xgraph ..)

theorem Xatom_smul (a : ℂ) (x : CField I) :
    Xatom D R (a • x) = ‖a‖ * Xatom D R x := by
  rw [Xatom, Xatom, wn_smul, Xgraph_smul, geom_scale (norm_nonneg _)]

variable [Period]

theorem Xspec : AtomicSpec (Fits (full 1)) (Xatom D R) where
  zero := Fits.zero
  add _ _ := Fits.add
  smul _ _ hx := hx.rsmul _
  nonneg _ _ := Xatom_nonneg ..
  cost_smul a x _ := by
    simpa [Complex.coe_smul] using (Xatom_smul D R a x).le

theorem Xg_valid : (Xg D R).Valid := (Xspec D R).valid

theorem Xg_mem : (Xg D R).mem x ↔ Fits (full 1) x := (Xspec D R).mem_iff

theorem Xg_iff {c : ℝ} : Xg D R x c ↔ Fits (full 1) x ∧ Xr D R x ≤ c := by
  rw [(Xg_valid D R).ball_iff, Xg_mem, Xr]

theorem Xg_self (hx : Fits (full 1) x) : Xg D R x (Xr D R x) :=
  (Xg_iff ..).mpr ⟨hx, le_rfl⟩

theorem Xg_smul (a : ℂ) {c : ℝ} (hx : Xg D R x c) :
    Xg D R (a • x) (‖a‖ * c) :=
  atomicGauge_smul a (norm_nonneg _) (fun _ h => h.smul _) (fun _ _ => (Xatom_smul ..).le) hx

theorem Xr_nonneg (x : CField I) : 0 ≤ Xr D R x := by
  rw [Xr]; exact (Xg_valid D R).norm_nonneg x

theorem Xr_le_atom (hx : Fits (full 1) x) :
    Xr D R x ≤ Xatom D R x := by
  rw [Xr]
  exact (Xg_valid D R).norm_le (atomicGauge_single hx)

theorem Xr_le_graph (hx : Fits (full 1) x) : Xr D R x ≤ Xgraph D R x :=
  (Xr_le_atom D R hx).trans (Xatom_le_graph ..)

@[simp] theorem Xr_zero : Xr D R 0 = 0 := by
  rw [Xr]; exact (Xg_valid D R).norm_zero

theorem Xr_smul (a : ℂ) (x : CField I) : Xr D R (a • x) = ‖a‖ * Xr D R x := by
  rw [Xr]
  exact gauge_norm_smul (Xg_valid D R) (fun a _ _ => Xg_smul D R a) a x

theorem Xr_rsmul (a : ℝ) (x : CField I) : Xr D R (a • x) = |a| * Xr D R x := by
  simpa [Complex.coe_smul] using Xr_smul D R a x

@[simp] theorem Xr_neg (x : CField I) : Xr D R (-x) = Xr D R x := by
  simpa using Xr_smul D R (-1) x

theorem Xr_add_le (hx : Fits (full 1) x) (hy : Fits (full 1) y) :
    Xr D R (x + y) ≤ Xr D R x + Xr D R y := by
  rw [Xr]; exact (Xg_valid D R).norm_add_le ((Xg_mem ..).mpr hx) ((Xg_mem ..).mpr hy)

theorem Xr_sub_le (hx : Fits (full 1) x) (hy : Fits (full 1) y) :
    Xr D R (x - y) ≤ Xr D R x + Xr D R y := by
  simpa only [sub_eq_add_neg, Xr_neg] using Xr_add_le D R hx hy.neg

theorem Xr_sum_le {ι : Type*} {s : Finset ι} {f : ι → CField I}
    (hf : ∀ i ∈ s, Fits (full 1) (f i)) :
    Xr D R (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Xr D R (f i) := by
  rw [Xr]; exact gauge_norm_sum_le (Xg_valid D R) fun i hi => (Xg_mem ..).mpr (hf i hi)

/-- Atomic elimination. -/
theorem Xr_elim (f : CField I → ℝ)
    (add : ∀ u v, Fits (full 1) u → Fits (full 1) v → f (u + v) ≤ f u + f v)
    {A : ℝ} (hA : 0 ≤ A)
    (atom : ∀ u, Fits (full 1) u → f u ≤ A * Xatom D R u)
    (hx : Fits (full 1) x) :
    f x ≤ A * Xr D R x := by
  rw [Xr]
  exact (Xspec D R).elim f add hA atom hx

theorem Xr_elim_one (f : CField I → ℝ)
    (add : ∀ u v, Fits (full 1) u → Fits (full 1) v → f (u + v) ≤ f u + f v)
    (atom : ∀ u, Fits (full 1) u → f u ≤ Xatom D R u)
    (hx : Fits (full 1) x) :
    f x ≤ Xr D R x := by
  simpa only [one_mul] using Xr_elim D R f add zero_le_one
    (by simpa only [one_mul] using atom) hx

theorem path_l2 (hx : Fits (full 1) x) : Fits 1 x :=
  hx.wmono (full.one_le zero_le_one)

theorem sqrtMass_wnorm_le_Xr (hx : Fits (full 1) x) :
    √(pathMass R) * wnorm 1 x ≤ Xr D R x := by
  refine Xr_elim_one D R (fun x => √(pathMass R) * wnorm 1 x) ?_
    (fun _ _ => sqrtMass_wnorm_le_Xatom ..) hx
  intro u v hu hv
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((wg_valid 1).norm_add_le (path_l2 hu) (path_l2 hv))
    (Real.sqrt_nonneg _)

theorem wnorm_le_Xr (hx : Fits (full 1) x) : wnorm 1 x ≤ Xr D R x :=
  (le_mul_of_one_le_left (wnorm_nonneg _ _)
    (Real.one_le_sqrt.mpr (one_le_pathMass _))).trans (sqrtMass_wnorm_le_Xr D R hx)

theorem Xr_eq_zero (hx : Fits (full 1) x) : Xr D R x = 0 ↔ x = 0 :=
  ⟨fun h => ((path_l2 hx).self.mono ((wnorm_le_Xr D R hx).trans h.le)).eq_zero,
    fun h => by rw [h, Xr_zero]⟩

theorem Xg_separated : (Xg D R).Separated := by
  intro x hx
  obtain ⟨h, k⟩ := (Xg_iff ..).mp hx
  exact (Xr_eq_zero D R h).mp (k.antisymm (Xr_nonneg ..))

theorem Xr_mono_mass {S : ℝ} (h : pathMass R ≤ pathMass S)
    (hx : Fits (full 1) x) :
    Xr D R x ≤ Xr D S x := by
  refine Xr_elim_one D S (Xr D R) (fun _ _ => Xr_add_le D R) ?_ hx
  intro u hu
  apply (Xr_le_atom D R hu).trans
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right h (wnorm_nonneg _ _)) _) (wnorm_nonneg _ _))

theorem X_le_Xr (hx : Fits (full 1) x) : X D x ≤ Xr D R x :=
  Xr_mono_mass D 1 (pathMass_one.le.trans (one_le_pathMass R)) hx

variable (D' : MatOp (CIdx × J) (CIdx × J)) (S : ℝ)

/-- Linear interpolation between L² and graph. -/
theorem Xr_interpolate (f : CField I → CField J)
    (add : ∀ u v, Fits (full 1) u → Fits (full 1) v → f (u + v) = f u + f v)
    (map : ∀ u, Fits (full 1) u → Fits (full 1) (f u))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (l2 : ∀ u, Fits (full 1) u → wnorm 1 (f u) ≤ A * wnorm 1 u)
    (graph : ∀ u, Fits (full 1) u → Xgraph D' S (f u) ≤ B * Xgraph D R u)
    (hx : Fits (full 1) x) :
    Xr D' S (f x) ≤ √(A * B) * Xr D R x := by
  refine Xr_elim D R (fun x => Xr D' S (f x)) ?_ (Real.sqrt_nonneg _) ?_ hx
  · intro u v hu hv
    rw [add u v hu hv]
    exact Xr_add_le D' S (map u hu) (map v hv)
  · intro u hu
    exact (Xr_le_atom D' S (map u hu)).trans
      (geom_mono hA hB (wnorm_nonneg _ _) (Xgraph_nonneg ..) (l2 u hu) (graph u hu))

theorem Xr_elim₂ (f : CField I → CField J → ℝ)
    (add₁ : ∀ u u' v, Fits (full 1) u → Fits (full 1) u' → Fits (full 1) v →
      f (u + u') v ≤ f u v + f u' v)
    (add₂ : ∀ u v v', Fits (full 1) u → Fits (full 1) v → Fits (full 1) v' →
      f u (v + v') ≤ f u v + f u v')
    {A : ℝ} (hA : 0 ≤ A)
    (atom : ∀ u v, Fits (full 1) u → Fits (full 1) v →
      f u v ≤ A * Xatom D R u * Xatom D' S v)
    {z : CField J} (hx : Fits (full 1) x) (hz : Fits (full 1) z) :
    f x z ≤ A * Xr D R x * Xr D' S z := by
  rw [mul_right_comm]
  refine Xr_elim D R (fun x => f x z) (fun _ _ h k => add₁ _ _ _ h k hz)
    (mul_nonneg hA (Xr_nonneg ..)) ?_ hx
  intro u hu
  rw [mul_right_comm]
  exact Xr_elim D' S (f u) (fun _ _ => add₂ _ _ _ hu)
    (mul_nonneg hA (Xatom_nonneg ..)) (fun v => atom u v hu) hz

/-- Bilinear interpolation: L²×graph and graph×L². -/
theorem Xr_cross (f : CField I → CField J → ℝ)
    (add₁ : ∀ u u' v, Fits (full 1) u → Fits (full 1) u' → Fits (full 1) v →
      f (u + u') v ≤ f u v + f u' v)
    (add₂ : ∀ u v v', Fits (full 1) u → Fits (full 1) v → Fits (full 1) v' →
      f u (v + v') ≤ f u v + f u v')
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (bd₁ : ∀ u v, Fits (full 1) u → Fits (full 1) v →
      f u v ≤ A * (wnorm 1 u * Xgraph D' S v))
    (bd₂ : ∀ u v, Fits (full 1) u → Fits (full 1) v →
      f u v ≤ B * (Xgraph D R u * wnorm 1 v))
    {z : CField J} (hx : Fits (full 1) x) (hz : Fits (full 1) z) :
    f x z ≤ √(A * B) * Xr D R x * Xr D' S z :=
  Xr_elim₂ D R D' S f add₁ add₂ (Real.sqrt_nonneg _)
    (fun u v hu hv => le_cross_geom hA hB (mul_nonneg (wnorm_nonneg _ _) (Xgraph_nonneg ..))
      (bd₁ u v hu hv) (bd₂ u v hu hv))
    hx hz

end

/-! ## T -/

open MeasureTheory

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ → E}
  {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

namespace Tpath

theorem continuous (ha : Tpath a) : Continuous a := ha.diff.continuous

theorem differentiable (ha : Tpath a) : Differentiable ℝ a :=
  ha.diff.differentiable one_ne_zero

theorem continuous_deriv (ha : Tpath a) : Continuous (deriv a) := ha.diff.continuous_deriv_one

theorem memLp (ha : Tpath a) : MemLp a 2 volume :=
  ha.continuous.memLp_of_hasCompactSupport ha.supp

theorem memLp_deriv (ha : Tpath a) : MemLp (deriv a) 2 volume :=
  ha.continuous_deriv.memLp_of_hasCompactSupport ha.supp.deriv

theorem zero : Tpath (0 : ℝ → E) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem add (ha : Tpath a) (hb : Tpath b) : Tpath (a + b) :=
  ⟨ha.diff.add hb.diff, ha.supp.add hb.supp⟩

theorem sub (ha : Tpath a) (hb : Tpath b) : Tpath (a - b) :=
  ⟨ha.diff.sub hb.diff, ha.supp.sub hb.supp⟩

theorem neg (ha : Tpath a) : Tpath (-a) := ⟨ha.diff.neg, ha.supp.neg⟩

theorem const_smul (ha : Tpath a) (z : 𝕜) : Tpath (z • a) :=
  ⟨ha.diff.const_smul z, ha.supp.comp_left (smul_zero z)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, Tpath (f i)) : Tpath (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun _ h => hf _ (Finset.mem_insert_of_mem h))

end Tpath

variable (R : ℝ)

theorem Tgraph_nonneg (a : ℝ → E) : 0 ≤ Tgraph R a :=
  add_nonneg (mul_nonneg (pathMass_nonneg _) lpNorm_nonneg) lpNorm_nonneg

theorem mass_lpNorm_le_Tgraph (a : ℝ → E) :
    pathMass R * lpNorm a 2 volume ≤ Tgraph R a :=
  le_add_of_nonneg_right lpNorm_nonneg

theorem lpNorm_le_Tgraph (a : ℝ → E) : lpNorm a 2 volume ≤ Tgraph R a :=
  (le_mul_of_one_le_left lpNorm_nonneg (one_le_pathMass _)).trans (mass_lpNorm_le_Tgraph ..)

theorem deriv_le_Tgraph (a : ℝ → E) : lpNorm (deriv a) 2 volume ≤ Tgraph R a :=
  le_add_of_nonneg_left (mul_nonneg (pathMass_nonneg _) lpNorm_nonneg)

theorem Tgraph_smul (z : 𝕜) (a : ℝ → E) : Tgraph R (z • a) = ‖z‖ * Tgraph R a := by
  have h : deriv (z • a) = z • deriv a := funext fun _ => deriv_const_smul_field ..
  rw [Tgraph, h, lpNorm_const_smul, lpNorm_const_smul, mul_left_comm, ← mul_add]; rfl

variable {x y : ℝ → E}

theorem Tatom_nonneg (x : ℝ → E) : 0 ≤ Tatom R x := Real.sqrt_nonneg _

theorem sqrtMass_lpNorm_le_Tatom (x : ℝ → E) :
    √(pathMass R) * lpNorm x 2 volume ≤ Tatom R x :=
  mass_geom_le (pathMass_nonneg _) lpNorm_nonneg (mass_lpNorm_le_Tgraph ..)

theorem Tatom_le_graph (x : ℝ → E) : Tatom R x ≤ Tgraph R x :=
  geom_le (Tgraph_nonneg ..) (lpNorm_le_Tgraph ..)

theorem Tatom_smul (a : 𝕜) (x : ℝ → E) :
    Tatom R (a • x) = ‖a‖ * Tatom R x := by
  rw [Tatom, Tatom, lpNorm_const_smul, Tgraph_smul]
  exact geom_scale (norm_nonneg _)

theorem Tspec : AtomicSpec (Tpath (E := E)) (Tatom R) where
  zero := Tpath.zero
  add _ _ := Tpath.add
  smul _ _ hx := hx.const_smul _
  nonneg _ _ := Tatom_nonneg ..
  cost_smul a x _ := by
    simpa using (Tatom_smul R a x).le

theorem Tg_valid : (Tg (E := E) R).Valid := (Tspec R).valid

theorem Tg_mem : (Tg (E := E) R).mem x ↔ Tpath x := (Tspec R).mem_iff

theorem Tg_iff {c : ℝ} : Tg R x c ↔ Tpath x ∧ T R x ≤ c := by
  rw [(Tg_valid R).ball_iff, Tg_mem, T]

theorem Tg_self (hx : Tpath x) : Tg R x (T R x) :=
  (Tg_iff ..).mpr ⟨hx, le_rfl⟩

theorem Tg_smul (a : 𝕜) {c : ℝ} (hx : Tg R x c) :
    Tg R (a • x) (‖a‖ * c) :=
  atomicGauge_smul a (norm_nonneg _) (fun _ h => h.const_smul _)
    (fun _ _ => (Tatom_smul ..).le) hx

theorem T_nonneg (x : ℝ → E) : 0 ≤ T R x := by
  rw [T]; exact (Tg_valid R).norm_nonneg x

theorem T_le_atom (hx : Tpath x) :
    T R x ≤ Tatom R x := by
  rw [T]
  exact (Tg_valid R).norm_le (atomicGauge_single hx)

theorem T_le_graph (hx : Tpath x) : T R x ≤ Tgraph R x :=
  (T_le_atom R hx).trans (Tatom_le_graph ..)

@[simp] theorem T_zero : T (E := E) R 0 = 0 := by
  rw [T]; exact (Tg_valid R).norm_zero

theorem T_smul (a : 𝕜) (x : ℝ → E) : T R (a • x) = ‖a‖ * T R x := by
  rw [T]
  exact gauge_norm_smul (Tg_valid R) (fun a _ _ => Tg_smul R a) a x

@[simp] theorem T_neg (x : ℝ → E) : T R (-x) = T R x := by
  simpa using T_smul R (-1 : ℝ) x

theorem T_add_le (hx : Tpath x) (hy : Tpath y) :
    T R (x + y) ≤ T R x + T R y := by
  rw [T]; exact (Tg_valid R).norm_add_le ((Tg_mem ..).mpr hx) ((Tg_mem ..).mpr hy)

theorem T_sub_le (hx : Tpath x) (hy : Tpath y) :
    T R (x - y) ≤ T R x + T R y := by
  simpa only [sub_eq_add_neg, T_neg] using T_add_le R hx hy.neg

theorem T_sum_le {ι : Type*} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, Tpath (f i)) :
    T R (∑ i ∈ s, f i) ≤ ∑ i ∈ s, T R (f i) := by
  rw [T]; exact gauge_norm_sum_le (Tg_valid R) fun i hi => (Tg_mem ..).mpr (hf i hi)

/-- Atomic elimination. -/
theorem T_elim (f : (ℝ → E) → ℝ)
    (add : ∀ u v, Tpath u → Tpath v → f (u + v) ≤ f u + f v)
    {A : ℝ} (hA : 0 ≤ A)
    (atom : ∀ u, Tpath u → f u ≤ A * Tatom R u)
    (hx : Tpath x) :
    f x ≤ A * T R x := by
  rw [T]
  exact (Tspec R).elim f add hA atom hx

theorem T_elim_one (f : (ℝ → E) → ℝ)
    (add : ∀ u v, Tpath u → Tpath v → f (u + v) ≤ f u + f v)
    (atom : ∀ u, Tpath u → f u ≤ Tatom R u)
    (hx : Tpath x) :
    f x ≤ T R x := by
  simpa only [one_mul] using T_elim R f add zero_le_one
    (by simpa only [one_mul] using atom) hx

theorem sqrtMass_lpNorm_le_T (hx : Tpath x) :
    √(pathMass R) * lpNorm x 2 volume ≤ T R x := by
  refine T_elim_one R (fun x => √(pathMass R) * lpNorm x 2 volume) ?_
    (fun _ _ => sqrtMass_lpNorm_le_Tatom ..) hx
  intro u v hu hv
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (lpNorm_add_le hu.memLp one_le_two)
    (Real.sqrt_nonneg _)

theorem lpNorm_le_T (hx : Tpath x) : lpNorm x 2 volume ≤ T R x :=
  (le_mul_of_one_le_left lpNorm_nonneg
    (Real.one_le_sqrt.mpr (one_le_pathMass _))).trans (sqrtMass_lpNorm_le_T R hx)

theorem T_eq_zero (hx : Tpath x) : T R x = 0 ↔ x = 0 :=
  ⟨fun h => (hx.continuous.ae_eq_iff_eq volume continuous_zero).mp
      ((lpNorm_eq_zero hx.memLp (by norm_num)).mp
        (((lpNorm_le_T R hx).trans h.le).antisymm lpNorm_nonneg)),
    fun h => by rw [h, T_zero]⟩

theorem Tg_separated : (Tg (E := E) R).Separated := by
  intro x hx
  obtain ⟨h, k⟩ := (Tg_iff ..).mp hx
  exact (T_eq_zero R h).mp (k.antisymm (T_nonneg ..))

theorem T_mono_mass {S : ℝ} (h : pathMass R ≤ pathMass S)
    (hx : Tpath x) :
    T R x ≤ T S x := by
  refine T_elim_one S (T R) (fun _ _ => T_add_le R) ?_ hx
  intro u hu
  apply (T_le_atom R hu).trans
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right h lpNorm_nonneg) _) lpNorm_nonneg)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : ℝ)

/-- Linear interpolation between L² and graph. -/
theorem T_interpolate (f : (ℝ → E) → ℝ → F)
    (add : ∀ u v, Tpath u → Tpath v → f (u + v) = f u + f v)
    (map : ∀ u, Tpath u → Tpath (f u))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (l2 : ∀ u, Tpath u → lpNorm (f u) 2 volume ≤ A * lpNorm u 2 volume)
    (graph : ∀ u, Tpath u → Tgraph S (f u) ≤ B * Tgraph R u)
    (hx : Tpath x) :
    T S (f x) ≤ √(A * B) * T R x := by
  refine T_elim R (fun x => T S (f x)) ?_ (Real.sqrt_nonneg _) ?_ hx
  · intro u v hu hv
    rw [add u v hu hv]
    exact T_add_le S (map u hu) (map v hv)
  · intro u hu
    exact (T_le_atom S (map u hu)).trans
      (geom_mono hA hB lpNorm_nonneg (Tgraph_nonneg ..) (l2 u hu) (graph u hu))

theorem T_elim₂ (f : (ℝ → E) → (ℝ → F) → ℝ)
    (add₁ : ∀ u u' v, Tpath u → Tpath u' → Tpath v →
      f (u + u') v ≤ f u v + f u' v)
    (add₂ : ∀ u v v', Tpath u → Tpath v → Tpath v' →
      f u (v + v') ≤ f u v + f u v')
    {A : ℝ} (hA : 0 ≤ A)
    (atom : ∀ u v, Tpath u → Tpath v →
      f u v ≤ A * Tatom R u * Tatom S v)
    {z : ℝ → F} (hx : Tpath x) (hz : Tpath z) :
    f x z ≤ A * T R x * T S z := by
  rw [mul_right_comm]
  refine T_elim R (fun x => f x z) (fun _ _ h k => add₁ _ _ _ h k hz)
    (mul_nonneg hA (T_nonneg ..)) ?_ hx
  intro u hu
  rw [mul_right_comm]
  exact T_elim S (f u) (fun _ _ => add₂ _ _ _ hu)
    (mul_nonneg hA (Tatom_nonneg ..)) (fun v => atom u v hu) hz

/-- Bilinear interpolation: L²×graph and graph×L². -/
theorem T_cross (f : (ℝ → E) → (ℝ → F) → ℝ)
    (add₁ : ∀ u u' v, Tpath u → Tpath u' → Tpath v →
      f (u + u') v ≤ f u v + f u' v)
    (add₂ : ∀ u v v', Tpath u → Tpath v → Tpath v' →
      f u (v + v') ≤ f u v + f u v')
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (bd₁ : ∀ u v, Tpath u → Tpath v →
      f u v ≤ A * (lpNorm u 2 volume * Tgraph S v))
    (bd₂ : ∀ u v, Tpath u → Tpath v →
      f u v ≤ B * (Tgraph R u * lpNorm v 2 volume))
    {z : ℝ → F} (hx : Tpath x) (hz : Tpath z) :
    f x z ≤ √(A * B) * T R x * T S z :=
  T_elim₂ R S f add₁ add₂ (Real.sqrt_nonneg _)
    (fun u v hu hv => le_cross_geom hA hB (mul_nonneg lpNorm_nonneg (Tgraph_nonneg ..))
      (bd₁ u v hu hv) (bd₂ u v hu hv))
    hx hz

end

/-! ## Dual X -/

section

variable [Period] {I : Type} (D : MatOp (CIdx × I) (CIdx × I)) (R : ℝ)
  {x f g : CField I} {c : ℝ}

theorem XdualG_smul (a : ℂ) (hf : XdualG D R f c) :
    XdualG D R (a • f) (‖a‖ * c) :=
  ⟨mul_nonneg (norm_nonneg _) hf.1, fun x hx => by
    rw [pair_smul_right, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf.2 _ hx) (norm_nonneg _)⟩

theorem XdualG_valid : (XdualG D R).Valid where
  nonneg _ _ h := h.1
  mono _ _ _ h hrs := ⟨h.1.trans hrs, fun x hx =>
    (h.2 x hx).trans (mul_le_mul_of_nonneg_left hrs (Xr_nonneg ..))⟩
  closed f r h := by
    refine ⟨le_of_forall_gt_imp_ge_of_dense (fun _ hs => (h _ hs).1), fun x hx => ?_⟩
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    obtain ⟨s, hs, hst⟩ := mul_slack (Xr_nonneg ..) ht
    exact ((h _ hs).2 x hx).trans hst
  zero := ⟨le_rfl, fun _ _ => by simp⟩
  add _ _ _ _ h k := ⟨add_nonneg h.1 k.1, fun x hx => by
    rw [pair_add_right, mul_add]
    exact (norm_add_le ..).trans (add_le_add (h.2 x hx) (k.2 x hx))⟩
  smul a _ _ h := by simpa [Complex.coe_smul] using XdualG_smul D R a h

theorem XdualR_nonneg (f : CField I) : 0 ≤ XdualR D R f := by
  rw [XdualR]; exact (XdualG_valid D R).norm_nonneg _

theorem XdualR_le (hc : 0 ≤ c)
    (h : ∀ x, Fits (full 1) x → ‖pair x f‖ ≤ Xr D R x * c) :
    XdualR D R f ≤ c := by
  rw [XdualR]; exact (XdualG_valid D R).norm_le ⟨hc, h⟩

theorem XdualG_of_l2 (hf : Fits 1 f) : XdualG D R f (wnorm 1 f) :=
  ⟨wnorm_nonneg _ _, fun _ hx => ((path_l2 hx).self.pair_le_one hf.self).trans
    (mul_le_mul_of_nonneg_right (wnorm_le_Xr D R hx) (wnorm_nonneg _ _))⟩

theorem XdualR_le_wnorm (hf : Fits 1 f) : XdualR D R f ≤ wnorm 1 f := by
  rw [XdualR]; exact (XdualG_valid D R).norm_le (XdualG_of_l2 D R hf)

theorem XdualG_mem (hf : Fits 1 f) : (XdualG D R).mem f := ⟨_, XdualG_of_l2 D R hf⟩

theorem XdualG_iff (hf : Fits 1 f) : XdualG D R f c ↔ XdualR D R f ≤ c := by
  rw [(XdualG_valid D R).ball_iff, XdualR, and_iff_right (XdualG_mem D R hf)]

theorem XdualG_self (hf : Fits 1 f) : XdualG D R f (XdualR D R f) :=
  (XdualG_iff D R hf).mpr le_rfl

theorem pair_le_Xr (hx : Fits (full 1) x) (hf : Fits 1 f) :
    ‖pair x f‖ ≤ Xr D R x * XdualR D R f :=
  (XdualG_self D R hf).2 x hx

theorem pair_le_Xr' (hf : Fits 1 f) (hx : Fits (full 1) x) :
    ‖pair f x‖ ≤ XdualR D R f * Xr D R x := by
  rw [← conj_pair, Complex.norm_conj, mul_comm]
  exact pair_le_Xr D R hx hf

theorem XdualG_iff_unit :
    XdualG D R f c ↔ ∀ x, Fits (full 1) x → Xr D R x ≤ 1 → ‖pair x f‖ ≤ c := by
  refine ⟨fun h x hx h1 => (h.2 x hx).trans (mul_le_of_le_one_left h.1 h1), fun h => ?_⟩
  refine ⟨by simpa using h 0 Fits.zero (by simp), fun x hx => ?_⟩
  rcases (Xr_nonneg D R x).eq_or_lt with hz | hz
  · rw [(Xr_eq_zero D R hx).mp hz.symm]
    simp
  have hi := h _ (hx.rsmul (Xr D R x)⁻¹) (by
    rw [Xr_rsmul, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne'])
  rw [pair_rsmul_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz.le)]
    at hi
  exact (inv_mul_le_iff₀ hz).mp hi

theorem XdualR_le_of_unit (h : ∀ x, Fits (full 1) x → Xr D R x ≤ 1 → ‖pair x f‖ ≤ c) :
    XdualR D R f ≤ c := by
  rw [XdualR]; exact (XdualG_valid D R).norm_le ((XdualG_iff_unit ..).mpr h)

variable {y : CField I}

@[simp] theorem XdualR_zero : XdualR D R 0 = 0 := by
  rw [XdualR]; exact (XdualG_valid D R).norm_zero

theorem XdualR_smul (a : ℂ) (x : CField I) : XdualR D R (a • x) = ‖a‖ * XdualR D R x := by
  rw [XdualR]
  exact gauge_norm_smul (XdualG_valid D R) (fun a _ _ => XdualG_smul D R a) a x

theorem XdualR_rsmul (a : ℝ) (x : CField I) : XdualR D R (a • x) = |a| * XdualR D R x := by
  simpa [Complex.coe_smul] using XdualR_smul D R a x

@[simp] theorem XdualR_neg (x : CField I) : XdualR D R (-x) = XdualR D R x := by
  simpa using XdualR_smul D R (-1) x

theorem XdualR_add_le (hx : Fits 1 x) (hy : Fits 1 y) :
    XdualR D R (x + y) ≤ XdualR D R x + XdualR D R y := by
  rw [XdualR]; exact (XdualG_valid D R).norm_add_le (XdualG_mem D R hx) (XdualG_mem D R hy)

theorem XdualR_sub_le (hx : Fits 1 x) (hy : Fits 1 y) :
    XdualR D R (x - y) ≤ XdualR D R x + XdualR D R y := by
  simpa only [sub_eq_add_neg, XdualR_neg] using XdualR_add_le D R hx hy.neg

theorem XdualR_sum_le {ι : Type*} {s : Finset ι} {f : ι → CField I}
    (hf : ∀ i ∈ s, Fits 1 (f i)) :
    XdualR D R (∑ i ∈ s, f i) ≤ ∑ i ∈ s, XdualR D R (f i) := by
  rw [XdualR]; exact gauge_norm_sum_le (XdualG_valid D R) fun i hi => XdualG_mem D R (hf i hi)

theorem XdualG_separated : (XdualG D R).Separated := by
  intro f hf
  apply funext
  intro i
  have h := hf.2 (unit i) (ball_unit _ i).fits
  simpa using h

theorem XdualR_eq_zero (hf : Fits 1 f) : XdualR D R f = 0 ↔ f = 0 :=
  ⟨fun h => XdualG_separated D R ((XdualG_iff D R hf).mpr h.le),
    fun h => by rw [h, XdualR_zero]⟩

theorem XdualG_iff_atom :
    XdualG D R f c ↔
      0 ≤ c ∧ ∀ x, Fits (full 1) x → ‖pair x f‖ ≤ Xatom D R x * c := by
  constructor
  · exact fun h => ⟨h.1, fun x hx => (h.2 x hx).trans
      (mul_le_mul_of_nonneg_right (Xr_le_atom D R hx) h.1)⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun x hx => ?_⟩
    rw [mul_comm]
    refine Xr_elim D R (fun x => ‖pair x f‖) ?_ hc (by simpa only [mul_comm c] using h) hx
    intro u v _ _
    rw [pair_add_left]
    exact norm_add_le ..

/-- The principal evolution maps path to dual path. -/
theorem XdualR_D_le
    (map : ∀ x, Fits (full 1) x → Fits 1 (D x))
    (adj : ∀ x y, Fits (full 1) x → Fits (full 1) y →
      pair x (D y) = pair (D x) y)
    (hx : Fits (full 1) x) :
    XdualR D R (D x) ≤ Xr D R x := by
  refine XdualR_le D R (Xr_nonneg ..) (fun y hy => ?_)
  rw [← one_mul (Xr D R y), ← Real.sqrt_one, ← one_mul (1 : ℝ)]
  refine Xr_cross D R D R (fun y x => ‖pair y (D x)‖) ?_ ?_
    zero_le_one zero_le_one ?_ ?_ hy hx
  · intro _ _ _ _ _ _
    rw [pair_add_left]
    exact norm_add_le ..
  · intro _ _ _ _ _ _
    rw [map_add, pair_add_right]
    exact norm_add_le ..
  · intro u v hu hv
    rw [one_mul]
    exact ((path_l2 hu).self.pair_le_one (map _ hv).self).trans
      (mul_le_mul_of_nonneg_left (D_le_Xgraph ..) (wnorm_nonneg _ _))
  · intro u v hu hv
    rw [one_mul, adj u v hu hv]
    exact ((map _ hu).self.pair_le_one (path_l2 hv).self).trans
      (mul_le_mul_of_nonneg_right (D_le_Xgraph ..) (wnorm_nonneg _ _))

end

/-! ## Density and continuity -/

open Filter Topology

theorem gauge_norm_le_add {E : Type} [AddCommGroup E] [Module ℝ E]
    {g : Gauge E} (h : g.Valid) {x y : E} {c : ℝ}
    (hxy : g (x - y) c) : g.norm x ≤ c + g.norm y := by
  by_cases hx : g.mem x
  · have hy : g.mem y := by
      simpa using h.sub_mem hx ⟨_, hxy⟩
    exact h.norm_le (by simpa using h.add hxy (h.self hy))
  rw [junk g hx]
  exact add_nonneg (h.nonneg hxy) (h.norm_nonneg _)

theorem gauge_tendsto_norm {E : Type} [AddCommGroup E] [Module ℝ E]
    {g : Gauge E} (h : g.Valid)
    {ι : Type*} {l : Filter ι} {f : ι → E} {x : E}
    (hf : g.Tendsto f l x) :
    Tendsto (fun i => g.norm (f i)) l (𝓝 (g.norm x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hle⟩ := exists_between hε
  filter_upwards [hf _ hδ] with i hi
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hle
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (gauge_norm_le_add h hi),
    sub_le_iff_le_add.mpr (gauge_norm_le_add h (by simpa using h.neg hi))⟩

section

variable [Period] {I : Type}
  (D : MatOp (CIdx × I) (CIdx × I)) (R : ℝ)
  {ι : Type*} {l : Filter ι} {f : ι → CField I} {x : CField I}

private theorem tendsto_L2 (hf : WTendsto (full 1) f l x) : WTendsto 1 f l x :=
  fun _ h => (hf _ h).mono fun _ hi => hi.wmono (full.one_le zero_le_one)

theorem tendsto_Xgraph (hD : MMaps (full 1) 1 D) (hf : WTendsto (full 1) f l x) :
    Tendsto (fun i => Xgraph D R (f i)) l (𝓝 (Xgraph D R x)) :=
  ((gauge_tendsto_norm (wg_valid 1) (tendsto_L2 hf)).const_mul (pathMass R)).add
    (gauge_tendsto_norm (wg_valid 1) (hf.map hD))

theorem tendsto_Xatom (hD : MMaps (full 1) 1 D) (hf : WTendsto (full 1) f l x) :
    Tendsto (fun i => Xatom D R (f i)) l (𝓝 (Xatom D R x)) :=
  ((gauge_tendsto_norm (wg_valid 1) (tendsto_L2 hf)).mul (tendsto_Xgraph D R hD hf)).sqrt

theorem tendsto_Xg (hD : MMaps (full 1) 1 D) (hf : WTendsto (full 1) f l x) :
    (Xg D R).Tendsto f l x := by
  have h : WTendsto (full 1) (fun i => f i - x) l 0 := by
    simpa using hf.sub (WTendsto.const (x := x))
  intro ε hε
  have hzero : Xatom D R 0 < ε := by simpa [(Xspec D R).cost_zero]
  filter_upwards [hf _ hε, (tendsto_Xatom D R hD h).eventually (ge_mem_nhds hzero)]
    with i hi hle
  exact (Xg_iff ..).mpr ⟨hi.fits, (Xr_le_atom D R hi.fits).trans hle⟩

theorem tendsto_Xr (hD : MMaps (full 1) 1 D) (hf : WTendsto (full 1) f l x) :
    Tendsto (fun i => Xr D R (f i)) l (𝓝 (Xr D R x)) := by
  rw [Xr]; exact gauge_tendsto_norm (Xg_valid D R) (tendsto_Xg D R hD hf)

theorem tendsto_XdualG (hf : WTendsto 1 f l x) : (XdualG D R).Tendsto f l x :=
  fun _ h => (hf _ h).mono fun _ hi =>
    (XdualG_valid D R).mono (XdualG_of_l2 D R hi.fits) hi.wnorm_le

theorem tendsto_XdualR (hf : WTendsto 1 f l x) :
    Tendsto (fun i => XdualR D R (f i)) l (𝓝 (XdualR D R x)) := by
  rw [XdualR]
  exact gauge_tendsto_norm (XdualG_valid D R) (tendsto_XdualG D R hf)

/--
Elimination when working on a smaller domain (e.g. smooth inputs), provided
all finitely supported arrays are allowed.
-/
theorem Xr_elim_dense (hD : MMaps (full 1) 1 D)
    (p : CField I → Prop)
    (fits : ∀ u, p u → Fits (full 1) u)
    (fin : ∀ u, FinSupp u → p u)
    (sub : ∀ u v, p u → p v → p (u - v))
    (F : CField I → ℝ)
    (add : ∀ u v, p u → p v → F (u + v) ≤ F u + F v)
    {A : ℝ} (hA : 0 ≤ A)
    (atom : ∀ u, p u → F u ≤ A * Xatom D R u)
    (hx : p x) :
    F x ≤ A * Xr D R x := by
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
  obtain ⟨s, hs, hst⟩ := mul_slack hA ht
  obtain ⟨κ, hκ, y, hy, he, hys⟩ :=
    atomicGauge_iff.mp (Xg_self D R (fits _ hx)) s hs
  apply le_trans _ ((mul_le_mul_of_nonneg_left hys hA).trans hst)
  let a := Xatom D R
  let P (S : Finset (CIdx × I)) := projOp (S : Set (CIdx × I))
  have hp (S u) : p (P S u) := fin _ (FinSupp.proj_finset ..)
  have hzero : a 0 = 0 := (Xspec D R).cost_zero
  have hsum (S : Finset (CIdx × I)) (K : Finset κ) :
      F (P S (∑ i ∈ K, y i)) ≤ A * ∑ i ∈ K, a (P S (y i)) := by
    classical
    induction K using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact (atom _ (hp S 0)).trans (by rw [map_zero, (Xspec D R).cost_zero])
    | @insert i K hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, mul_add]
      exact (add _ _ (hp ..) (hp ..)).trans (add_le_add (atom _ (hp ..)) ih)
  have hlim : Tendsto (fun S =>
      A * a (x - P S x) + A * ∑ i, a (P S (y i))) atTop
      (𝓝 (A * a 0 + A * ∑ i, a (y i))) := by
    have hw : WTendsto (full 1) (fun S => x - P S x) atTop 0 := by
      simpa using (WTendsto.const (x := x)).sub (fits _ hx).tendsto_proj
    exact ((tendsto_Xatom D R hD hw).const_mul A).add
      ((tendsto_finsetSum _ (fun i _ => tendsto_Xatom D R hD (hy i).tendsto_proj)).const_mul A)
  rw [hzero, mul_zero, zero_add] at hlim
  refine ge_of_tendsto' hlim fun S => ?_
  have hd := sub _ _ hx (hp S x)
  have ha := add _ _ hd (hp S x)
  rw [sub_add_cancel] at ha
  exact ha.trans (add_le_add (atom _ hd) (by rw [he]; exact hsum S _))

theorem Xr_elim_full (hD : MMaps (full 1) 1 D) {s : ℝ} (hs : 1 ≤ s)
    (F : CField I → ℝ)
    (add : ∀ u v, Fits (full s) u → Fits (full s) v → F (u + v) ≤ F u + F v)
    {A : ℝ} (hA : 0 ≤ A)
    (atom : ∀ u, Fits (full s) u → F u ≤ A * Xatom D R u)
    (hx : Fits (full s) x) :
    F x ≤ A * Xr D R x :=
  Xr_elim_dense D R hD (Fits (full s)) (fun _ h => h.wmono (full.mono hs))
    (fun _ h => h.fits _) (fun _ _ => Fits.sub) F add hA atom hx

/-- To bound the dual norm for an L² source it suffices to test finite inputs. -/
theorem XdualR_le_fin (hD : MMaps (full 1) 1 D) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ y, FinSupp y → ‖pair y x‖ ≤ Xatom D R y * c)
    (hx : Fits 1 x) :
    XdualR D R x ≤ c := by
  refine (XdualG_iff D R hx).mp ((XdualG_iff_atom ..).mpr ⟨hc, fun y hy => ?_⟩)
  have hL := tendsto_L2 hy.tendsto_proj
  obtain ⟨_, hb⟩ := hL.bound (path_l2 hy)
  have hx2 : Fits (1 : Wt _)⁻¹ x := by rwa [inv_one]
  exact le_of_tendsto_of_tendsto' (hx2.tendsto_pair' hL.tendsto hb).norm
    ((tendsto_Xatom D R hD hy.tendsto_proj).mul_const c)
    (fun _ => h _ (FinSupp.proj_finset ..))

end

/-! ## Hyper-input interpolation

Convenience lemmas. To bound an internal expression by `A * X D x` up to
a budget-valued loss one can use a bound by `A * Xatom D 1 x`, for all
hyper-inputs but not requiring a uniform constant in the hypothesis.
The sub-additivity condition is internal.
-/

open Ultra

section

/-- Lift a principle reducing a bound to atomic tests. -/
theorem path_lift {b : Budget} {E : Hy Type} [∀ [UIdx], Nonempty E]
    (p : [UIdx] → E → Prop) (c : [UIdx] → E → ℝ)
    (hc : Ev (∀ x, 0 ≤ c x))
    (f : [UIdx] → E → ℝ)
    {A a z : Hy ℝ}
    (ha : Ev (0 ≤ a)) (hz : Ev (0 ≤ z))
    (atom : ∀ u : ([UIdx] → E), Ev (p u) → f u ≲[b] A * c u)
    (step : Ev (∀ K : ℝ, 0 ≤ K → (∀ u, p u → f u ≤ K * c u) → z ≤ K * a)) :
    z ≲[b] A * a := by
  obtain ⟨C, hC, hp, h⟩ := b.uniform p f (fun u => A * c u) atom
  refine ⟨C, hC, hp, ?_⟩
  filter_upwards [hc, ha, hz, hp, step, h] with i hc ha hz hp step h
  rw [abs_of_nonneg hz, abs_mul, abs_of_nonneg ha, ← mul_assoc]
  exact step _ (mul_nonneg hp.le (abs_nonneg _)) fun u hu => by
    have h' := h u hu
    rw [abs_mul, abs_of_nonneg (hc u), ← mul_assoc] at h'
    exact (le_abs_self _).trans h'

variable {b : Budget} {A : Hy ℝ}
  [HPeriod]
  {I : Hy Type}
  (D : [UIdx] → MatOp (CIdx × I) (CIdx × I)) (R : Hy ℝ)
  {x : [UIdx] → CField I}

theorem Xr_elim_budget (f : [UIdx] → CField I → ℝ)
    (nonneg : Ev (0 ≤ f x))
    (add : Ev (∀ u v, Fits (full 1) u → Fits (full 1) v → f (u + v) ≤ f u + f v))
    (atom : ∀ u : ([UIdx] → CField I), Ev (Fits (full 1) u) →
      f u ≲[b] A * Xatom D R u)
    (hx : Ev (Fits (full 1) x)) :
    f x ≲[b] A * Xr D R x := by
  refine path_lift (Fits (full 1)) (Xatom D R) (.of_forall (Xatom_nonneg D R)) f
    (.of_forall (Xr_nonneg ..)) nonneg atom ?_
  filter_upwards [add, hx] with i ha hi
  exact fun _ hK h => Xr_elim D R f ha hK h hi

theorem Xr_elim_full_budget (hD : Ev (MMaps (full 1) 1 D)) {s : Hy ℝ} (hs : Ev (1 ≤ s))
    (f : [UIdx] → CField I → ℝ)
    (nonneg : Ev (0 ≤ f x))
    (add : Ev (∀ u v, Fits (full s) u → Fits (full s) v → f (u + v) ≤ f u + f v))
    (atom : ∀ u : ([UIdx] → CField I), Ev (Fits (full s) u) →
      f u ≲[b] A * Xatom D R u)
    (hx : Ev (Fits (full s) x)) :
    f x ≲[b] A * Xr D R x := by
  refine path_lift (Fits (full s)) (Xatom D R) (.of_forall (Xatom_nonneg D R)) f
    (.of_forall (Xr_nonneg ..)) nonneg atom ?_
  filter_upwards [hD, hs, add, hx] with i hd hs ha hi
  exact fun _ hK h => Xr_elim_full D R hd hs f ha hK h hi

theorem XdualR_le_budget
    (h : ∀ u : ([UIdx] → CField I), Ev (Fits (full 1) u) →
      ‖pair u x‖ ≲[b] A * Xr D R u) :
    XdualR D R x ≲[b] A := by
  suffices XdualR D R x ≲[b] A * 1 by simpa only [mul_one]
  refine path_lift (Fits (full 1)) (Xr D R) (.of_forall (Xr_nonneg D R))
    (fun u => ‖pair u x‖) (.of_forall zero_le_one) (.of_forall (XdualR_nonneg ..)) h ?_
  exact .of_forall (by
    intro i K hK hp
    rw [mul_one]
    exact XdualR_le D R hK fun u hu => by rw [mul_comm]; exact hp u hu)

theorem XdualR_le_unit_budget
    (h : ∀ u : ([UIdx] → CField I), Ev (Fits (full 1) u) → Ev (Xr D R u ≤ 1) →
      ‖pair u x‖ ≲[b] A) :
    XdualR D R x ≲[b] A := by
  obtain ⟨C, hC, hp, h⟩ := b.uniform (fun u => Fits (full 1) u ∧ Xr D R u ≤ 1)
    (fun u => ‖pair u x‖) (fun _ => A) (fun u hu => h u (ev_and.mp hu).1 (ev_and.mp hu).2)
  refine ⟨C, hC, hp, ?_⟩
  filter_upwards [h] with i hi
  rw [abs_of_nonneg (XdualR_nonneg ..)]
  exact XdualR_le_of_unit D R fun u hu h1 => (le_abs_self _).trans (hi u ⟨hu, h1⟩)

end

section

variable {b : Budget}
  {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]

theorem T_elim_budget (R : Hy ℝ) (f : [UIdx] → (ℝ → E) → ℝ)
    {A : Hy ℝ} {x : [UIdx] → ℝ → E}
    (nonneg : Ev (0 ≤ f x))
    (add : Ev (∀ u v, Tpath u → Tpath v → f (u + v) ≤ f u + f v))
    (atom : ∀ u : ([UIdx] → ℝ → E), Ev (Tpath u) → f u ≲[b] A * Tatom R u)
    (hx : Ev (Tpath x)) :
    f x ≲[b] A * T R x := by
  refine path_lift Tpath (Tatom R) (.of_forall (Tatom_nonneg R)) f
    (.of_forall (T_nonneg ..)) nonneg atom ?_
  filter_upwards [add, hx] with i ha hi
  exact fun _ hK h => T_elim R f ha hK h hi

end

section

variable {b : Budget} {A B : Hy ℝ}

/-- Geometric mean bounds with a budget. -/
theorem geom_budget {s t u v z : Hy ℝ}
    (hs : Ev (0 ≤ s)) (ht : Ev (0 ≤ t)) (hu : Ev (0 ≤ u)) (hv : Ev (0 ≤ v))
    (h : s ≲[b] A * u) (g : t ≲[b] B * v)
    (hz : Ev (|z| ≤ √(s * t))) :
    z ≲[b] √|A * B| * √(u * v) := by
  obtain ⟨C, hC, hCp, h⟩ := h
  obtain ⟨D, hD, hDp, g⟩ := g
  refine b.of_at (b.max_ok hC hD) ?_
  filter_upwards [hs, ht, hu, hv, hCp, hDp, h, g, hz] with i hs ht hu hv cp dp h g hz
  let L := max C D
  have hL : 0 ≤ L := cp.le.trans (le_max_left ..)
  rw [abs_of_nonneg hs, abs_mul, abs_of_nonneg hu, ← mul_assoc] at h
  rw [abs_of_nonneg ht, abs_mul, abs_of_nonneg hv, ← mul_assoc] at g
  apply hz.trans
  apply (geom_mono (mul_nonneg cp.le (abs_nonneg _)) (mul_nonneg dp.le (abs_nonneg _))
    hs ht h g).trans
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    mul_mul_mul_comm C, ← abs_mul, Real.sqrt_mul (mul_nonneg cp.le dp.le), mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt (mul_le_mul (le_max_left ..) (le_max_right ..) dp.le hL)).trans
    (Real.sqrt_mul_self hL).le

theorem geom_budget_same {s t u v z : Hy ℝ}
    (hs : Ev (0 ≤ s)) (ht : Ev (0 ≤ t)) (hu : Ev (0 ≤ u)) (hv : Ev (0 ≤ v))
    (h : s ≲[b] A * u) (g : t ≲[b] A * v)
    (hz : Ev (|z| ≤ √(s * t))) :
    z ≲[b] A * √(u * v) := by
  obtain ⟨C, hC, p, h⟩ := geom_budget hs ht hu hv h g hz
  exact ⟨C, hC, p, by simpa only [abs_mul, Real.sqrt_mul_self (abs_nonneg _), abs_abs] using h⟩

variable [HPeriod] {I J : Hy Type}
  (D : [UIdx] → MatOp (CIdx × I) (CIdx × I)) (R : Hy ℝ)
  (D' : [UIdx] → MatOp (CIdx × J) (CIdx × J)) (S : Hy ℝ)

/-- Hyper-input linear interpolation, common factor. -/
theorem Xr_interpolate_budget (f : [UIdx] → CField I → CField J)
    (add : Ev (∀ u v, Fits (full 1) u → Fits (full 1) v → f (u + v) = f u + f v))
    (map : Ev (∀ u, Fits (full 1) u → Fits (full 1) (f u)))
    (l2 : ∀ u : ([UIdx] → CField I), Ev (Fits (full 1) u) →
      wnorm 1 (f u) ≲[b] A * wnorm 1 u)
    (graph : ∀ u : ([UIdx] → CField I), Ev (Fits (full 1) u) →
      Xgraph D' S (f u) ≲[b] A * Xgraph D R u)
    {x : [UIdx] → CField I} (hx : Ev (Fits (full 1) x)) :
    Xr D' S (f x) ≲[b] A * Xr D R x := by
  refine Xr_elim_budget D R (fun u => Xr D' S (f u)) (.of_forall (Xr_nonneg ..)) ?_ ?_ hx
  · filter_upwards [add, map] with i hi hm
    intro u v hu hv
    rw [hi u v hu hv]
    exact Xr_add_le _ _ (hm _ hu) (hm _ hv)
  · intro u hu
    refine geom_budget_same (.of_forall (wnorm_nonneg ..)) (.of_forall (Xgraph_nonneg ..))
      (.of_forall (wnorm_nonneg ..)) (.of_forall (Xgraph_nonneg ..))
      (l2 u hu) (graph u hu) ?_
    filter_upwards [map, hu] with i hm hu
    rw [abs_of_nonneg (Xr_nonneg ..)]
    exact Xr_le_atom D' S (hm _ hu)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
