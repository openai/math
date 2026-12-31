module

public import OAI.NumberTheory.Langlands.Fr.RibbonDistance
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
A warmed shell is valid: approximate in rank by sampling clocks on step
partitions respecting the frame data.

Integrate the fiber formulas. Ribbon interface implementation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

section

open Filter Topology

/-- Step samplers approximating the identity and respecting any given step data. -/
lemma samplers {X : Type} {f : ℝ → X} {s : Set ℝ} (hf : StepOn f s) :
    ∃ w : ℕ → ℝ → ℝ, (∀ n, StepOn (w n) s) ∧
      (∀ n x, x ∈ s → w n x ∈ s ∧ f (w n x) = f x) ∧
      (∀ x ∈ s, Tendsto (fun n => w n x) atTop (𝓝 x)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let code (n : ℕ) (x : ℝ) := (f x, fun j : Fin n => x ≤ e j)
  have step (n : ℕ) : StepOn (code n) s := hf.pair (StepOn.pi fun j => StepOn.mem_Iic _)
  let choose (n : ℕ) (z : X × (Fin n → Prop)) :=
    Classical.epsilon fun x => x ∈ s ∧ code n x = z
  let w (n : ℕ) (x : ℝ) := choose n (code n x)
  have hw (n : ℕ) (x : ℝ) (hx : x ∈ s) : w n x ∈ s ∧ code n (w n x) = code n x :=
    Classical.epsilon_spec (p := fun y => y ∈ s ∧ code n y = code n x) ⟨x, hx, rfl⟩
  refine ⟨w, fun n => (step n).map (choose n), fun n x hx =>
    ⟨(hw n x hx).1, congrArg Prod.fst (hw n x hx).2⟩, ?_⟩
  intro x hx
  have ev (q : ℚ) : ∀ᶠ n in atTop, w n x ≤ q ↔ x ≤ q := by
    obtain ⟨j, rfl⟩ := he q
    filter_upwards [eventually_gt_atTop j] with n hn
    exact Iff.of_eq (congrFun (congrArg Prod.snd (hw n x hx).2) ⟨j, hn⟩)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha
    exact (ev q).mono fun n h => hq.trans (lt_of_not_ge (h.not.mpr hq'.not_ge))
  · intro a ha
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha
    exact (ev q).mono fun n h => (h.mpr hq.le).trans_lt hq'

namespace Ribbon

variable [Fintype ι] [DecidableEq ι] {α : Type} {rs : ℝ → Ribbon p ι α} {c : α → Cell p ι}
variable {g b : GL ι ℚ_[p]} {T S u : ℝ} {w : ℝ → α → ι → ℝ}

lemma Based.band (hr : Based rs c g b T) (hu : u ∈ slit p) :
    Band g b (T * Real.exp (-u)) (rs u) c :=
  ⟨hr.fit u hu, hr.le, hr.lower u hu, hr.upper u hu⟩

local notation "G" => fiber p (DA p (Rel g b))
local notation "P" => physical p (Rel g b)
local notation "sh" => shell rs c g b

variable [API p] [ShellAPI]

omit [ShellAPI] in
lemma Weights.between (hw : Weights rs c T w) :
    BetweenOn 0 T (sh T w) (-logP p) 0 := by
  intro u _
  rw [zero_mul]
  exact slice_between g b (mul_nonneg hw.nonneg (Real.exp_pos _).le) _

private lemma approx (hr : Based rs c g b T) (hw : Weights rs c T w)
    (hu : u ∈ slit p) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 u))
    (he : ∀ n, v n ∈ slit p ∧ rs (v n) = rs u) :
    Tendsto (fun n => (G).rank (sh T w (v n)) (sh T w u)) atTop (𝓝 0) := by
  let d (x : ℝ) := T * Real.exp (-x)
  let f (x : ℝ) (a : α) (i : ι) := w x a i * Real.exp (-x)
  let F (x : ℝ) := fare g (rs u).first * (d x - d u)^2 +
    (rs u).sum c (fun a i => (f x a i - f u a i)^2)
  have hc : Continuous F := by
    have cf (a : α) (i : ι) : Continuous (fun x => f x a i) :=
      (hw.cont a i).mul (continuous_neg.rexp)
    exact Continuous.add (by unfold d; fun_prop)
      (continuous_sum _ _ fun a i => ((cf a i).sub continuous_const).pow 2)
  have h0 : F u = 0 := by simp [F, sum_zero]
  have lim : Tendsto (fun n => Real.sqrt ((G).mass * F (v n))) atTop (𝓝 0) := by
    simpa [h0] using ((hc.continuousAt.tendsto.comp hv).const_mul (G).mass).sqrt
  have valid (x : ℝ) : (G).valid (sh T w x) :=
    slice_valid g b (mul_nonneg hw.nonneg (Real.exp_pos _).le) _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => (G).rank_nonneg (valid _) (valid _)) (fun n => Real.le_sqrt_of_sq_le ?_)
  suffices (G).dSq (sh T w (v n)) (sh T w u) = F (v n) by
    rw [← this]
    exact (G).rank_sq_le (valid _) (valid _)
  obtain ⟨hn, en⟩ := he n
  have band : Band g b (max (d (v n)) (d u)) (rs u) c := by
    rcases max_choice (d (v n)) (d u) with h | h
    · rw [h, ← en]
      exact hr.band hn
    · rw [h]
      exact hr.band hu
  have hd (x : ℝ) : 0 ≤ d x := mul_nonneg hw.nonneg (Real.exp_pos _).le
  change (G).dSq (bead g b (rs (v n)) c (d (v n)) (f (v n))) _ = _
  rw [en]
  exact band.dSq ⟨hd _, le_max_left ..⟩ ⟨hd _, le_max_right ..⟩
    (en ▸ hw.depth hn) (hw.depth hu)

open MeasureTheory

lemma Based.valid (hr : Based rs c g b T) (hw : Weights rs c T w) : IsShell (sh T w) := by
  obtain ⟨v, vs, ve, vt⟩ := samplers hr.step
  refine ⟨⟨_, _, hw.between⟩, fun n u => sh T w (v n u),
    fun n => (vs n).map _, fun n u hu => (hw.between (ve n u hu).1).isLat, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact approx hr hw hu (vt u hu) (fun n => ve n u hu)

end Ribbon
end

open MeasureTheory

namespace Ribbon

variable [Fintype ι] [DecidableEq ι] {α : Type} {rs : ℝ → Ribbon p ι α} {c : α → Cell p ι}
variable {g b : GL ι ℚ_[p]} {T S u : ℝ} {w : ℝ → α → ι → ℝ}

local notation "y" => rate g (fun u => Ribbon.first (rs u))

private lemma integrate (hr : StepOn rs (slit p)) {f : ℝ → ℝ} {C : ℝ}
    (hw : ∀ a i, Continuous (fun u => w u a i))
    (h : ∀ u ∈ slit p, f u = fare g (rs u).first * C + (rs u).sum c (w u)) :
    ∫ u in slit p, f u = y * C + bill rs c w := by
  let m (u : ℝ) := fare g (rs u).first
  have hi := integrable_deg (hr.map Ribbon.first)
  have hj : IntegrableOn (fun _ => (deg (rat g) : ℝ)) (slit p) :=
    integrable_deg (StepOn.const _)
  have hf : IntegrableOn m (slit p) := hi.sub hj
  have e : ∫ u in slit p, m u = y := by
    rw [rate, ← height_const]
    exact integral_sub hi hj
  rw [setIntegral_congr_fun (s := slit p) measurableSet_Ioc
      (g := fun u => m u * C + (rs u).sum c (w u)) (fun u hu => h u hu),
    integral_add (hf.mul_const C) (billable_of_continuous hr c hw),
    integral_mul_const, e]
  rfl

local notation "G" => fiber p (DA p (Rel g b))
local notation "P" => physical p (Rel g b)
local notation "sh" => shell rs c g b

variable [API p] [ShellAPI]

lemma Based.cost (hr : Based rs c g b T) (hw : Weights rs c T w) :
    (P).cost (sh T w) = y*T + bill rs c w := by
  refine (cost_shellOn (hr.valid hw)).trans (integrate hr.step hw.cont ?_)
  intro u hu
  have e := (hr.band hu).cost (mul_nonneg hw.nonneg (Real.exp_pos _).le) (hw.depth hu)
  change (G).cost (sh T w u) = _ at e
  rw [e, sum_mul_right, Real.exp_neg]
  field_simp

lemma Based.metric (hr : Based rs c g b T) {s t : ℝ} {w' : ℝ → α → ι → ℝ}
    (hs : s ≤ T) (ht : t ≤ T)
    (hw : Weights rs c s w) (hw' : Weights rs c t w') :
    (P).dSq (sh s w) (sh t w') =
      y*(s-t)^2 + bill rs c (fun u a i => (w u a i - w' u a i)^2) := by
  refine (ShellFacts.dSq ((hr.shorten hs).valid hw) ((hr.shorten ht).valid hw')).trans
    (integrate hr.step (fun a i => ((hw.cont a i).sub (hw'.cont a i)).pow 2) ?_)
  intro u hu
  have hn := (Real.exp_pos (-u)).le
  have e := (hr.band hu).dSq
    ⟨mul_nonneg hw.nonneg hn, mul_le_mul_of_nonneg_right hs hn⟩
    ⟨mul_nonneg hw'.nonneg hn, mul_le_mul_of_nonneg_right ht hn⟩
    (hw.depth hu) (hw'.depth hu)
  change (G).dSq (sh s w u) (sh t w' u) = _ at e
  simp only [e, ← sub_mul, mul_pow]
  rw [sum_mul_right _ _ (fun a i => (w u a i - w' u a i)^2), Real.exp_neg]
  field_simp

lemma Based.exact (hr : Based rs c g b T) : Exact rs c g b T := by
  refine ⟨hr.bounds_first, hr.bounds_last, ?_, fun hs ht => hr.metric hs ht⟩
  intro w hw
  refine ⟨hw.between.window (hr.valid hw),
    fun _ _ => slice_mono g b last_le_melt,
    fun u hu => slice_mono g b ((hr.fit u hu).melt_le_first _),
    hr.cost hw, ?_⟩
  have e : sh 0 (fun _ _ _ => 0) = (P).std := by
    funext u
    unfold shell
    rw [zero_mul]
    have h (M : Mod) : slice g b 0 M = (G).std := by
      obtain ⟨h, h'⟩ := slice_between g b le_rfl M
      rw [shift_zero] at h h'
      exact le_antisymm h' h
    exact h _
  simpa only [e, sub_zero] using hr.metric le_rfl hw.nonneg hw
    (weights_const ⟨le_rfl, le_rfl⟩)

end Ribbon

theorem ribbonAPI (p : ℕ) [Fact p.Prime] [API p] [ShellAPI] : RibbonAPI p where
  exactness := Ribbon.Based.exact

end OAI.NumberTheory.Langlands.Fr
