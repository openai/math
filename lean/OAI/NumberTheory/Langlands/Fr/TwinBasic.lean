module

public import OAI.NumberTheory.Langlands.Fr.Twin
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Fr.Clear
import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry
import OAI.NumberTheory.Langlands.Fr.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-! Contact via digits. -/

public section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Digit LatticeModifications.Period MeasureTheory Set Filter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {g b : GL ι ℚ_[p]} {M N : ℝ → Fr p ι} {t s : ℝ}

lemma Inside.eventually (h : Inside g M) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, Bounds g (uniform p ι ^ n * g) M t := by
  filter_upwards [eventually_bounds g h.step t] with n hn
  exact ⟨h.step, lat_uniform_pow .., hn.lower, h.upper _⟩

lemma twin_nonneg (g : GL ι ℚ_[p]) (M N : ℝ → Fr p ι) (t : ℝ) :
    0 ≤ twin g M N t :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

variable [Fr.API p] [ShellAPI]

lemma twin_cost (hx : Bounds g b M t) (hy : Bounds g b N t) (ht : 0 ≤ t) :
    twin g M N t = (physical p (Rel g b)).cost (path g b M t ⊔ path g b N t) := by
  have wx := (path_ray hx).window ⟨ht, le_rfl⟩
  have wy := (path_ray hy).window ⟨ht, le_rfl⟩
  rw [Geometry.cost, (Geometry.window_join wx wy).lo_std, sub_zero]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  change _ = Real.exp u * (boxOut p (std p _) (_ ⊔ _)).toReal
  rw [← raw_rat g b (t * Real.exp (-u)), path, path, raw, raw, raw,
    ← shape_sup _ _ (hx.upper u hu).span deep_le_span deep_le_span,
    boxOut_shape hx.le le_rfl ((hx.lower u hu).span.trans le_sup_left) deep_le_span]

lemma twin_mono (hx : Bounds g b M t) (hy : Bounds g b N t) (hs : 0 ≤ s) (hst : s ≤ t) :
    twin g M N s ≤ twin g M N t := by
  have ht := hs.trans hst
  have wx := (path_ray hx).window ⟨ht, le_rfl⟩
  have wy := (path_ray hy).window ⟨ht, le_rfl⟩
  rw [twin_cost hx hy ht, twin_cost (hx.mono hst) (hy.mono hst) hs,
    (path_ray hx).profile (path_ray hy) le_rfl le_rfl ⟨hs,hst⟩]
  let G := physical p (Rel g b)
  exact sub_le_self _ (G.gap_nonneg (G.valid_delta _ G.valid_std)
    (Geometry.window_join wx wy).valid)

lemma twin_continuous (hx : Bounds g b M t) (hy : Bounds g b N t) (ht : 0 ≤ t) :
    ContinuousOn (twin g M N) (Icc 0 t) :=
  ((path_ray hx).continuous_profile (path_ray hy) ht).congr
    (fun _ h => twin_cost (hx.mono h.2) (hy.mono h.2) h.1)

lemma twin_sub (hx : Bounds g b M t) (hy : Bounds g b N t) (ht : 0 ≤ t)
    (h : SubTo t M N) :
    twin g M N t = t * rate g N := by
  rw [← (path_ray hy).cost ⟨ht,le_rfl⟩, twin_cost hx hy ht]
  have e : EqOn (path g b M t ⊔ path g b N t) (path g b N t) (slit p) :=
    fun u hu => sup_of_le_right ((h u hu).raw_le g b)
  exact congrArg₂ (· - ·) (gapOn_congr (fun _ _ => rfl) e) (gapOn_congr e (fun _ _ => rfl))

lemma Inside.twin_mono (hx : Inside g M) (hy : Inside g N) (hs : 0 ≤ s) (hst : s ≤ t) :
    twin g M N s ≤ twin g M N t :=
  let ⟨_,h₁,h₂⟩ := ((hx.eventually t).and (hy.eventually t)).exists
  Fr.twin_mono h₁ h₂ hs hst

lemma Inside.twin_sub (hx : Inside g M) (hy : Inside g N) (ht : 0 ≤ t)
    (h : SubTo t M N) : twin g M N t = t * rate g N :=
  let ⟨_,h₁,h₂⟩ := ((hx.eventually t).and (hy.eventually t)).exists
  Fr.twin_sub h₁ h₂ ht h

end OAI.NumberTheory.Langlands.Fr
