module

public import OAI.NumberTheory.Beal.Jets.StageRings
public import OAI.NumberTheory.Beal.Jets.Project
public import OAI.NumberTheory.Beal.Jets.WittScale

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

local notation "p" => v.resPrime.val

private lemma enough (hs : s ≤ b.shifts) :
    (p:ℝ)^s * b.energy ≤ b.n * Real.log p := by
  obtain ⟨d,hd,h,_⟩ := b.enough
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prime_gt _).le hs) b.pos.le).trans (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_prime_pos _).le))

include hκ

/-- The ghost stage looks at higher frequencies than the main stage. -/
lemma high (hs : s ≤ b.shifts) :
    Project Z b (κ * p^s) .id (Y := Q Z b) (fun _ => (Red.mk (p^b.n)).toAddMonoidHom) := by
  have ha : 0 < κ * p^s := mul_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => Red.surj _, ⟨Shape.mul, fun _ _ _ => map_mul (Red.mk _) ..⟩, ?_⟩
  intro I g W x hx hk
  rw [← Z.view_full]
  exact Z.has_view_scalar_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (enough b hs) hκ.le))
    (by rwa [up_zero]) hk

private lemma low_enough (hk : k ≤ b.n) :
    κ / p^(2*b.n) * b.energy ≤ κ * (Real.log p / p^k) := by
  have he : b.energy ≤ b.n * Real.log p := by simpa using enough b (Nat.zero_le _)
  have hn : (b.n:ℝ) ≤ (p:ℝ)^b.n := by
    exact_mod_cast (Nat.lt_pow_self v.resPrime.prop.one_lt).le
  have hp := prime_gt v.resPrime
  have hp' := one_pos.trans hp
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), two_mul, pow_add]
  calc
    _ ≤ ((p:ℝ)^b.n * Real.log p) * p^b.n := by
      have hp1 := hp.le
      have := log_prime_pos v.resPrime
      gcongr
      exact he.trans (by gcongr)
    _ = _ := by ring

/-- Before coefficient extension: main frame at an intermediate precision k. -/
lemma deep (hk : k ≤ b.n) :
    Project Z b (κ / p^(2*b.n)) (W.shape p k) (Y := T Z k)
      (fun _ => (W.map (Red.mk p)).toAddMonoidHom) := by
  have ha : 0 < κ / p^(2*b.n) := div_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => W.map_surj _ (Red.surj _),
    ⟨W.mul_op p k, fun _ _ _ => map_mul (W.map _) ..⟩, ?_⟩
  intro I g Ω x hx hz
  rw [← Z.view_full]
  exact Z.has_view_witt_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low) (low_enough hκ b hk))
    (by rwa [up_zero]) hz

/-- The base probe. -/
abbrev base (I : Sector) (g : Strip b) : BProbe Z.series I (T Z b.n) :=
  (deep Z hκ b le_rfl).heights I g

variable {I : Sector} {Ω : World Z.series}

/-- A main reading supplies a ghost reading. Lift to raw Witt vectors with
enough slots, then apply the homogeneous ghost map. -/
lemma has_late (hs : s ≤ b.shifts) (g : Strip b)
    {x} (hx : Ω.Has (base Z hκ b I g).raw x) :
    Ω.Has ((high Z hκ b hs).heights I g).raw (fun j ω => late Z b s j (x j ω)) := by
  obtain ⟨y,hy,rfl⟩ := (deep Z hκ b le_rfl).has.mp hx
  have hw : Window 0 (fun r => g (r / (κ / p^(2*b.n)))) := by
    simpa only [div_eq_inv_mul] using
      g.win.dilate (inv_pos.mpr (deep Z hκ b le_rfl).pos)
  rw [← Z.view_full] at hy
  obtain ⟨z,hz,rfl⟩ := Z.has_trunc_lift hw.toRadial hw.logIntegrable hy
    (show b.n ≤ 2*b.n+s+1 by omega)
  refine (high Z hκ b hs).has.mpr
    ⟨fun j ω => W.ghost (z j ω), ?_, funext fun _ => funext fun _ => (W.late_trunc ..).symm⟩
  rw [← Z.view_full]
  apply Z.has_view_ghost (radial_strip (high Z hκ b hs).pos g)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have e (r : ℝ) : (p:ℝ)^(2*b.n+s) * r / (κ * p^s) = r / (κ / p^(2*b.n)) := by
    rw [pow_add]
    field_simp
  simpa only [Nat.cast_pow, e]

lemma base_teich (I : Sector) {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0)
    {f g : Strip b}
    (hg : ∀ r, 0 < r → g r = max 0 (f r - p^(2*b.n) * (-Real.log ‖z‖) / r)) :
    (base Z hκ b I f).pull (fun j => .mulLeft (W.teich (Red.mk p (Z.sec z j)))) =
      base Z hκ b I g := by
  let M := deep Z hκ b le_rfl
  apply (BProbe.pull_inj _ (Eventually.of_forall M.surj)).mp
  rw [BProbe.pull_pull]
  have e := BProbe.pull_pull (base Z hκ b I f)
    (fun _ => (W.map (Red.mk p)).toAddMonoidHom)
    (fun j => .mulLeft (W.teich (Z.sec z j)))
  refine ((BProbe.pull_congr _ ?_).trans e.symm).trans ?_
  · exact Eventually.of_forall fun j x => by simp
  apply BProbe.raw_injective
  rw [BProbe.raw_pull, M.pull, M.pull, ← Z.view_full]
  have hf := radial_strip M.pos f
  rw [← up_zero]
  refine (Z.view_pull_witt_sec hf hz hne).trans ?_
  rw [Z.view_full]
  apply Z.win_congr
    (hf.tilt (mul_nonneg hκ.le (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))))
    (radial_strip M.pos g)
  intro r hr
  rw [hg _ (div_pos hr M.pos)]
  congr 2
  have hp := one_pos.trans (prime_gt v.resPrime)
  field_simp

end OAI.NumberTheory.Beal.Jets.Build
