module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The bad Floquet pencil [V M1]

At a world failing to be pinned, construct a polynomially sized seam
dual, invariant up to negligible error on polynomial data. First
pass to the transpose by the (pointwise) Fredholm alternative on
the disk; next pay for high regularity of a detecting test by
cutting on the **input** side of a long iterate.
The result is `Seed`, a useful handle on our dual.
Finally, pull it back to arbitrary times under an extra condition
(invariance under the free pencil), obtaining a `Loop`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
@[expose] public section
noncomputable section

open Focus Aug Set Filter
open Aug renaming work_working → wk
variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)}

/-! ## The abstract pencil on Banach space -/

section Fredholm
open scoped Sat.Tactic
open scoped Accelerate FastAdditive
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem disk_index {A : E →L[ℂ] E} (hq : QuasiCompact A 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Fredholm (1 - w • A) 0 := by
  rcases eq_or_ne w 0 with rfl | hn
  · rw [zero_smul, sub_zero]
    exact Fredholm.id
  have hs : Fredholm (w⁻¹ • 1 - A) 0 :=
    hq.fredholm (by rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr hn)]; exact hw)
  have ht : Fredholm (w • 1 : E →L[ℂ] E) 0 :=
    Fredholm.of_bijective (MulAction.bijective (Units.mk0 _ hn))
  simpa [ContinuousLinearMap.smul_comp, smul_sub, smul_smul, hn] using! ht.comp hs

open ContinuousLinearMap

/-- For index-zero Fredholm operators a minimum modulus estimate on
the transpose implies the same estimate on the original. -/
private theorem pencil_transpose {A : E →L[ℂ] E} (hA : Fredholm A 0)
    {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ f : E →L[ℂ] ℂ, ‖f‖ ≤ r * ‖f.comp A‖)
    (x : E) : ‖x‖ ≤ r * ‖A x‖ := by
  obtain ⟨B, h, _⟩ := hA.parametrix
  have hy (y : E) : A (B y) = y := by
    refine sub_eq_zero.mp (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun g => ?_)
    let f := g.comp (A.comp B - 1)
    have hc : f.comp A = 0 := by
      have e : (1 : E →L[ℂ] E).comp A = A := rfl
      dsimp only [f]
      rw [comp_assoc, sub_comp, comp_assoc, h, e, sub_self, comp_zero]
    have hn : f = 0 := norm_le_zero_iff.mp (by simpa [hc] using hb f)
    change f y = 0
    rw [hn, zero_apply]
  have hi : Function.Injective A := hA.injective_iff_surjective.mpr fun y => ⟨_, hy y⟩
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℂ x
  have e (z : E) : B (A z) = z := hi (hy _)
  have he : (g.comp B).comp A = g := by ext; simp [e]
  have hn : ‖g.comp B‖ ≤ r :=
    (hb _).trans (by rw [he]; exact mul_le_of_le_one_right hr hg)
  simpa [e, hx] using (g.comp B).le_of_opNorm_le hn (A x)

private theorem pencil_ball {A : E →L[ℂ] E} (hA : QuasiCompact A 1)
    {r : ℝ} (hr : 0 ≤ r)
    (hn : ¬ ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ x, ‖x‖ ≤ r * ‖x - w • A x‖) :
    ∃ w : ℂ, ∃ f : E →L[ℂ] ℂ,
      ‖w‖ ≤ 1 ∧ ‖f‖ = 1 ∧ r * ‖f.comp (1 - w • A)‖ < 1 := by
  obtain ⟨w, hn⟩ := not_forall.mp hn
  obtain ⟨hw, hn⟩ := Classical.not_imp.mp hn
  have : ¬ ∀ f : E →L[ℂ] ℂ, ‖f‖ ≤ r * ‖f.comp (1 - w • A)‖ :=
    fun h => hn (pencil_transpose (disk_index hA hw) hr h)
  push Not at this
  obtain ⟨f, hf⟩ := this
  have hp : 0 < ‖f‖ := lt_of_le_of_lt (by positivity) hf
  refine ⟨w, (‖f‖ : ℂ)⁻¹ • f, hw, ?_, ?_⟩
  · simp [norm_smul, hp.ne']
  · rw [smul_comp, norm_smul, norm_inv, Complex.norm_of_nonneg hp.le,
      mul_left_comm, inv_mul_lt_iff₀ hp, mul_one]
    exact hf

/-- Failure gives negligible transpose defect by saturation. -/
private theorem transpose {A : ℋ (E →L[ℂ] E)}
    (hA : Ev (QuasiCompact A 1))
    (h : ¬ ∃ M : ℋ ℝ, K.Modt M ∧
      Ev (∀ w : ℂ, ‖w‖ ≤ 1 → ∀ x, ‖x‖ ≤ M * ‖x - w • A x‖)) :
    ∃ (w : ℋ ℂ) (f : ℋ (E →L[ℂ] ℂ)), Ev (‖w‖ ≤ 1 ∧ ‖f‖ = 1) ∧
      K.Negl (f.comp (1 - w • A)) := by
  -- Still no bound at some scale L much larger than K.
  obtain ⟨L, hL, hall⟩ := K.exists_bigger
    (fun L => Ev (¬ ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ x, ‖x‖ ≤ L.val * ‖x - w • A x‖)) (by sati)
    (fun _ hm => Ev.not_iff.mpr fun hb => h ⟨_, hm, hb⟩)
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp ((hA.and hall).mono fun hh =>
    pencil_ball hh.1 L.pos.le hh.2)
  obtain ⟨f, hf⟩ := Ev.exists_iff.mp hw
  refine ⟨w, f, hf.mono (fun h => ⟨h.1, h.2.1⟩),
    .of_boost hL (.of_le ?_) (neg_neg_of_pos zero_lt_one)⟩
  evt [hf]
  rw [Real.rpow_neg_one, ← one_div, le_div_iff₀' L.pos]
  exact hf.2.2.le

/-- Precompose the approximate null-vector with `wA` so that it respects
agreement modulo the kernel. This barely changes it. -/
private theorem dual {A : ℋ (E →L[ℂ] E)}
    (hA : Ev (QuasiCompact A 1))
    (h : ¬ ∃ M : ℋ ℝ, K.Modt M ∧
      Ev (∀ w : ℂ, ‖w‖ ≤ 1 → ∀ x, ‖x‖ ≤ M * ‖x - w • A x‖)) :
    ∃ (w : ℋ ℂ) (g : ℋ (E →L[ℂ] ℂ)) (r : ℋ ℝ), K.Negl r ∧
      Ev (‖w‖ ≤ 1 ∧ 1/2 < ‖g‖ ∧ ‖g‖ ≤ 2 ∧
          (∀ x y, A x = A y → g x = g y) ∧
          (∀ x, ‖g x - w * g (A x)‖ ≤ r * ‖A x‖)) := by
  obtain ⟨w, f, hb, he⟩ := transpose hA h
  let g : ℋ (E →L[ℂ] ℂ) := f.comp (w • A)
  have herr : K.Negl (f - g) := by
    simpa only [comp_sub, show ∀ f : E →L[ℂ] ℂ, f.comp (1 : E →L[ℂ] E) = f from fun _ => rfl]
      using he
  have hn : Ev (1/2 < ‖g‖ ∧ ‖g‖ ≤ 2) := by
    evt [hb, herr.cv.norm.eventually (gt_mem_nhds
      (show ‖(0 : E →L[ℂ] ℂ)‖ < 1/2 by simp))] with hb h
    have ht := abs_le.mp (abs_norm_sub_norm_le f g)
    constructor <;> linarith only [ht, hb.2, h]
  refine ⟨w, g, _, herr.norm, ?_⟩
  evt [hb, hn]
  refine ⟨hb.1, hn.1, hn.2, fun _ _ e => ?_, fun x => ?_⟩
  · simp only [g, comp_apply, smul_apply, e]
  · have hg : g x = w * f (A x) := map_smul f w _
    rw [hg, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.1).trans ((f - g).le_opNorm _)

end Fredholm

/-! ## Extending linear maps at the working level -/

namespace Pencil

private abbrev S (c : Source.Config) := Space c (work c)
abbrev Covector (c : Source.Config) := State c →ₗ[ℂ] ℂ

private theorem retract :
    ∃ r : State c →ₗ[ℂ] S c, ∀ x : S c, r x.val = x := by
  let i : S c →ₗ[ℂ] State c := ⟨⟨fun x => x.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun _ _ => HScale.Space.ext)
  exact ⟨r, fun x => LinearMap.congr_fun hr x⟩

private theorem prop_agree [c.Ready] {p : Play c} (h : p.Host)
    {free : Bool} {a b : ℝ} (hw : p.Window free a b) (hab : a ≤ b)
    {x y : State c} (hx : x.Has (work c)) (hy : y.Has (work c))
    (he : Snap.Agree (p.slice a) x.decode y.decode) :
    p.prop free a b 0 x = p.prop free a b 0 y := by
  rw [← h.prop_project wk hw hab .zero hx, ← h.prop_project wk hw hab .zero hy,
    (h.stage.project_eq_iff five_work hx hy).mpr he]

end Pencil

open Pencil

theorem World.mon [c.Ready] (g : World v K p) {x : ℋ (State c)}
    (hx : Test K (work c) x) : Test K (work c) (p.mon x) := by
  exact g.prop_lab wk ⟨_, Scale.Modt.zero, Ev.all CBd.zero⟩ hx (free := false) (Ev.all .step)
    (g.host.mono fun hp => hp.stage.pos.le)

/-! ## Pencil extraction -/

/-- A seam dual at multiplier in the closed disk. -/
structure Seed (v : j.Venue) (K : Scale) (p : ℋ (Play c)) (w : ℋ ℂ)
    (ℓ : ℋ (Covector c)) : Prop extends World v K p where
  size_w : Ev (‖w‖ ≤ 1)
  ball : Ev (∀ y : State c, y.Has (work c) → ‖ℓ y‖ ≤ 2 * y.norm (work c))
  norming : ∃ y : ℋ (State c), Ev (y.Bd (work c) 1 ∧ 1 / 2 < ‖ℓ y‖)
  defect {y : ℋ (State c)} : Test K (work c) y → K.Negl (ℓ y - w * ℓ (p.mon y))
  agree : Ev (∀ y z : State c, y.Has (work c) → z.Has (work c) →
    Snap.Agree (p.slice 0) y.decode z.decode → ℓ y = ℓ z)

/-- Unless pinned there is a bad seam dual. -/
theorem World.seed [c.Ready] (g : World v K p) (h : ¬ Pin K p) :
    ∃ w ℓ, Seed v K p w ℓ := by
  obtain ⟨w, f, ε, hε, hb⟩ := dual (g.host.mono fun hp => hp.mono_quasi wk) h
  obtain ⟨r, hr⟩ := retract (c := c)
  let ℓ : ℋ (Covector c) := f.toLinearMap.comp r
  have hℓ : Ev (∀ y : S c, ℓ y.val = f y) :=
    Ev.all fun y => congrArg f (hr y)
  refine ⟨w, ℓ, g, hb.mono And.left, ?_, ?_, ?_, ?_⟩
  · evt [hb, hℓ]
    intro y hy
    let x : S c := ⟨y, hy⟩
    change ‖ℓ x.val‖ ≤ 2 * ‖x‖
    rw [hℓ]
    exact f.le_of_opNorm_le hb.2.2.1 x
  · suffices Ev (∃ y : State c, y.Bd (work c) 1 ∧ 1 / 2 < ‖ℓ y‖) from Ev.exists_iff.mp this
    evt [hb, hℓ]
    by_contra! hn
    have : ‖f‖ ≤ 1 / 2 :=
      ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun y hy => by
        rw [← hℓ]
        exact hn _ (HScale.bd_iff.mpr ⟨y.property, hy.le⟩)
    exact hb.2.1.not_ge this
  · intro y hy
    apply (hε.mul_modt (g.mon hy).norm).mono_norm
    evt [hb, hℓ, hy.has, g.host] with hb hℓ hy hp
    let x : S c := ⟨y, hy⟩
    change ‖ℓ x.val - w * ℓ (p.mon x.val)‖ ≤ ε * (p.mon x.val).norm _
    rw [← hp.mono_val wk, hℓ, hℓ]
    exact hb.2.2.2.2 x
  · evt [hb, hℓ, g.host] with hb hℓ hp
    intro y z hy hz e
    rw [show ℓ y = _ from hℓ ⟨_, hy⟩, show ℓ z = _ from hℓ ⟨_, hz⟩]
    apply hb.2.2.2.1
    apply HScale.Space.ext
    rw [hp.mono_val wk, hp.mono_val wk]
    exact prop_agree hp .step hp.stage.pos.le hy hz e

namespace Seed

variable {ℓ : ℋ (Covector c)} {w : ℋ ℂ} (d : Seed v K p w ℓ)
include d

theorem weight : K.Modt w := (K.const_bd _).modt.mono_norm d.size_w

theorem ell {x : ℋ (State c)} (hx : Test K (work c) x) : K.Modt (ℓ x) :=
  ((K.const_bd 2).modt.mul hx.norm).mono_norm
    ((d.ball.and hx.has).mono fun h => h.1 _ h.2)

variable [c.Ready]

theorem iterate {x : ℋ (State c)} (hx : Test K (work c) x) (n : ℕ) :
    K.Negl (ℓ x - w ^ n * ℓ (p.mon^[n] x)) := by
  induction n generalizing x with
  | zero =>
    simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using
      (Scale.Negl.refl : K.Negl (ℓ x - ℓ x))
  | succ n ih =>
    apply (d.defect hx).trans
    apply (d.weight.mul_negl (ih (d.mon hx))).congr
    exact Ev.all (by intro; rw [pow_succ', Function.iterate_succ_apply, mul_sub, mul_assoc])

/-- Upgrade the norming witness to *high* regularity. Cut off the
high frequencies (at polynomial frequency); the discarded part
is small after propagation by many steps and thus (by the pencil
relation) also when tested against the dual. -/
theorem witness : ∃ y : ℋ (State c), Test K (workHi c) y ∧ ¬ K.Negl (ℓ y) := by
  obtain ⟨x, hx⟩ := d.norming
  obtain ⟨n, R, hR, h⟩ := (d.fleet.high_pass false wk (show (0 : ℝ) < 1 / 8 by norm_num)).exists
  let y : ℋ (State c) := (level c).cut R x
  have xt : Test K (work c) x := .of_bd (K.const_bd _).modt (hx.mono And.left)
  have yt : Test K (workHi c) y := by
    have rm : K.Modt (R ^ ((workHi c : ℝ) - work c)) := by
      apply (hR.pow (workHi c - work c)).congr
      apply Ev.all
      intro
      rw [← Nat.cast_sub wk.2, Real.rpow_natCast]
    apply Test.of_bd (((K.const_bd ((level c).cost (workHi c))).modt.mul rm).mul xt.norm)
    evt [h, xt.has] with h hx
    exact ((level c).op_cut_up (zero_le_one.trans h.1) (Nat.cast_le.mpr wk.2)).bd hx.bd
  refine ⟨y, yt, fun hy => ?_⟩
  have he := hy.add (d.iterate (xt.sub (yt.lower wk.2)) n)
  have ht := he.cv.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 4 by norm_num))
  obtain ⟨_, ⟨⟨⟨hx, h⟩, hw⟩, hb⟩, ht⟩ := ((((hx.and h).and d.size_w).and d.ball).and ht).exists
  let z := p.mon^[n] (x - y)
  have hz : z.Bd (work c) (1 / 8 * 1) := h.2.bd hx.1
  have he : ‖w ^ n * ℓ z‖ ≤ 2 * (1 / 8 * 1) := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)).trans
      ((hb _ hz.has).trans (mul_le_mul_of_nonneg_left hz.norm_le (by norm_num)))
  rw [map_sub, ← add_sub_assoc, add_sub_cancel] at ht
  change ‖ℓ x - w ^ n * ℓ z‖ < 1 / 4 at ht
  linarith only [ht, he, hx.2, norm_le_norm_sub_add (ℓ x) (w ^ n * ℓ z)]

theorem w_nn : ¬ K.Negl w := by
  obtain ⟨y, hy, hn⟩ := d.witness
  have yt := hy.lower wk.2
  have h := d.ell (d.mon yt)
  intro hw
  exact hn (((d.defect yt).add (hw.mul_modt h)).congr (Ev.all (sub_add_cancel ..)))

theorem disk : Ev (w ≠ 0 ∧ ‖w‖ ≤ 1) :=
  let ⟨_, hlo⟩ := Scale.not_negl_iff.mp d.w_nn
  hlo.ne_zero.and d.size_w

theorem lower : K.Modt (w⁻¹) :=
  let ⟨_, hlo⟩ := Scale.not_negl_iff.mp d.w_nn
  hlo.inv.modt

end Seed

/-! ## Extension across the period

Given also invariance under the *free* monodromy, pull the dual
back from the first seam at or after the testing time.
-/

variable {w : ℋ ℂ} {ℓ : ℋ (Covector c)}

theorem Seed.power [c.Ready] (d : Seed v K p w ℓ) (n : ℤ) : K.Modt (w ^ n) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa only [zpow_natCast] using d.weight.pow n
  · simpa only [zpow_neg, zpow_natCast, inv_pow] using d.lower.pow n

namespace Pencil

def Short (L a b : ℝ) : Prop := a ≤ b ∧ b ≤ a + L

theorem Short.window {p : Play c} {a b : ℝ} (h : Short p.L a b) :
    p.Window true a b :=
  ⟨h.2, by simp⟩

def period (L t : ℝ) : ℤ := ⌈t / L⌉

def stop (L t : ℝ) := period L t * L

variable {L a b t : ℝ}

theorem shift (h : 0 < L) (t : ℝ) (n : ℤ) : period L (t + n * L) = period L t + n := by
  simp only [period, add_div, mul_div_cancel_right₀ _ h.ne', Int.ceil_add_intCast]

theorem stop_short (h : 0 < L) (t : ℝ) : Short L t (stop L t) :=
  ⟨(div_le_iff₀ h).mp (Int.le_ceil _), by
    rw [stop, ← le_div_iff₀ h, add_div, div_self h.ne']
    exact (Int.ceil_lt_add_one _).le⟩

private theorem period_mono (h : 0 < L) : Monotone (period L) :=
  fun _ _ hab => Int.ceil_mono (div_le_div_of_nonneg_right hab h.le)

theorem crosses (h : 0 < L) (hab : Short L a b) (hne : period L b ≠ period L a) :
    period L b = period L a + 1 := by
  have lo := period_mono h hab.1
  have hi := period_mono h hab.2
  have e : period L (a + L) = period L a + 1 := by simpa using shift h a 1
  omega

theorem period_limited (h : 0 < L) {t : ℋ ℝ} (ht : ordinary.Dom t 1) :
    ∃ n : ℤ, Ev (period L t = n) := by
  obtain ⟨c, hc⟩ := ht
  have : Ev (∃ n : Icc (period L (-c)) (period L c), period L t = n.val) := by
    evt [hc]
    rw [abs_one, mul_one, Real.norm_eq_abs, abs_le] at hc
    exact ⟨⟨_, period_mono h hc.1, period_mono h hc.2⟩, rfl⟩
  obtain ⟨n, hn⟩ := Ev.exists_finite.mp this
  exact ⟨n, hn⟩

section Free
variable [c.Ready] {p : Play c} {y : State c}
    (hp : p.Host) (hab : Short p.L a b) (hy : y.Has (work c))
include hp hab hy

theorem free_has : (p.freeProp a b y).Has (work c) :=
  hp.prop_has wk hab.window hab.1 .zero hy

theorem free_comp (ht : t ∈ Icc a b) :
    p.freeProp t b (p.freeProp a t y) = p.freeProp a b y :=
  hp.prop_comp wk hab.window hab.1 .zero hy rfl ht

theorem free_shift (n : ℤ) :
    p.freeProp (a + n*p.L) (b + n*p.L) y = p.freeProp a b y :=
  hp.prop_shift wk hab.window hab.1 .zero hy rfl n

theorem free_through (he : period p.L b = period p.L a + 1) :
    p.freeProp b (stop p.L b) (p.freeProp a b y) =
      p.freeProp 0 p.L (p.freeProp a (stop p.L a) y) := by
  let s := stop p.L a
  have hs := stop_short hp.stage.pos a
  have ht := stop_short hp.stage.pos b
  have e : stop p.L b = s + p.L := by simp [s, stop, he, add_mul]
  rw [e] at ht ⊢
  have hsb : s ≤ b := le_of_add_le_add_right ht.2
  have hz := free_has hp hs hy
  rw [← free_comp hp hab hy (t := s) ⟨hs.1, hsb⟩]
  have hu : Short p.L s (s + p.L) := ⟨le_add_of_nonneg_right hp.stage.pos.le, le_rfl⟩
  rw [free_comp hp hu hz ⟨hsb, ht.1⟩]
  rw [add_comm s p.L]
  simpa only [zero_add] using! free_shift hp (show Short p.L 0 p.L from
    ⟨hp.stage.pos.le, (zero_add _).ge⟩) hz (period p.L a)

end Free

structure Pullback (p : Play c) (w : ℂ) (ℓ : Covector c)
    (Λ : ℝ → Covector c) : Prop where
  shift (t : ℝ) (n : ℤ) : Λ (t + n*p.L) = w ^ n • Λ t
  value (t : ℝ) (y : State c) (hy : y.Has (work c)) :
    Λ t y = w ^ period p.L t * ℓ (p.freeProp t (stop p.L t) y)

private theorem pullback [c.Ready] {p : Play c} (hp : p.Host)
    {w : ℂ} (hw : w ≠ 0) (ℓ : Covector c) :
    ∃ Λ, Pullback p w ℓ Λ := by
  obtain ⟨r, hr⟩ := retract (c := c)
  have lift (t) : ∃ g : S c →ₗ[ℂ] State c, ∀ x, g x = p.freeProp t (stop p.L t) x.val := by
    have ht := stop_short hp.stage.pos t
    obtain ⟨_, h⟩ := hp.prop_op wk ht.window ht.1
    exact ⟨⟨⟨fun x => p.freeProp t (stop p.L t) x.val, fun x y => h.add x.property y.property⟩,
      fun z x => h.smul z x.property⟩, fun _ => rfl⟩
  choose g hg using lift
  refine ⟨fun t => w ^ period p.L t • ℓ.comp ((g t).comp r), ?_, ?_⟩
  · intro t n
    have e := shift hp.stage.pos t n
    suffices g (t + n*p.L) = g t by
      rw [this, smul_smul, e, zpow_add₀ hw, mul_comm (w ^ n)]
    have s : stop p.L (t + n*p.L) = stop p.L t + n*p.L := by simp [stop, e, add_mul]
    apply LinearMap.ext
    intro x
    rw [hg, hg, s, free_shift hp (stop_short hp.stage.pos t) x.property]
  · intro t y hy
    rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, LinearMap.comp_apply, hg,
      show r y = ⟨y, hy⟩ from hr ⟨_, hy⟩]

end Pencil

/-- Extension to test times. -/
structure Loop (v : j.Venue) (K : Scale) (p : ℋ (Play c)) (w : ℋ ℂ)
    (ℓ : ℋ (Covector c)) (Λ : ℋ (ℝ → Covector c)) : Prop extends Seed v K p w ℓ where
  pull : Ev (Pullback p w ℓ Λ)
  free_step {y : ℋ (State c)} : Test K (work c) y →
    K.Negl (w * ℓ (p.freeProp 0 p.L y) - ℓ y)

theorem Seed.loop [c.Ready] (d : Seed v K p w ℓ)
    (hf : ∀ {y : ℋ (State c)}, Test K (work c) y →
      K.Negl (w * ℓ (p.freeProp 0 p.L y) - ℓ y)) :
    ∃ Λ, Loop v K p w ℓ Λ :=
  let ⟨Λ, hΛ⟩ := Ev.exists_iff.mp ((d.host.and d.disk).mono fun h =>
    pullback h.1 h.2.1 ℓ)
  ⟨Λ, d, hΛ, fun hy => hf hy⟩

theorem World.follows [c.Ready] (g : World v K p) : Ev (p.L = j.root.L) := by
  evt [g.stage] with h
  rw [h]
  rfl

namespace Loop
variable [c.Ready] {Λ : ℋ (ℝ → Covector c)} (d : Loop v K p w ℓ Λ)
include d

theorem zero : Ev (∀ y : State c, y.Has (work c) → Λ 0 y = ℓ y) := by
  evt [d.pull, d.host, d.agree] with ht hp e
  intro y hy
  have h := hp.stage.holds_project (t := 0) five_work hy
  simpa [ht.value _ _ hy, period, stop, Play.freeProp, Play.prop]
    using (e _ _ hy h.has h.agree).symm

private theorem seam_power {t : ℋ ℝ} (ht : ordinary.Dom t 1) :
    K.Modt (w ^ period p.L t) := by
  obtain ⟨n, hn⟩ := period_limited d.positive ht
  apply (d.power n).congr
  evt [hn, d.follows] with hn h
  rw [h, hn]

theorem limit {t : ℋ ℝ} (ht : ordinary.Dom t 1) :
    ∃ r : ℋ ℝ, K.Modt r ∧ Ev (∀ y : State c, y.Has (work c) →
      ‖Λ t y‖ ≤ r * y.norm (work c)) := by
  obtain ⟨M, hM, charge⟩ := d.charge_lab wk
  refine ⟨_, ((d.seam_power ht).norm.mul (K.const_bd 2).modt).mul hM, ?_⟩
  evt [d.pull, d.host, charge, d.ball] with ht hp charge bd
  intro y hy
  have hs := stop_short hp.stage.pos t
  have z : (p.freeProp t _ y).Bd (work c) (M * y.norm (work c)) :=
    charge _ _ _ hs.window hs.1 _ _ _ (CBd.zero.mono hy.bd.nonneg) hy.bd
  rw [ht.value _ _ hy, norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((bd _ z.has).trans
    (mul_le_mul_of_nonneg_left z.norm_le (by norm_num))) (norm_nonneg _)

/-- Local invariance, whether or not we cross a seam. -/
theorem move {a b : ℋ ℝ} {y : ℋ (State c)}
    (ha : ordinary.Dom a 1) (hab : Ev (Short p.L a b)) (hy : Test K (work c) y) :
    K.Negl (Λ b (p.freeProp a b y) - Λ a y) := by
  by_cases he : Ev (period p.L b = period p.L a)
  · apply Scale.Negl.zero.congr
    evt [d.pull, d.host, he, hab, hy.has] with ht hp he hab hy
    have ea : stop p.L b = stop p.L a := by rw [stop, stop, he]
    have hb : b ≤ stop p.L a := ea ▸ (stop_short hp.stage.pos b).1
    rw [ht.value _ _ (free_has hp hab hy), ht.value _ _ hy, ea, he,
      free_comp hp (stop_short hp.stage.pos _) hy ⟨hab.1, hb⟩, sub_self]
  · have hz : Test K (work c) (p.freeProp a (stop p.L a) y) := by
      apply d.free wk hy
      evt [d.follows] with h
      rw [h]
      exact stop_short d.positive a
    apply ((d.seam_power ha).mul_negl (d.free_step hz)).congr
    evt [d.pull, d.host, d.disk, Ev.not_iff.mpr he, hab, hy.has] with ht hp hw he hab hy
    have he := crosses hp.stage.pos hab he
    rw [ht.value _ _ (free_has hp hab hy), ht.value _ _ hy, he, zpow_add_one₀ hw.1,
      free_through hp hab hy he, mul_sub, ← mul_assoc]

/-- To finish the construction of a shade only smooth vanishing remains. -/
theorem valid (hf : ∀ {a b : ℝ} {x : X 4} {f : ℋ Field},
      x ∈ j.arena → a < x 0 → x 0 < b → b < a + j.root.L →
      Ev (COn ⊤ f univ) →
      (∀ y : ℋ (X 4), K.g.Sym ⊤ f y 1 1) →
      (∀ y : ℋ (X 4), Ev (y ∈ tsupport f) → Cv y x) →
      K.Negl (Λ b (p.prop true a b (give p f) 0))) :
    (Shade.mk w Λ : Shade j K p).Valid v where
  toWorld := d.toWorld
  disk := d.disk
  lower := d.lower
  bound := fun h => d.limit h
  smooth := fun h => hf h
  move h t := d.move h (by evt [t, d.follows] with t e; rw [e]; exact t)
  twist := by
    evt [d.pull, d.follows] with ht h
    intro t
    simpa [h] using ht.shift t 1
  agree := by
    evt [d.pull, d.host, d.stage] with ht hp h
    intro t y z hy hz e
    have hs := stop_short hp.stage.pos t
    have eq : p.freeProp t _ y = p.freeProp t _ z :=
      prop_agree hp hs.window hs.1 hy hz (by rw [h]; exact e)
    change Λ t y = Λ t z
    rw [ht.value _ _ hy, ht.value _ _ hz, eq]
  witness := by
    obtain ⟨y, hy, hn⟩ := d.witness
    exact ⟨y, hy, fun h => hn (h.congr
      ((d.zero.and (hy.lower wk.2).has).mono fun h => h.1 _ h.2))⟩

end Loop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
