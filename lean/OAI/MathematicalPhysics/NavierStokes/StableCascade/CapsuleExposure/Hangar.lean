module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Caps
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-! # Weather on raw movement calls (Paper IV §GM)

For chamber stages in this directory we use raw weather, **clipped
to the right-open slot of each movement**, including viscosity.
That is, `Caps.clip` sets wind to zero and viscosity to nominal
outside the slot.

Here: build environments `main` and `minus` from the weather, on
real inputs and complex pencils through the real inputs. Global
(pre-clip), plus `Fits` for slots. We get both the bounds for the
solvers (`Mild` + jet estimate) and reality/holomorphy tests.

For Main, the weather may be out-of-bounds outside the window of
intended use. The *clipped* environments have `Mild` globally
(`Fits`). Also retain `Ambient` for the global environment, at least
if paid on the full stage — here wind bounded on the *closed*
stage, viscosity controlled globally. We can cut off the wind at
the end of the stage: the operations only charge for the half-open
slots of their calls.
-/

open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.CapsuleExposure.Hangar

open LocalizedVorticity SDK Set
open scoped FastVector ContDiff

@[expose] public section

abbrev order : ℕ := 1000000
abbrev Wind (c : Caps) := SmTime order c.L
abbrev Cause (c : Caps) := Wind c × ℝ × ℝ

def minus (c : Caps) (u : Wind c) : Env where
  w t x := ofRealVec ℂ (u t x)
  ν _ := (((c.V ^ 2)⁻¹ : ℝ) : ℂ)

def draft {c : Caps} (u : Wind c) (t : ℝ) : R3 → R3 :=
  if t < 0.18 then u t else 0

def factor {c : Caps} (u : Cause c) (t : ℝ) : ℝ :=
  if t < 0.145 then u.2.1 else u.2.2

def main (c : Caps) (u : Cause c) : Env where
  w t x := ofRealVec ℂ (draft u.1 t x)
  ν t := (((c.V ^ 2)⁻¹ * factor u t : ℝ) : ℂ)

def minusLine (c : Caps) (u v : Wind c) (z : ℂ) : Env where
  w t x := (minus c u).w t x + z • (minus c v).w t x
  ν := (minus c u).ν

def mainLine (c : Caps) (u v : Cause c) (z : ℂ) : Env where
  w t x := (main c u).w t x + z • (main c v).w t x
  ν t := (main c u).ν t + z * (main c v).ν t

/-- Raw price scaled so base + unit-disk step fits the `Mild` budget. -/
abbrev fee (E : ℝ) := E ^ (-3.995 : ℝ) / 2

def MinusFee (c : Caps) (E : ℝ) (u : Wind c) :=
  ‖u‖ ≤ fee E / c.V

/-- Base or direction. For Main we can pay on just a window. -/
structure MainFee (c : Caps) (I : Set ℝ) (E a : ℝ) (u : Cause c) : Prop where
  wind t : t ∈ I → ‖u.1 t‖ ≤ fee E / c.V
  visc t : t ∈ I → |factor u t - a| ≤ fee E

structure Ambient (c : Caps) (I : Set ℝ) (E : ℝ) (e : Env) : Prop where
  mild : c.Mild E I e
  pace : Pace I order 1 e.w

/-- Movement authorization through slots in I.
Use with movement endpoints, irrespective of score identities. -/
def Fits (c : Caps) (I : Set ℝ) (E : ℝ) (e : Env) : Prop :=
  ∀ a b, Ico a b ⊆ I → Ambient c univ E (c.clip (Ico a b) e)

abbrev stage := Ico (0.13 : ℝ) 0.18

structure MinusSeal (c : Caps) (E : ℝ) (e : Env) : Prop where
  fits : Fits c univ E e
  ambient : Ambient c univ E e

structure MainSeal (c : Caps) (I : Set ℝ) (E : ℝ) (e : Env) : Prop where
  fits : Fits c I E e
  ambient : stage ⊆ I → Ambient c (Icc 0.13 0.18) E e

end

/-! ## Parked weather

We park environments in `Parked`: the wind is regular globally,
but its jet bill is on a time window. For Main we cut it off at
the last stage time so that, if billed through the right-open
stage, we can take it right-closed and use the SDK. The viscosity
bill is then automatic even off the stage: both of the two values
have already been charged. Also localizes well (clip viscosity too):
the clip to a right-open subinterval satisfies the bill globally.
-/

abbrev radius (E : ℝ) := E ^ (-3.995 : ℝ)

structure Parked (c : Caps) (I : Set ℝ) (E : ℝ) (e : Env) : Prop where
  v : 1 ≤ c.V
  one : 1 ≤ E
  reg : e.Regular c.toRoom univ
  wind t : t ∈ I ∨ t = 0.18 → Jets order (radius E / c.V) (e.w t)
  visc t : t ∈ I ∨ stage ⊆ I → ‖e.ζ c.toRoom t‖ ≤ radius E

variable {c : Caps} {E : ℝ} {I : Set ℝ} {e : Env} {z : ℂ}

namespace Parked

lemma ambient (h : Parked c I E e) {J} (hs : stage ⊆ I)
    (hj : ∀ t ∈ J, t ∈ I ∨ t = 0.18) : Ambient c J E e where
  mild := {
    toRegular := h.reg.mono (subset_univ _)
    viscosity := fun t => h.visc t (.inr hs)
    w := fun t ht => ((h.wind t (hj t ht)).order (by decide)).sup_le univ_nonempty }
  pace := fun t ht => (h.wind t (hj t ht)).weaken (by unfold radius; pay [h.one, h.v])

lemma clip (h : Parked c I E e) {a b} (hs : Ico a b ⊆ I) :
    Parked c univ E (c.clip (Ico a b) e) where
  v := h.v
  one := h.one
  reg := (h.reg.mono (subset_univ _)).clip_univ
  wind t _ :=
    Pace.clip (c := c) (I := Ico a b) (J := univ)
      (fun _ ht => h.wind _ (.inl (hs ht))) (by unfold radius; pay [h.v, h.one]) t trivial
  visc t _ := c.clip_viscosity_local (zero_lt_one.trans_le h.v) (by unfold radius; pay [h.one])
    (fun _ ht => h.visc _ (.inl (hs ht))) t

lemma all (h : Parked c univ E e) : Ambient c univ E e :=
  h.ambient (subset_univ _) (fun _ ht => .inl ht)

lemma fits (h : Parked c I E e) : Fits c I E e :=
  fun _ _ hs => (h.clip hs).all

end Parked

lemma regular_line (hl : 0 < c.L) (f g : Wind c) (z : ℂ)
    (hw : e.w = f.air + z • g.air) (hn : ContinuousOnR e.ν univ) :
    e.Regular c.toRoom univ := by
  have hf := f.air_cxr hl
  have hg : CxRPer ∞ c.L (z • g.air) univ :=
    (g.air_cxr hl).smul_time (.const z) hl
  refine ⟨hw.symm ▸ hf.add hg hl, fun t ht => ?_, hn⟩
  funext x
  rw [hw, Pi.add_apply, coordDivergence_op.add_pi
    ((hf.slice _ ht).smooth.differentiable (by simp) x)
    ((hg.slice _ ht).smooth.differentiable (by simp) x),
    Pi.smul_apply, coordDivergence_op.const_smul_pi, f.air_div, g.air_div, smul_zero]
  simp

lemma line_fee (hz : z ∈ disk) {a b p : ℝ} (ha : a ≤ p) (hb : b ≤ p) (hb0 : 0 ≤ b) :
    a + ‖z‖ * b ≤ p + p :=
  add_le_add ha ((mul_le_of_le_one_left hb0 (mem_ball_zero_iff.mp hz).le).trans hb)

lemma wind_line (hz : z ∈ disk) (f g : Wind c) (t)
    (hf : ‖f t‖ ≤ fee E / c.V) (hg : ‖g t‖ ≤ fee E / c.V) :
    Jets order (radius E / c.V) (f.air t + z • g.air t) := by
  apply ((f.air_jet t).add ((g.air_jet t).const_smul z)).weaken
  refine (line_fee hz hf hg (norm_nonneg _)).trans ?_
  rw [← add_div, fee, add_halves]

public lemma minus_seal (hl : 0 < c.L) (hv : 1 ≤ c.V) (he : 1 ≤ E)
    {f g} (hf : MinusFee c E f) (hg : MinusFee c E g) (hz : z ∈ disk) :
    MinusSeal c E (minusLine c f g z) := by
  have p : Parked c univ E (minusLine c f g z) :=
    { v := hv
      one := he
      reg := regular_line hl f g z rfl (BRCOn.const _).cont
      wind := fun t _ =>
        wind_line hz f g t ((f.norm_apply_le t).trans hf) ((g.norm_apply_le t).trans hg)
      visc := fun _ _ => by
        rw [Env.ζ_eq_zero (zero_lt_one.trans_le hv) rfl, norm_zero]
        unfold radius
        pay [he] }
  exact ⟨p.fits, p.all⟩

/-! ## Park the Main line

Truncation legal since storing càdlàg fields. -/
def front (u : Cause c) : Wind c :=
  SmTime.mk (fun t => if t < 0.18 then u.1 t else 0) fun k => by
    convert (u.1.isCad_all k).splice (.const 0) 0.18 using 1
    funext t
    split <;> rfl

lemma front_norm (hv : 1 ≤ c.V) (he : 1 ≤ E) {a u}
    (hu : MainFee c I E a u) {t} (ht : t ∈ I ∨ t = 0.18) :
    ‖front u t‖ ≤ fee E / c.V := by
  rw [front, SmTime.mk_apply]
  split
  · rename_i h
    exact hu.wind _ (ht.resolve_right h.ne)
  · rw [norm_zero]
    unfold fee; pay [hv, he]

lemma front_eq (u : Cause c) :
    (main c u).w = (front u).air := by
  funext t x
  simp only [main, draft, SmTime.air, front, SmTime.mk_apply]
  split <;> rfl

lemma factor_cad (u : Cause c) : IsCad (factor u) :=
  (IsCad.const _).splice (.const _) _

lemma main_cad (u : Cause c) : IsCad (main c u).ν :=
  (factor_cad u).map (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

lemma line_cont (u v : Cause c) (z) : ContinuousOnR (mainLine c u v z).ν univ := by
  intro t _
  rw [univ_inter]
  exact ((main_cad u).add ((main_cad v).map (continuous_const.mul continuous_id))).right t

lemma factor_range {u a} (hu : MainFee c I E a u) {t} (ht : t ∈ I ∨ stage ⊆ I) :
    |factor u t - a| ≤ fee E := by
  rcases ht with ht | hs
  · exact hu.visc t ht
  have h1 := hu.visc 0.13 (hs ⟨le_rfl, by norm_num⟩)
  have h2 := hu.visc 0.145 (hs ⟨by norm_num, by norm_num⟩)
  rw [factor, ite_eq_left (by norm_num)] at h1
  rw [factor, ite_eq_right (lt_irrefl _)] at h2
  rw [factor]
  split <;> assumption

lemma zeta_eq (hv : 1 ≤ c.V) (u v : Cause c) (z t) :
    (mainLine c u v z).ζ c.toRoom t =
      ((factor u t - 1 : ℝ) : ℂ) + z * ((factor v t - 0 : ℝ) : ℂ) := by
  have : (c.V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hv).ne'
  simp only [Env.ζ, mainLine, main]
  push_cast
  field_simp
  ring

public lemma main_seal (hl : 0 < c.L) (hv : 1 ≤ c.V) (he : 1 ≤ E)
    {u v} (hu : MainFee c I E 1 u) (hv' : MainFee c I E 0 v) (hz : z ∈ disk) :
    MainSeal c I E (mainLine c u v z) := by
  suffices p : Parked c I E (mainLine c u v z) from ⟨p.fits, fun hs => p.ambient hs
    (fun _ ht => ht.2.lt_or_eq.imp_left fun hl => hs ⟨ht.1, hl⟩)⟩
  have hw : (mainLine c u v z).w = (front u).air + z • (front v).air := by
    rw [← front_eq, ← front_eq]
    rfl
  refine ⟨hv, he, regular_line hl _ _ _ hw (line_cont u v z), ?_, ?_⟩
  · intro t ht
    rw [hw]
    exact wind_line hz _ _ t (front_norm hv he hu ht) (front_norm hv he hv' ht)
  · intro t ht
    rw [zeta_eq hv]
    apply (norm_add_le ..).trans
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact (line_fee hz (factor_range hu ht) (factor_range hv' ht) (abs_nonneg _)).trans
      (add_halves _).le

/-! ## Reality and holomorphy tests -/

public lemma minusLine_real (c : Caps) (f g : Wind c) (s : ℝ) :
    minusLine c f g s = minus c (f + s • g) :=
  Env.ext (by funext t x; simp [minusLine, minus]) rfl

lemma draft_add (f g : Wind c) (s t : ℝ) :
    draft (f + s • g) t = draft f t + s • draft g t := by
  simp only [draft]
  split
  · rfl
  simp

lemma factor_add (u v : Cause c) (s t : ℝ) :
    factor (u + s • v) t = factor u t + s * factor v t := by
  simp only [factor]
  split <;> rfl

public lemma mainLine_real (c : Caps) (u v : Cause c) (s : ℝ) :
    mainLine c u v s = main c (u + s • v) := by
  apply Env.ext
  · funext t x
    simp [mainLine, main, draft_add]
  · funext t
    simp only [mainLine, main, factor_add]
    push_cast
    ring

lemma hol_line (x y : C3) :
    TestVec .hol (fun z => x + z • y) :=
  vec_hol_iff.mpr (by fun_prop)

lemma real_vec (x : R3) : TestVec .real (fun _ => ofRealVec ℂ x) :=
  fun i => Test.real (x i)

public section

lemma mainLine_smul (d : Caps) (x v : Cause d) (s : ℝ) (z : ℂ) :
    mainLine d x (s • v) z = mainLine d x v (z * s) := by
  unfold mainLine main
  congr 1
  · funext t y
    rw [mul_smul, Complex.coe_smul]
    by_cases lt : t < 0.18 <;> simp [draft, lt]
  · funext t
    by_cases lt : t < 0.145 <;> simp [factor, lt] <;> ring

lemma minus_real (c u) : TestEnv .real univ (fun _ => minus c u) :=
  ⟨fun _ _ _ => real_vec _, fun _ => Test.real _⟩

lemma main_real (c u) : TestEnv .real univ (fun _ => main c u) :=
  ⟨fun _ _ _ => real_vec _, fun _ => Test.real _⟩

lemma minus_hol (c u v) : TestEnv .hol univ (minusLine c u v) :=
  ⟨fun _ _ _ => hol_line _ _, fun _ => differentiableOn_const _⟩

lemma main_hol (c u v) : TestEnv .hol univ (mainLine c u v) :=
  ⟨fun _ _ _ => hol_line _ _,
    fun _ => (differentiableOn_const _).add (differentiableOn_id.mul_const _)⟩

variable {I' : Set ℝ}

lemma Ambient.mono (h : Ambient c I E e) (sub : I' ⊆ I) :
    Ambient c I' E e :=
  ⟨h.mild.mono sub, fun t ht => h.pace t (sub ht)⟩

lemma Fits.mono (h : Fits c I E e) (sub : I' ⊆ I) :
    Fits c I' E e :=
  fun a b s => h a b (s.trans sub)

lemma MainFee.windOnly (he : 1 ≤ E) {v : Wind c} (h : ‖v‖ ≤ fee E / c.V) :
    MainFee c I E 0 (v, 0, 0) := by
  refine ⟨fun t _ => (v.norm_apply_le t).trans h, fun t _ => ?_⟩
  simpa [factor] using show 0 ≤ fee E by unfold fee; pay [he]

lemma MainFee.seal {u} (h : MainFee c I E 1 u)
    (hl : 0 < c.L) (hv : 1 ≤ c.V) (he : 1 ≤ E) :
    MainSeal c I E (main c u) := by
  have h0 : MainFee c I E 0 0 :=
    .windOnly he (by rw [norm_zero]; unfold fee; pay [he, hv])
  simpa only [zero_smul, add_zero, mainLine_real] using
    main_seal (z := ((0 : ℝ) : ℂ)) hl hv he h h0 (by simp [disk])

end

end StableCascade.CapsuleExposure.Hangar

end

end OAI.MathematicalPhysics.NavierStokes
