module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A smooth secant calculus

As part of the asymptotically flat end normalization we will make
comparisons, e.g. between an end and a Kerr end, in several different
charts. They share the same type of local estimate in rescaled variables.

* `Silk`: bounded jets on the halo of a standard point, plus smoothness
  (or analyticity if the flag is true).
* `Weave`: a short sequence of such families, whose successive differences
  also have controlled jets after dividing by certain small numbers. These
  secants need not be derivatives; in fact no extension in the discrete
  parameter is required. This notion is stable e.g. under composition and
  under inversion of local diffeomorphisms.

The rest of this file concerns:

* regularity (including analyticity) of integrals on compact intervals,
  and `Weave.integral`;
* division by a coordinate (`Pin`);
* extending from a meridian (`Weave.even`), using an integral formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology
open scoped FastInstances.Normed

section shadow
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

def Blur (x : Hy E) (a : E) : Prop := Near (𝓝 a) x

scoped infix:50 " ≈ₛ " => Blur

variable {x y : Hy E} {a : E}

lemma Blur.tendsto (h : x ≈ₛ a) : Tendsto @x uf (𝓝 a) := h

lemma Blur.ev (h : x ≈ₛ a) {p : E → Prop} (hp : ∀ᶠ z in 𝓝 a, p z) : Ev (p x) :=
  h.tendsto.eventually hp

lemma Blur.self : a ≈ₛ a := tendsto_const_nhds

lemma Blur.congr (h : x ≈ₛ a) (he : Ev (x = y)) : y ≈ₛ a := h.tendsto.congr' he

lemma Blur.unique [T2Space E] {b : E} (h : x ≈ₛ a) (h' : x ≈ₛ b) : a = b :=
  tendsto_nhds_unique h.tendsto h'.tendsto

lemma Blur.map (h : x ≈ₛ a) {f : E → F} (hf : ContinuousAt f a) : f x ≈ₛ f a :=
  hf.tendsto.comp h.tendsto

lemma Blur.pair (h : x ≈ₛ a) {y : Hy F} {b : F} (h' : y ≈ₛ b) : (x, y) ≈ₛ (a, b) :=
  h.tendsto.prodMk_nhds h'.tendsto

lemma Blur.fst {x : Hy (E × F)} {a : E × F} (h : x ≈ₛ a) : x.1 ≈ₛ a.1 :=
  h.map continuous_fst.continuousAt
lemma Blur.snd {x : Hy (E × F)} {a : E × F} (h : x ≈ₛ a) : x.2 ≈ₛ a.2 :=
  h.map continuous_snd.continuousAt

lemma Blur.compact {s : Set E} (hs : IsCompact s) (h : Ev (x ∈ s)) :
    ∃ a ∈ s, x ≈ₛ a :=
  isCompact_iff_ultrafilter_le_nhds.mp hs (ultra.map @x) (le_principal_iff.mpr h)

lemma Blur.thicken [FirstCountableTopology E] (hx : x ≈ₛ a) (p : Hy (E → Prop))
    (h : ∀ y : Hy E, y ≈ₛ a → Ev (p y)) : Ev (∀ᶠ z in 𝓝 x, p z) := by
  obtain ⟨s, hs, h⟩ := exists_set_of_near p h
  filter_upwards [hx.ev (eventually_eventually_nhds.mpr hs), h] with i hi hi'
  exact (eventually_mem_set.mpr hi).mono hi'

end shadow

variable {E : Type} [NormedAddCommGroup E]

section shadow
variable {x y : Hy E} {a : E}

lemma Blur.bounded (h : x ≈ₛ a) : ‖x‖ ≲ 1 :=
  .of_big (h.tendsto.norm.isBigO_one ℝ)

lemma Blur.bound {x : Hy ℝ} {a : ℝ} (h : x ≈ₛ a) : x ≲ 1 :=
  .of_big (h.tendsto.isBigO_one ℝ)

lemma blur_zero {x : Hy ℝ} : x ≈ₛ 0 ↔ x ≺ 1 := by
  rw [← little_one_iff, little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
  rfl

lemma blur_zero' : x ≈ₛ 0 ↔ ‖x‖ ≺ 1 := by
  rw [← blur_zero]
  exact tendsto_zero_iff_norm_tendsto_zero

lemma Blur.gap (h : x ≈ₛ a) (h' : y ≈ₛ a) : ‖x - y‖ ≺ 1 := by
  have : x - y ≈ₛ a - a := h.tendsto.sub h'.tendsto
  exact blur_zero'.mp ((sub_self a) ▸ this)

lemma Blur.of_gap (h : y ≈ₛ a) (h' : ‖x - y‖ ≺ 1) : x ≈ₛ a := by
  have : x - y + y ≈ₛ 0 + a := (blur_zero'.mpr h').tendsto.add h.tendsto
  simpa using this

lemma Blur.exists_of_bounded [ProperSpace E] (h : ‖x‖ ≲ 1) : ∃ a, x ≈ₛ a := by
  obtain ⟨C, h⟩ := bound_one_iff.mp h
  obtain ⟨a, _, ha⟩ := Blur.compact (x := x) (isCompact_closedBall 0 C) (by simpa using h)
  exact ⟨a, ha⟩

end shadow

/- The flag lets us require analyticity too, for some charts. -/

open Classical in
def sheen (P : Prop) : ℕ∞ω := if P then ω else ∞

variable {P Q : Prop}

lemma sheen_of (h : P) : sheen P = ω := ite_eq_left h
lemma sheen_not (h : ¬P) : sheen P = ∞ := ite_eq_right h
lemma sheen_succ : sheen P + 1 ≤ sheen P := by unfold sheen; split <;> simp
lemma sheen_ge : ∞ ≤ sheen P := by unfold sheen; split <;> simp
lemma sheen_ne : sheen P ≠ 0 := by unfold sheen; split <;> simp
lemma sheen_mono (h : Q → P) : sheen Q ≤ sheen P := by
  by_cases hq : Q
  · rw [sheen_of hq, sheen_of (h hq)]
  rw [sheen_not hq]
  exact sheen_ge

variable [NormedSpace ℝ E]
variable {F G : Type}
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Silk (P : Prop) (f : Hy (E → F)) (a : E) : Prop where
  cd {x : Hy E} : x ≈ₛ a → Ev (ContDiffAt ℝ (sheen P) f x)
  jet {x : Hy E} : x ≈ₛ a → AllJetAt .base 1 f x

variable {a : E} {b : F} {x y : Hy E}

namespace Silk
variable {f g : Hy (E → F)}

lemma mono (hf : Silk P f a) (h : Q → P) : Silk Q f a where
  cd hx := (hf.cd hx).mono fun hi => hi.of_le (sheen_mono h)
  jet hx := hf.jet hx

lemma bound (hf : Silk P f a) (hx : x ≈ₛ a) : ‖f x‖ ≲ 1 :=
  Budget.bound_base.mp (hf.jet hx).val

lemma diff (hf : Silk P f a) (hx : x ≈ₛ a) : Ev (DifferentiableAt ℝ f x) :=
  (hf.cd hx).mono fun hi => hi.differentiableAt sheen_ne

lemma congr (hf : Silk P f a) (h : ∀ x : Hy E, x ≈ₛ a → Ev (f x = g x)) :
    Silk P g a where
  cd hx := by
    filter_upwards [hf.cd hx, hx.thicken (fun z => f z = g z) h] with i h he
    exact h.congr_of_eventuallyEq (EventuallyEq.symm he)
  jet hx := (hf.jet hx).congr
    ((hx.thicken (fun z => f z = g z) h).mono fun he => EventuallyEq.symm he)

lemma lip (hf : Silk P f a) (hx : x ≈ₛ a) (hy : y ≈ₛ a) :
    ‖f x - f y‖ ≲ ‖x - y‖ :=
  Budget.bound_base.mp <| lip_of_halo_jet (fun _ hz =>
    hf.jet (hy.of_gap hz.strict) 1) (Budget.strict_base.mpr (hx.gap hy))

lemma blur (hf : Silk P f a) (hb : f a ≈ₛ b) (hx : x ≈ₛ a) : f x ≈ₛ b :=
  hb.of_gap ((hf.lip hx .self).trans_strict (hx.gap .self))

lemma const {y : Hy F} (hy : ‖y‖ ≲ 1) : Silk P (fun _ => y) a where
  cd _ := .of_forall contDiffAt_const
  jet _ := .const (Budget.bound_base.mpr hy)

lemma standard {f : E → F} (hf : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ (sheen P) f z) :
    Silk P f a where
  cd hx := hx.ev hf
  jet hx := .of_near (hf.self_of_nhds.of_le sheen_ge) hx

lemma analytic {f : E → F} (hf : ContDiffAt ℝ ω f a) : Silk P f a :=
  standard ((hf.eventually (by simp)).mono fun _ hi => hi.of_le le_top)

lemma pair {g : Hy (E → G)} (hf : Silk P f a) (hg : Silk P g a) :
    Silk P (fun z => (f z, g z)) a where
  cd hx := by
    filter_upwards [hf.cd hx, hg.cd hx] with _ h h' using h.prodMk h'
  jet hx := (hf.jet hx).prodMk (hg.jet hx)

lemma comp {g : Hy (F → G)} (hg : Silk P g b) (hf : Silk P f a) (hb : f a ≈ₛ b) :
    Silk P (fun z => g (f z)) a where
  cd hx := by
    filter_upwards [hf.cd hx, hg.cd (hf.blur hb hx)] with _ h h' using h'.comp _ h
  jet hx := (hf.jet hx).comp_left (hg.jet (hf.blur hb hx))

lemma fderiv (hf : Silk P f a) : Silk P (fderiv ℝ f) a where
  cd hx := (hf.cd hx).mono fun h => h.fderiv_right sheen_succ
  jet hx := (hf.jet hx).fderiv

end Silk

/-- The Schwarzschild, Kerr and perturbed families respectively. -/
abbrev Run := Fin 3
abbrev Hop := Fin 2

/-- Step sizes for two secants. -/
structure Warp where
  ε : Hy (Hop → ℝ)
  pos (i : Hop) : Ev (0 < ε i)
  tiny (i : Hop) : ε i ≺ 1

structure Weave (P : Prop) (c : Warp) (f : Hy (Run → E → F)) (a : E) : Prop where
  leg (i : Run) : Silk P (f i) a
  gap (i : Hop) {x : Hy E} : x ≈ₛ a →
    AllJetAt .base (c.ε i) (fun z => f i.succ z - f i.castSucc z) x

variable {c : Warp}

lemma ev_finite {ι : Type} [Finite ι] {p : Hy (ι → Prop)} (h : ∀ i, Ev (p i)) :
    Ev (∀ i, p i) :=
  eventually_all.mpr h

namespace Weave
variable {f g : Hy (Run → E → F)}

lemma mono (hf : Weave P c f a) (h : Q → P) : Weave Q c f a where
  leg i := (hf.leg i).mono h
  gap i := hf.gap i

lemma congr (hf : Weave P c f a) (h : ∀ i, ∀ x : Hy E, x ≈ₛ a → Ev (f i x = g i x)) :
    Weave P c g a where
  leg i := (hf.leg i).congr (h i)
  gap i _ hx := (hf.gap i hx).congr (by
    have aux j := hx.thicken (fun z => f j z = g j z) (h j)
    filter_upwards [aux i.succ, aux i.castSucc] with _ h h'
    filter_upwards [h, h'] with z hz hz'
    rw [hz, hz'])

lemma delta (hf : Weave P c f a) (i : Hop) (hx : x ≈ₛ a) :
    ‖f i.succ x - f i.castSucc x‖ ≲ c.ε i :=
  Budget.bound_base.mp (hf.gap i hx).val

lemma blur (hf : Weave P c f a) (hb : f 0 a ≈ₛ b) (i : Run) (hx : x ≈ₛ a) :
    f i x ≈ₛ b := by
  induction i using Fin.induction with
  | zero => exact (hf.leg 0).blur hb hx
  | succ i hi => exact hi.of_gap ((hf.delta i hx).trans_strict (c.tiny i))

lemma exists_blur [FiniteDimensional ℝ F] (hf : Weave P c f a) :
    ∃ b, f 0 a ≈ₛ b :=
  Blur.exists_of_bounded ((hf.leg 0).bound .self)

lemma of_silk {f : Hy (E → F)} (hf : Silk P f a) :
    Weave P c (fun _ => f) a where
  leg _ := hf
  gap _ _ _ := by simp only [sub_self]; exact .zero

lemma const {y : Hy F} (hy : ‖y‖ ≲ 1) : Weave P c (fun _ _ => y) a :=
  of_silk (.const hy)

lemma standard {f : E → F} (hf : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ (sheen P) f z) :
    Weave P c (fun _ => f) a :=
  of_silk (.standard hf)

lemma analytic {f : E → F} (hf : ContDiffAt ℝ ω f a) :
    Weave P c (fun _ => f) a :=
  of_silk (.analytic hf)

lemma id : Weave P c (fun _ z => z) a :=
  analytic contDiffAt_id

lemma pair {g : Hy (Run → E → G)} (hf : Weave P c f a) (hg : Weave P c g a) :
    Weave P c (fun i z => (f i z, g i z)) a where
  leg i := (hf.leg i).pair (hg.leg i)
  gap i _ hx := (hf.gap i hx).prodMk (hg.gap i hx)

lemma comp [CompleteSpace G] {g : Hy (Run → F → G)}
    (hg : Weave P c g b) (hf : Weave P c f a) (hb : f 0 a ≈ₛ b) :
    Weave P c (fun i z => g i (f i z)) a where
  leg i := (hg.leg i).comp (hf.leg i) (hf.blur hb i .self)
  gap i _ hx := by
    have h := (hf.gap i hx).comp_sub ((hf.leg i.succ).jet hx) ((hf.leg i.castSucc).jet hx)
      fun _ hz => (hg.leg i.succ).jet (Near.of_segment (hf.blur hb _ hx) (hf.blur hb _ hx) hz)
    simp only [one_mul] at h
    have h' := ((hf.leg i.castSucc).jet hx).comp_left (hg.gap i (hf.blur hb i.castSucc hx))
    simpa only [sub_add_sub_cancel] using h.add h'

lemma fderiv (hf : Weave P c f a) : Weave P c (fun i => fderiv ℝ (f i)) a where
  leg i := (hf.leg i).fderiv
  gap i _ hx := (hf.gap i hx).fderiv.congr <| hx.thicken _ (fun z hz => by
    filter_upwards [(hf.leg i.succ).diff hz, (hf.leg i.castSucc).diff hz] with _ h h'
    exact (fderiv_fun_sub h h').symm)

lemma pi {ι : Type} [Fintype ι] {f : Hy (Run → E → ι → F)}
    (hf : ∀ j, Weave P c (fun i z => f i z j) a) : Weave P c f a where
  leg i := {
    cd {x} hx := by
      simp only [contDiffAt_pi]
      exact ev_finite fun j => ((hf j).leg i).cd hx
    jet hx := .pi fun j => ((hf j).leg i).jet hx
  }
  gap i _ hx := .pi fun j => (hf j).gap i hx

lemma consts {y : Hy (Run → F)} (hy : ∀ i, ‖y i‖ ≲ 1)
    (h : ∀ i : Hop, ‖y i.succ - y i.castSucc‖ ≲ c.ε i) :
    Weave P c (fun i _ => y i) a where
  leg i := .const (hy i)
  gap i _ _ := .const (Budget.bound_base.mpr (h i))

lemma mapAt [CompleteSpace G] {g : F → G} (hf : Weave P c f a)
    (hb : f 0 a ≈ₛ b) (hg : ContDiffAt ℝ ω g b) :
    Weave P c (fun i z => g (f i z)) a :=
  (analytic hg).comp hf hb

lemma bind [FiniteDimensional ℝ F] [CompleteSpace G] {g : Hy (Run → F → G)}
    (hf : Weave P c f a) (hg : ∀ b, f 0 a ≈ₛ b → Weave P c g b) :
    Weave P c (fun i z => g i (f i z)) a := by
  obtain ⟨_, hb⟩ := hf.exists_blur
  exact (hg _ hb).comp hf hb

variable [FiniteDimensional ℝ F]

lemma map [CompleteSpace G] (hf : Weave P c f a) (g : F → G) (hg : ContDiff ℝ (sheen P) g) :
    Weave P c (fun i z => g (f i z)) a :=
  hf.bind fun _ _ => .standard (.of_forall fun _ => hg.contDiffAt)

lemma neg (hf : Weave P c f a) : Weave P c (fun i z => -f i z) a :=
  hf.map _ contDiff_id.neg

lemma add (hf : Weave P c f a) (hg : Weave P c g a) :
    Weave P c (fun i z => f i z + g i z) a :=
  (hf.pair hg).map _ (contDiff_fst.add contDiff_snd)

lemma sub (hf : Weave P c f a) (hg : Weave P c g a) :
    Weave P c (fun i z => f i z - g i z) a :=
  (hf.pair hg).map _ (contDiff_fst.sub contDiff_snd)

lemma smul {f : Hy (Run → E → ℝ)} (hf : Weave P c f a) (hg : Weave P c g a) :
    Weave P c (fun i z => f i z • g i z) a :=
  (hf.pair hg).map _ (contDiff_fst.smul contDiff_snd)

lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    {f g : Hy (Run → E → R)} (hf : Weave P c f a) (hg : Weave P c g a) :
    Weave P c (fun i z => f i z * g i z) a :=
  (hf.pair hg).map _ (contDiff_fst.mul contDiff_snd)

lemma apply {ι : Type} [Fintype ι] {f : Hy (Run → E → ι → F)}
    (hf : Weave P c f a) (j : ι) : Weave P c (fun i z => f i z j) a :=
  hf.map _ (contDiff_apply ℝ F j)

variable [FiniteDimensional ℝ G]

lemma fst {f : Hy (Run → E → F × G)} (hf : Weave P c f a) :
    Weave P c (fun i z => (f i z).1) a :=
  hf.map _ contDiff_fst

lemma snd {f : Hy (Run → E → F × G)} (hf : Weave P c f a) :
    Weave P c (fun i z => (f i z).2) a :=
  hf.map _ contDiff_snd

lemma app {f : Hy (Run → E → F →L[ℝ] G)} (hf : Weave P c f a) (hg : Weave P c g a) :
    Weave P c (fun i z => f i z (g i z)) a :=
  (hf.pair hg).map _ (contDiff_fst.clm_apply contDiff_snd)

end Weave

namespace Weave
variable {f : Hy (Run → E → F)}

lemma of_gap (h₀ : Silk P (f 0) a)
    (hc : ∀ i, ∀ x : Hy E, x ≈ₛ a → Ev (ContDiffAt ℝ (sheen P) (f i) x))
    (hg : ∀ i, ∀ x : Hy E, x ≈ₛ a → AllJetAt .base (c.ε i)
      (fun z => f i.succ z - f i.castSucc z) x) : Weave P c f a where
  leg i := by
    induction i using Fin.induction with
    | zero => exact h₀
    | succ i hi =>
      refine ⟨fun hx => hc _ _ hx, fun hx => ?_⟩
      simpa only [sub_add_cancel] using
        ((hg i _ hx).mono (Budget.bound_base.mpr (c.tiny i).bound)).add (hi.jet hx)
  gap i x := hg i x

lemma secant (hf : Weave P c f a) (i : Hop) :
    Silk P (fun z => (c.ε i)⁻¹ • (f i.succ z - f i.castSucc z)) a where
  cd hx := by
    filter_upwards [(hf.leg i.succ).cd hx, (hf.leg i.castSucc).cd hx] with _ h h'
    exact contDiffAt_const.smul (h.sub h')
  jet hx := ((hf.gap i hx).const_smul .rfl).mono
    (.of_ev_eq ((c.pos i).mono fun h => inv_mul_cancel₀ h.ne'))

lemma stretch {d : Warp} (hf : Weave P c f a) (h : ∀ i, c.ε i ≲ d.ε i) :
    Weave P d f a where
  leg := hf.leg
  gap i _ hx := (hf.gap i hx).mono (Budget.bound_base.mpr (h i))

lemma rescale {d : Warp} {t : Hy ℝ} (hf : Weave P c f a)
    (h₀ : Silk P (fun z => t • f 0 z) a) (h : ∀ i, t * c.ε i ≲ d.ε i) :
    Weave P d (fun i z => t • f i z) a :=
  of_gap h₀ (fun i _ hx => ((hf.leg i).cd hx).mono fun h => contDiffAt_const.smul h)
    (fun i _ hx => by
      simp only [← smul_sub]
      exact ((hf.gap i hx).const_smul .rfl).mono (Budget.bound_base.mpr (h i)))

lemma upgrade (hf : Weave P c f a)
    (hc : ∀ i, ∀ x : Hy E, x ≈ₛ a → Ev (ContDiffAt ℝ (sheen Q) (f i) x)) :
    Weave Q c f a where
  leg i := ⟨fun hx => hc i _ hx, fun hx => (hf.leg i).jet hx⟩
  gap i := hf.gap i

end Weave

/-! ### Local inversion -/

structure Reel (P : Prop) (f : Hy (E → F)) (a : E) (b : F) (L : E →L[ℝ] F)
    extends Silk P f a where
  target : f a ≈ₛ b
  tangent : fderiv ℝ f a ≈ₛ L
  inv : L.IsInvertible

variable {L : E →L[ℝ] F}

namespace Reel

variable {f : Hy (E → F)} (hf : Reel P f a b L)
include hf

lemma sends (hx : x ≈ₛ a) : f x ≈ₛ b := hf.toSilk.blur hf.target hx

variable [CompleteSpace E]

lemma unit (hx : x ≈ₛ a) : UnitOn .base (fderiv ℝ f x) :=
  .of_near hf.inv (hf.toSilk.fderiv.blur hf.tangent hx)

lemma solve {v : Hy F} (hv : v ≈ₛ b) :
    ∃ z : Hy E, z ≈ₛ a ∧ Ev (f z = v) := by
  have aux {z : Hy E} (hz : ‖z - a‖ ≲[Budget.base] ‖f a - v‖) : z ≈ₛ a :=
    Blur.self.of_gap ((Budget.bound_base.mp hz).trans_strict (hf.target.gap hv))
  obtain ⟨z, eq, hz, _⟩ := (hf.unit .self).solve (f := fun z => f z - v)
    (f' := fderiv ℝ f) (y := a) .rfl fun _ hz => ⟨
      (hf.diff (aux hz)).mono fun h => h.hasFDerivAt.sub_const _,
      Budget.strict_base.mpr ((hf.toSilk.fderiv.blur hf.tangent (aux hz)).gap hf.tangent)⟩
  exact ⟨z, aux hz, eq.mono fun hi => sub_eq_zero.mp hi⟩

lemma unique [CompleteSpace F] (hx : x ≈ₛ a) (hy : y ≈ₛ a)
    (eq : Ev (f x = f y)) : Ev (x = y) := by
  have aux (z : Hy (E × E)) (hz : ‖z - (a, a)‖ ≺[Budget.base] 1) :
      JetAt .base 1 1 (chord f) z := by
    have h := Blur.self.of_gap hz.strict
    exact AllJetAt.chord (fun _ hw => hf.jet (Near.of_segment h.fst h.snd hw)) 1
  have hg := (hx.pair hy).gap .self
  have hl := lip_of_halo_jet aux (Budget.strict_base.mpr hg)
  simp only [chord_diag] at hl
  have hu := (hf.unit .self).perturb (Budget.strict_base.mpr
    ((Budget.bound_base.mp hl).trans_strict hg))
  have hc : Ev (∀ w ∈ segment ℝ x y, ContDiffAt ℝ 1 f w) := by
    rw [ev_forall]
    exact fun _ => ev_imp.mpr fun hw => (hf.cd (Near.of_segment hx hy hw)).mono fun hi =>
      hi.of_le (le_trans (by simp) sheen_ge)
  filter_upwards [hu.isInvertible, eq, hc] with _ hu he hc
  apply sub_eq_zero.mp
  apply hu.injective
  rw [chord_apply_sub hc, map_zero, he, sub_self]

variable {g : Hy (F → E)} (hl : ∀ z : Hy E, z ≈ₛ a → Ev (g (f z) = z)) {v : Hy F}
include hl

lemma right (hv : v ≈ₛ b) : g v ≈ₛ a ∧ Ev (f (g v) = v) := by
  obtain ⟨z, hz, eq⟩ := hf.solve hv
  have he : Ev (z = g v) := by
    filter_upwards [eq, hl _ hz] with _ h h'
    rw [← h, h']
  exact ⟨hz.congr he, by filter_upwards [he, eq] with _ h h'; rwa [← h]⟩

private lemma cd_inv (hv : v ≈ₛ b) : Ev (ContDiffAt ℝ (sheen P) g v) := by
  obtain ⟨z, hz, eq⟩ := hf.solve hv
  filter_upwards [hz.thicken (fun z => g (f z) = z) hl, hf.cd hz,
    (hf.unit hz).isInvertible, eq] with i h hc hi he
  obtain ⟨D, hd⟩ := hi
  have hd' : HasFDerivAt f (D : E →L[ℝ] F) z :=
    hd.symm ▸ (hc.differentiableAt sheen_ne).hasFDerivAt
  rw [← he]
  exact (hc.to_localInverse hd' sheen_ne).congr_of_eventuallyEq
    ((hc.hasStrictFDerivAt' hd' sheen_ne).localInverse_unique h)

lemma inverse [CompleteSpace F] : Silk P g b where
  cd hv := hf.cd_inv hl hv
  jet {v} hv := by
    have hb := (hf.right hl hv).1
    let R : Hy (F × E → F) := fun z => f z.2 - z.1
    have jet : AllJetAt .base 1 R (v, g v) := by
      have h : AllJetAt .base 1 id (v, g v) := .of_near contDiffAt_id (hv.pair hb)
      exact (h.snd.comp_left (hf.jet hb)).sub h.fst
    have hi : UnitOn .base (fderiv ℝ R (v, g v) ∘L .inr ℝ F E) :=
      (hf.unit hb).congr ((hf.diff hb).mono fun h => by
        have hd :=
          (h.hasFDerivAt.comp ((v : F), g v) (f := Prod.snd) hasFDerivAt_snd).sub hasFDerivAt_fst
        rw [show fderiv ℝ R (v, g v) = _ from hd.fderiv]
        ext; simp)
    have e := hv.thicken (fun w => R (w, g w) = 0) fun _ hw =>
      (hf.right hl hw).2.mono fun hi => sub_eq_zero.mpr hi
    intro k
    have j := (jet (k+1)).implicit (by omega) hi
      ((hf.cd_inv hl hv).mono fun h => h.continuousAt) e
    have j' := j.add (.const (Budget.bound_base.mpr hb.bounded))
    simp only [sub_add_cancel] at j'
    exact j'.of_le (.of_forall (Nat.le_succ k))

end Reel

namespace Weave

variable {f : Hy (Run → E → F)} (hf : Weave P c f a)
  (hb : f 0 a ≈ₛ b) (ht : _root_.fderiv ℝ (f 0) a ≈ₛ L) (hi : L.IsInvertible)
include hf hb ht hi

lemma reel (i) : Reel P (f i) a b L :=
  ⟨hf.leg i, hf.blur hb i .self, hf.fderiv.blur ht i .self, hi⟩

lemma inverse [CompleteSpace E] [CompleteSpace F] {g : Hy (Run → F → E)}
    (hl : ∀ i, ∀ z : Hy E, z ≈ₛ a → Ev (g i (f i z) = z)) :
    Weave P c g b := by
  have r := hf.reel hb ht hi
  have s i := (r i).inverse (hl i)
  refine ⟨s, ?_⟩
  intro i x hx
  let j := i.succ
  let k := i.castSucc
  have hy := ((r j).right (hl j) hx).1
  -- g_j - g_k = g_k(f_k(g_j)) - g_k(f_j(g_j))
  have h := (hf.gap i hy).comp_sub ((r j).jet hy) ((r k).jet hy) fun _ hz =>
    (s k).jet (Near.of_segment ((r j).sends hy) ((r k).sends hy) hz)
  simp only [one_mul] at h
  refine (((s j).jet hx).comp_left h).neg.congr (hx.thicken _ fun z hz => ?_)
  obtain ⟨ht', he⟩ := (r j).right (hl j) hz
  filter_upwards [he, hl k _ ht'] with _ h h'
  rw [h, h', neg_sub]

end Weave

/-! ### Compact interval integrals -/

open Set MeasureTheory

section primitive
open scoped NNReal

private lemma average_analytic {f : E → F} (hf : AnalyticAt ℝ f a)
    {T : ℝ → E →L[ℝ] E} (hT : Continuous T) (h : ∀ t ∈ Icc 0 1, ‖T t‖ ≤ 1) :
    AnalyticAt ℝ (fun z => ∫ t in Icc (0:ℝ) 1, f (a + T t z)) 0 := by
  obtain ⟨p, r, hp⟩ := hf
  let q n t := p.compContinuousLinearMap (T t) n
  have qc (n) : Continuous (q n) :=
    ((p n).compContinuousLinearMapLRight (E := fun _ => E)).cont.comp
      (continuous_pi fun _ => hT)
  have qb n t (ht : t ∈ Icc 0 1) : ‖q n t‖ ≤ ‖p n‖ :=
    (p.norm_compContinuousLinearMap_le (T t) n).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h t ht)))
  refine ⟨fun n => ∫ t in Icc (0:ℝ) 1, q n t, r, ?_, hp.r_pos, ?_⟩
  · refine hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n => ?_)
    simpa using norm_setIntegral_le_of_norm_le_const
      (isCompact_Icc.measure_lt_top (μ := volume)) (qb n)
  intro z hz
  have bz : (↑‖z‖₊ : ENNReal) < r := by simpa [Metric.mem_eball, enorm_eq_nnnorm] using hz
  rw [zero_add, show
      (fun n => (∫ t in Icc (0:ℝ) 1, q n t) (fun _ => z)) =
        (fun n => ∫ t in Icc (0:ℝ) 1, q n t (fun _ => z)) from
      funext fun n => ContinuousMultilinearMap.integral_apply (qc n).integrableOn_Icc _]
  have ae := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  have hs : Summable fun n => ‖p n‖ * ‖z‖ ^ n := by
    simpa only [coe_nnnorm] using p.summable_norm_mul_pow (bz.trans_le hp.r_le)
  refine hasSum_integral_of_dominated_convergence (fun n _ => ‖p n‖ * ‖z‖ ^ n) ?_ ?_
    (.of_forall fun _ => hs)
    (integrable_const (∑' n, ‖p n‖ * ‖z‖ ^ n)) (ae.mono fun t ht => hp.hasSum (y := T t z) ?_)
  · exact fun n => ((p n).cont.comp (continuous_pi fun _ =>
      hT.clm_apply (continuous_const (y := z)))).aestronglyMeasurable
  · intro n
    filter_upwards [ae] with t ht
    refine ((q n t).le_opNorm _).trans ?_
    simpa using mul_le_mul_of_nonneg_right (qb n t ht) (pow_nonneg (norm_nonneg z) n)
  · have : ‖T t z‖₊ ≤ ‖z‖₊ :=
      (T t).le_of_opNorm_le (h t ht) z |>.trans (one_mul _).le
    simpa [Metric.mem_eball, enorm_eq_nnnorm] using (ENNReal.coe_le_coe.mpr this).trans_lt bz

variable [CompleteSpace F]

private lemma primitive {f : E × ℝ → F} {r : ℝ}
    (hf : ContDiffAt ℝ ω f (a, r)) :
    ContDiffAt ℝ ω (fun z : E × ℝ => ∫ t in r..z.2, f (z.1, t)) (a, r) := by
  let T u := (ContinuousLinearMap.fst ℝ E ℝ).prod ((u : ℝ) • ContinuousLinearMap.snd ℝ E ℝ)
  have hc : Continuous T :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp
      (continuous_const.prodMk (continuous_id'.smul continuous_const))
  have hb u (hu : u ∈ Icc 0 1) : ‖T u‖ ≤ 1 := by
    apply (T u).opNorm_le_bound zero_le_one
    intro z
    rw [one_mul]
    refine max_le (le_max_left ..) (le_trans ?_ (le_max_right ..))
    change ‖u • z.2‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hu.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  have h := (average_analytic hf.analyticAt hc hb).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self (a, r))
  refine ((contDiffAt_snd.sub (contDiffAt_const (c := r))).smul h.contDiffAt).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  change _ = (z.2-r) • ∫ u in Icc (0:ℝ) 1, f ((a,r) + T u (z-(a,r)))
  have e u : (a, r) + T u (z - (a, r)) = (z.1, r + (z.2-r)*u) := by ext <;> simp [T, mul_comm]
  simp only [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.smul_integral_comp_add_mul (fun t => f (z.1,t))]
  simp

private lemma analytic_integral {f : E × ℝ → F} {l r : ℝ}
    (hf : ∀ t ∈ uIcc l r, ContDiffAt ℝ ω f (a, t)) :
    ContDiffAt ℝ ω (fun z => ∫ t in l..r, f (z,t)) a := by
  refine isPreconnected_uIcc.induction₂
    (fun u v => ContDiffAt ℝ ω (fun z => ∫ t in u..v, f (z,t)) a)
    ?_ ?_ ?_ left_mem_uIcc right_mem_uIcc
  · intro u hu
    have h : Tendsto (fun v => (a, v)) (𝓝[uIcc l r] u) (𝓝 (a, u)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [h.eventually ((primitive (hf u hu)).eventually (by simp))] with v hv
    exact hv.comp (f := fun z => (z, v)) _ (contDiffAt_id.prodMk contDiffAt_const)
  · intro u v w hu hv hw h h'
    have he : ∀ᶠ z in 𝓝 a, ∀ t ∈ uIcc l r, ContDiffAt ℝ ω f (z, t) :=
      isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht =>
        (hf t ht).eventually (by simp)
    refine (h.add h').congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    have hc : ContinuousOn (fun t => f (z,t)) (uIcc l r) := fun t ht =>
      ((hz t ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.mono (uIcc_subset_uIcc hu hv)).intervalIntegrable
      (hc.mono (uIcc_subset_uIcc hv hw)).intervalIntegrable).symm
  · intro u v _ _ h
    simp only [intervalIntegral.integral_symm u v]
    exact h.neg

lemma cd_integral {n : ℕ∞ω} {f : E × ℝ → F} {l r : ℝ} (lr : l ≤ r)
    (hf : ∀ t ∈ Icc l r, ContDiffAt ℝ n f (a,t)) :
    ContDiffAt ℝ n (fun z => ∫ t in l..r, f (z,t)) a := by
  by_cases h : n = ω
  · subst n
    exact analytic_integral (by rwa [uIcc_of_le lr])
  simp only [intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc]
  exact contDiffAt_setIntegral_compact isCompact_Icc hf h

end primitive

section interval
variable {l r : ℝ} {f : Hy (E × ℝ → F)}

private lemma Silk.cd_interval (hf : ∀ t ∈ Icc l r, Silk P f (a,t)) (hx : x ≈ₛ a) :
    Ev (∀ t ∈ Icc l r, ContDiffAt ℝ (sheen P) f (x,t)) := by
  rw [ev_forall]
  intro t
  rw [ev_imp]
  intro ht
  obtain ⟨u, hu, h⟩ := Blur.compact isCompact_Icc ht
  exact (hf u hu).cd (hx.pair h)

private lemma allJet_integral {A : Hy ℝ} (lr : l ≤ r)
    (hf : ∀ u ∈ Icc l r, ∀ t : Hy ℝ, t ≈ₛ u → AllJetAt .base A f (x,t)) :
    AllJetAt .base A (fun z => ∫ t in l..r, f (z,t)) x := by
  simp only [intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc]
  refine (AllJetAt.setIntegral_compact (A := A) (ev_const.mpr isCompact_Icc) ?_).mono ?_
  · intro t ht
    obtain ⟨u, hu, h⟩ := Blur.compact isCompact_Icc ht
    exact hf u hu _ h
  · simpa only [mul_one] using Budget.Bound.mul (Budget.Bound.refl (b := .base) A)
      (.const (volume.real (Icc l r)))

variable [CompleteSpace F]

lemma Silk.integral (lr : l ≤ r) (hf : ∀ t ∈ Icc l r, Silk P f (a,t)) :
    Silk P (fun z => ∫ t in l..r, f (z,t)) a where
  cd hx := (Silk.cd_interval hf hx).mono fun h => cd_integral lr h
  jet hx := allJet_integral lr fun t ht _ h => (hf t ht).jet (hx.pair h)

lemma Weave.integral {f : Hy (Run → E × ℝ → F)} (lr : l ≤ r)
    (hf : ∀ t ∈ Icc l r, Weave P c f (a,t)) :
    Weave P c (fun i z => ∫ t in l..r, f i (z,t)) a where
  leg i := .integral lr fun t ht => (hf t ht).leg i
  gap i _ hx := by
    refine (allJet_integral lr (fun t ht _ h => (hf t ht).gap i (hx.pair h))).congr
      (hx.thicken _ fun z hz => ?_)
    have aux j : Ev (IntervalIntegrable (fun t => f j (z,t)) volume l r) :=
      (Silk.cd_interval (fun t ht => (hf t ht).leg j) hz).mono fun h => by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le lr]
        intro t ht
        exact ((h t ht).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    filter_upwards [aux i.succ, aux i.castSucc] with _ h h'
    exact (intervalIntegral.integral_sub h h').symm

end interval

/-! ### Division by a coordinate -/

structure Pin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  q : E →L[ℝ] ℝ
  d : E
  qd : q d = 1

namespace Pin
variable (p : Pin E)

def div (f : E → F) (a : E) : F :=
  if p.q a = 0 then fderiv ℝ f a p.d else (p.q a)⁻¹ • f a

variable {f : E → F}

lemma div_of_zero (ha : p.q a = 0) : p.div f a = fderiv ℝ f a p.d :=
  ite_eq_left ha

lemma div_of_ne (ha : p.q a ≠ 0) : p.div f a = (p.q a)⁻¹ • f a :=
  ite_eq_right ha

lemma cancel (h : p.q a = 0 → f a = 0) : p.q a • p.div f a = f a := by
  by_cases ha : p.q a = 0
  · rw [ha, h ha, zero_smul]
  rw [div_of_ne p ha, smul_inv_smul₀ ha]

def rod (z : E × ℝ) : E := z.1 + (z.2 * p.q z.1 - p.q z.1) • p.d

lemma rod_cd : ContDiff ℝ ω p.rod :=
  contDiff_fst.add (((contDiff_snd.mul (p.q.contDiff.comp contDiff_fst)).sub
    (p.q.contDiff.comp contDiff_fst)).smul contDiff_const)

lemma rod_eq (ha : p.q a = 0) (t : ℝ) : p.rod (a,t) = a := by simp [rod, ha]

lemma rod_zero (a : E) : p.q (p.rod (a,0)) = 0 := by simp [rod, p.qd]

variable [CompleteSpace F]

lemma div_rod (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (p.rod (a,t)))
    (hz : f (p.rod (a,0)) = 0) :
    (∫ t in (0:ℝ)..1, fderiv ℝ f (p.rod (a,t)) p.d) = p.div f a := by
  by_cases ha : p.q a = 0
  · simp [rod_eq p ha, div_of_zero p ha]
  rw [div_of_ne p ha, eq_inv_smul_iff₀ ha, ← intervalIntegral.integral_smul]
  have hd t : HasDerivAt (fun t => p.rod (a,t)) (p.q a • p.d) t := by
    simpa [rod] using
      ((((hasDerivAt_id' t).mul_const (p.q a)).sub_const (p.q a)).smul_const p.d).const_add a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (p.rod (a,t)))]
  · simp only [hz, sub_zero]; simp [rod]
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [← map_smul]
    exact ((hf t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hd t)
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    have hc := ((hf t ht).fderiv_right (show (0:ℕ∞ω)+1 ≤ 1 by simp)).continuousAt
    exact (continuousAt_const.smul
      (ContinuousAt.clm_apply
        (hc.comp (f := fun t => p.rod (a,t)) (hd t).continuousAt) continuousAt_const)).continuousWithinAt

lemma cd_div (hf : ContDiffAt ℝ (sheen P) f a)
    (hz : ∀ᶠ z in 𝓝 a, p.q z = 0 → f z = 0) :
    ContDiffAt ℝ (sheen P) (p.div f) a := by
  by_cases ha : p.q a = 0
  · have h t : ContDiffAt ℝ (sheen P)
        (fun z => fderiv ℝ f (p.rod z) p.d) (a,t) := by
      refine (.clm_apply (.comp _ ?_ (p.rod_cd.contDiffAt.of_le le_top)) contDiffAt_const)
      rw [p.rod_eq ha]
      exact hf.fderiv_right sheen_succ
    have hc : ∀ᶠ z in 𝓝 a, ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (p.rod (z,t)) :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
        apply p.rod_cd.continuous.continuousAt.eventually
        rw [p.rod_eq ha]
        exact (hf.of_le (le_trans (by simp) sheen_ge)).eventually (by simp)
    have ct : Tendsto (fun z => p.rod (z,0)) (𝓝 a) (𝓝 a) := by
      nth_rw 2 [← p.rod_eq ha 0]
      exact (p.rod_cd.continuous.tendsto _).comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)
    refine (cd_integral zero_le_one (fun t _ => h t)).congr_of_eventuallyEq ?_
    filter_upwards [hc, ct.eventually hz] with z h h'
    exact (p.div_rod h (h' (p.rod_zero _))).symm
  · refine ((p.q.contDiff.contDiffAt.inv ha).smul hf).congr_of_eventuallyEq ?_
    filter_upwards [p.q.continuous.continuousAt.eventually_ne ha] with z h using p.div_of_ne h

end Pin

lemma Weave.div_pin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {p : Pin E} {f : Hy (Run → E → F)}
    (hf : Weave P c f a)
    (hz : ∀ i, ∀ z : Hy E, z ≈ₛ a → Ev (p.q z = 0 → f i z = 0)) :
    Weave P c (fun i => p.div (f i)) a := by
  by_cases ha : p.q a = 0
  · have h t : Weave P c (fun i z => _root_.fderiv ℝ (f i) (p.rod z) p.d) (a,t) :=
      (hf.fderiv.comp (analytic p.rod_cd.contDiffAt)
        (by rw [p.rod_eq ha]; exact .self)).app (.const (.const _))
    refine (integral zero_le_one (fun t _ => h t)).congr ?_
    intro i z h
    have he (t : Hy ℝ) {s} (ht : t ≈ₛ s) : p.rod (z, t) ≈ₛ a := by
      simpa only [p.rod_eq ha] using (h.pair ht).map p.rod_cd.continuous.continuousAt
    have hc : Ev (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (f i) (p.rod (z,t))) := by
      rw [ev_forall]
      intro t
      rw [ev_imp]
      intro ht
      obtain ⟨s, _, hs⟩ := Blur.compact isCompact_Icc ht
      exact ((hf.leg i).cd (he _ hs)).mono fun h => h.of_le (le_trans (by simp) sheen_ge)
    filter_upwards [hc, hz i _ (he 0 .self)] with _ h h' using p.div_rod h (h' (p.rod_zero _))
  · exact ((analytic (p.q.contDiff.contDiffAt.inv ha)).smul hf).congr fun _ _ h =>
      (h.ev (p.q.continuous.continuousAt.eventually_ne ha)).mono fun h => (p.div_of_ne h).symm

/-! ### Even descent

We need the familiar lemma that an even smooth function of a signed
radius extends smoothly in Cartesian coordinates. We give a variant
which uses the same operations for analyticity and uniform smoothness
of families. The key formula, writing `s = xω₁ + yω₂`, is
\[
  f(\sqrt{x^2+y^2}) = \mathop{\mathrm{avg}}_{ω∈S²} (f(s) + s f'(s)).
\]

For convenience we give a direct proof with interval integrals.
-/

open Real (sin cos)
open scoped Real

lemma deriv_integral {f : ℝ × ℝ → F} {u l r : ℝ} (lr : l ≤ r)
    (hf : ∀ t ∈ Icc l r, ContDiffAt ℝ 1 f (u,t)) :
    deriv (fun z => ∫ t in l..r, f (z,t)) u =
      ∫ t in l..r, deriv (fun z => f (z,t)) u := by
  simp only [intervalIntegral.integral_of_le lr, ← integral_Icc_eq_integral_Ioc]
  exact (hasDerivAt_setIntegral_compact isCompact_Icc hf).deriv

namespace fan

private lemma ct_deriv {f : ℝ × ℝ → F} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    Continuous (fun t => deriv (fun x => f (x,t)) r) :=
  ((ContDiff.fderiv (f := fun t x => f (x,t)) (hf.comp (contDiff_snd.prodMk contDiff_fst))
    contDiff_const (show (0:ℕ∞ω)+1 ≤ 1 by simp)).continuous.clm_apply continuous_const)

variable [CompleteSpace F]

private lemma integral_deriv_zero {f : ℝ → F} (hf : ContDiff ℝ 1 f) (h : f π = f 0) :
    (∫ t in (0:ℝ)..π, deriv f t) = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub (fun _ _ => hf.differentiable one_ne_zero _)
      (hf.continuous_deriv_one.intervalIntegrable _ _), h, sub_self]

private lemma conserve {A B C : (ℝ × ℝ) × ℝ → F}
    (ha : ContDiff ℝ 1 A) (hb : ContDiff ℝ 1 B) (hc : ContDiff ℝ 1 C)
    (hd : ∀ x y z, deriv (fun t => A ((t,y),z)) x - deriv (fun t => B ((x,t),z)) y =
      deriv (fun t => C ((x,y),t)) z)
    (b : ∀ x z, B ((x,π),z) = B ((x,0),z)) (c : ∀ x y, C ((x,y),π) = C ((x,y),0))
    (s : ℝ) :
    (∫ y in (0:ℝ)..π, ∫ z in (0:ℝ)..π, A ((s,y),z)) =
      ∫ y in (0:ℝ)..π, ∫ z in (0:ℝ)..π, A ((0,y),z) := by
  let a (p : ℝ × ℝ) := ∫ z in (0:ℝ)..π, A (p,z)
  have h (p) : ContDiffAt ℝ 1 a p := cd_integral Real.pi_pos.le fun _ _ => ha.contDiffAt
  refine is_const_of_deriv_eq_zero (f := fun x => ∫ y in (0:ℝ)..π, a (x,y))
    (fun x => (cd_integral Real.pi_pos.le (fun _ _ => h _)).differentiableAt one_ne_zero)
    (fun x => ?_) s 0
  let β y := ∫ z in (0:ℝ)..π, B ((x,y),z)
  have hx : ContDiff ℝ 1 (fun p : ℝ × ℝ => B ((x,p.1),p.2)) :=
    hb.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hβ : ContDiff ℝ 1 β := contDiff_iff_contDiffAt.mpr fun y =>
    cd_integral Real.pi_pos.le fun _ _ => hx.contDiffAt
  rw [deriv_integral Real.pi_pos.le (fun _ _ => h _),
    ← integral_deriv_zero hβ (by simp only [β, b])]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hy : ContDiff ℝ 1 (fun p : ℝ × ℝ => A ((p.1,y),p.2)) :=
    ha.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  rw [deriv_integral Real.pi_pos.le (fun _ _ => hy.contDiffAt),
    deriv_integral Real.pi_pos.le (fun _ _ => hx.contDiffAt),
    ← sub_eq_zero, ← intervalIntegral.integral_sub
      ((ct_deriv hy x).intervalIntegrable _ _) ((ct_deriv hx y).intervalIntegrable _ _)]
  simp only [hd]
  exact integral_deriv_zero (hc.comp (contDiff_const.prodMk contDiff_id)) (c x y)

private lemma iso {r : ℝ} {h : ℝ → F} (hr : 0 ≤ r)
    (hh : ∀ t : ℝ, |t| ≤ 2*r → ContDiffAt ℝ 1 h t) (s : ℝ) :
    (∫ y in (0:ℝ)..π, ∫ z in (0:ℝ)..π,
      sin y • h (r * (cos s * cos y + sin s * sin y * cos z))) =
      π • (∫ y in (0:ℝ)..π, sin y • h (r * cos y)) := by
  let w (p : (ℝ × ℝ) × ℝ) := r * (cos p.1.1 * cos p.1.2 + sin p.1.1 * sin p.1.2 * cos p.2)
  have hw p : ContDiffAt ℝ 1 h (w p) := by
    apply hh
    unfold w
    rw [mul_comm 2 r, abs_mul, abs_of_nonneg hr]
    refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) hr
    simp only [abs_mul]
    rw [show (2:ℝ) = 1 + 1 by norm_num]
    exact add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _))
      ((mul_le_of_le_one_left
        (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_sin_le_one _))).trans (Real.abs_cos_le_one _))
  have cd : ContDiff ℝ 1 (fun p => h (w p)) :=
    contDiff_iff_contDiffAt.mpr fun p => (hw p).comp _ (by unfold w; fun_prop)
  refine (conserve (contDiff_fst.snd.sin.smul cd)
    ((contDiff_fst.snd.sin.neg.mul contDiff_snd.cos).smul cd)
    ((contDiff_fst.snd.cos.mul contDiff_snd.sin).smul cd) ?_ (by simp) (by simp) s).trans ?_
  swap
  · rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp [w]
    exact smul_comm ..
  · intro x y z
    let u := r * (-sin x * cos y + cos x * sin y * cos z)
    let v := r * (cos x * -sin y + sin x * cos y * cos z)
    let t := r * (sin x * sin y * -sin z)
    have hu : HasDerivAt (fun x => w ((x,y),z)) u x :=
      (((Real.hasDerivAt_cos x).mul_const (cos y)).add
        (((Real.hasDerivAt_sin x).mul_const (sin y)).mul_const (cos z))).const_mul r
    have hv : HasDerivAt (fun y => w ((x,y),z)) v y :=
      (((Real.hasDerivAt_cos y).const_mul (cos x)).add
        (((Real.hasDerivAt_sin y).const_mul (sin x)).mul_const (cos z))).const_mul r
    have ht : HasDerivAt (fun z => w ((x,y),z)) t z :=
      (((Real.hasDerivAt_cos z).const_mul (sin x * sin y)).const_add (cos x * cos y)).const_mul r
    have dh := ((hw ((x,y),z)).differentiableAt one_ne_zero).hasDerivAt
    erw [((dh.scomp x hu).const_smul (sin y)).deriv,
      (((Real.hasDerivAt_sin y).neg.mul_const (cos z)).smul (dh.scomp y hv)).deriv,
      (((Real.hasDerivAt_sin z).const_mul (cos y)).smul (dh.scomp z ht)).deriv]
    simp only [Function.comp_apply, Pi.neg_apply, smul_smul]
    rw [← sub_sub, ← sub_smul, neg_mul (cos y), neg_smul, sub_neg_eq_add,
      show sin y*u - -sin y*cos z*v = cos y*sin z*t by
        unfold u v t
        linear_combination r * sin x * cos y * sin y * (Real.sin_sq_add_cos_sq z)]

omit [CompleteSpace F] in
lemma polar (x y : ℝ) :
    ∃ α, √(x^2 + y^2) * cos α = x ∧ √(x^2 + y^2) * sin α = y := by
  let z : ℂ := ⟨x,y⟩
  rw [show √(x^2+y^2) = ‖z‖ by simp [Complex.norm_def, Complex.normSq_apply, z, pow_two]]
  exact ⟨_, z.norm_mul_cos_arg, z.norm_mul_sin_arg⟩

lemma formula (x y : ℝ) {f h : ℝ → F}
    (hf : ∀ t : ℝ, |t| ≤ 2*√(x^2+y^2) →
      ContDiffAt ℝ 1 h t ∧ ∃ d, HasDerivAt f d t ∧ h t = f t + t • d)
    (he : f (-√(x^2+y^2)) = f √(x^2+y^2)) :
    (2*π)⁻¹ • (∫ t in (0:ℝ)..π, ∫ u in (0:ℝ)..π,
      sin t • h (x * cos t + y * sin t * cos u)) = f √(x^2+y^2) := by
  obtain ⟨α, hx, hy⟩ := polar x y
  set r := √(x^2+y^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rw [← hx, ← hy]
  simp only [mul_assoc r, ← mul_add]
  rw [iso hr (fun t ht => (hf t ht).1)]
  have aux t : |r * cos t| ≤ 2*r := by
    rw [abs_mul, abs_of_nonneg hr, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((Real.abs_cos_le_one _).trans (by norm_num)) hr
  have hd t : HasDerivAt (fun t => -cos t • f (r * cos t)) (sin t • h (r * cos t)) t := by
    obtain ⟨d, h, eq⟩ := (hf _ (aux t)).2
    rw [eq, smul_add, add_comm]
    have k := (Real.hasDerivAt_cos t).neg.smul (h.scomp t ((Real.hasDerivAt_cos t).const_mul r))
    rw [Pi.neg_apply, smul_smul, show -cos t * (r * -sin t) = sin t * (r * cos t) by ring,
      ← smul_smul, neg_neg] at k
    exact k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · have hk : 2*π ≠ 0 := by positivity
    simp only [Real.cos_pi, Real.cos_zero, mul_neg, mul_one, neg_neg, he, neg_smul,
      one_smul, sub_neg_eq_add]
    rw [← two_smul ℝ, smul_smul π, mul_comm π, inv_smul_smul₀ hk]
  · apply ContinuousOn.intervalIntegrable
    intro t _
    exact ((Real.continuous_sin.continuousAt).smul
      ((hf _ (aux t)).1.continuousAt.comp (f := fun t => r * cos t) (continuousAt_const.mul
        Real.continuous_cos.continuousAt))).continuousWithinAt

end fan

lemma Weave.even [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X Y : E → ℝ} {f : Hy (Run → ℝ × E → F)}
    (hf : Weave P c f (√(X a^2 + Y a^2), a))
    (hX : ContDiffAt ℝ ω X a) (hY : ContDiffAt ℝ ω Y a)
    (he : X a = 0 → Y a = 0 → ∀ i, ∀ t : Hy ℝ, ∀ z : Hy E, t ≈ₛ 0 → z ≈ₛ a →
      Ev (f i (-t,z) = f i (t,z))) :
    Weave P c (fun i z => f i (√(X z^2 + Y z^2), z)) a := by
  by_cases ha : X a^2 + Y a^2 = 0
  swap
  · exact hf.comp (analytic ((((hX.pow 2).add (hY.pow 2)).sqrt ha).prodMk contDiffAt_id))
      .self
  have hx : X a = 0 := by nlinarith
  have hy : Y a = 0 := by nlinarith
  rw [ha, Real.sqrt_zero] at hf
  let g : Hy (Run → ℝ × E → F) :=
    fun i z => f i z + z.1 • _root_.fderiv ℝ (f i) z (1,0)
  have hg : Weave P c g (0,a) :=
    hf.add ((analytic contDiffAt_fst).smul (hf.fderiv.app (const (.const _))))
  let w (p : (E × ℝ) × ℝ) := (X p.1.1 * cos p.1.2 + Y p.1.1 * sin p.1.2 * cos p.2, p.1.1)
  have wo t u : ContDiffAt ℝ ω w ((a,t),u) :=
    (((hX.comp _ contDiffAt_fst.fst).mul contDiffAt_fst.snd.cos).add
      (((hY.comp _ contDiffAt_fst.fst).mul contDiffAt_fst.snd.sin).mul contDiffAt_snd.cos)
    ).prodMk contDiffAt_fst.fst
  refine ((const (.const ‖(2*π)⁻¹‖)).smul (integral Real.pi_pos.le fun t _ =>
    integral Real.pi_pos.le fun u _ => (analytic contDiffAt_fst.snd.sin).smul
      (hg.comp (analytic (wo t u)) (by simp [w, hx, hy]; exact .self)))).congr ?_
  intro i z hz
  let r (z) := √(X z^2 + Y z^2)
  have hr : r z ≈ₛ 0 := by
    simpa only [Pi.add_apply, Pi.pow_apply, ha, Real.sqrt_zero] using
      hz.map (((hX.continuousAt.pow 2).add (hY.continuousAt.pow 2)).sqrt)
  have hc : Ev (∀ t : ℝ, |t| ≤ 2*r z →
      DifferentiableAt ℝ (f i) (t,z) ∧ ContDiffAt ℝ (sheen P) (g i) (t,z)) := by
    rw [ev_forall]
    intro t
    rw [ev_imp]
    intro ht
    have bt : t ≈ₛ 0 := blur_zero.mpr
      ((Bound.of_at 2 (ht.mono fun h => h.trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))).trans_strict
          (blur_zero.mp hr))
    exact ((hf.leg i).diff (bt.pair hz)).and ((hg.leg i).cd (bt.pair hz))
  filter_upwards [hc, he hx hy i _ _ hr hz] with _ hc he
  refine fan.formula (f := fun t => f i (t,z)) (h := fun t => g i (t,z)) _ _ ?_ he
  intro t ht
  obtain ⟨hd, hc⟩ := hc t ht
  exact ⟨(hc.of_le (le_trans (by simp) sheen_ge)).comp t
          (contDiffAt_id.prodMk contDiffAt_const),
    _, hd.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_left t (z : E)).hasDerivAt, rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
