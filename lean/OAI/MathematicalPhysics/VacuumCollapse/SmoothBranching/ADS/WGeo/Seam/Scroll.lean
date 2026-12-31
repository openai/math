module

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.CutProof.Cross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.SeamSteps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.SeamAPI

/-!
# Estimates on the long yard, in rows

Here and below time increases toward the past (see `Yard`, ADS Y setup).

To handle the long pieces of cylinder, read an object as a "scroll" of
successive time-translates. Thus we can work at bounded coordinates on
each row. `Says` packages comparison in smooth norms to a standard model,
and also a **better** comparison row to row at spacing two. The estimates
are local around a standard point (read on any row) and stable under
smooth operations including differentiation, division across a hypersurface
and changes of coordinates.

Here are tools for working locally and for checking global estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open scoped Ultra.Auction

open _root_.Set _root_.Filter Matrix Ultra
open CutProof (near_of_tiny near_segment near_germ)
open scoped Real Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable [Request] [Design] [Scene]

/-- Polynomial losses at scale d. -/
def coin : Budget := Budget.poly 0 d⁻¹

private lemma coin_big : Huge 0 d⁻¹ := by
  intro x hx
  obtain ⟨a, h⟩ := std_zero_iff.mp hx
  price [h]

lemma coin_iff {x y : Hy ℝ} :
    x ≲[coin] y ↔ ∃ b : ℝ, Ev (|x| ≤ |y| * d ^ (-b)) := by
  rw [coin, coin_big.bound_poly_iff]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨a, he⟩ := std_zero_iff.mp hb
    exact ⟨a, by price [he, h]⟩
  · rintro ⟨b, h⟩
    exact ⟨b, .const _, by price [h]⟩

lemma coin_D : d ≐[coin] 1 := by
  have h : d⁻¹ ≐[coin] 1 := coin_big.same_poly
  price [h]

attribute [scoped price_rule coin] coin_D

section

variable [Sparse]

lemma coin_M : M ≺[coin] 1 := by
  intro h
  obtain ⟨_, he⟩ := coin_iff.mp h
  price [he]

attribute [scoped price_rule coin] coin_M

lemma spray_small : √M ≺[coin] 1 := by price []

end

lemma uniform_coin {X : Type} [Nonempty X] (p : Hy (X → Prop)) (f : Hy (X → ℝ)) {a : Hy ℝ}
    (ha : Ev (0 ≤ a)) (h : ∀ x : Hy X, Ev (p x) → f x ≲[coin] a) :
    ∃ b : ℝ, Ev (∀ x, p x → |f x| ≤ a * d ^ (-b)) := by
  obtain ⟨C, hC, -, e⟩ := coin.uniform p f (fun _ => a) h
  obtain ⟨b, hb⟩ := coin_iff.mp (coin.bound_one.mpr hC)
  refine ⟨b, ((e.and ha).and hb).mono ?_⟩
  rintro i ⟨⟨e, ha⟩, hb⟩ x hx
  rw [abs_one, one_mul] at hb
  calc
    _ ≤ _ := e x hx
    _ ≤ _ := by
      rw [abs_of_nonneg ha, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) ha

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth comparison with a fixed model, at a point. The index `j`
ranges over rows (typically corresponding to marks); in addition to
the square-root gain against the model we record a stronger estimate in
the comparison of two rows two steps apart. -/
structure Says (x₀ : E) (f₀ : E → F) (f : Hy (ℤ → E → F)) : Prop where
  smooth : ContDiffAt ℝ ∞ f₀ x₀
  cd (j : Hy ℤ) {x : Hy E} (hx : Near (𝓝 x₀) x) : Ev (ContDiffAt ℝ ∞ (f j) x)
  pair (j : Hy ℤ) {x : Hy E} (hx : Near (𝓝 x₀) x) (k) :
    PairAt coin k √M (f j) f₀ x x
  echo (j : Hy ℤ) {x : Hy E} (hx : Near (𝓝 x₀) x) {r : ℝ} (hr : r ∈ Ioo 0 1.4) (k) :
    PairAt coin k (M ^ r) (f (j + 2)) (f j) x x

variable {x₀ : E} {f₀ : E → F} {f : Hy (ℤ → E → F)} {x : Hy E}

namespace Says
open Ultra.Extensions

lemma jet (h : Says x₀ f₀ f) (j : Hy ℤ) (hx : Near (𝓝 x₀) x) :
    AllJetAt coin √M (f j - f₀) x :=
  fun _ => (h.pair j hx _).sub_jet

lemma val (h : Says x₀ f₀ f) (j : Hy ℤ) (hx : Near (𝓝 x₀) x) :
    ‖f j x - f₀ x‖ ≲[coin] √M :=
  (h.pair j hx 0).val

lemma near [Sparse] (h : Says x₀ f₀ f) (j : Hy ℤ) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (f₀ x₀)) (f j x) :=
  near_of_tiny (b := coin) (hx.map_nhds h.smooth.continuousAt) (by price [h.val j hx])

lemma fixed (hc : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ ∞ f₀ y) :
    Says x₀ f₀ (fun _ => f₀) where
  smooth := hc.self_of_nhds
  cd _ {_} hx := hx.tendsto.eventually hc
  pair _ {_} hx _ := .refl (.of_near (hc.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)) hx)
  echo _ {_} hx {_} _ _ := .refl (.of_near (hc.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)) hx)

lemma standard (hc : ContDiff ℝ ∞ f₀) : Says x₀ f₀ (fun _ => f₀) :=
  fixed (.of_forall fun _ => hc.contDiffAt)

protected lemma id : Says x₀ id (fun _ => id) :=
  standard contDiff_id

lemma const (v : F) : Says x₀ (fun _ => v) (fun _ _ => v) :=
  standard contDiff_const

lemma germ {g : Hy (ℤ → E → F)} {g₀ : E → F} (h : Says x₀ f₀ f)
    (e₀ : g₀ =ᶠ[𝓝 x₀] f₀)
    (e : ∀ (j : Hy ℤ) (x : Hy E), Near (𝓝 x₀) x → Ev (g j =ᶠ[𝓝 x] f j)) :
    Says x₀ g₀ g where
  smooth := h.smooth.congr_of_eventuallyEq e₀
  cd j {x} hx := ((h.cd j hx).and (e j x hx)).mono fun p => p.1.congr_of_eventuallyEq p.2
  pair j {x} hx k :=
    (h.pair j hx k).congr (e j x hx) (hx.tendsto.eventually e₀.eventually_nhds)
  echo j {x} hx {_} hr k := (h.echo j hx hr k).congr (e _ x hx) (e j x hx)

lemma via {g : Hy (ℤ → E → F)} {g₀ : E → F} (h : Says x₀ f₀ f)
    (e₀ : g₀ =ᶠ[𝓝 x₀] f₀)
    (e : ∀ (j : Hy ℤ) (x : Hy E), Near (𝓝 x₀) x → Ev (g j x = f j x)) :
    Says x₀ g₀ g :=
  h.germ e₀ fun j _ hx => near_germ (P := fun z => g j z = f j z) hx (e j)

lemma change {g₀ : E → F} (h : Says x₀ f₀ f)
    (e₀ : g₀ =ᶠ[𝓝 x₀] f₀) : Says x₀ g₀ f :=
  h.via e₀ fun _ _ _ => .of_forall rfl

lemma as {g : Hy (ℤ → E → F)} (h : Says x₀ f₀ f)
    (e : ∀ (j : Hy ℤ) (x : Hy E), Near (𝓝 x₀) x → Ev (g j x = f j x)) :
    Says x₀ f₀ g :=
  h.via .rfl e

lemma prodMk {g₀ : E → G} {g : Hy (ℤ → E → G)} (h : Says x₀ f₀ f) (hg : Says x₀ g₀ g) :
    Says x₀ (fun x => (f₀ x, g₀ x)) (fun j x => (f j x, g j x)) where
  smooth := h.smooth.prodMk hg.smooth
  cd j {_} hx := ((h.cd j hx).and (hg.cd j hx)).mono fun p => p.1.prodMk p.2
  pair j {_} hx k := (h.pair j hx k).prodMk (hg.pair j hx k)
  echo j {_} hx {_} hr k := (h.echo j hx hr k).prodMk (hg.echo j hx hr k)

protected lemma fderiv (h : Says x₀ f₀ f) :
    Says x₀ (fderiv ℝ f₀) (fun j => fderiv ℝ (f j)) where
  smooth := h.smooth.fderiv_right (by simp)
  cd j {_} hx := (h.cd j hx).mono fun hc => hc.fderiv_right (by simp)
  pair j {_} hx _ := (h.pair j hx _).fderiv
  echo j {_} hx {_} hr _ := (h.echo j hx hr _).fderiv

lemma offset (h : Says x₀ f₀ f) (l : Hy ℤ) :
    Says x₀ f₀ (fun j => f (l + j)) where
  smooth := h.smooth
  cd _ {_} hx := h.cd _ hx
  pair _ {_} hx k := h.pair _ hx k
  echo j {_} hx {_} hr k := by simpa only [add_assoc] using h.echo (l + j) hx hr k

variable [Sparse]

lemma comp {g₀ : F → G} {g : Hy (ℤ → F → G)}
    (hg : Says (f₀ x₀) g₀ g) (h : Says x₀ f₀ f) :
    Says x₀ (fun x => g₀ (f₀ x)) (fun j x => g j (f j x)) where
  smooth := hg.smooth.comp _ h.smooth
  cd j {_} hx := ((hg.cd j (h.near j hx)).and (h.cd j hx)).mono fun p => p.1.comp _ p.2
  pair j {_} hx k := by
    have a := h.pair j hx k
    have hy := h.near j hx
    refine a.comp_left ((hg.pair j hy k).trans (.of_near (hg.smooth.of_le ?_)
      hy (hx.map_nhds h.smooth.continuousAt) a.val))
    exact WithTop.coe_le_coe.mpr le_top
  echo j {_} hx {_} hr k := by
    have a := h.echo j hx hr k
    have hy := h.near (j + 2) hx
    refine a.comp_left ((hg.echo j hy hr k).trans (.of_segment ?_ a.val))
    exact fun z hz => (hg.pair j (near_segment hy (h.near j hx) hz) _).left

lemma post (h : Says x₀ f₀ f) (g : F → G)
    (hc : ∀ᶠ y in 𝓝 (f₀ x₀), ContDiffAt ℝ ∞ g y) :
    Says x₀ (fun x => g (f₀ x)) (fun j x => g (f j x)) :=
  (fixed hc).comp h

lemma map (h : Says x₀ f₀ f) (g : F → G) (hc : ContDiff ℝ ∞ g) :
    Says x₀ (fun x => g (f₀ x)) (fun j x => g (f j x)) :=
  (standard hc).comp h

lemma add {g₀ : E → F} {g : Hy (ℤ → E → F)} (h : Says x₀ f₀ f) (hg : Says x₀ g₀ g) :
    Says x₀ (fun x => f₀ x + g₀ x) (fun j x => f j x + g j x) :=
  (h.prodMk hg).map (fun x => x.1 + x.2) (contDiff_fst.add contDiff_snd)

lemma sub {g₀ : E → F} {g : Hy (ℤ → E → F)} (h : Says x₀ f₀ f) (hg : Says x₀ g₀ g) :
    Says x₀ (fun x => f₀ x - g₀ x) (fun j x => f j x - g j x) :=
  (h.prodMk hg).map (fun x => x.1 - x.2) (contDiff_fst.sub contDiff_snd)

lemma smul {g₀ : E → ℝ} {g : Hy (ℤ → E → ℝ)} (hg : Says x₀ g₀ g) (h : Says x₀ f₀ f) :
    Says x₀ (fun x => g₀ x • f₀ x) (fun j x => g j x • f j x) :=
  (hg.prodMk h).map (fun x => x.1 • x.2) (contDiff_fst.smul contDiff_snd)

/-! ### Introduction -/

lemma of_jet (hc : ContDiffAt ℝ ∞ f₀ x₀)
    (h : ∀ (j : Hy ℤ) (x : Hy E), Near (𝓝 x₀) x →
      Ev (ContDiffAt ℝ ∞ (f j) x) ∧ AllJetAt coin √M (f j - f₀) x ∧
        ∀ r ∈ Ioo (0:ℝ) 1.4, AllJetAt coin (M ^ r) (f (j + 2) - f j) x) :
    Says x₀ f₀ f := by
  have P (j : Hy ℤ) {x : Hy E} (hx : Near (𝓝 x₀) x) (k) :
      PairAt coin k √M (f j) f₀ x x :=
    .of_right (.of_near (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hx)
      spray_small.bound ((h j x hx).2.1 k)
  exact ⟨hc, fun j _ hx => (h j _ hx).1, P, fun j x hx r hr k =>
    .mk_same (P _ hx k).left (P _ hx k).left ((h j x hx).2.2 r hr k)⟩

/-- When introducing a saying, it's enough to have the better estimate
for values (since we only ask any rate below the threshold). -/
lemma intro (hc : ContDiffAt ℝ ∞ f₀ x₀)
    (h : ∀ (j : Hy ℤ) (x : Hy E), Near (𝓝 x₀) x →
      Ev (ContDiffAt ℝ ∞ (f j) x) ∧ AllJetAt coin √M (f j - f₀) x ∧
        ∀ r ∈ Ioo (0:ℝ) 1.4, ‖f (j + 2) x - f j x‖ ≲[coin] M ^ r) :
    Says x₀ f₀ f := by
  refine of_jet hc fun j x hx => ⟨(h j x hx).1, (h j x hx).2.1, fun r hr => ?_⟩
  obtain ⟨s, hrs, hs⟩ := exists_between hr.2
  have hs₀ := hr.1.trans hrs
  have hb (y : Hy E) (hy : Near (𝓝 x₀) y) :
      AllJetAt coin 1 (f (j+2) - f j) y := by
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using!
      (((h (j+2) y hy).2.1.sub (h j y hy).2.1).mono spray_small.bound)
  have ha (y : Hy E) (hy : Near (𝓝 x₀) y) :
      ‖(f (j+2) - f j) y‖ ≲[coin] M ^ s :=
    (h j y hy).2.2 s ⟨hs₀, hs⟩
  refine (AllJetAt.interp (θ := 1-r/s) (A := M ^ s) (B := 1)
    (fun y hy => ha y (near_of_tiny hx hy)) (fun y hy => hb y (near_of_tiny hx hy))
    (sub_pos.mpr ((div_lt_one hs₀).mpr hrs)) (sub_le_self _ (div_pos hr.1 hs₀).le)).mono ?_
  refine .of_ev_eq (.of_forall ?_)
  intro i
  rw [sub_sub_cancel, abs_one, Real.one_rpow, mul_one, abs_of_pos (Real.rpow_pos_of_pos M_pos _),
    ← Real.rpow_mul M_pos.le, mul_div_cancel₀ _ hs₀.ne']

lemma zero (h : ∀ (j : Hy ℤ) (x : Hy E), Near (𝓝 x₀) x →
      Ev (ContDiffAt ℝ ∞ (f j) x) ∧ AllJetAt coin √M (f j) x ∧
        ∀ r ∈ Ioo (0:ℝ) 1.4, ‖f (j + 2) x - f j x‖ ≲[coin] M ^ r) :
    Says x₀ (fun _ => 0) f := by
  change Says x₀ 0 f
  refine intro contDiffAt_const fun j x hx => ?_
  simpa only [sub_zero] using h j x hx

lemma amplitude {u : Hy F} (hu : ‖u‖ ≲[coin] √M) :
    Says x₀ (fun _ => 0) (fun _ _ => u) :=
  zero fun _ _ _ =>
    ⟨.of_forall contDiffAt_const, AllJetAt.const hu, by
      intro _ _
      simp only [sub_self, norm_zero]
      exact .zero⟩

omit [Sparse] in
lemma zero_jet (h : Says x₀ (fun _ => 0) f) (j : Hy ℤ) (hx : Near (𝓝 x₀) x) :
    AllJetAt coin √M (f j) x := by
  have : AllJetAt coin √M (f j - 0) x := h.jet j hx
  simpa only [sub_zero] using this

open MeasureTheory in
lemma integral_zero {g : Hy (ℤ → E × ℝ → F)} {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ t ∈ K, Says (x₀, t) (fun _ => 0) g) :
    Says x₀ (fun _ => 0) (fun j x => ∫ t in K, g j (x, t)) := by
  refine zero fun j x hx => ?_
  have hK' : Ev (IsCompact K) := .of_forall (fun [_] => hK)
  have hc (l : Hy ℤ) : Ev (∀ t ∈ K, ContDiffAt ℝ ∞ (g l) (x, t)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨_, ht₀, hn⟩ := hK.exists_near ht
    exact (h _ ht₀).cd l (hx.prodMk hn)
  refine ⟨(hc j).mono fun hg => contDiffAt_setIntegral_compact hK hg (by simp), ?_, ?_⟩
  · refine (AllJetAt.setIntegral_compact (A := √M) hK' ?_).mono ?_
    · intro t ht
      obtain ⟨_, ht₀, hn⟩ := hK.exists_near ht
      exact (h _ ht₀).zero_jet j (hx.prodMk hn)
    · aprice []
  · intro r hr
    have e : AllJetAt coin (M ^ r) (fun y => ∫ t in K, g (j+2) (y, t) - g j (y, t)) x := by
      refine (AllJetAt.setIntegral_compact (A := M ^ r) hK' ?_).mono ?_
      · intro t ht
        obtain ⟨_, ht₀, hn⟩ := hK.exists_near ht
        exact fun k => ((h _ ht₀).echo j (hx.prodMk hn) hr k).sub_jet
      · aprice []
    refine .trans (.of_ev_eq ?_) (e 0).val
    have hi (l : Hy ℤ) : Ev (IntegrableOn (fun t => g l (x, t)) K) := by
      apply (hc l).mono
      intro i hs
      refine ContinuousOn.integrableOn_compact hK fun t ht => ?_
      exact ((hs t ht).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    filter_upwards [hi (j+2), hi j] with i h₁ h₂
    rw [integral_sub h₁ h₂]

end Says

/-! ## Row cutoffs -/

open Yard (time)
section
omit [Request] [Design] [Scene]

lemma time_add (j k : ℤ) : time (j + k) = time j + time k := by simp [time, add_mul]

def key (t : ℝ) : ℤ := round (t / π)

lemma key_lt (t : ℝ) : |t - time (key t)| < 2 := by
  have h := abs_sub_round (t/π)
  rw [div_sub' Real.pi_ne_zero, mul_comm π, abs_div, abs_of_pos Real.pi_pos,
    div_le_iff₀ Real.pi_pos] at h
  exact h.trans_lt (by linarith only [Real.pi_lt_four])

/-- A cutoff (one to the left). -/
def shutter (a b t : ℝ) : ℝ := Real.smoothTransition ((b - t) / (b - a))

lemma shutter_CD (a b : ℝ) : ContDiff ℝ ∞ (shutter a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma shutter_one {a b t : ℝ} (hab : a < b) (h : t ≤ a) : shutter a b t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by rw [one_mul]; gcongr))

lemma shutter_zero {a b t : ℝ} (hab : a < b) (h : b ≤ t) : shutter a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hab.le))

def hood (t : ℝ) : ℝ := shutter (0.5^2) (0.7^2) (t^2)

lemma hood_one {t : ℝ} (ht : |t| ≤ 0.5) : hood t = 1 :=
  shutter_one (by norm_num) (sq_le_sq.mpr (ht.trans (le_abs_self _)))

lemma hood_zero {t : ℝ} (ht : 0.7 ≤ |t|) : hood t = 0 :=
  shutter_zero (by norm_num) (sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 0.7)]))

lemma hood_CD : ContDiff ℝ ∞ hood := (shutter_CD ..).comp (contDiff_id.pow 2)

/-- Schedule operations near each mark. -/
def schedule (t : ℝ) (a : ℤ → F) : F :=
  hood (t - time (key t)) • a (key t)

/-- Local reading identity, including through the discontinuities in `key`. -/
lemma schedule_eq {t : ℝ} {j : ℤ} (h : |t - time j| ≤ 2) (a : ℤ → F) :
    schedule t a = hood (t - time j) • a j := by
  unfold schedule
  by_cases he : key t = j
  · rw [he]
  have hp : 3 < |time (key t) - time j| := by
    rw [time, time, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos]
    refine Real.pi_gt_three.trans_le (le_mul_of_one_le_left Real.pi_pos.le ?_)
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)
  have hk := key_lt t
  have ha : 3 < |t - time (key t)| + |t - time j| := by
    rw [abs_sub_comm t (time (key t))]
    exact hp.trans_le (abs_sub_le ..)
  rw [hood_zero (by linarith only [ha, h]), hood_zero (by linarith only [ha, hk]),
    zero_smul, zero_smul]

lemma schedule_inner {t : ℝ} {j : ℤ} (h : |t - time j| ≤ 0.5) (a : ℤ → F) :
    schedule t a = a j := by rw [schedule_eq (h.trans (by norm_num)), hood_one h, one_smul]

end

lemma scheduled [Sparse] {t : Hy (ℤ → E → ℝ)} {t₀ : E → ℝ}
    {a : Hy (ℤ → E → ℤ → F)} (ht : Says x₀ t₀ (fun j x => t j x - time j))
    (h : ∀ l, |t₀ x₀ - time l| ≤ 0.7 → Says x₀ (fun _ => 0) (fun j x => a j x (l+j))) :
    Says x₀ (fun _ => 0) (fun j x => schedule (t j x) (a j x)) := by
  let l := key (t₀ x₀)
  have hs : Says x₀ (fun x => t₀ x - time l) (fun j x => t j x - time (l+j)) := by
    apply (ht.sub (Says.const (time l))).as
    exact fun _ _ _ => .of_forall (by intro; rw [time_add]; ring)
  have hb (j : Hy ℤ) (x : Hy E) (hx : Near (𝓝 x₀) x) :
      Near (𝓝 |t₀ x₀ - time l|) |t j x - time (l+j)| :=
    (hs.near j hx).map_nhds continuous_abs.continuousAt
  by_cases hl : |t₀ x₀ - time l| ≤ 0.7
  · apply ((hs.map hood hood_CD).smul (h l hl)).via
    · exact .of_forall fun _ => (smul_zero _).symm
    · exact fun j x hx => ((hb j x hx).ev_lt (.const _) (key_lt _)).mono fun hh => schedule_eq hh.le _
  · apply (Says.const (0:F)).as
    intro j x hx
    filter_upwards [(hb j x hx).mem (Ioo_mem_nhds (not_le.mp hl) (key_lt _))] with i hi
    rw [schedule_eq hi.2.le, hood_zero hi.1.le, zero_smul]

/-! ## Disk estimates -/

def tick (j : ℤ) : V 4 := tx (time j) 0

/-- Recenter domain at a mark. -/
def row {X : Type} (a : V 4 → X) (j : ℤ) (x : V 4) : X := a (tick j + x)

/-- Recenter domain and range at a mark. -/
def lane (a : V 4 → V 4) (j : ℤ) (x : V 4) : V 4 := a (tick j + x) - tick j

def beat {X : Type} [Sub X] (a : V 4 → X) (x : V 4) : X :=
  a (x + tx (2*π) 0) - a x

section
omit [Request] [Design] [Scene]

lemma tick_add (j k : ℤ) : tick (j + k) = tick j + tick k := by
  rw [tick, time_add, tick, tick, ← tx_add, add_zero]

lemma tick_two : tick 2 = tx (2*π) 0 := by norm_num [tick, time]
lemma tick_time (j : ℤ) : tick j 0 = time j := tx_zero ..
lemma tick_sp (j : ℤ) : sp (tick j) = 0 := sp_tx ..

lemma time_row (j : ℤ) (x : V 4) : (tick j + x) 0 = time j + x 0 := by
  rw [Pi.add_apply, tick_time]

lemma sp_row (j : ℤ) (x : V 4) : sp (tick j + x) = sp x := by
  rw [sp_add, tick_sp, zero_add]

lemma z_row (j : ℤ) (x : V 4) : defZ (tick j + x) = defZ x := by
  rw [defZ, sp_row, defZ]

lemma bg_row (j : ℤ) (x : V 4) : bg (tick j + x) = bg x := by
  rw [bg, sp_row, bg]

lemma beat_row {X : Type} [Sub X] (a : V 4 → X) (j : ℤ) :
    row (beat a) j = row a (j+2) - row a j := by
  funext x
  rw [row, beat, Pi.sub_apply, row, row, tick_add, tick_two, add_right_comm]

lemma z_CD : ContDiff ℝ ∞ defZ := ((sph.contDiff_factor ∞).comp contDiff_sp).sub contDiff_const

lemma space_bound {x : V 4} (hz : -0.5 ≤ defZ x) : ‖sp x‖ ≤ 2 := by
  rw [defZ, sph.factor, le_sub_iff_add_le, le_div_iff₀ (sph.one_add_dot_pos _), ← rad_sq] at hz
  exact (norm_le_rad _).trans ((sq_le_sq₀ (rad_nonneg _) (by norm_num)).mp (by linarith))

/-- It suffices to work in bounded row coordinates (and far south). -/
lemma rows (x : Hy (V 4)) :
    Ev (defZ x < -0.5) ∨ ∃ (j : Hy ℤ) (p : V 4) (y : Hy (V 4)),
      Near (𝓝 p) y ∧ @x = fun [UIdx] => tick j + y := by
  by_cases h : Ev (defZ x < -0.5)
  · exact Or.inl h
  let j : Hy ℤ := key (x 0)
  let y : Hy (V 4) := x - tick j
  have hb : Ev (‖y‖ ≤ 2) := by
    apply (ev_not.mpr h).mono
    intro i hi
    rw [← tx_sp y, norm_tx]
    dsimp only [y]
    rw [sp_sub, tick_sp, sub_zero, Pi.sub_apply, tick_time]
    exact max_le (key_lt _).le (space_bound (not_lt.mp hi))
  obtain ⟨p, hy⟩ := exists_near_of_norm_le hb
  exact Or.inr ⟨j, p, y, hy, by simp only [y, add_sub_cancel]⟩

lemma cd_of_row {n : ℕ∞ω} {a : V 4 → F} {j : ℤ} {x : V 4}
    (h : ContDiffAt ℝ n (row a j) x) : ContDiffAt ℝ n a (tick j + x) := by
  let f (p : V 4) := -tick j + p
  have h' : ContDiffAt ℝ n (row a j ∘ f) (tick j + x) :=
    ContDiffAt.comp _ (by simpa only [f, neg_add_cancel_left] using h)
      (contDiffAt_const.add contDiffAt_id)
  rwa [show row a j ∘ f = a by ext; simp [row, f]] at h'

lemma jet_row {b : Budget} {R : Hy ℝ} {a : Hy (V 4 → F)} {j : Hy ℤ} {x : Hy (V 4)} :
    AllJetAt b R (row a j) x ↔ AllJetAt b R a (tick j + x) := by
  refine ⟨fun h => ?_, AllJetAt.comp_add_left _⟩
  have h' : AllJetAt b R (row a j) (-tick j + (tick j + x)) := by
    simpa only [neg_add_cancel_left] using h
  simpa only [row, ← add_assoc, add_neg_cancel, zero_add] using AllJetAt.comp_add_left _ h'

end

/-- Global estimates for perturbations. -/
structure Light (a : Hy (V 4 → F)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ a)
  jet (x : Hy (V 4)) : AllJetAt coin √M a x
  echo (x : Hy (V 4)) {r : ℝ} (hr : r ∈ Ioo 0 1.4) :
    AllJetAt coin (M ^ r) (beat a) x

namespace Light

variable {a : Hy (V 4 → F)}

lemma val (ha : Light a) (x : Hy (V 4)) : ‖a x‖ ≲[coin] √M := (ha.jet x).val

lemma intro
    (h : ∀ x : Hy (V 4), Ev (ContDiffAt ℝ ∞ a x) ∧ AllJetAt coin √M a x ∧
      ∀ r ∈ Ioo (0:ℝ) 1.4, AllJetAt coin (M ^ r) (beat a) x) :
    Light a where
  smooth := by
    simp only [contDiff_iff_contDiffAt, ev_forall]
    exact fun x => (h x).1
  jet x := (h x).2.1
  echo x {_} hr := (h x).2.2 _ hr

lemma of_far {v : Hy F} (hv : ‖v‖ ≲[coin] √M)
    (hs : Ev (∀ x, defZ x < -0.5 → a x = v))
    (h : ∀ x, Says x (fun _ => 0) (row a)) : Light a := by
  refine intro fun x => ?_
  rcases rows @x with hx|⟨j, p, y, hy, e⟩
  · have he : Ev (a =ᶠ[𝓝 x] fun _ => v) := by
      filter_upwards [hs, hx] with i hs hx
      exact (z_CD.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono hs
    refine ⟨he.mono (fun e => contDiffAt_const.congr_of_eventuallyEq e),
      (AllJetAt.const hv).congr he, fun r _ => ?_⟩
    refine (AllJetAt.const (c := 0) (by simp only [norm_zero]; exact .zero)).congr ?_
    filter_upwards [hs, hx] with i hs hx
    filter_upwards [z_CD.continuous.continuousAt.eventually (gt_mem_nhds hx)] with z hz
    rw [beat, ← tick_two, add_comm, hs z hz, hs _ (by rwa [z_row]), sub_self]
  · subst x
    have hp := h p
    refine ⟨(hp.cd j hy).mono fun hg => cd_of_row hg, jet_row.mp (hp.zero_jet j hy), fun r hr => ?_⟩
    refine jet_row.mp ?_
    simp only [beat_row]
    exact fun k => (hp.echo j hy hr k).sub_jet

lemma of_support (hs : Ev (∀ x, defZ x < -0.5 → a x = 0))
    (h : ∀ x, Says x (fun _ => 0) (row a)) : Light a :=
  of_far (by simp only [norm_zero]; exact .zero) hs h

lemma bound (ha : Light a) (k : ℕ) :
    ∃ b : ℝ, Ev (∀ x, jnorm k a x ≤ √M * d ^ (-b)) := by
  obtain ⟨b, hb⟩ := uniform_coin (fun _ => True) (jnorm k a) (.of_forall (Real.sqrt_nonneg M))
    fun x _ => (ha.jet x k).bound
  exact ⟨b, hb.mono fun h x => (le_abs_self _).trans (h x trivial)⟩

variable [Sparse]

lemma small (ha : Light a) (T : Hy ℝ) : Yard.Small a T where
  bound := ha.bound
  delta k := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun _ => ?_
    change Ev (jnorm k (beat a) x ≤ M ^ (1.25 : ℝ))
    price [(ha.echo x (r := 1.3) (by norm_num) k).bound]

lemma rows (ha : Light a) (p : V 4) : Says p (fun _ => 0) (row a) := by
  refine .zero fun j x _ => ⟨ha.smooth.mono fun h =>
    (h.comp (contDiff_const.add contDiff_id)).contDiffAt,
    jet_row.mpr (ha.jet _), fun r hr => ?_⟩
  have h := (jet_row (j := j) (x := x)).mpr (ha.echo _ hr)
  simp only [beat_row] at h
  exact h.val

lemma tiny (ha : Light a) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Ev (∀ x, jnorm k a x ≤ ε) :=
  ev_forall.mpr fun x => by price [(ha.jet x k).bound, hε]

lemma near (ha : Light a) (x : Hy (V 4)) : Near (𝓝 (0:F)) (a x) :=
  near_of_tiny (b := coin) (.const _) (by simp only [sub_zero]; price [ha.val x])

variable {φ : Hy (V 4 → V 4)}

/-- Lane estimate for a perturbation of the identity. -/
lemma lane (h : Light (φ - id)) (p : V 4) : Says p id (Seam.lane φ) := by
  refine ((h.rows p).add Says.id).via (.of_forall fun _ => (zero_add _).symm) ?_
  intro j x _
  exact .of_forall (by intro; simp only [Seam.lane, row, Pi.sub_apply, id_eq]; abel)

lemma of_lane {v : Hy (V 4)} (hv : ‖v‖ ≲[coin] √M)
    (hs : Ev (∀ x, defZ x < -0.5 → φ x = v + x))
    (h : ∀ p, Says p id (Seam.lane φ)) :
    Light (φ - id) := by
  refine of_far hv (hs.mono fun hh x hx => sub_eq_iff_eq_add.mpr (hh x hx)) fun p => ?_
  refine ((h p).sub Says.id).via (.of_forall fun _ => (sub_self _).symm) ?_
  intro j x _
  exact .of_forall (by intro; simp only [Seam.lane, row, Pi.sub_apply, id_eq]; abel)

end Light

/-! ## Coordinate inversion -/

variable [Sparse]

lemma Says.tends (h : Says x₀ f₀ f) (j : Hy ℤ) :
    TendsCAt ∞ uf (fun i => @f i (@j i)) f₀ x₀ := by
  refine TendsCAt.of_near_jet h.smooth fun x hx =>
    ⟨h.cd j hx, fun k hk => near_of_tiny (b := coin) (h.smooth.tendsCAt.near_jet hx hk) ?_⟩
  price [(h.pair j hx k).iter le_rfl]

lemma Says.inv [CompleteSpace E] {a b : Hy (ℤ → E → E)}
    (ha : Says x₀ id a) (hb : Ev (∀ j, ContDiff ℝ ∞ (b j)))
    (hab : Ev (∀ j, Function.LeftInverse (b j) (a j) ∧ Function.RightInverse (b j) (a j))) :
    Says x₀ id b := by
  have hd : (fderiv ℝ id x₀).IsInvertible := by
    rw [fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have ht (j : Hy ℤ) : TendsCAt ∞ uf (fun i => @b i (@j i)) id x₀ :=
    (ha.tends j).inverse (by simp) hd
      ((tendsto_fst.eventually hab).mono (fun _ h => (h _).1 _)) (.of_forall fun _ => rfl)
  have J (j : Hy ℤ) {x : Hy E} (hx : Near (𝓝 x₀) x) : AllJetAt coin 1 (b j) x := by
    intro k
    have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have h := (((ht j).tendsto_jnorm hk).comp hx.index_pair.tendsto).eventually
      (ge_mem_nhds (lt_add_one _))
    exact JetAt.of_bound (.const _) ((hb.mono fun h => ((h _).of_le hk).contDiffAt).and h)
  refine Says.intro contDiffAt_id fun j x hx =>
    ⟨hb.mono fun h => (h _).contDiffAt, ?_, fun r hr => ?_⟩
  · refine ((J j hx).comp_left (ha.jet j ((ht j).near hx))).neg.congr ?_
    exact hab.mono fun h => .of_forall fun y => by
      simp only [Pi.sub_apply, id_eq, (h j).2 y, neg_sub]
  · have hy := (ht j).near hx
    have h := ha.echo j hy hr 0
    have hp : PairAt coin 0 (M ^ r) (b (j+2)) (b (j+2)) (a j (b j x)) (a (j+2) (b j x)) :=
      .of_segment (fun _ hz => J _ (near_segment (ha.near j hy) (ha.near (j+2) hy) hz) _)
        h.symm.val
    refine .trans (.of_ev_eq ?_) hp.val
    exact hab.mono fun h => by rw [(h _).2, (h _).1]

structure Turnable (a b : E → E) : Prop where
  cd : ContDiff ℝ ∞ a
  cd_inv : ContDiff ℝ ∞ b
  left : Function.LeftInverse b a
  right : Function.RightInverse b a

namespace Turnable

open ContinuousLinearEquiv
open scoped NNReal

omit [Request] [Design] [Scene] [Sparse]

private lemma of_homeo [CompleteSpace E] (f : E ≃ₜ E) (hc : ContDiff ℝ ∞ f)
    (hd : ∀ x, (fderiv ℝ f x).IsInvertible) :
    Turnable f (Function.invFun f) := by
  have hr := Function.rightInverse_invFun f.surjective
  have eq : Function.invFun f = f.symm := funext fun x =>
    f.injective ((hr x).trans (f.apply_symm_apply x).symm)
  rw [eq]
  refine ⟨hc, contDiff_iff_contDiffAt.mpr fun x => ?_, f.left_inv, f.right_inv⟩
  obtain ⟨L, hL⟩ := hd (f.symm x)
  have hl : HasFDerivAt f L.toContinuousLinearMap (f.symm x) :=
    hL.symm ▸ (hc.differentiable (by simp) _).hasFDerivAt
  exact f.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ _) hl hc.contDiffAt

lemma near_id [CompleteSpace E] [Nontrivial E] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : E → E, ContDiff ℝ ∞ (a - id) →
      (∀ x, ‖fderiv ℝ (a - id) x‖ ≤ δ) →
      Turnable a (Function.invFun a) := by
  let e := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp (ContinuousLinearEquiv.isOpen.mem_nhds
    (show (e : E →L[ℝ] E).IsInvertible from ⟨e, rfl⟩))
  refine ⟨min (δ/2) (1/2), by positivity, fun a h0 ha => ?_⟩
  have hc : ContDiff ℝ ∞ a := by simpa using h0.add contDiff_id
  have hD (x) : ‖fderiv ℝ a x - e‖ ≤ min (δ/2) (1/2) := by
    specialize ha x
    rw [fderiv_sub (hc.differentiable (by simp) x) differentiableAt_id, fderiv_id] at ha
    exact ha
  have ha' (x) := (hc.differentiable (by simp) x).hasFDerivAt
  have hp : ApproximatesLinearOn a (e : E →L[ℝ] E) univ (1/2) := by
    intro x hx y hy
    refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z _ => (ha' z).hasFDerivWithinAt) (fun z _ => ?_) hy hx
    push_cast
    exact (hD z).trans (min_le_right ..)
  have hd (x) : (fderiv ℝ a x).IsInvertible :=
    h (show dist _ _ < δ by
      rw [dist_eq_norm]
      exact ((hD x).trans (min_le_left ..)).trans_lt (half_lt_self hδ))
  exact of_homeo (hp.toHomeomorph a (.inr (by norm_num [e]))) hc hd

lemma symm {a b : E → E} (h : Turnable a b) : Turnable b a :=
  ⟨h.cd_inv, h.cd, h.right, h.left⟩

lemma comp {a b c d : E → E} (h : Turnable a b) (g : Turnable c d) :
    Turnable (a ∘ c) (d ∘ b) :=
  ⟨h.cd.comp g.cd, g.cd_inv.comp h.cd_inv, h.left.comp g.left, h.right.comp g.right⟩

lemma lanes {a b : V 4 → V 4} (h : Turnable a b) (j : ℤ) :
    Turnable (lane a j) (lane b j) where
  cd := (h.cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  cd_inv := (h.cd_inv.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  left x := by simp only [lane, add_sub_cancel, h.left _, add_sub_cancel_left]
  right x := by simp only [lane, add_sub_cancel, h.right _, add_sub_cancel_left]

end Turnable

lemma Light.turnable {a : Hy (V 4 → V 4)} (ha : Light (a - id)) :
    Ev (Turnable a (Function.invFun a)) := by
  obtain ⟨δ, hδ, h⟩ := Turnable.near_id (E := V 4)
  filter_upwards [ha.smooth, ha.tiny 1 δ hδ] with i hc hd
  exact h _ hc fun x => (fderiv_le_jnorm le_rfl).trans (hd x)

/-! ## Division by z -/

section
omit [Request] [Design] [Scene] [Sparse]
open MeasureTheory

/-- Vector such that `x - z(x) • drift x` lies on the wall (off the axis). -/
def drift (x : V 4) : V 4 :=
  let y := sp x
  tx 0 ((-(1 + rad y ^ 2) / (1 + rad y)) • dir y)

private lemma drift_cd {x : V 4} (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ drift x := by
  let g (y : V 3) := (-(1 + rad y ^ 2) / (1 + rad y)) • dir y
  change ContDiffAt ℝ ∞ (txCLE 3 ∘ fun x => (0, (g ∘ sp) x)) x
  refine (txCLE 3).contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk
    (ContDiffAt.comp _ ?_ contDiff_sp.contDiffAt))
  exact (((contDiffAt_const.add ((contDiffAt_rad hx).pow 2)).neg).div
    (contDiffAt_const.add (contDiffAt_rad hx))
      (add_pos_of_pos_of_nonneg zero_lt_one (rad_nonneg _)).ne').smul (contDiffAt_dir hx)

lemma z_rad (x : V 4) : defZ x = 2 / (1 + rad (sp x) ^ 2) - 1 := by
  rw [defZ, sph.factor, rad_sq]

lemma z_nonaxis {x : V 4} (hx : defZ x = 0) : sp x ≠ 0 := by
  intro h
  rw [z_rad, h, rad_zero] at hx
  norm_num at hx

private lemma drifts {x : V 4} (hx : sp x ≠ 0) : defZ (x - defZ x • drift x) = 0 := by
  have h : defZ x * (-(1 + rad (sp x) ^ 2) / (1 + rad (sp x))) = rad (sp x) - 1 := by
    have := rad_nonneg (sp x)
    rw [z_rad]
    field_simp
    ring
  rw [z_rad, sp_sub, sp_smul, drift]
  simp only [sp_tx, smul_smul, h, sub_smul, rad_smul_dir, one_smul,
    sub_sub_cancel, rad_dir hx]
  norm_num

/-- Quotient by the defining function, using differentiation for the value
at the wall. In use the numerator vanishes there. -/
def seamQuo (a : V 4 → ℝ) (x : V 4) : ℝ :=
  if defZ x = 0 then fderiv ℝ a x (drift x) else a x / defZ x

lemma seamQuo_eq {a : V 4 → ℝ} (h : ∀ x, defZ x = 0 → a x = 0) (x) :
    seamQuo a x * defZ x = a x := by
  by_cases hx : defZ x = 0
  · rw [hx, h x hx, mul_zero]
  rw [seamQuo, ite_eq_right hx, div_mul_cancel₀ _ hx]

private def bridge (x : V 4) (t : ℝ) := (t-1) • (defZ x • drift x) + x

private lemma quotient_formula {a : V 4 → ℝ} (hc : ContDiff ℝ ∞ a)
    (h : ∀ x, defZ x = 0 → a x = 0) {x : V 4} (hx : sp x ≠ 0) :
    seamQuo a x = ∫ t in Icc (0:ℝ) 1, fderiv ℝ a (bridge x t) (drift x) := by
  rw [seamQuo]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split
  · rename_i he
    simp [bridge, he]
  · rename_i he
    rw [div_eq_iff he, ← intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := a ∘ bridge x)]
    · simp only [Function.comp_apply, bridge, sub_self, zero_smul, zero_add, zero_sub,
        neg_smul, one_smul]
      rw [add_comm, ← sub_eq_add_neg, h _ (drifts hx), sub_zero]
    · intro t _
      have hb : HasDerivAt (bridge x) (defZ x • drift x) t := by
        simpa only [one_smul] using!
          (((hasDerivAt_id' t).sub_const 1).smul_const (defZ x • drift x)).add_const x
      rw [mul_comm, ← smul_eq_mul, ← map_smul]
      exact ((hc.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hb
    · refine Continuous.intervalIntegrable
        ((((hc.fderiv_right (m := ∞) (by simp)).continuous.comp ?_).clm_apply
          continuous_const).mul continuous_const) _ _
      exact ((continuous_id.sub continuous_const).smul continuous_const).add continuous_const

lemma fderiv_row (a : V 4 → F) (j : ℤ) (x : V 4) :
    fderiv ℝ (row a j) x = fderiv ℝ a (tick j + x) := fderiv_comp_add_left ..

end

/-- Smooth division by the defining function preserves the estimates. -/
lemma Light.seamQuotient {a : Hy (V 4 → ℝ)} (ha : Light a)
    (hw : Ev (∀ x, defZ x = 0 → a x = 0))
    (hs : Ev (∀ x, defZ x < -0.5 → a x = 0)) :
    Light (seamQuo a) := by
  refine of_support (hs.mono ?_) fun p => ?_
  · intro i h x hx
    rw [seamQuo, ite_eq_right (hx.trans (by norm_num : (-0.5:ℝ) < 0)).ne, h x hx, zero_div]
  by_cases he : defZ p = 0
  · let g : Hy (ℤ → V 4 × ℝ → ℝ) := fun j y =>
      fderiv ℝ (row a j) (bridge y.1 y.2) (drift y.1)
    have hn : ∀ᶠ x in 𝓝 p, sp x ≠ 0 :=
      (contDiff_sp.continuous (n := ∞)).continuousAt.eventually_ne (z_nonaxis he)
    have hg (t : ℝ) : Says (p, t) (fun _ => 0) g := by
      have hd : Says (p, t) (fun y => drift y.1) (fun _ y => drift y.1) :=
        .fixed ((continuous_fst.continuousAt.eventually hn).mono
          fun _ h => (drift_cd h).comp _ contDiffAt_fst)
      have hb : Says (p, t) (Function.uncurry bridge) (fun _ => Function.uncurry bridge) :=
        ((Says.standard (contDiff_snd.sub contDiff_const)).smul
          ((Says.standard (z_CD.comp contDiff_fst)).smul hd)).add (Says.standard contDiff_fst)
      apply (((((ha.rows _).fderiv).comp hb).prodMk hd).map (fun z => z.1 z.2)
        (contDiff_fst.clm_apply contDiff_snd)).change
      simp
    refine (Says.integral_zero (K := Icc 0 1) isCompact_Icc (fun t _ => hg t)).as fun j x hx => ?_
    filter_upwards [ha.smooth, hw, hx.tendsto.eventually hn] with i hc hw hx
    rw [row, quotient_formula hc hw (by rwa [sp_row])]
    congr 1
    ext
    simp only [g, fderiv_row, bridge, z_row, drift, sp_row, add_left_comm]
  · have hn := z_CD.continuous.continuousAt.eventually_ne he
    have hd : Says p (fun x => (defZ x)⁻¹) (fun _ x => (defZ x)⁻¹) :=
      .fixed (hn.mono fun _ h => z_CD.contDiffAt.inv h)
    refine (hd.smul (ha.rows p)).via (.of_forall fun _ => (smul_zero _).symm) fun j x hx => ?_
    exact (hx.tendsto.eventually hn).mono fun _ h => by
      rw [row, seamQuo, z_row, ite_eq_right h, div_eq_inv_mul]; rfl

/-! ## Changing gauge -/

section
omit [Request] [Design] [Scene] [Sparse]

lemma z_zero_iff (x : V 4) : defZ x = 0 ↔ rad (sp x) = 1 := by
  rw [z_rad, sub_eq_zero, div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    exact (sq_eq_sq₀ (rad_nonneg _) zero_le_one).mp (by linarith)
  · intro h
    rw [h]
    norm_num

lemma z_dense : Dense {x | defZ x ≠ 0} := by
  intro x
  by_cases hx : defZ x ≠ 0
  · exact subset_closure hx
  push Not at hx
  have h : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    simpa only [Pi.smul_apply', id_eq, one_smul] using!
      (continuous_id.smul (continuous_const (y := x))).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Ioi 1))
  apply mem_closure_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  show defZ (t • x) ≠ 0
  rw [ne_eq, z_zero_iff, sp_smul, rad_smul, (z_zero_iff _).mp hx, mul_one]
  exact (lt_of_lt_of_le ht (le_abs_self t)).ne'

lemma flip_CD : ContDiff ℝ ∞ Yard.flip := (contDiff_apply ..).tx contDiff_sp.neg

lemma z_flip (x : V 4) : defZ (Yard.flip x) = defZ x := by
  rw [z_rad, Yard.flip, sp_tx, rad_neg, z_rad]

/-- Conformal scale. Intended for pullbacks of representatives. -/
def tint (φ : V 4 → V 4) (x : V 4) : ℝ :=
  (1 + seamQuo (defZ ∘ φ - defZ) x)⁻¹

/-- Exact conditions on a disk map. Use `Dress` when also recording the
actual scale. Off the wall that's determined, and hence it's determined
everywhere by continuity. -/
structure Line (φ ψ : V 4 → V 4) : Prop extends Turnable φ ψ where
  flip (x : V 4) : φ (Yard.flip x) = Yard.flip (φ x)
  wall (x : V 4) : defZ x = 0 → defZ (φ x) = 0

structure Dress (φ ψ : V 4 → V 4) : Prop extends Line φ ψ where
  smooth : ContDiff ℝ ∞ (tint φ)
  pos (x : V 4) : 0 < tint φ x
  ratio (x : V 4) : defZ x = tint φ x * defZ (φ x)
  south : ∃ v : V 4, sp v = 0 ∧ ∀ x, defZ x < -0.22 → φ x = v + x

variable {φ ψ : V 4 → V 4}

lemma Dress.unique (h : Dress φ ψ) {a : V 4 → ℝ} (hc : Continuous a)
    (e : ∀ x, defZ x = a x * defZ (φ x)) : tint φ = a := by
  refine h.smooth.continuous.ext_on z_dense hc fun x hx => ?_
  refine mul_right_cancel₀ ?_ ((h.ratio x).symm.trans (e x))
  intro hn
  exact hx (by rw [e, hn, mul_zero])

lemma Dress.tint_flip (h : Dress φ ψ) (x : V 4) : tint φ (Yard.flip x) = tint φ x := by
  refine congrFun (h.unique (h.smooth.continuous.comp flip_CD.continuous) ?_).symm x
  intro y
  simpa only [Function.comp_apply, h.flip, z_flip] using h.ratio (Yard.flip y)

lemma Dress.tint_comp {φ' ψ' : V 4 → V 4} (h : Dress φ ψ) (g : Dress φ' ψ')
    (hg : Dress (φ ∘ φ') (ψ' ∘ ψ)) (x : V 4) :
    tint (φ ∘ φ') x = tint φ' x * tint φ (φ' x) := by
  refine congrFun (hg.unique
    (g.smooth.continuous.mul (h.smooth.continuous.comp g.cd.continuous)) ?_) x
  intro y
  rw [g.ratio, h.ratio, ← mul_assoc]; rfl

lemma z_add {v : V 4} (hv : sp v = 0) (x : V 4) : defZ (v + x) = defZ x := by
  rw [defZ, sp_add, hv, zero_add, defZ]

lemma Dress.tint_south (h : Dress φ ψ) {x : V 4} (hx : defZ x < -0.22) : tint φ x = 1 := by
  obtain ⟨v, hv, e⟩ := h.south
  refine mul_right_cancel₀ (hx.trans (by norm_num : (-0.22:ℝ) < 0)).ne ?_
  simpa only [one_mul, e x hx, z_add hv] using (h.ratio x).symm

end

/-- A change of gauge, with estimates. -/
structure Gentle (φ ψ : Hy (V 4 → V 4)) : Prop where
  line : Ev (Line φ ψ)
  light : Light (φ - id)
  south : ∃ v : Hy (V 4), ‖v‖ ≲[coin] √M ∧ Ev (sp v = 0 ∧ ∀ x, defZ x < -0.22 → φ x = v + x)

namespace Gentle

variable {φ ψ : Hy (V 4 → V 4)}

lemma intro {v : Hy (V 4)} (hv : ‖v‖ ≲[coin] √M)
    (hs : Ev (sp v = 0 ∧ ∀ x, defZ x < -0.22 → φ x = v + x))
    (hf : Ev (∀ x, φ (Yard.flip x) = Yard.flip (φ x)))
    (hw : Ev (∀ x, defZ x = 0 → defZ (φ x) = 0))
    (h : ∀ p, Says p id (lane φ)) : Gentle φ (Function.invFun φ) := by
  have hl : Light (φ - id) := .of_lane hv
    (hs.mono fun h x hx => h.2 x (hx.trans (by norm_num))) h
  refine ⟨?_, hl, v, hv, hs⟩
  filter_upwards [hl.turnable, hf, hw] with i hh hf hw
  exact ⟨hh, hf, hw⟩

lemma dressed (h : Gentle φ ψ) : Ev (Dress φ ψ) ∧ Light (tint φ - 1) := by
  obtain ⟨v, -, hs⟩ := h.south
  let a : Hy (V 4 → ℝ) := defZ ∘ φ - defZ
  have hw : Ev (∀ x, defZ x = 0 → a x = 0) := by
    exact h.line.mono fun g x hx => sub_eq_zero.mpr ((g.wall x hx).trans hx.symm)
  have ha : Ev (∀ x, defZ x < -0.5 → a x = 0) := by
    refine hs.mono ?_
    intro i g x hx
    rw [show a x = defZ (φ x) - defZ x from rfl, g.2 x (hx.trans (by norm_num)), z_add g.1, sub_self]
  have hl : Light a := by
    refine .of_support ha fun p => ?_
    apply (((h.light.lane p).map defZ z_CD).sub (Says.standard z_CD)).via
      (.of_forall fun _ => (sub_self _).symm)
    intro j x _
    exact .of_forall (by
      intro
      simp only [a, row, Pi.sub_apply, Function.comp_apply, z_row]
      rw [← z_row j (lane φ j x), lane, add_sub_cancel])
  have hd := hl.seamQuotient hw ha
  have he : Ev (Dress φ ψ) := by
    have hp : Ev (∀ x, 0 < 1 + seamQuo a x) :=
      ev_forall.mpr fun x => ((Near.const (1:ℝ)).add (hd.near x)).mem (lt_mem_nhds (by norm_num))
    filter_upwards [h.line, hs, hw, hd.smooth, hp] with i g hs hw hc hp
    refine ⟨g, (contDiff_const.add hc).inv (fun x => (hp x).ne'),
      fun x => inv_pos.mpr (hp x), fun x => ?_, v, hs⟩
    change defZ x = (1 + seamQuo a x)⁻¹ * defZ (φ x)
    rw [eq_inv_mul_iff_mul_eq₀ (hp x).ne', add_mul, one_mul, seamQuo_eq hw]
    exact add_sub_cancel ..
  refine ⟨he, .of_support (he.mono fun g x hx =>
    sub_eq_zero.mpr (g.tint_south (hx.trans (by norm_num)))) fun p => ?_⟩
  apply ((hd.rows p).post (fun y => (1+y)⁻¹ - 1) ?_).change
  · exact .of_forall fun _ => by norm_num
  · have hn : ∀ᶠ y in 𝓝 (0:ℝ), 1+y ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    exact hn.mono fun y hy => ((contDiffAt_const.add contDiffAt_id).inv hy).sub contDiffAt_const

lemma mk_lane {v : Hy (V 4)} (hv : ‖v‖ ≲[coin] √M)
    (hs : Ev (sp v = 0 ∧ ∀ x, defZ x < -0.22 → φ x = v + x))
    (hl : Ev (Line φ ψ)) (h : ∀ p, Says p id (lane φ)) : Gentle φ ψ :=
  ⟨hl, .of_lane hv (hs.mono fun g x hx => g.2 x (hx.trans (by norm_num))) h, v, hv, hs⟩

lemma symm (h : Gentle φ ψ) : Gentle ψ φ := by
  obtain ⟨v, hv, hs⟩ := h.south
  refine mk_lane (v := -v) (by simpa only [norm_neg] using hv) ?_ ?_ ?_
  · filter_upwards [h.line, hs] with i g hs
    have hz : sp (-v) = 0 := by rw [sp_neg, hs.1, neg_zero]
    refine ⟨hz, fun x hx => g.left.injective ?_⟩
    rw [g.right x, hs.2 _ (by rwa [z_add hz]), add_neg_cancel_left]
  · refine h.dressed.1.mono ?_
    intro i g
    refine ⟨g.toTurnable.symm, fun x => g.left.injective ?_, fun x hx => ?_⟩
    · rw [g.right _, g.flip, g.right _]
    · rw [g.ratio, g.right _, hx, mul_zero]
  · intro p
    exact (h.light.lane p).inv
      (h.line.mono fun g j => (g.lanes j).cd_inv)
      (h.line.mono fun g j => ⟨(g.lanes j).left, (g.lanes j).right⟩)

lemma comp {φ' ψ' : Hy (V 4 → V 4)} (h : Gentle φ ψ) (g : Gentle φ' ψ') :
    Gentle (φ ∘ φ') (ψ' ∘ ψ) := by
  obtain ⟨v, hv, hs⟩ := h.south
  obtain ⟨w, hw, gs⟩ := g.south
  refine mk_lane (hv.norm_add hw) ?_ ?_ ?_
  · filter_upwards [hs, gs] with i hs gs
    refine ⟨by rw [sp_add, hs.1, gs.1, zero_add], fun x hx => ?_⟩
    rw [Function.comp_apply, gs.2 x hx, hs.2 _ (by rwa [z_add gs.1]), add_assoc]
  · filter_upwards [h.line, g.line] with i a b
    exact ⟨a.toTurnable.comp b.toTurnable, fun x => by
      rw [Function.comp_apply, b.flip, a.flip, Function.comp_apply],
      fun x hx => a.wall _ (b.wall x hx)⟩
  · intro p
    refine ((h.light.lane p).comp (g.light.lane p)).as fun _ _ _ => .of_forall ?_
    intro
    simp only [lane, Function.comp_apply, add_sub_cancel]

end Gentle

end

/-!
# Preparing and transforming disk metrics

Small smooth scrolls; more particularly, metrics that are also regular
through reflection. Stability under gauge transformations and reversal.
See Yard.
-/

open _root_.Set _root_.Filter Matrix Ultra DiskChart
open scoped Real Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Unit wall conormal -/

def Normal (g : Rep) : Prop :=
  ∀ x, defZ x = 0 → bil (g x)⁻¹ (Yard.dz x) (Yard.dz x) = 1

def Parity (g : Rep) : Prop :=
  ∀ x, pull (g (Yard.flip x)) (-eta 4) = g x

lemma ip_pull (g : Mat 4 4) {A : Mat 4 4} (hA : A.det ≠ 0) (u v : V 4) :
    bil (pull g A)⁻¹ (Aᵀ *ᵥ u) (Aᵀ *ᵥ v) = bil g⁻¹ u v := by
  have ha := isUnit_iff_ne_zero.mpr hA
  unfold pull bil
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul _ (by rwa [det_transpose]), Matrix.mul_one,
    ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, vecMul_vecMul,
    mul_nonsing_inv _ ha, vecMul_one]

lemma dz_dot (x v : V 4) : fderiv ℝ defZ x v = Yard.dz x ⬝ᵥ v := by
  rw [dotProduct_comm]
  conv_lhs =>
    rw [← (Pi.basisFun ℝ (Fin 4)).sum_repr v, map_sum]
    simp only [map_smul, Pi.basisFun_repr, Pi.basisFun_apply]
  rfl

section

variable {g : Rep} {φ ψ : V 4 → V 4} {a : V 4 → ℝ}

lemma Turnable.det (h : Turnable φ ψ) (x : V 4) : (jacmat φ x).det ≠ 0 := by
  refine det_ne_zero_of_left_inverse (B := jacmat ψ (φ x)) ?_
  rw [← jacmat_comp (h.cd_inv.differentiable (by decide) _) (h.cd.differentiable (by decide) _),
    show ψ ∘ φ = id from funext h.left, jacmat_id]

lemma Normal.act (hg : Normal g) (h : Turnable φ ψ)
    (ha : ContDiff ℝ ∞ a) (hp : ∀ x, 0 < a x)
    (e : ∀ x, defZ x = a x * defZ (φ x)) :
    Normal (diskPull φ (fun x => a x ^ 2) g) := by
  intro x hx
  have hz := (mul_eq_zero.mp ((e x).symm.trans hx)).resolve_left (hp x).ne'
  let A := a x • jacmat φ x
  have d : Yard.dz x = Aᵀ *ᵥ Yard.dz (φ x) := by
    funext i
    have hφ := h.cd.differentiable (by decide) x
    have hZ := z_CD.differentiable (by decide) (φ x)
    change pd i defZ x = _
    conv_lhs =>
      rw [show defZ = a * (defZ ∘ φ) from funext e,
        pd_mul (ha.differentiable (by decide) _) (hZ.comp x hφ),
        pd_comp hZ hφ, Function.comp_apply, hz, mul_zero, zero_add,
        dz_dot, dotProduct_comm]
    rw [show Aᵀ = a x • (jacmat φ x)ᵀ from transpose_smul .., smul_mulVec]
    rfl
  have p : pull (g (φ x)) A = diskPull φ (fun x => a x ^ 2) g x := by
    simp only [diskPull, pull, A, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, sq]
  have hA : A.det ≠ 0 := by
    unfold A
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (hp x).ne') (h.det _)
  rw [d, ← p, ip_pull _ hA, hg _ hz]

lemma flip_vec (x : V 4) : Yard.flip x = -Canvas.timeFlip x := by
  rw [← tx_sp (-Canvas.timeFlip x), Pi.neg_apply, Canvas.timeFlip_coord,
    neg_neg, sp_neg, Canvas.sp_timeFlip]
  rfl

lemma flip_mulVec (x : V 4) : (-eta 4) *ᵥ x = Yard.flip x := by
  rw [neg_mulVec, flip_vec]; rfl

lemma jac_flip (x : V 4) : jacmat Yard.flip x = -eta 4 := by
  rw [show Yard.flip = -Canvas.timeFlip from funext flip_vec, ← jacmat_timeFlip x]
  simp only [jacmat, pd_neg]
  rfl

lemma pull_flip (hf : ∀ x, φ (Yard.flip x) = Yard.flip (φ x))
    {x : V 4} (h : DifferentiableAt ℝ φ x) (h' : DifferentiableAt ℝ φ (Yard.flip x))
    (hg : pull (g (Yard.flip (φ x))) (-eta 4) = g (φ x)) :
    pull (pull (g (φ (Yard.flip x))) (jacmat φ (Yard.flip x))) (-eta 4) =
      pull (g (φ x)) (jacmat φ x) := by
  have hd := flip_CD.differentiable (by decide)
  rw [DiskChart.pull_pull, ← jac_flip x, ← jacmat_comp h' (hd _),
    show φ ∘ Yard.flip = Yard.flip ∘ φ from funext hf,
    jacmat_comp (hd _) h, jac_flip, hf, ← DiskChart.pull_pull, hg]

lemma pull_scale (c : ℝ) (G A : Mat 4 4) : pull (c • G) A = c • pull G A := by
  rw [pull, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma Parity.act (hg : Parity g) (hc : ContDiff ℝ ∞ φ)
    (hf : ∀ x, φ (Yard.flip x) = Yard.flip (φ x)) (ha : ∀ x, a (Yard.flip x) = a x) :
    Parity (diskPull φ a g) := by
  intro x
  have hd := hc.differentiable (by decide)
  rw [diskPull, ha, pull_scale, pull_flip hf (hd x) (hd _) (hg (φ x))]
  rfl

end

/-! ## Quiet scrolls -/

structure Modes (g : Rep) : Prop where
  symm : ∀ x, (g x).IsSymm
  parity : Parity g
  south : ∀ x, defZ x < -0.3 → g x = bg x

variable [Request] [Design] [Scene]

structure Calm (g : Hy Rep) : Prop where
  modes : Ev (Modes g)
  light : Light (g - bg)

structure Ready (g : Hy Rep) : Prop extends Calm g where
  normal : Ev (Normal g)
  even : Ev (EvenDisk g)

variable [Sparse]
variable {g : Hy Rep}

namespace Calm

lemma make (hm : Ev (Modes g)) (hs : ∀ p, Says p bg (row g)) : Calm g := by
  refine ⟨hm, Light.of_support ?_ fun p => ?_⟩
  · filter_upwards [hm] with i hm x hx
    exact sub_eq_zero.mpr (hm.south x (hx.trans (by norm_num)))
  · refine ((hs p).sub (.standard cd_bg)).via (by simp) ?_
    exact fun _ _ _ => .of_forall (by simp [row,bg_row])

lemma read (h : Calm g) (p : V 4) : Says p bg (row g) := by
  refine ((h.light.rows p).add (.standard cd_bg)).via (by simp) ?_
  exact fun _ _ _ => .of_forall (by simp [row,bg_row])

variable [DoubleTheory]

lemma nice (h : Calm g) : Ev (Yard.Nice g) := by
  obtain ⟨δ,hd,H⟩ := yard_nice
  filter_upwards [h.modes, h.light.smooth, h.light.tiny 0 δ hd] with i hm hc hs
  have cg : ContDiff ℝ ∞ g := by simpa only [Pi.sub_apply,sub_add_cancel] using hc.add cd_bg
  exact H g cg hm.symm hm.parity (fun x hx => hm.south x (hx.trans_lt (by norm_num)))
    (fun x => (norm_le_jnorm 0 (g - bg) x).trans (hs x))

lemma close (h : Calm g) (T : Hy ℝ) : Yard.Close g T :=
  Yard.Close.of_disk h.nice (h.light.small T)

lemma det (h : Calm g) : Ev (∀ x, (g x).det ≠ 0) :=
  h.nice.mono fun h x => det_sliced (h.sliced x)

end Calm

namespace Ready

open Ray

variable [DoubleTheory] (h : Ready g)
include h

lemma ray : Close (doubled g) := (h.close 0).ray h.even

omit [Sparse] in
lemma opposite : Ev (∀ p, doubled g (ESU.opposite p) = doubled g p) := by
  filter_upwards [h.modes,h.even] with i hm he
  exact doubled_opposite (fun x _ => hm.parity x) he.cm.continuous

lemma bounds (k : ℕ) : ∃ ε : Hy ℝ, ε ≲[coin] √M ∧
    Ev (Mild (doubled g) ε ∧ Cover (doubled g - empty) k ε) := by
  obtain ⟨a,ha⟩ := h.light.bound 2
  obtain ⟨b,hb⟩ := h.light.bound k
  obtain ⟨C,hC⟩ := DoubleTheory.bounds 2
  obtain ⟨K,hK⟩ := DoubleTheory.bounds k
  refine ⟨max (C*(√M*d^(-a))) (K*(√M*d^(-b))), by price [], ?_⟩
  filter_upwards [ha,hb,h.even,h.ray.good] with i ha hb he hg
  refine ⟨(show Mild _ _ from ⟨hg,hC.small le_rfl he (fun x _ => ha x)⟩).mono
    (le_max_left ..), ?_⟩
  rw [← doubled_sub_bg]
  exact (hK.cover (he.sub even_bg) (fun x _ => hb x)).mono (le_max_right ..)

lemma mild {δ : ℝ} (hd : 0 < δ) : Ev (Mild (doubled g) δ) := by
  obtain ⟨ε,he,hg⟩ := h.bounds 0
  exact (hg.and (show Ev (ε ≤ δ) by price [he,hd])).mono fun p => p.1.1.mono p.2

end Ready

lemma Says.jac {x : V 4} {f₀ : V 4 → V 4} {f : Hy (ℤ → V 4 → V 4)}
    (h : Says x f₀ f) :
    Says x (jacmat f₀) (fun j => jacmat (f j)) :=
  h.fderiv.map (fun A => of (fun i j => A (Pi.single j 1) i))
    (contDiff_matrix.mpr fun i _ =>
      (contDiff_apply ℝ ℝ i).comp (contDiff_id.clm_apply contDiff_const))

lemma Says.pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f₀ g₀ : E → Mat 4 4} {f g : Hy (ℤ → E → Mat 4 4)}
    (h : Says x f₀ f) (k : Says x g₀ g) :
    Says x (fun y => SmoothBranching.pull (f₀ y) (g₀ y)) (fun j y => SmoothBranching.pull (f j y) (g j y)) :=
  (h.prodMk k).map (fun p => SmoothBranching.pull p.1 p.2)
    ((contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd)

/-! ## Action by small gauges -/

/-- Also regular on reflection. -/
structure Change (φ ψ : Hy (V 4 → V 4)) : Prop extends Gentle φ ψ where
  even : Ev (EvenMap φ)

section

omit [Request] [Design] [Scene] [Sparse]

def get (φ : V 4 → V 4) (g : Rep) : Rep :=
  diskPull φ (fun x => tint φ x ^ 2) g

lemma jac_lane (φ : V 4 → V 4) (j : ℤ) (x : V 4) :
    jacmat (lane φ j) x = jacmat φ (tick j + x) := by
  unfold lane jacmat pd
  rw [fderiv_sub_const]
  rw [fderiv_comp_add_left]

lemma jac_one {φ : V 4 → V 4} {x v : V 4} (e : φ =ᶠ[𝓝 x] (fun y => v + y)) :
    jacmat φ x = 1 := by
  rw [← jacmat_id (z := x)]
  unfold jacmat pd
  rw [e.fderiv_eq, fderiv_const_add]
  rfl

namespace Dress

variable {φ ψ : V 4 → V 4}

lemma side (h : Dress φ ψ) : SideMap φ :=
  SideMap.of_ratio h.cd (fun x _ => h.pos x) (fun x _ => h.ratio x)

lemma modes (h : Dress φ ψ) {g : Rep} (hm : Modes g) :
    Modes (get φ g) where
  symm _ := (DiskChart.pull_symm _ _ (hm.symm _)).smul _
  parity := hm.parity.act h.cd h.flip (fun _ => congrArg (· ^ 2) (h.tint_flip _))
  south x hx := by
    obtain ⟨v, hv, he⟩ := h.south
    have hx' := hx.trans (by norm_num : (-0.3:ℝ) < -0.22)
    have e : φ =ᶠ[𝓝 x] (fun y => v + y) := by
      filter_upwards [z_CD.continuous.continuousAt.eventually (gt_mem_nhds hx')] with y using he y
    rw [get, diskPull, h.tint_south hx', one_pow, one_smul, jac_one e, DiskChart.pull_one,
      he x hx', hm.south _ (by rwa [z_add hv])]
    simp only [bg, sp_add, hv, zero_add]

lemma nested (h : Dress φ ψ) {φ' ψ' : V 4 → V 4} (h' : Dress φ' ψ')
    (h₂ : Dress (φ ∘ φ') (ψ' ∘ ψ)) (g : Rep) :
    get φ' (get φ g) = get (φ ∘ φ') g := by
  funext x
  simp only [get, diskPull]
  rw [pull_scale, smul_smul, DiskChart.pull_pull, h.tint_comp h' h₂,
    jacmat_comp (h.cd.differentiable (by decide) _) (h'.cd.differentiable (by decide) _),
    mul_pow]
  rfl

end Dress

end

variable {φ ψ : Hy (V 4 → V 4)}

lemma Gentle.tint_read (h : Gentle φ ψ) (p : V 4) :
    Says p (fun _ => 1) (row (tint φ)) := by
  refine ((h.dressed.2.rows p).add (.const 1)).via (by simp) ?_
  exact fun _ _ _ => .of_forall (by simp [row])

lemma Gentle.jac_read (h : Gentle φ ψ) (p : V 4) :
    Says p (fun _ => 1) (row (jacmat φ)) := by
  refine (h.light.lane p).jac.via (.of_forall fun _ => jacmat_id.symm) ?_
  exact fun _ _ _ => .of_forall (jac_lane ..).symm

lemma Gentle.on {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Gentle φ ψ) {f : Hy (V 4 → F)} {f₀ : V 4 → F} {p : V 4}
    (hs : Says p f₀ (row f)) :
    Says p f₀ (row (f ∘ φ)) :=
  (hs.comp (h.light.lane p)).as fun _ _ _ => .of_forall (by simp [row,lane])

lemma Calm.gauge (hg : Calm g) (h : Gentle φ ψ) :
    Calm (get φ g) := by
  refine make ((h.dressed.1.and hg.modes).mono fun a => a.1.modes a.2) fun p => ?_
  have hp := (h.on (hg.read p)).pull (h.jac_read p)
  exact (((h.tint_read p).map (· ^ 2) (contDiff_id.pow _)).smul hp).change
    (by simp [DiskChart.pull_one])

namespace Change

lemma symm (h : Change φ ψ) : Change ψ φ := by
  refine ⟨h.toGentle.symm, ?_⟩
  filter_upwards [h.toGentle.symm.dressed.1,h.even] with i hd he
  exact hd.side.even_of_inverse he hd.left hd.right

lemma comp (h : Change φ ψ) {φ' ψ' : Hy (V 4 → V 4)} (h' : Change φ' ψ') :
    Change (φ ∘ φ') (ψ' ∘ ψ) :=
  ⟨h.toGentle.comp h'.toGentle, (h.even.and h'.even).mono fun e => e.1.comp e.2⟩

lemma nested (h : Change φ ψ) {φ' ψ' : Hy (V 4 → V 4)} (h' : Change φ' ψ') (g : Hy Rep) :
    Ev (get φ' (get φ g) = get (φ ∘ φ') g) := by
  filter_upwards [h.dressed.1,h'.dressed.1,(h.comp h').dressed.1] with i h h' hc
  exact h.nested h' hc _

end Change

namespace Ready

open Ray

variable [GaugeTheory]

lemma gauge (hg : Ready g) (h : Change φ ψ) :
    Ready (get φ g) := by
  refine ⟨hg.toCalm.gauge h.toGentle, ?_, ?_⟩
  · filter_upwards [hg.normal,h.dressed.1] with i hn hd
    exact hn.act hd.toTurnable hd.smooth hd.pos hd.ratio
  · filter_upwards [hg.even,h.even,h.dressed.1] with i hg he hd
    exact hg.pull he (.sq (.of_scale he hd.smooth hd.pos fun x _ => hd.ratio x))

lemma oriented [DoubleTheory] [GaugeBridge] (hg : Ready g) (h : Change φ ψ) :
    Ev (Oriented (doubled (get φ g)) (doubled g) (castDiffeo φ) .pos) := by
  obtain ⟨δ,hδ,hi⟩ := EvenMap.oriented_radius
  filter_upwards [h.dressed.1,h.even,h.light.tiny 1 δ hδ,(hg.gauge h).mild hδ] with i hd he hs hg
  exact hi he (fun x _ => hs x) (fun x _ => pow_pos (hd.pos x) _) hg

end Ready

/-! ## Reversing the preface -/

section

omit [Request] [Design] [Scene] [Sparse]

lemma rev_z (x : V 4) : defZ (Canvas.timeFlip x) = defZ x := by simp only [defZ, Canvas.sp_timeFlip]

lemma turn_turnable : Turnable Canvas.timeFlip Canvas.timeFlip :=
  ⟨side_timeFlip.smooth, side_timeFlip.smooth, Canvas.timeFlip_timeFlip, Canvas.timeFlip_timeFlip⟩

lemma turn_tick (j : ℤ) (x : V 4) :
    Canvas.timeFlip (tick j + x) = tick (-j) + Canvas.timeFlip x := by
  rw [Canvas.timeFlip, mulVec_add]
  change Canvas.timeFlip (tick j) + Canvas.timeFlip x = _
  simp [tick, Canvas.timeFlip_tx, Yard.time]

lemma bg_turn (x : V 4) : pull (bg (Canvas.timeFlip x)) (eta 4) = bg x := by
  have h : bg (Canvas.timeFlip x) = bg (Yard.flip x) := by simp only [bg, Canvas.sp_timeFlip, flip_factor]
  rw [h]
  simpa only [pull, transpose_neg, neg_mul, mul_neg, neg_neg] using flip_bg x

lemma Modes.reverse {g : Rep} (h : Modes g) : Modes (Canvas.rev g) where
  symm _ := DiskChart.pull_symm _ _ (h.symm _)
  parity := by
    rw [rev_eq]
    refine h.parity.act side_timeFlip.smooth ?_ (fun _ => rfl)
    intro x
    rw [flip_vec, flip_vec, Canvas.timeFlip]
    rw [mulVec_neg]
    rfl
  south x hx := by
    rw [Canvas.rev, h.south _ (by rwa [rev_z]), bg_turn]

lemma Normal.reverse {g : Rep} (h : Normal g) : Normal (Canvas.rev g) := by
  rw [rev_eq, show (1 : V 4 → ℝ) = fun _ => 1 ^ 2 from funext fun _ => (one_pow _).symm]
  exact h.act turn_turnable contDiff_const (fun _ => zero_lt_one) (fun _ => by rw [rev_z,one_mul])

end

omit [Sparse] in
lemma Says.reverse {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : E} {f₀ : E → F} {f : Hy (ℤ → E → F)} (h : Says p f₀ f) :
    Says p f₀ (fun j => f (-j)) where
  smooth := h.smooth
  cd _ {_} hx := h.cd _ hx
  pair _ {_} hx k := h.pair _ hx k
  echo j {_} hx {_} hr k := by
    simpa only [neg_add, neg_add_cancel_right] using (h.echo (-(j+2)) hx hr k).symm

lemma Calm.reverse (h : Calm g) : Calm (Canvas.rev g) := by
  refine make (h.modes.mono fun h => h.reverse) fun p => ?_
  have hu := (h.read _).reverse.comp (x₀ := p) (.standard side_timeFlip.smooth)
  refine (hu.pull (.const (eta 4))).via (.of_forall fun _ => (bg_turn _).symm) ?_
  exact fun _ _ _ => .of_forall (by intro; simp only [row, Canvas.rev, turn_tick])

lemma Ready.reverse [Ray.GaugeTheory] (h : Ready g) : Ready (Canvas.rev g) :=
  ⟨h.toCalm.reverse, h.normal.mono fun h => h.reverse, h.even.mono fun h => h.rev⟩

omit [Request] [Design] [Scene] [Sparse] in
lemma beat_bg (g : Rep) : beat (g - bg) = beat g := by
  funext x
  simp only [beat, Pi.sub_apply, ← tick_two]
  rw [add_comm x (tick 2), bg_row, sub_sub_sub_cancel_right]

omit [Sparse] in
lemma Light.make {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Hy (V 4 → F)} (hc : Ev (ContDiff ℝ ∞ a))
    (h : ∀ (x : Hy (V 4)) (k : ℕ), jnorm k a x ≲[coin] √M ∧
      ∀ r ∈ Ioo (0:ℝ) 1.4, jnorm k (beat a) x ≲[coin] M ^ r) : Light a where
  smooth := hc
  jet x k := ⟨hc.mono (fun hc => hc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), (h x k).1⟩
  echo x {_} hr k := by
    refine ⟨hc.mono fun hc => ?_, (h x k).2 _ hr⟩
    exact ((hc.comp (contDiff_id.add contDiff_const)).sub hc).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)

variable [DoubleTheory]

open Wave

variable [Puffer] [PufferOK]

lemma ready_preface : Ready preface := by
  refine ⟨⟨?_,Light.make (Preface.nice.mono (fun h => h.smooth.sub cd_bg)) ?_⟩,
    Preface.wall,Preface.disk⟩
  · have hw : Ev (d ^ c 158 ≤ 0.3) := by price []
    filter_upwards [Preface.nice, hw] with i h hw
    exact ⟨fun x => (h.sliced x).isSymm, h.flip,
      fun x hx => Preface.south (hx.le.trans (neg_le_neg hw))⟩
  · intro x k
    have hb := Preface.bounds k
    have l : Preface.loss k ≲[coin] 1 := by unfold Preface.loss; price []
    have h₁ : Ev (jnorm k (preface - bg) x ≤ √M * Preface.loss k) :=
      hb.mono fun h => (h x).1
    have h₂ : Ev (jnorm k (beat preface) x ≤ M * √M * Preface.loss k) :=
      hb.mono fun h => (h x).2
    constructor
    · exact .trans (.of_le (.of_forall (jnorm_nonneg ..)) h₁) (by price [l])
    · intro r hr
      simp only [beat_bg]
      exact .trans (.of_le (.of_forall (jnorm_nonneg ..)) h₂) (by price [l,hr.2])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam
