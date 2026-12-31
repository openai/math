module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Supply
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Algebra.Order.ToIntervalMod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck.Valid

/-!
# The coefficient supply

We construct a deterministic supply of coefficients for all stages
of the window solver. Synchronization with the optical medium and all
needed bounds are proved here: `synced`, `linked`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window

set_option autoImplicit false

open StableAttractors StableAttractors.Torus
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open scoped StableAttractors.Dominance StableAttractors.EvRW StableAttractors.Price

/-!
## Retraction to the optical patch

A periodic retraction with no mixing of coordinates, bounded cost on
symbols; and cutoff supported where the retraction changes each point
only by periods.
-/

section
open Topology Filter
open scoped Real

private def tight : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by price, by price⟩

private def loose : ContDiffBump (0 : ℝ) :=
  ⟨3, 6, by price, by price⟩

private def modPi (x : ℝ) : ℝ :=
  toIocMod Real.two_pi_pos (-π) x

private def stop (w : Window) (x : ℝ) : ℝ :=
  tight (w.radius⁻¹ * modPi x)

private def clip (w : Window) (x : ℝ) : ℝ :=
  modPi x * loose (w.radius⁻¹ * modPi x)

/-- Cutoff to patch, equals 1 on the patch and supported where `ret` acts
by lattice translations. -/
def cut (w : Window) (x : X 4) : ℝ :=
  ∏ i, stop w (x i)

/-- Clip to patch one coordinate at a time. -/
def ret (w : Window) (x : X 4) : X 4 :=
  fun i => clip w (x i)

variable {x y : ℝ} {w : Window}

lemma mod_per (x : ℝ) (n : ℤ) :
    modPi (x + n * (2*π)) = modPi x :=
  toIocMod_add_intCast_mul ..

lemma mod_self (hx : x ∈ Set.Ioc (-π) π) : modPi x = x :=
  (toIocMod_eq_self ..).mpr (by price)

lemma mod_shift (h : |modPi x + (y - x)| < π) :
    modPi y = modPi x + (y - x) := by
  unfold modPi at *
  obtain ⟨_, n, hn⟩ := (toIocMod_eq_iff (hp := Real.two_pi_pos) (a := -π) (b := x)).mp rfl
  exact (toIocMod_eq_iff ..).mpr ⟨by price, n, by price!⟩

lemma mod_near (hx : |modPi x| < π) :
    ∀ᶠ y in 𝓝 x, modPi y = modPi x + (y - x) := by
  filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
  exact mod_shift (by price)

lemma mod_far {a : ℝ} (ha : a < π) (hx : a < |modPi x|) :
    ∀ᶠ y in 𝓝 x, a < |modPi y| := by
  filter_upwards [Metric.ball_mem_nhds x (lt_min (sub_pos.mpr ha) (sub_pos.mpr hx))] with y hy
  by_contra! h
  price [mod_shift (x := y) (y := x) (by price)]

lemma mod_self_small (hw : 0 < w.radius ∧ 10 * w.radius ≤ 1) (hx : |x| ≤ 3*w.radius) :
    modPi x = x :=
  mod_self (by price [Real.two_le_pi])

lemma stop_one (hw : 0 < w.radius ∧ 10 * w.radius ≤ 1) (hx : |x| ≤ w.radius) :
    stop w x = 1 := by
  rw [stop, mod_self_small hw (by price)]
  exact tight.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (show _ ≤ 1 by price))

lemma stop_zero (hr : 0 < w.radius) (hx : 2*w.radius ≤ |modPi x|) :
    stop w x = 0 :=
  tight.zero_of_le_dist (show 2 ≤ _ by price)

lemma clip_id (hw : 0 < w.radius ∧ 10 * w.radius ≤ 1) (hx : |x| ≤ 3*w.radius) :
    clip w x = x := by
  rw [clip, mod_self_small hw hx, loose.one_of_mem_closedBall, mul_one]
  exact mem_closedBall_zero_iff.mpr (show _ ≤ 3 by price)

lemma clip_zero (hr : 0 < w.radius) (hx : 6*w.radius ≤ |modPi x|) :
    clip w x = 0 := by
  rw [clip, loose.zero_of_le_dist (show 6 ≤ _ by price), mul_zero]

lemma clip_le (hr : 0 < w.radius) : |clip w x| ≤ 6*w.radius := by
  by_cases hx : 6*w.radius ≤ |modPi x|
  · rw [clip_zero hr hx]; price
  unfold clip
  rw [abs_mul, abs_of_nonneg loose.nonneg]
  exact (mul_le_of_le_one_right (abs_nonneg _) loose.le_one).trans (le_of_not_ge hx)

lemma mod_step (x : X 4) (k : Z 4) (i : Fin 4) :
    modPi ((x + step k) i) = modPi (x i) := by
  change modPi (x i + (2*π)* (k i)) = _
  rw [mul_comm (2*π), mod_per]

lemma ret_per (w : Window) : Per w.ret := by
  intro x k
  funext i
  simp only [ret, clip, mod_step]

lemma cut_per (w : Window) : Per w.cut := by
  intro x k
  simp only [cut, stop, mod_step]

/-- Key compatibility of cutoff and retraction. -/
lemma cut_germ (hw : 0 < w.radius ∧ 10 * w.radius ≤ 1) (x : X 4) (hx : x ∈ cube 4) :
    w.cut =ᶠ[𝓝 x] 0 ∨ w.ret =ᶠ[𝓝 x] id := by
  by_cases h : ∀ i, |x i| ≤ 2*w.radius
  · right
    filter_upwards [Metric.ball_mem_nhds x hw.1] with y hy
    funext i
    have hyi : ‖y i - x i‖ < w.radius :=
      lt_of_le_of_lt (norm_le_pi_norm (y-x) i) (by rw [← dist_eq_norm]; exact hy)
    exact clip_id hw (by price [h i])
  · left
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hmi : 2*w.radius < |modPi (x i)| := by
      rw [mod_self (hx i)]
      exact not_le.mp hi
    filter_upwards [(continuous_apply i).continuousAt.eventually
      (mod_far (by price [Real.two_le_pi]) hmi)] with y hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (stop_zero hw.1 hy.le)

namespace Scene

variable {W : ℋ Window} (s : Scene W)
include s

lemma ret_mem : Ev (∀ x, W.ret x ∈ W.deck.dom) := by
  evt [s.small, s.room] with hw h
  intro x
  apply h
  rw [mem_ball_zero_iff]
  have hb : ‖W.ret x‖ ≤ 6*W.radius :=
    (pi_norm_le_iff_of_nonneg (by price)).mpr fun i => clip_le hw.1
  price

/-- Exact fidelity on patch. -/
lemma ret_patch : Ev (∀ x ∈ W.patch, W.ret x = x ∧ W.cut x = 1) := by
  evt [s.small] with hw
  intro x hx
  have hi (i : Fin 4) : |x i| ≤ W.radius :=
    (norm_le_pi_norm x i).trans (mem_ball_zero_iff.mp hx).le
  exact ⟨funext fun i => clip_id hw (by price [hi i]),
    Finset.prod_eq_one fun i _ => stop_one hw (hi i)⟩

lemma ret_or :
    Ev (∀ x ∈ cube 4, W.cut =ᶠ[𝓝 x] 0 ∨ W.ret =ᶠ[𝓝 x] id) :=
  s.small.mono (fun hw => cut_germ hw)

lemma ret_zero :
    Ev (∀ x : X 4, |x 0| ≤ 6 * W.deck.w → W.ret x 0 = x 0) := by
  have h : s.K.Bd (-s.δ) (6 * W.deck.w) := by dominance only [s.shutter]
  evt [s.small, h.ev_lt s.radius.lo (by wp s)] with hw he
  intro x hx
  exact clip_id hw (by price)

open StableAttractors.Gauge

/-- Symbol bounds for both coordinate windows. Near a period cell boundary
both vanish; near the origin use composition. -/
lemma window_sym (x : ℋ ℝ) :
    s.K.g.Sym ⊤ (stop W) x 1 1 ∧ s.K.g.Sym ⊤ (clip W) x 1 1 := by
  by_cases h : Ev (|modPi x| ≤ 6 * W.radius)
  · have hid : s.K.g.Drift ⊤ (fun y => y) x 1 1 :=
      Drift.coord_self () (by simp only [Pi.one_apply, mul_one]; exact .refl)
    have hm : s.K.g.Sym ⊤ modPi x 1 1 := by
      refine Drift.sym (((Drift.const (modPi x)).add
        (hid.sub (Drift.const x))).congr ?_) (.of_le ?_)
      · evt [s.small, h] with hw h
        exact mod_near (by price [Real.two_le_pi])
      · evt [s.small, h] with hw h
        price
    have hr : s.K.g.Dom W.radius⁻¹ 1 := by dominance only [s.radius]
    have ha : s.K.g.Sym ⊤ (fun y => W.radius⁻¹ * modPi y) x 1 1 := by
      simpa only [one_mul] using (Sym.const hr).mul hm
    have hb (b : ContDiffBump (0 : ℝ)) :
        s.K.g.Sym ⊤ (fun y => b (W.radius⁻¹ * modPi y)) x 1 1 := by
      have hC : COn ⊤ (⇑b) (Set.Icc (-6) 6) :=
        fun _ _ => b.contDiff.contDiffAt
      exact ha.smooth hC (.of_compact isCompact_Icc
        (by evt [s.small, h] with hw h; price))
    exact ⟨hb tight, by simpa only [one_mul] using! hm.mul (hb loose)⟩
  · have hz : Ev (stop W =ᶠ[𝓝 x] 0 ∧ clip W =ᶠ[𝓝 x] 0) := by
      evt [s.small, Ev.not_iff.mpr h] with hw hx
      have hy := mod_far (by price [Real.two_le_pi]) (not_le.mp hx)
      exact ⟨hy.mono (fun y hy => stop_zero hw.1 (by price)),
        hy.mono (fun _ hy => clip_zero hw.1 hy.le)⟩
    exact ⟨Sym.zero.congr (hz.mono (·.1)), Sym.zero.congr (hz.mono (·.2))⟩

/-- The clipping function fits even at higher derivative price `c`: each positive
order derivative is dominated by `c^order / c`. -/
lemma clip_scaled (x : ℋ ℝ) {c : ℋ ℝ} (hc : s.K.g.Dom (1:ℋ ℝ) c) :
    s.K.g.Drift ⊤ (clip W) x (fun _ => c) c⁻¹ where
  uc := (s.window_sym x).2.uc
  bound w hn _ _ := by
    refine ((s.window_sym x).2.bound w le_top).trans ?_
    cases w with
    | nil => contradiction
    | cons i w =>
      have g : s.K.g.Dom ((w.map fun _ => (1:ℝ)).prod) _ := Dom.list_prod _ fun _ _ => hc
      simp only [List.map_cons, List.prod_cons, Pi.one_apply, one_mul]
      refine g.congr_right ?_
      evt [hc.ne_of_ne (Ev.all one_ne_zero)] with h
      rw [inv_mul_cancel_left₀ h]

variable (x : ℋ (X 4)) {d : ℋ (Fin 4 → ℝ)}

lemma ret_drift (i : Fin 4) (h : s.K.g.Dom (1:ℋ ℝ) (d i)) :
    s.K.g.Drift ⊤ (fun y => W.ret y i) x d (d i)⁻¹ :=
  (s.clip_scaled (x i) h).comp (x := x) (f := fun y => y i) (Fits.id.coord i)

lemma ret_fit (hd : ∀ i, s.K.g.Dom (1:ℋ ℝ) (d i)) :
    s.K.g.Fits ⊤ W.ret x d d :=
  Fits.of_inv (fun i => s.ret_drift x i (hd i))

lemma cut_sym :
    s.K.g.Sym ⊤ W.cut x 1 1 := by
  have h (i : Fin 4) :
      s.K.g.Sym ⊤ (fun y => stop W (y i)) x 1 1 :=
    (s.window_sym (x i)).1.comp (x := x) (f := fun y => y i) (Fits.id.coord i)
  simpa only [Finset.prod_const_one] using!
    Sym.prod Finset.univ (fun i _ => h i)

/-- Jacobian diagonal. -/
lemma ret_tied : Tied some some W.ret x := by
  intro i j _ hij
  have he : Ev (∀ z, Axes.coord j (pd i W.ret z) = 0) := by
    refine Ev.forall_iff.mpr fun z => ?_
    evt [(s.ret_fit z (d := 1) fun _ => .refl).uc.diff le_top,
      (s.window_sym (z j)).2.uc.diff le_top] with hr hc
    rw [← pd_clm _ _ hr]
    let A : X 4 →L[ℝ] ℝ := Axes.coord j
    change pd i (fun y => clip W (A y)) z = 0
    rw [pd_chain (f := ⇑A) _ hc A.differentiableAt, pd_of _ A.hasFDerivAt]
    have hz : A (axis (X 4) i) = 0 :=
      Axes.ne (fun h => hij (congrArg _ h.symm))
    rw [hz, map_zero]
  exact he.mono (fun h => Eventually.of_forall h)

/-- Retraction preserves symbol estimates, even masked. -/
lemma ret_sym {f : ℋ (X 4 → ℝ)} {n : ℕ∞} {m : Mask (Fin 4)} {a : ℋ ℝ}
    (hf : s.K.g.Sym n f (W.ret x) d a m)
    (hd : ∀ i, s.K.g.Dom (1:ℋ ℝ) (d i)) :
    s.K.g.Sym n (f ∘ W.ret) x d a m := by
  have he : m = m.via some := Mask.ext (fun w => by simp [Mask.mem_via])
  rw [he] at hf ⊢
  exact hf.comp_mask (((s.ret_fit x hd).lower le_top).mask le_top) (s.ret_tied x)

end Scene
end

/-!
## Printing coefficients and building the supply

Retraction for host coefficients; periodization with cutoff for
through-shutter corrections.
-/

section
open Axial
open scoped Classical

variable (w : Window)

section
variable {E : Type}

def bank (h : X 4 → E) : X 4 → E :=
  h ∘ w.ret

variable [AddCommGroup E] [Module ℝ E]

/-- Periodize with cutoff. -/
def press (f : X 4 → E) : X 4 → E :=
  fun x => w.cut x • f (w.ret x)

/-- Actual medium. -/
def printOn (h f : X 4 → E) : X 4 → E :=
  w.bank h + w.press (f - h)

end

/-- Reference for radiative evolution. In Born regime, use host at low frequency
and host plus the `far` part of the correction at medium frequency. In thick regime,
use actual. -/
def printRef (h f : X 4 → ℝ) : X 4 → ℝ :=
  if w.Born then
    if |w.τ| ≤ w.deck.ℓ ^ (-0.997:ℝ) then w.bank h
    else w.bank h + w.press (w.deck.far h f)
  else w.printOn h f

/-- The supply used throughout. -/
public def printed : Supply w where
  track := w.ret
  extend z := w.printOn (z w.deck.host) (z w.deck.act)
  via z := w.printRef (z w.deck.host) (z w.deck.act)

/-- Periodic extension of couplings. Not part of `Supply`, since depends on `C`. -/
public def pullback {k : Shape} (C : Coupler k) : Wave.LinearEq k.Idx :=
  w.printOn (C.host ∘ w.deck.host.y) (C.actual ∘ w.deck.act.y)

end

/-!
## Spectral extension of envelope coefficients

Pass through five dimensions to make the detuning lattice exact. The
difference between carrier phase and integer part of carrier phase is
absorbed at slow cost.
-/

section
namespace Scene
open StableAttractors.Gauge

variable {W : ℋ Window} {s : Scene W}

variable {α : ℋ ℝ} {b : ℝ}

/-- Get spectral statements for a real field from symbol estimates. -/
lemma inspect {n : ℕ} {f : ℋ (X n → ℝ)} {d : ℋ (Fin n → ℝ)}
    (p : Ev (Per f)) {a : Fin n → ℝ}
    (ha : ∀ i, s.K.Bd (a i) (d i)) (hb : s.K.Bd b α)
    (hf : ∀ x : ℋ (X n), s.K.g.Sym ⊤ f x d α) :
    s.K.RegT (cx f) ∧ s.K.SupT b (cx f) ∧
    ∀ k : ℋ (Z n), s.K.Spec (cx f) k → ∀ i, s.K.Bd (a i) (lat k i) := by
  have pc : Ev (Per (cx f)) := by
    evt [p]
    intro x k; exact congrArg Complex.ofReal (p x k)
  exact (Scale.regT_sym_iff pc a b).mp fun x =>
    (((hf x).clm Complex.ofRealCLM).cost (fun i => (ha i).dom)).mono hb.dom

/-- Exponents for the derivative prices `Opt.cap`, for any width exponent `-y`. -/
def schedule (s : Scene W) (y : ℝ) (i : Fin 4) : ℝ :=
  if i.val < 2 then s.σ else y + s.σ

lemma scheduled {l : ℋ ℝ} {y : ℝ}
    (hl : s.K.Mag (-y) l) (i : Fin 4) :
    s.K.Mag (schedule s y i) (Opt.cap W.loss l i) := by
  by_cases h : i.val < 2
  · simpa only [schedule, Opt.cap, h, ↓reduceIte] using s.loss
  · simp only [schedule, Opt.cap, h, ↓reduceIte]
    dominance only [s.loss, hl]

lemma schedule_bounds (s : Scene W) {y : ℝ} (hy : 0 ≤ y) (i : Fin 4) :
    s.σ ≤ schedule s y i ∧ schedule s y i ≤ y + s.σ := by
  unfold schedule
  split <;> price

lemma one_cap {l : ℋ ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hl : s.K.Mag (-y) l) (i : Fin 4) :
    s.K.g.Dom (1 : ℋ ℝ) (Opt.cap W.loss l i) := by
  dominance only [scheduled hl i, s.schedule_bounds hy i, s.σpos]

variable {h f : ℋ (X 4 → ℝ)}

lemma bank_per (w : Window) (h : X 4 → ℝ) : Per (w.bank h) :=
  fun x k => congrArg h (w.ret_per x k)

lemma press_per (w : Window) (f : X 4 → ℝ) : Per (w.press f) := by
  intro x k; rw [press, w.cut_per x k, w.ret_per x k]; rfl

/-- Host extension: any slow coefficient. -/
lemma bank_field
    (hh : Opt.Slow s.K W.deck W.loss α h) (hb : s.K.Bd b α) :
    s.Field b (cx (W.bank h)) ∧ s.Tiny s.σ (cx (W.bank h)) := by
  obtain ⟨hr, hs, ht⟩ := inspect (a := fun _ => s.σ) (d := fun _ => W.loss)
    (Ev.all (bank_per W h)) (fun _ => s.loss.bd) hb fun x =>
      s.ret_sym x (hh (W.ret x) (s.ret_mem.mono (fun h => h x)))
        (fun _ => by dominance only [s.loss, s.σpos])
  have ht' : s.Tiny s.σ (cx (W.bank h)) := fun k hk => .pi (ht k hk)
  exact ⟨⟨ht'.soft hr, hs⟩, ht'⟩

/-- The slice condition is automatic for a pressed correction that vanishes
off-shutter: it remains zero in the buffers through periodization. -/
lemma make_press (hoff : Ev (∀ x ∈ W.deck.dom, W.deck.w < |x 0| → f x = 0))
    (hr : s.K.RegT (cx (W.press f))) (hs : s.K.SupT b (cx (W.press f)))
    (hc : ∀ k : ℋ (Z 4), s.K.Spec (cx (W.press f)) k → s.Color (lat k)) :
    s.Field b (cx (W.press f)) := by
  refine ⟨⟨hr, hc, ?_⟩, hs⟩
  intro u hu k hk
  exfalso
  refine Scale.not_spec_zero (hk.congr ?_ (Ev.all rfl))
  evt [hoff, hu, s.ret_mem, s.ret_zero, s.pos_w] with hoff hu hm hr hp
  change 1.5 * _ ≤ _ ∧ _ at hu
  funext x
  have hu' : W.deck.w < |W.ret (X.cons u x) 0| := by
    rw [hr _ (show |u| ≤ _ by price)]
    change _ < |u|
    price
  change Complex.ofReal (_ • _) = 0
  rw [hoff _ (hm _) hu', smul_zero, Complex.ofReal_zero]

/-- Periodize any correction with estimates on the `cap` schedule
(for use with far parts). Such corrections don't need the fifth coordinate. -/
lemma cap_press {l : ℋ ℝ} {y : ℝ}
    (hy : 0 ≤ y) (yh : y ≤ s.h)
    (hl : s.K.Mag (-y) l) (hb : s.K.Bd b α)
    (hf : ∀ x : ℋ (X 4), Ev (x ∈ W.deck.dom) →
      s.K.g.Sym ⊤ f x (Opt.cap W.loss l) α)
    (hoff : Ev (∀ x ∈ W.deck.dom, W.deck.w < |x 0| → f x = 0)) :
    s.Field b (cx (W.press f)) ∧ s.Tiny (y+s.σ) (cx (W.press f)) := by
  have hsym (x : ℋ (X 4)) : s.K.g.Sym ⊤ (W.press f) x (Opt.cap W.loss l) α := by
    have h := s.ret_sym x (hf _ (s.ret_mem.mono fun h => h x)) (one_cap hy hl)
    have hc : s.K.g.Sym ⊤ W.cut x (Opt.cap W.loss l) 1 :=
      (s.cut_sym x).cost (one_cap hy hl)
    simpa only [one_mul] using! hc.mul h
  obtain ⟨hr, hs, ht⟩ := inspect (Ev.all (press_per W f)) (fun i => (scheduled hl i).bd) hb hsym
  have ht' : s.Tiny (y+s.σ) (cx (W.press f)) := fun k hk =>
    .pi (fun i => (ht k hk i).mono (s.schedule_bounds hy i).2)
  refine ⟨make_press hoff hr hs ?_, ht'⟩
  intro k hk
  refine ⟨⟨0, ?_, ?_⟩, ht k hk 1, fun i => ((ht' k hk).coord _).mono (by wp s)⟩
  · simp only [Int.cast_zero]
    exact .zero
  · simp only [Int.cast_zero, zero_mul, sub_zero]
    exact ht k hk 0

lemma far_field (a : Opt.Leading s.K W.deck W.loss h f) :
    s.Field (s.σ - s.h) (cx (W.press (W.deck.far h f))) ∧
    s.Tiny (0.92*s.h+s.σ) (cx (W.press (W.deck.far h f))) := by
  refine cap_press (by wp s) (by wp s) ?_ ((s.loss.bd.mul s.waist.bd).mono (by price)) a.far ?_
  · dominance only [s.mag_ℓ 0.92]
  evt [a.off] with hoff
  intro x hx hx'
  rw [Deck.far, hoff x hx hx', sub_self, mul_zero]

/-! ### The fifth coordinate -/

def cost4 (w : Window) := Opt.cap w.loss w.deck.ℓ

def cost5 (w : Window) : Fin 5 → ℝ := X.cons w.loss (cost4 w)

def prices5 (s : Scene W) : Fin 5 → ℝ := X.cons s.σ (schedule s s.h)

def fracΩ (w : Window) := w.deck.Ω - ⌊w.deck.Ω⌋

/-- Slow winding: absorbs fractional part of phase rate. -/
def wind (w : Window) (z : X 5) : X 4 × ℝ :=
  (w.ret (X.tail z), z 0 + fracΩ w * w.ret (X.tail z) 0)

/-- Five-dimensional periodization of an envelope `F`. -/
def echo (w : Window) (F : X 4 × ℝ → ℝ) (z : X 5) : ℝ :=
  w.cut (X.tail z) * F (wind w z)

section
variable (s)

lemma one_cost (i : Fin 4) : s.K.g.Dom (1 : ℋ ℝ) (cost4 W i) :=
  one_cap s.hpos.le s.waist i

lemma scheduled5 (i : Fin 5) :
    s.K.Mag (prices5 s i) (cost5 W i) := by
  cases i using Fin.cases with
  | zero => exact s.loss
  | succ i => exact scheduled s.waist i

lemma tail_fit (z : ℋ (X 5)) :
    s.K.g.Fits ⊤ X.tail z (cost5 W) (cost4 W) :=
  Fits.id.xtail

lemma wind_fit (z : ℋ (X 5)) :
    s.K.g.Fits ⊤ (wind W) z (cost5 W) (Opt.costPhase W.loss W.deck.ℓ) := by
  have hr (i) :
      s.K.g.Drift ⊤ (fun z => W.ret (X.tail z) i) z (cost5 W) (cost4 W i)⁻¹ :=
    (s.ret_drift _ i (s.one_cost i)).comp (s.tail_fit z)
  refine Fits.of_inv ?_
  rintro (i | ⟨⟩)
  · exact hr i
  change s.K.g.Drift ⊤ (fun z => z 0 + fracΩ W * W.ret (X.tail z) 0)
    z (cost5 W) W.loss⁻¹
  refine Drift.add (Drift.coord_self 0 ?_) ?_
  · change s.K.g.Dom 1 (W.loss⁻¹ * W.loss)
    dominance only [s.loss]
  · have hf : s.K.g.Dom (fracΩ W) 1 :=
      Scale.Bd.zero_iff.mp (bd_floor_error W.deck.Ω)
    simpa only [one_mul] using! (hr 0).map (hf.clm (ContinuousLinearMap.mul ℝ ℝ))

end

variable {F : ℋ (X 4 × ℝ → ℝ)}

lemma echo_sym
    (hf : ∀ x : ℋ (X 4), Ev (x ∈ W.deck.dom) → ∀ θ : ℋ ℝ,
      s.K.g.Sym ⊤ F (x, θ) (Opt.costPhase W.loss W.deck.ℓ) α)
    (z : ℋ (X 5)) :
    s.K.g.Sym ⊤ (echo W F) z (cost5 W) α := by
  have hc : s.K.g.Sym ⊤ W.cut (X.tail z) (cost4 W) 1 :=
    (s.cut_sym _).cost s.one_cost
  have h : s.K.g.Sym ⊤ F (wind W z) (Opt.costPhase W.loss W.deck.ℓ) α :=
    hf _ (s.ret_mem.mono fun h => h _) _
  simpa only [one_mul] using! (hc.comp (s.tail_fit z)).mul (h.comp (s.wind_fit z))

/-- Relation between a field and the envelope in `Opt.Envelope`. -/
def Hear (w : Window) (F : X 4 × ℝ → ℝ) (f : X 4 → ℝ) : Prop :=
  ∀ x ∈ w.deck.dom,
    (∀ θ, F (x, θ + 2 * Real.pi) = F (x, θ)) ∧ F (x, w.deck.Ω * x 0) = f x

/-- Restriction to the graph with integer slope. The extra coordinate is the first one. -/
def dive (w : Window) (x : X 4) : X 5 :=
  X.cons ((⌊w.deck.Ω⌋ : ℝ) * x 0) x

section
variable (s)
include s

lemma echo_per (h : Ev (Hear W F f)) :
    Ev (Per (echo W F)) := by
  evt [h, s.ret_mem] with h hm
  intro z k
  have he : X.tail (z + step k) = X.tail z + step (tailZ k) := rfl
  simp only [echo, he, W.cut_per _ _, wind, W.ret_per _ _, Pi.add_apply]
  have hs : step k 0 = k 0 * (2 * Real.pi) := mul_comm ..
  rw [hs, add_right_comm]
  have hp : Function.Periodic (fun θ => F (W.ret (X.tail z), θ)) (2 * Real.pi) :=
    (h _ (hm _)).1
  exact congrArg (_ * ·) (hp.int_mul (k 0) _)

/-- Through `dive`, the periodized envelope yields exactly the periodized field. -/
lemma echo_dive (h : Ev (Hear W F f)) :
    Ev ((echo W F) ∘ dive W = W.press f) := by
  evt [h, s.echo_per h, s.ret_or, s.ret_mem] with h hp hor hm
  apply funext
  change ∀ x, echo W F (dive W x) = W.press f x
  refine Per.of_cube ?_ ?_
  · intro x k
    dsimp only
    let l : Z 5 := Fin.cases (⌊W.deck.Ω⌋ * k 0) k
    have he : dive W (x + step k) = dive W x + step l := by
      funext i
      cases i using Fin.cases
      · change (⌊W.deck.Ω⌋ : ℝ) * (x 0 + (2*Real.pi) * (k 0)) =
          (⌊W.deck.Ω⌋ : ℝ) * (x 0) + (2*Real.pi) * ((⌊W.deck.Ω⌋ * k 0 : ℤ) : ℝ)
        price
      · rfl
    rw [he, hp, press_per W f]
  · intro x hx
    change W.cut x * F (W.ret x, (⌊W.deck.Ω⌋ : ℝ) * x 0 + fracΩ W * W.ret x 0) =
      W.cut x * f (W.ret x)
    rcases hor x hx with h₀ | he
    · rw [show W.cut x = 0 from h₀.eq_of_nhds, zero_mul, zero_mul]
    · rw [← (h _ (hm x)).2, show W.ret x = x from he.eq_of_nhds]
      have hb : (⌊W.deck.Ω⌋ : ℝ) * x 0 + fracΩ W * x 0 = W.deck.Ω * x 0 := by
        unfold fracΩ; price
      rw [hb]

end

/-- For regularity under restriction; any large exponent suffices. -/
lemma dive_fit (s : Scene W) (x : ℋ (X 4)) :
    s.K.g.Fits ⊤ (dive W) x (fun _ => s.K.val ^ (5*s.h)) (cost5 W) := by
  refine Fits.of_inv fun i => ?_
  cases i using Fin.cases with
  | succ j =>
    refine Drift.coord_self j ?_
    change s.K.g.Dom 1 ((Opt.cap W.loss W.deck.ℓ j)⁻¹ * _)
    dominance only [scheduled s.waist j, s.schedule_bounds s.hpos.le j, s.ledger]
  | zero =>
    let L : ℋ (X 4 →L[ℝ] ℝ) := (⌊W.deck.Ω⌋ : ℝ) • Axes.coord 0
    refine Drift.of_linear L fun i => ?_
    change s.K.g.Dom ((⌊W.deck.Ω⌋ : ℝ) * (axis (X 4) i 0)) (W.loss⁻¹ * _)
    dominance only [s.loss, s.bd_N, s.ledger]

/-- Dual action of `dive`. -/
def merge (w : Window) (k : Z 5) : Z 4 :=
  Fin.cases (k 0 * ⌊w.deck.Ω⌋ + k 1) (fun i => k i.succ.succ)

lemma wave_dive (w : Window) (k : Z 5) (x : X 4) :
    wave (lat k) (dive w x) = wave (lat (merge w k)) x := by
  suffices e : lat k ⬝ᵥ dive w x = lat (merge w k) ⬝ᵥ x by rw [wave, wave, e]
  simp only [dotProduct]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  conv => rhs; rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ rfl
  change (k 0:ℝ) * ((⌊w.deck.Ω⌋ : ℝ) * x 0) + (k 1:ℝ) * x 0 =
    ((k 0 * ⌊w.deck.Ω⌋ + k 1 : ℤ) : ℝ) * x 0
  price

lemma color_merge {k : ℋ (Z 5)}
    (h : ∀ i, s.K.Bd (prices5 s i) (lat k i)) :
    s.Color (lat (merge W k)) where
  t := h 2
  y i := (h i.succ.succ.succ).mono (s.schedule_bounds s.hpos.le i.succ.succ).2
  u := by
    refine ⟨k 0, h 0, (h 1).congr ?_⟩
    evt []
    change (k 1:ℝ) = ((k 0 * ⌊W.deck.Ω⌋ + k 1 : ℤ) : ℝ) - _
    price

/-- An envelope correction periodizes to a soft coefficient. The sharp spectral
claim follows by exact restriction of Fourier series under `dive`, using `spec_comp`. -/
lemma echo_field
    (henv : Opt.Envelope s.K W.deck W.loss α f)
    (hb : s.K.Bd b α)
    (hoff : Ev (∀ x ∈ W.deck.dom, W.deck.w < |x 0| → f x = 0)) :
    s.Field b (cx (W.press f)) := by
  obtain ⟨F, hF, hf⟩ := henv
  obtain ⟨hr, _, ht⟩ := inspect (s.echo_per hF) (fun i => (s.scheduled5 i).bd) hb (echo_sym hf)
  obtain ⟨hr', hs, _⟩ := inspect (Ev.all (press_per W f))
    (a := fun _ => 5*s.h) (d := fun _ => s.K.val ^ (5*s.h))
    (fun _ => (s.K.pow_mag _).bd) hb
    (fun x => ((echo_sym hf _).comp (s.dive_fit x)).congr (by
      evt [s.echo_dive hF] with he
      rw [he]))
  refine make_press hoff hr' hs ?_
  intro j hj
  obtain ⟨k, he, hk⟩ := hr.spec_comp (dive W) (merge W) (Ev.all (wave_dive W)) (hj.congr (by
    evt [s.echo_dive hF] with he
    rw [← he]; rfl) (Ev.all rfl))
  evrw [← he]
  exact color_merge (ht k hk)

lemma fst_fit (s : Scene W) (z : ℋ (X 4 × ℝ)) :
    s.K.g.Fits ⊤ Prod.fst z (Opt.costPhase W.loss W.deck.ℓ) (fun _ => W.loss) := by
  refine Fits.of_inv fun i => Drift.coord_self (x := z) (Sum.inl i) ?_
  change s.K.g.Dom 1 (W.loss⁻¹ * Opt.cap W.loss W.deck.ℓ i)
  dominance only [s.loss, scheduled s.waist i, s.schedule_bounds s.hpos.le i]

/-- In `Pair` we have the envelope for the full actual coefficient. Also the difference. -/
lemma env_sub (hh : Opt.Pair s.K W.deck W.loss α h f) :
    Opt.Envelope s.K W.deck W.loss α (f-h) := by
  obtain ⟨F, hf, hF⟩ := hh.env
  refine ⟨fun z => F z - h z.1, ?_, fun x hx θ => ?_⟩
  · evt [hf]
    intro x hx
    simp only [(hf x hx).1, (hf x hx).2, Pi.sub_apply]
    exact ⟨fun _ => trivial, trivial⟩
  · exact (hF x hx θ).sub ((hh.slow x hx).comp (x := (x, θ)) (f := Prod.fst) (s.fst_fit (x, θ)))

lemma pair_field (hh : Opt.Pair s.K W.deck W.loss α h f)
    (hb : s.K.Bd b α) : s.Field b (cx (W.printOn h f)) := by
  simp only [printOn, cx_add]
  refine (bank_field hh.slow hb).1.add (echo_field (env_sub hh) hb ?_)
  evt [hh.off] with hoff
  intro x hx hu; exact sub_eq_zero.mpr (hoff x hx hu)

end Scene
end

/-!
## Tracking coefficients

Transfer size, regularity, force information from the coefficient table
to the three extensions.
-/

section
namespace Scene
open Axial

variable {W : ℋ Window} {s : Scene W}
  {h f : ℋ (X 4 → ℝ)} {k : Axial.Flag}

local notation "Rated " k:arg => Opt.Rated s.K W.deck W.loss k h f
local notation "H" => cx (W.bank h)
local notation "D" => cx (W.press (f-h))
local notation "P" => cx (W.printOn h f)
local notation "R" => cx (W.printRef h f)

lemma host_tiny (hc : Rated k) :
    s.Field 0 H ∧ s.Tiny s.σ H :=
  bank_field hc.slow (s.K.const_bd _)

lemma low_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℋ (X 4 → E)} {x : ℋ (X 4)}
    (hh : s.K.g.Sym 10 g x 1 1 Opt.tang) (i : Fin 3) :
    s.K.Bd 0 (pd i.succ g x) := by
  have hi : [i.succ] ∈ Opt.tang := by
    exact List.mem_singleton.not.mpr (Ne.symm (Fin.succ_ne_zero _))
  apply Scale.Bd.zero_iff.mpr
  simpa only [pds_cons, pds_nil, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Pi.one_apply, one_mul] using hh.bound _ (by change ((1:ℕ):ℕ∞) ≤ 10; decide) hi

lemma host_pd (hc : Rated k) (i : Fin 3) : s.K.SupT 0 (pd i.succ H) := by
  intro x
  apply low_pd
  exact (s.ret_sym x (hc.low _ (s.ret_mem.mono fun h => h x)) (fun _ => .refl)).clm
    Complex.ofRealCLM

lemma host_velocity (hc : Rated k) : s.Velocity 0 H :=
  ⟨(host_tiny hc).1, host_pd hc 0, fun i => host_pd hc i.succ⟩

/-! ### Tags -/

/-- Exponent of `Opt.tab`, the price by tag of a coefficient perturbation. -/
def charge (s : Scene W) : Axial.Flag → ℝ
  | .d => -s.h
  | .b => -s.h / 2
  | .B => 0
  | .s => s.h / 2
  | .S => s.h

lemma charge_bd (s : Scene W) (k : Axial.Flag) :
    s.K.Bd (charge s k) (Opt.tab W.deck.ℓ k) := by
  cases k <;> simp only [charge, Opt.tab] <;>
    dominance only [s.waist, s.pos_ℓ]

lemma delta (hc : Rated k) : s.Field (s.σ + charge s k) D :=
  echo_field hc.env (s.loss.bd.mul (charge_bd s k))
    (hc.off.mono fun he x hx hx' => sub_eq_zero.mpr (he x hx hx'))

lemma rated_field (hc : Rated k) {a : ℝ} (ha : 0 ≤ a) (hcost : s.σ + charge s k ≤ a) :
    s.Field a P := by
  simp only [printOn, cx_add]
  exact ((host_tiny hc).1.mono ha).add ((delta hc).mono hcost)

lemma rated_c (hc : Rated k) : s.Field s.c P := by
  apply rated_field hc s.cpos.le
  cases k <;> simp only [charge] <;> wp s

lemma rated_d (hc : Rated .d) : s.Field 0 P :=
  rated_field hc le_rfl (by rw [charge]; wp s)

lemma rated_b (hc : Rated .b) : s.Field 0 P :=
  rated_field hc le_rfl (by rw [charge]; wp s)

lemma rated_B (hc : Rated .B) : s.Field s.σ P :=
  rated_field hc s.σpos.le (by rw [charge]; wp s)

lemma delta_d (hc : Rated .d) : s.Field (s.σ - s.h) D :=
  (delta hc).mono (by rw [charge, sub_eq_add_neg])

lemma rated_d_dy (hc : Rated .d) (i : Fin 2) :
    s.K.SupT (2*s.σ) (pd i.succ.succ P) := by
  simp only [printOn, cx_add]
  exact sup_pd_add (host_tiny hc).1.reg (delta_d hc).reg
    ((host_pd hc _).mono (by wp s)) (((delta_d hc).dy i).mono (by wp s))

lemma ret_cases (s : Scene W) {x : ℋ (X 4)} (hx : Ev (x ∈ cube 4)) :
    Ev (Filter.EventuallyEq (nhds x) W.cut 0) ∨
      (Ev (Filter.EventuallyEq (nhds x) W.ret id) ∧ Ev (x ∈ W.deck.dom)) := by
  rw [← Ev.and_iff, ← Ev.or_iff]
  evt [hx, s.ret_or, s.ret_mem] with hx h hm
  rcases h x hx with h | h
  · exact .inl h
  · exact .inr ⟨h, (show W.ret x = x from h.eq_of_nhds) ▸ hm x⟩

open scoped Classical

lemma weight_pos (s : Scene W) (x : ℋ (X 4)) :
    Ev (1 ≤ Opt.weight W.deck x) := by
  evt [s.pos_ℓ] with h
  exact le_add_of_nonneg_right (by positivity)

/-- On the fundamental cube, transfer a pointwise bound through periodization. -/
lemma press_dom (s : Scene W) {y : ℋ ℝ} {x : ℋ (X 4)} (hx : Ev (x ∈ cube 4))
    (hf : Ev (x ∈ W.deck.dom) → s.K.g.Dom (f x) y) :
    s.K.g.Dom (cx (W.press f) x) y := by
  suffices h : s.K.g.Dom (W.press f x) y from h.clm Complex.ofRealCLM
  rcases s.ret_cases hx with hz | ⟨he, hd⟩
  · refine Gauge.Dom.zero.congr ?_
    evt [hz]
    rw [press, show W.cut x = 0 from hz.eq_of_nhds, zero_smul]
  refine (((s.cut_sym x).val.mul (hf hd)).congr_right (Ev.all (one_mul _))).congr ?_
  evt [he]
  rw [press, show W.ret x = x from he.eq_of_nhds]; rfl

/-- Localization for singular tags survives extension.
We absorb `loss` times the tag-dependent gain in exponent `a`. -/
lemma localized {a : ℝ} (hc : Rated k) (ha : 0 ≤ a)
    (hl : s.K.Bd a (W.loss * (if k = .S then 1 else W.deck.ℓ ^ (0.2 : ℝ)))) :
    s.Waist a P where
  toSoft := (rated_c hc).toSoft
  bound x hx := by
    simp only [printOn, cx_add, Pi.add_apply]
    apply Gauge.Dom.add
    · dominance only [(host_tiny hc).1.sup x, s.weight_pos x, ha]
    · refine s.press_dom hx fun hd => ?_
      exact (hc.localize x hd).trans
        ((hl.dom.mul_right (Opt.weight W.deck x)).congr (Ev.all (mul_right_comm ..)))

lemma rated_mild (hc : Rated .s) : s.Waist 0 P :=
  localized hc le_rfl (by
    simp only [reduceCtorEq, ↓reduceIte]
    dominance only [s.waist, s.pos_ℓ, s.loss, s.ledger])

lemma rated_heavy (hc : Rated .S) : s.Waist s.σ P :=
  localized hc s.σpos.le (by simp only [↓reduceIte, mul_one]; exact s.loss.bd)

/-! ### Spatial slope -/

variable {x : ℋ (X 4)} {b : ℝ}

lemma rated_val (hc : Rated k) (hb : s.σ + charge s k ≤ b)
    (hx : Ev (x ∈ W.deck.dom)) : s.K.Bd b (f x - h x) := by
  obtain ⟨g, he, hg⟩ := hc.env
  have hval := (hg _ hx (W.deck.Ω * x 0)).val
  refine (Scale.of_dom_bd hval ((s.loss.bd.mul (charge_bd s k)).mono hb)).congr ?_
  evt [he, hx]; exact (he x hx).2

/-- Differentiability of the correction follows from that of its envelope. -/
lemma diff_delta (hc : Rated k) (hx : Ev (x ∈ W.deck.dom)) :
    Ev (DifferentiableAt ℝ (f-h) x) := by
  obtain ⟨g, he, hg⟩ := hc.env
  evt [hx, he, s.table.valid, (hg _ hx (W.deck.Ω * x 0)).uc.diff le_top] with hx he hv dg
  have dd : DifferentiableAt ℝ (fun y : X 4 => (y, W.deck.Ω * y 0)) x :=
    differentiableAt_id.prodMk ((differentiableAt_pi.mp differentiableAt_id 0).const_mul _)
  exact (dg.comp x dd).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (hv.act.open_dom.mem_nhds hx) (fun y hy => (he y hy).2.symm))

lemma pd_cut (s : Scene W) (i : Fin 4) : s.K.Bd 0 (pd i W.cut x) := by
  have ht := ((s.cut_sym x).pd i (show 0 + 1 ≤ (⊤:ℕ∞) from le_top)).val
  exact Scale.Bd.zero_iff.mpr (by simpa only [Pi.one_apply, one_mul] using ht)

lemma all_cube {g : ℋ Signal} {K : Scale} (hp : Ev (Per g))
    (hh : ∀ x : ℋ (X 4), Ev (x ∈ cube 4) → K.Bd b (g x)) : K.SupT b g := by
  intro x
  obtain ⟨j, hj⟩ := Ev.exists_iff.mp (Ev.all (existsUnique_cube x).exists)
  refine (hh (x + step j) hj).congr ?_
  evt [hp]; exact hp x j

section
variable (s h f)
lemma ref_cases :
    (¬ Ev W.Born ∧ 1.003*s.h ≤ s.m ∧ Ev (R = P)) ∨
    (s.m ≤ 0.997*s.h ∧ Ev (R = H)) ∨
    (0.997*s.h ≤ s.m ∧ s.m ≤ 1.003*s.h ∧
      Ev (R = H + cx (W.press (W.deck.far h f)))) := by
  by_cases hb : Ev W.Born
  · right
    by_cases hl : Ev (|W.τ| ≤ W.deck.ℓ ^ (-0.997:ℝ))
    · exact .inl ⟨s.below _ hl, by evt [hb, hl]; rw [printRef, ite_eq_left hb, ite_eq_left hl]⟩
    · have hm := Ev.not_iff.mpr hl
      exact .inr ⟨s.above _ hm, s.born_max hb,
        by evt [hb, hm]; rw [printRef, ite_eq_left hb, ite_eq_right hm, cx_add]⟩
  · have hm := Ev.not_iff.mpr hb
    exact .inl ⟨hb, s.thick_min hm, by evt [hm]; rw [printRef, ite_eq_right hm]⟩

end

section Leading
open scoped StableAttractors.Est
variable (hc : Opt.Leading s.K W.deck W.loss h f)
include hc

/-- Y slope transfer through the pressed correction. -/
lemma delta_pd (i : Fin 4) (hb : 0 ≤ b) (hx : Ev (x ∈ cube 4))
    (hh : Ev (x ∈ W.deck.dom) → Ev (W.ret x = x) →
      s.K.Bd b (pd i f x - pd i h x)) :
    s.K.Bd b (pd i D x) := by
  rcases s.ret_cases hx with hz | ⟨he, hd⟩
  · refine Scale.Bd.zero.congr ?_
    evt [hz]
    have he : Filter.EventuallyEq (nhds x) D (fun _ => 0) := by
      filter_upwards [hz] with y hy
      change Complex.ofReal (W.cut y * _) = _
      rw [show W.cut y = 0 from hy, zero_mul, Complex.ofReal_zero]
    rw [pd_congr _ he, pd_const]
  have hr := hh hd (he.mono fun h => h.eq_of_nhds)
  have hk := Scale.Bd.zero_iff.mpr (s.cut_sym x).val
  have hd' : s.K.Bd b (pd i W.cut x * (f x - h x) + W.cut x * (pd i f x - pd i h x)) := by
    est_core [s.pd_cut (x := x) i, rated_val hc.toRated (b := 0) (by rw [charge]; wp s) hd]
    price
  refine (bd_cx hd').congr ?_
  evt [he, diff_delta hc.toRated hd, (hc.slow x hd).uc.diff le_top, (s.cut_sym x).uc.diff le_top]
    with he d dh mk
  have df : DifferentiableAt ℝ f x := by
    simpa only [sub_add_cancel] using d.add dh
  have he' : Filter.EventuallyEq (nhds x) D
      (fun y => Complex.ofRealCLM (W.cut y * (f y - h y))) := by
    filter_upwards [he] with y hy
    simp only [cx, press, show W.ret y = y from hy]; rfl
  rw [pd_congr _ he']
  change DifferentiableAt ℝ (fun y => f y - h y) x at d
  rw [pd_clm (f := fun y => W.cut y * (f y - h y)) _ _ (mk.mul d), pd_mul _ mk d, pd_sub _ df dh]
  rfl

lemma full_pd (i : Fin 3) (hb : 0 ≤ b) (hx : Ev (x ∈ cube 4))
    (hh : Ev (x ∈ W.deck.dom) → Ev (W.ret x = x) →
      s.K.Bd b (pd i.succ f x - pd i.succ h x)) :
    s.K.Bd b (pd i.succ P x) := by
  simp only [printOn, cx_add]
  evrw [pd_sum2 (host_tiny hc.toRated).1.reg (delta hc.toRated).reg i.succ]
  exact ((host_pd hc.toRated i x).mono hb).add (delta_pd hc i.succ hb hx hh)

/-- Leading: velocity bounds from a bound on the original change in screen slope. -/
lemma full_velocity (hb : 0 ≤ b)
    (hh : ∀ (x : ℋ (X 4)), Ev (x ∈ W.deck.dom) → ∀ i : Fin 2,
      s.K.Bd b (pd i.succ.succ f x - pd i.succ.succ h x)) :
    s.Velocity b P where
  toField := rated_d hc.toRated
  t := by
    simp only [printOn, cx_add]
    exact sup_pd_add (host_velocity hc.toRated).reg (delta_d hc.toRated).reg
      (host_velocity hc.toRated).t
      ((delta_d hc.toRated).dt.mono (by wp s))
  dy i := all_cube ((rated_d hc.toRated).reg.per.mono fun h => h.pd _) fun x hx =>
    full_pd hc i.succ hb hx (fun hd _ => hh x hd i)

/-! ### Reference choice and compactness -/

lemma far_velocity :
    s.Velocity 0 (cx (W.press (W.deck.far h f))) := by
  obtain ⟨hv, ht⟩ := far_field hc
  have hd (i) : s.K.SupT 0 (pd i (cx (W.press (W.deck.far h f)))) :=
    (hv.reg.sup_pd hv.sup (fun k hk => (ht k hk).coord i)).mono (by wp s)
  exact ⟨hv.mono (by wp s), hd _, fun _ => hd _⟩

lemma full_close : s.K.SupT (s.σ-s.h) (P - H) := by
  simpa only [printOn, cx_add, add_sub_cancel_left] using (delta_d hc.toRated).sup

/-- Check `Trio` using bounds on the printed actual coefficient.
Each of the three possible reference choices works. -/
lemma trio (hb : 0 ≤ b) (hv : s.Velocity b P) :
    s.Trio b H P R := by
  have hh := host_velocity hc.toRated
  have ht := (host_tiny hc.toRated).2
  have make {g : ℋ Signal} (e : Ev (R = g)) (vel : s.Velocity b g)
      (tight : Ev W.Born → s.Tiny (s.m - 100*s.δ) g)
      (close : s.K.SupT (s.σ-s.h) (g-H)) :
      s.Trio b H P R := by
    have e' := e.mono (·.symm)
    exact ⟨hh, hv, vel.congr e', ht, fun h => (tight h).congr e', full_close hc,
      by evrw [e]; exact close⟩
  rcases s.ref_cases h f with ⟨thick, _, e⟩ | ⟨_, e⟩ | ⟨ml, _, e⟩
  · exact make e hv (fun h => (thick h).elim) (full_close hc)
  · apply make e (hh.mono hb) (fun _ => ht.mono (by wp s))
    simp only [sub_self]
    exact fun _ => Scale.Bd.zero
  · obtain ⟨hf, hf'⟩ := far_field hc
    refine make e ((hh.add (far_velocity hc)).mono hb) (fun _ => ?_) ?_
    · exact (ht.mono (by wp s)).add (hf'.mono (by wp s)) hh.reg hf.reg
    · simpa only [add_sub_cancel_left] using hf.sup

/-- Error on the fundamental cube. Only in the middle range do we
need the bound on the near part. -/
lemma error (hx : Ev (x ∈ cube 4))
    (he : 0.997*s.h ≤ s.m → s.m ≤ 1.003*s.h → Ev (x ∈ W.deck.dom) →
      s.K.g.Dom (f x - h x - W.deck.far h f x) (W.loss * W.deck.ℓ ^ (1.02:ℝ))) :
    s.K.Bd (-s.m - s.δ) ((P-R) x) := by
  change s.K.Bd _ (P x - R x)
  rcases s.ref_cases h f with ⟨_, _, e⟩ | ⟨low, e⟩ | ⟨ml, mu, e⟩
  · evrw [e]
    simp only [sub_self]
    exact .zero
  · evrw [e]
    exact (full_close hc x).mono (by wp s)
  evrw [e]
  simp only [printOn, cx_add, Pi.add_apply, add_sub_add_left_eq_sub]
  change s.K.Bd _ (Complex.ofReal (W.cut x * (f (W.ret x) - h (W.ret x))) -
    Complex.ofReal (W.cut x * W.deck.far h f (W.ret x)))
  simp only [← Complex.ofReal_sub, ← mul_sub]
  have hm := s.press_dom (f := f - h - W.deck.far h f) hx (he ml mu)
  exact Scale.of_dom_bd hm ((s.loss.bd.mul (s.mag_ℓ _).bd).mono (by wp s))

lemma veer_of
    (hv : ∀ x : ℋ (X 4), Ev (x ∈ W.deck.dom) → ∀ i : Fin 2,
      s.K.Bd s.δ (pd i.succ.succ f x)) :
    s.Veer H P R := by
  have ht := trio hc s.pos.le
    (full_velocity hc s.pos.le fun x hx i =>
      (hv x hx i).sub ((low_pd (hc.low x hx) _).mono s.pos.le))
  refine ⟨ht, ?_⟩
  by_cases hm : 0.997*s.h ≤ s.m ∧ s.m ≤ 1.003*s.h
  · refine .inr ⟨hm.1, hm.2, fun x hx hz => ?_⟩
    refine (s.K.bd_or_lo _ _).resolve_right fun hr => hz ?_
    refine error hc hx fun _ _ hd => hc.far_error x hd ?_
    evt [(s.mag_ℓ 0.90).bd.ev_lt hr (by wp s)] with hl
    have h : 0 ≤ W.deck.radius x := norm_nonneg _
    price
  · exact .inl (all_cube (ht.full.toField.sub ht.ref.toField).reg.per fun _ hx =>
      error hc hx fun a b _ => (hm ⟨a, b⟩).elim)

/-- An unbounded spatial slope in the reference comes from one in the original coefficient,
at a point in the deck fixed by the retraction. This only happens in the thick case. -/
lemma trouble (i : Fin 2) (hx : Ev (x ∈ cube 4))
    (hs : ¬ s.K.Bd 0 (pd i.succ.succ R x)) :
    0.997*s.h ≤ s.m ∧ Ev (W.ret x = x) ∧
    Ev (x ∈ W.deck.dom) ∧ ¬ s.K.Bd 0 (pd i.succ.succ f x) := by
  have hv := host_velocity hc.toRated
  rcases s.ref_cases h f with ⟨_, hm, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩
  · evrw [e] at hs
    refine ⟨by wp s, ?_⟩
    by_contra! h
    apply hs
    exact full_pd hc _ le_rfl hx fun hx' he =>
      (h he hx').sub (low_pd (hc.low x hx') _)
  · evrw [e] at hs; exact (hs (hv.dy i x)).elim
  · evrw [e] at hs; exact (hs ((hv.add (far_velocity hc)).dy i x)).elim

end Leading

/-- For `v`, actual screen slope from `Table.force`. The error bound is
except near the waist in the middle range. -/
lemma veer (s : Scene W) :
    s.Veer (cx W.printed.H.v) (cx W.printed.P.v) (cx W.printed.R.v) := by
  refine veer_of s.table.v fun x hx i => ?_
  rw [← screen.eq_succ]
  exact Scale.of_dom_bd (s.table.force i x hx) (by dominance only [s.shutter])

/-- Regular tables give first-class trios (including global error). -/
lemma regular (hc : Opt.Regular s.K W.deck W.loss h f) : s.First H P R := by
  have ht := trio hc.toLeading le_rfl
    (full_velocity hc.toLeading le_rfl fun x hx i => by
      rw [← screen.eq_succ i]
      exact rated_val (k := .b) (hc.transverse i) (by rw [charge]; wp s) hx)
  exact ⟨ht, all_cube (ht.full.toField.sub ht.ref.toField).reg.per fun x hx =>
    error hc.toLeading hx fun _ _ => hc.global_error x⟩

lemma force (s : Scene W) (i : Fin 2) (hx : Ev (x ∈ cube 4))
    (hs : ¬ s.K.Bd 0 (pd i.succ.succ (cx W.printed.R.v) x)) :
    0.997*s.h ≤ s.m ∧ Ev (W.ret x = x) ∧ Ev (x ∈ W.deck.strong) := by
  obtain ⟨hm, he, ho, hd⟩ := trouble s.table.v i hx hs
  refine ⟨hm, he, ?_⟩
  by_contra hn
  apply hd
  rw [← screen.eq_succ]
  exact Scale.Bd.zero_iff.mpr (s.table.calm i x ho (Ev.not_iff.mpr hn))

end Scene
end

/-!
## Coefficient printing: the Synced interface
-/

namespace Scene
open Axial

variable {W : ℋ Window} (s : Scene W)

/-! ### Scalar components of vector table entries -/

section Proj
variable {s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h f : ℋ (X 4 → E)} {b : ℋ ℝ} (L : E →L[ℝ] ℝ) {k : Axial.Flag}

lemma env_proj (hf : Opt.Envelope s.K W.deck W.loss b f) :
    Opt.Envelope s.K W.deck W.loss b (fun x => L (f x)) := by
  obtain ⟨F, hm, hF⟩ := hf
  refine ⟨fun z => L (F z), ?_, fun x hx θ => (hF x hx θ).clm L⟩
  evt [hm]
  intro x hx
  exact ⟨fun θ => congrArg L ((hm x hx).1 θ), congrArg L (hm x hx).2⟩

lemma pair_proj (hc : Opt.Pair s.K W.deck W.loss b h f) :
    Opt.Pair s.K W.deck W.loss b (fun x => L (h x)) (fun x => L (f x)) where
  slow x hx := (hc.slow x hx).clm L
  env := env_proj L hc.env
  off := hc.off.mono fun hh x hx hu => congrArg L (hh x hx hu)

lemma rated_proj (hc : Opt.Rated s.K W.deck W.loss k h f) :
    Opt.Rated s.K W.deck W.loss k (fun x => L (h x)) (fun x => L (f x)) where
  slow x hx := (hc.slow x hx).clm L
  low x hx := (hc.low x hx).clm L
  env := by
    simpa only [Pi.sub_apply, map_sub] using! env_proj L hc.env
  localize x hx := by
    simpa only [map_sub] using (hc.localize x hx).clm L
  off := hc.off.mono fun hh x hx hu => congrArg L (hh x hx hu)

end Proj

/-! ### Local fidelity -/

lemma print_at {E : Type} [AddCommGroup E] [Module ℝ E]
    {w : Window} {x : X 4} (e : w.ret x = x ∧ w.cut x = 1)
    (h f : X 4 → E) : w.printOn h f x = f x := by
  simp only [printOn, Pi.add_apply, bank, Function.comp_apply, press,
    Pi.sub_apply, e, one_smul, add_sub_cancel]

include s

/-- The coupling extension agrees on the patch. -/
public lemma pullback_eq {k : Shape} {C : ℋ (Coupler k)} :
    Ev (Set.EqOn (W.pullback C) (C.actual ∘ W.deck.act.y) W.patch) := by
  evt [s.ret_patch] with h
  intro x hx
  exact print_at (h x hx) _ _

/-! ### Supply -/

/-- All supply conditions. -/
public theorem synced : s.Synced W.printed := by
  have t {z : Coef} {k : Axial.Flag} (hz : z.In k) := s.table.tagged k _ hz
  exact {
    used := s.ret_patch.mono fun h x hx _ => print_at (h x hx) _ _
    track := s.ret_mem
    c i := regular (s.table.shift i)
    v := s.veer
    b := regular s.table.lapse
    β i := regular (s.table.beta i)
    blades i j := regular (s.table.screen_vec i (screen j))
    force _ hx i := s.force i hx
    reg i j := by
      let L : Mat 4 →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i : X 4 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj j : Mat 4 →L[ℝ] X 4)
      exact pair_field (pair_proj L s.table.jac_inv) s.cost.bd
    l i := rated_c (rated_proj (ContinuousLinearMap.proj i) (s.table.frame 1))
    coef z := pair_field (s.table.grade _ _ z.grade)
      ((s.cost.bd.pow _).mono (by wp s))
    czero := by
      evt []
      change W.printed.extend (Coef.val 0) = _
      funext x
      rw [Coef.val_zero]
      simp [printed, printOn, press, bank]
    tagged hz := (rated_c (t hz)).sup
    dd hz := rated_d_dy (t hz)
    tagged_b hz := rated_b (t hz)
    tagged_B hz := rated_B (t hz)
    mild hz := rated_mild (t hz)
    heavy hz := rated_heavy (t hz)
  }

/-- Off the shutter, we also represent the host medium there. -/
public lemma printing_off :
    Ev (W.printed.M.Agrees W.deck.host (W.patch ∩ {x | W.deck.w < |x 0|})) := by
  evt [s.synced.agrees, s.table.valid] with h hv
  have fr (x : X 4) (hx : x ∈ W.patch ∩ {x : X 4 | W.deck.w < |x 0|})
      (i j) : W.deck.act.fr i x j = W.deck.host.fr i x j :=
    congrFun ((hv.off x (h.sub hx.1) hx.2).2.2.2.2.2 i) j
  exact {
    valid := hv.host
    isOpen := h.isOpen.inter (isOpen_lt continuous_const (continuous_apply 0).abs)
    sub := by rw [hv.same]; exact fun _ hx => h.sub hx.1
    coef z x hx := (h.coef z hx.1).trans
      (hv.generated_off z.generated x (h.sub hx.1) hx.2)
    reg i j x hx := (h.reg i j hx.1).trans
      (congrArg (fun z => z.inv j i) (hv.J_off x (h.sub hx.1) hx.2))
    beta i x hx := (h.beta i hx.1).trans (fr x hx _ _)
    l i x hx := (h.l i hx.1).trans (fr x hx _ _)
    e i j x hx := (h.e i j hx.1).trans (fr x hx _ _)
  }

variable {k : Shape} {C : ℋ (Coupler k)}

/-- Coupling estimates. -/
public lemma linked (h : s.Admits C) : s.Linked (W.pullback C) := by
  intro z
  refine (pair_field (pair_proj z.toContinuousLinearMap h) s.cost.bd).congr ?_
  evt []
  apply congrArg cx
  funext x
  simp only [pullback, printOn, Pi.add_apply, press, Pi.sub_apply,
    bank, Function.comp_apply, map_add, map_smul, map_sub]
  rfl

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window
