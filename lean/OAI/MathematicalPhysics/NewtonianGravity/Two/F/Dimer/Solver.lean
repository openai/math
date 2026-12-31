module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Goals
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible

/-!
# Solving the planar dynamics

* Solver in raw boxes (`Valid.solver`).
* Dimer limiting map at compact and growing scales
  (`Valid.window`, `Valid.window_d`, `Valid.onBoard`).
* Cone growth (`Valid.rise`).

## Raw short edge solver

Given input position and momentum, we invert the bond equations to get
the other endpoint, with estimates over a range of exponentially growing
scales. We only need existence, so use a direct 2D intermediate value
theorem for the normalized triangular system.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul
open scoped Pair Gauge

/-! ### A Poincaré–Miranda variant -/

namespace Miranda

open Metric

private theorem same {h : Pair → ℝ} (hc : ContinuousOn h (sphere 0 1)) :
    ∃ x ∈ sphere (0 : Pair) 1, h x = h (-x) := by
  have hn {x : Pair} (hx : x ∈ sphere 0 1) : -x ∈ sphere 0 1 := by
    simpa only [mem_sphere, dist_zero_right, norm_neg] using hx
  have hc' : ContinuousOn (fun x => h (-x)) (sphere 0 1) :=
    hc.comp continuous_neg.continuousOn (fun _ hx => hn hx)
  have hs : IsConnected (sphere (0 : Pair) 1) :=
    isConnected_sphere (by norm_num [Pair]) _ zero_le_one
  obtain ⟨a, ha⟩ := hs.nonempty
  rcases le_total (h a) (h (-a)) with h | h
  · exact hs.2.intermediate_value₂ ha (hn ha) hc hc' h (by rwa [neg_neg])
  · exact hs.2.intermediate_value₂ (hn ha) ha hc hc' (by rwa [neg_neg]) h

private theorem ray {f : Pair → Pair}
    (hf : ∀ x, ‖x‖ < 2 → ContinuousAt f x ∧ f x ≠ 0) :
    ∃ x, ‖x‖ = 1 ∧ 0 ≤ (f x).1 * (f (-x)).1 ∧ 0 ≤ (f x).2 * (f (-x)).2 := by
  let U := ball (0 : Pair) 2
  let : ContractibleSpace U :=
    (convex_ball ..).contractibleSpace ⟨_, mem_ball_self (by norm_num)⟩
  have hs : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  simp only [← dist_zero_right, ← mem_ball] at hf
  let e := Complex.equivRealProdCLM.symm
  have hc : ContinuousOn (e ∘ f) U := e.continuous.comp_continuousOn
    (fun x hx => (hf x hx).1.continuousWithinAt)
  have hn : 0 ∉ (e ∘ f) '' U := fun ⟨x, hx, h⟩ =>
    (hf x hx).2 (e.injective (h.trans (map_zero e).symm))
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_ball hc hn
  have hu : sphere 0 1 ⊆ U := fun x hx => lt_of_eq_of_lt (mem_sphere.mp hx) (by norm_num)
  have : ContinuousOn (fun x => (L x).im) (sphere 0 1) :=
    Complex.continuous_im.comp_continuousOn (hL.mono hu)
  obtain ⟨x, hx, hl⟩ := same this
  have hx' : -x ∈ sphere 0 1 := by simpa only [mem_sphere, dist_zero_right, norm_neg] using hx
  refine ⟨x, by simpa only [mem_sphere, dist_zero_right] using hx, ?_⟩
  have he' (y) (hy : y ∈ sphere 0 1) : e (f y) = Complex.exp (L y) := (he (hu hy)).symm
  change 0 ≤ (e (f x)).re * (e (f (-x))).re ∧ 0 ≤ (e (f x)).im * (e (f (-x))).im
  rw [he' _ hx, he' _ hx', Complex.exp_re, Complex.exp_re, Complex.exp_im, Complex.exp_im, hl]
  constructor <;> rw [mul_mul_mul_comm, ← sq] <;> positivity

variable [World] {g : Gauge (Ul ℝ)}

/-- Two scalar equations with diagonal leading part have a bounded solution.

Proof: if no zero, the direction of the output admits an argument; then
two antipodal inputs on the unit circle have outputs in the same direction. -/
theorem find {a b : Ul ℝ} {f : Ul Pair → Ul Pair}
    (hf : ∀ z, un z ≼⟦g⟧ 1 → UCont 1 f z ∧
      (f z).fst - a * z.fst ≺⟦g⟧ a ∧ (f z).snd - b * z.snd ≺⟦g⟧ b) :
    ∃ z, un z ≼⟦g⟧ 1 ∧ f z = 0 := by
  obtain ⟨f, rfl⟩ := (hf 0 (by trop)).1.internal
  by_contra! hn
  have hc (z) (hz : un z < 2) :
      Ul.std (ContinuousAt (X := Pair) (Y := Pair)) f z ∧ f z ≠ 0 := by
    have hz' : un z ≼⟦g⟧ 1 := by trop [hz]
    refine ⟨?_, hn z hz'⟩
    transfer [(hf z hz').1.cont 0 (by simp)]
    exact fun h => h.continuousAt
  obtain ⟨z, hz, hx, hy⟩ : ∃ z, un z = 1 ∧
      0 ≤ (f z).fst * (f (-z)).fst ∧ 0 ≤ (f z).snd * (f (-z)).snd := by
    transfer [hc]
    exact ray
  obtain ⟨-, hx₁, hy₁⟩ := hf z (by trop [hz])
  obtain ⟨-, hx₂, hy₂⟩ := hf (-z) (by trop [hz])
  rw [show (-z).fst = -z.fst by transfer; rfl] at hx₂
  rw [show (-z).snd = -z.snd by transfer; rfl] at hy₂
  have hx' : z.fst ≺⟦g⟧ 1 := by trop [hx₁, hx₂, hx]
  have hy' : z.snd ≺⟦g⟧ 1 := by trop [hy₁, hy₂, hy]
  rw [un_prod] at hz
  trop [hx', hy', hz]

end Miranda

namespace Scene

variable [World] (S : Scene)

/-! ### Raw edge law -/

/-- Prediction for next center. -/
def predY (q : Bool) (r : Ul Raw) :=
  r.snd.snd - Tuned.wall q * r.fst.snd

/-- Prediction for next binding once next center is given. -/
def predF (q : Bool) (r : Ul Raw) (y : Ul ℝ) :=
  S.t.D S.H S.h q * r.fst.fst + S.t.S S.h q * y + (y - r.fst.fst)^(2:ℕ) - r.snd.fst

def predU (q : Bool) (r : Ul Raw) (y : Ul ℝ) :=
  -S.t.S S.h q * r.fst.fst - S.t.D S.H S.h q * y + (y - r.fst.fst)^(2:ℕ) - r.fst.snd

def predV (q : Bool) (r : Ul Raw) (f : Ul ℝ) :=
  r.fst.fst - Tuned.wall q * f

structure Scale (a b : Ul ℝ) : Prop where
  lo : S.t.ρ ≼⟦S.g⟧ a
  hi : a ≼⟦S.g⟧ S.s (-3.9)
  cases : (a ≼⟦S.g⟧ 1 ∧ b = a) ∨ (1 ≼⟦S.g⟧ a ∧ b = a^(2:ℕ))

structure Predict (a b : Ul ℝ) (q : Bool) (r : Ul Raw) : Prop where
  x : r.fst.fst ≼⟦S.g⟧ a
  f : r.fst.snd ≼⟦S.g⟧ b
  y : predY q r ≼⟦S.g⟧ a
  next : S.predF q r (predY q r) ≼⟦S.g⟧ b

structure Follow (a b : Ul ℝ) (q : Bool) (r w : Ul Raw) : Prop where
  bond : S.Bond q r w
  y : w.fst.fst - predY q r ≼⟦S.g⟧ S.s 0.05 * a
  y' : w.fst.fst - predY q r ≼⟦S.g⟧ S.s 0.05 * S.t.ρ * b
  f : w.fst.snd - S.predF q r w.fst.fst ≼⟦S.g⟧ S.s 0.05 * a^(2:ℕ)
  u : w.snd.fst - S.predU q r w.fst.fst ≼⟦S.g⟧ S.s 0.05 * a^(2:ℕ)
  v : w.snd.snd - predV q r w.fst.snd ≼⟦S.g⟧ S.s 0.05 * a
  v' : w.snd.snd - predV q r w.fst.snd ≼⟦S.g⟧ S.s 0.05 * S.t.ρ * b

/-! ### The triangular solve

On an `(a,b)` position box for the raw law, use center width `c` the
smaller (in magnitude) of `a` and `ρ * b`. Given a trial center within that
width of the prediction, the binding prediction recalculated at the trial
center still fits the box. Use it plus a width-`b` perturbation as trial
binding. Thus in (binding perturbation, center perturbation), the two
momentum equations have diagonal leading part. -/

variable {S}

private theorem grad_cont (h : S.Valid) (q : Bool) {x y : Ul Bed}
    (hx : un x ≼⟦S.g⟧ S.s (-9)) (hy : un y ≼⟦S.g⟧ S.s (-9)) :
    UCont 1 (S.t.grad S.c.toCal q x) y := by
  have ha : un (S.t.ends q x y) ≺⟦S.g⟧ 1 := by
    tide [h.decode_tiny q hx, h.decode_tiny (!q) hy] unfolding [Tuned.ends]
  have hc : UCont 1 (S.t.ends q x) y := by
    unfold Tuned.ends Tuned.decode
    ujet
  have hcy : UCont 1 (fun y => S.t.elim (S.t.ends q x y)) y :=
    hc.post ((h.elim_good (by rwa [sub_zero])).ucont.of_le le_top)
  have hp := (h.patches ha).1
  have he (y) : (S.t.ends q x y).fst = S.t.decode q x := fst_pair ..
  unfold outPatch at hp
  rw [he] at hp
  unfold Tuned.grad
  simp only [fst_pair, he]
  ujet [hcy, h.tuned.Gs, h.tuned.Gl]
  rw [sub_zero]
  exact hp

variable {a b : Ul ℝ}

/-- Position box for the raw law. -/
private def Box (S : Scene) (a b : Ul ℝ) (x : Ul Bed) :=
  x.fst ≼⟦S.g⟧ a ∧ x.snd ≼⟦S.g⟧ b

private theorem Box.small {x} (hx : Box S a b x) (h : S.Valid) (hs : S.Scale a b) :
    un x ≼⟦S.g⟧ S.s (-9) := by
  rw [un_prod]
  tide [hs.cases, hs.hi, h.small.tiny, hx.1, hx.2]

private theorem Box.flect {x} (hx : Box S a b x) : Box S a b (flect x) := by
  simp only [Box, F.flect, fst_pair, snd_pair]
  tide [hx.1, hx.2]

private theorem Scale.sq (hs : S.Scale a b) : a ^ (2:ℕ) ≼⟦S.g⟧ b := by tide [hs.cases]

private theorem coupling (h : S.Valid) (q) :
    S.t.S S.h q ≼⟦S.g⟧ S.t.ρ⁻¹ := by
  cases q <;> simp only [Tuned.S, Bool.cond_false, Bool.cond_true] <;>
    grade h.small [h.tuned.ρ] unfolding [Scene.h]

variable {q : Bool} {r : Ul Raw}

private theorem trial_fits (h : S.Valid) (hs : S.Scale a b) (hp : S.Predict a b q r)
    {c} (hc : c ≼⟦S.g⟧ a) (hc' : c ≼⟦S.g⟧ S.t.ρ * b)
    {α β} (ha : α ≼⟦S.g⟧ 1) (hb : β ≼⟦S.g⟧ 1) :
    let y := predY q r + c * β
    Box S a b (pair y (S.predF q r y - b * α)) := by
  intro y
  simp only [Box, fst_pair, snd_pair]
  have hy : y ≼⟦S.g⟧ a := by tide [hp.y, hc, hb] unfolding [y]
  have he : S.predF q r y = S.predF q r (predY q r) + S.t.S S.h q * (c * β) +
      (y - r.fst.fst)^(2:ℕ) - (predY q r - r.fst.fst)^(2:ℕ) := by
    grade [] unfolding [predF, y]
  rw [he]
  exact ⟨hy, by tide [hs.sq, hp.next, hp.x, hp.y, hy, hc', hb, ha, coupling h q]⟩

private theorem exists_width (h : S.Valid) (hs : S.Scale a b) :
    ∃ c, c ≼⟦S.g⟧ a ∧ c ≼⟦S.g⟧ S.t.ρ * b ∧ (c = a ∨ c = S.t.ρ * b) ∧
      c ≠ 0 ∧ b ≠ 0 := by
  by_cases he : a ≼⟦S.g⟧ S.t.ρ * b
  · exact ⟨a, by tide [hs.lo, hs.sq, h.tuned.ρ_neg, he]⟩
  · exact ⟨S.t.ρ * b, by tide [hs.lo, hs.sq, h.tuned.ρ_neg, he]⟩

/-- Solve for the offset in the second position producing the exact bond law. -/
private theorem position (h : S.Valid) (hs : S.Scale a b) (hp : S.Predict a b q r) :
    ∃ y, Box S a b y ∧ r.snd = S.t.grad S.c.toCal q r.fst y := by
  obtain ⟨c, hc, hc', hmin, hcn, hbn⟩ := exists_width h hs
  let Y (z : Ul Pair) := predY q r + c * z.snd
  let u (z : Ul Pair) := pair (Y z) (S.predF q r (Y z) - b * z.fst)
  let g := S.t.grad S.c.toCal q r.fst
  have hx : Box S a b r.fst := ⟨hp.x, hp.f⟩
  have hu {z} (hz : un z ≼⟦S.g⟧ 1) : Box S a b (u z) :=
    trial_fits h hs hp hc hc' (by pgrade h.small [hz]) (by pgrade h.small [hz])
  refine Exists.elim
    (Miranda.find (g := S.g) (a := b) (b := c) (f := fun z => g (u z) - r.snd) ?_)
    (fun z h => ⟨u z, hu h.1, (sub_eq_zero.mp h.2).symm⟩)
  intro z hz
  have hz' := hu hz
  have huc : UCont 1 u z := by unfold u Y predF; ujet
  refine ⟨(huc.post (grad_cont h q (hx.small h hs) (hz'.small h hs))).sub (UCont.const _), ?_⟩
  obtain ⟨h₁, h₂, h₂'⟩ := h.tuned.approx _ _ hs.lo hs.hi hs.cases q _ _ hx.1 hx.2 hz'.1 hz'.2
  have he₁ : S.t.D S.H S.h q * r.fst.fst + S.t.S S.h q * (u z).fst +
      ((u z).fst - r.fst.fst)^(2:ℕ) - (u z).snd = r.snd.fst + b * z.fst := by
    pgrade [] unfolding [u, predF]
  have he₂ : (u z).fst + Tuned.wall q * r.fst.snd = r.snd.snd + c * z.snd := by
    pgrade [] unfolding [u, Y, predY]
  rw [he₁] at h₁
  rw [he₂] at h₂ h₂'
  rw [ufst_sub, usnd_sub, sub_sub, sub_sub]
  constructor
  · tide [h.small.tiny, hs.sq, hbn, h₁] unfolding [g]
  · tide [h.small.tiny, hcn, hmin, h₂, h₂'] unfolding [g]

private theorem neg_le {g : Gauge (Ul ℝ)} {x y} (h : x ≼⟦g⟧ y) :
    -x ≼⟦g⟧ y := by trop [h]

/-- Raw edge solver. If the input and its prediction at a scale `(a,b)`
fit the allowed boxes, there exists a bonded output, with the stated errors. -/
theorem Valid.solver (h : S.Valid) (hs : S.Scale a b) (hp : S.Predict a b q r) :
    ∃ w, S.Follow a b q r w := by
  obtain ⟨y, hy, he⟩ := position h hs hp
  have hx : Box S a b r.fst := ⟨hp.x, hp.f⟩
  let k := S.t.grad S.c.toCal q (flect y) (flect r.fst)
  let w := pair y (swapP k)
  have hw : w.fst = y := fst_pair ..
  have hw' : w.snd = swapP k := snd_pair ..
  have hb : S.Bond q r w := by
    refine ⟨hx.small h hs, ?_, ?_, ?_⟩
    · unfold SmallRaw; rw [hw]; exact hy.small h hs
    · rwa [hw]
    · rw [hw, hw', swapP_swapP]
  obtain ⟨hf, hy₁, hy₂⟩ := h.tuned.approx _ _ hs.lo hs.hi hs.cases q _ _ hx.1 hx.2 hy.1 hy.2
  rw [← he] at hf hy₁ hy₂
  obtain ⟨hu, hv₁, hv₂⟩ := h.tuned.approx _ _ hs.lo hs.hi hs.cases q _ _
    hy.flect.1 hy.flect.2 hx.flect.1 hx.flect.2
  refine ⟨w, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hw]
  · convert neg_le hy₁ using 1
    grade [] unfolding [predY]
  · convert neg_le hy₂ using 1
    grade [] unfolding [predY]
  · convert hf using 1
    grade [] unfolding [predF]
  · rw [hw']
    convert hu using 1
    pgrade [] unfolding [predU, k, swapP, flect]
  · rw [hw']
    convert neg_le hv₁ using 1
    pgrade [] unfolding [predV, k, swapP, flect]
  · rw [hw']
    convert neg_le hv₂ using 1
    pgrade [] unfolding [predV, k, swapP, flect]

end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Dimer limit in moving windows

The planar direct dimer map (`Scene.run`) is controlled through the two limiting
polynomial steps, on windows ranging from bounded size all the way to the input
of the last dimer in the escape. In bounded windows we also record the spatial
information and discharge `OnBoard`.

These are value estimates first. We get tangents afterwards by interpolation
on affine probes.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

def aim (m b : ℝ) : Bool → State → State
  | true => weak m b ∘ strong
  | false => weak m b

theorem aim_smooth (m b : ℝ) (q) : ContDiff ℝ 1 (aim m b q) := by
  have hw : ContDiff ℝ 1 (weak m b) := by unfold weak; cd
  cases q
  · exact hw
  · exact hw.comp (by unfold strong; cd)

namespace Scene
open Ul
open scoped Gauge Pair
local notation "std" => Ul.std

variable [World] (S : Scene)

/-- Allowed window scales. -/
def Span (l : Ul ℝ) : Prop := l ≼⟦S.g⟧ S.s (-2.2) ∧ S.s 0 ≼⟦S.g⟧ l

def InBox (l w : Ul ℝ) (z : Ul State) : Prop :=
  z.fst.fst ≼⟦S.g⟧ w*l ∧ z.fst.snd ≼⟦S.g⟧ w*l^(2:ℕ) ∧
    z.snd.fst ≼⟦S.g⟧ w*l ∧ z.snd.snd ≼⟦S.g⟧ w*l

def OutBox (l w : Ul ℝ) (z : Ul State) : Prop :=
  z.fst.fst ≼⟦S.g⟧ w*l ∧ z.fst.snd ≼⟦S.g⟧ w*l^(2:ℕ) ∧
    z.snd.fst ≼⟦S.g⟧ w*l^(2:ℕ) ∧ z.snd.snd ≼⟦S.g⟧ w*l

/-! ### Polynomial models -/

@[ultra] def first (z : Ul State) : Ul State :=
  pair (pair z.fst.fst (z.fst.snd - 8*z.fst.fst^(2:ℕ)))
    (pair z.snd.fst (z.snd.snd - 8*z.snd.fst))

@[ultra] def last (z : Ul State) : Ul State :=
  let d := S.H/4 - S.h
  let Z := z.fst.fst
  let ζ := Z + z.snd.snd/2
  let u := ζ + Z
  pair (pair ζ (z.fst.snd - (d + S.h)*u + 2*u^(2:ℕ)))
    (pair ((-2*z.snd.fst - z.fst.snd + S.h*ζ + d*Z - u^(2:ℕ))/2) (-z.snd.snd))

theorem first_eq (z) : std strong z = first z := by transfer; rfl

theorem last_eq (z) : std (weak S.m S.b) z = S.last z := by
  unfold last H Scene.h
  transfer
  have : (S.m + 2*S.m*S.b + 2)/4 - S.m*S.b/2 = (S.m+2)/4 := by ring
  rw [this]
  rfl

theorem aim_true (z) : std (aim S.m S.b true) z = S.last (first z) := by
  rw [← last_eq, ← first_eq]; transfer; rfl

theorem aim_false (z) : std (aim S.m S.b false) z = S.last z := S.last_eq z

/-! ### One edge -/

private theorem strong_eqs :
    S.t.D S.H S.h true = 2/S.t.ρ ∧ S.t.S S.h true = 2/S.t.ρ ∧
      Tuned.wall true = 0 ∧ signQ true = 1 ∧ signQ (!true) = -1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem weak_eqs :
    S.t.D S.H S.h false = 2 + (S.H/4-S.h)*S.t.ρ ∧ S.t.S S.h false = 2-S.h*S.t.ρ ∧
      Tuned.wall false = 1 ∧ signQ false = -1 ∧ signQ (!false) = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {S} {l : Ul ℝ} {x y z : Ul State}

namespace Valid

variable (h : S.Valid)
include h

private theorem scale (hl : S.Span l) : S.Scale (S.t.ρ*l) (S.t.ρ*l) := by
  have : S.t.ρ ≼⟦S.g⟧ S.t.ρ*l ∧ S.t.ρ*l ≼⟦S.g⟧ S.s (-3.9) ∧ S.t.ρ*l ≼⟦S.g⟧ 1 := by
    grade h.small varying hl.1 hl.2 [h.tuned.ρ]
  exact ⟨this.1, this.2.1, .inl ⟨this.2.2, rfl⟩⟩

private theorem predict (hl : S.Span l) (hx : S.InBox l 1 x) (q) :
    S.Predict (S.t.ρ*l) (S.t.ρ*l) q (S.enc q x) := by
  suffices
      let a := S.t.ρ*l
      let r := S.enc q x
      r.fst.fst ≼⟦S.g⟧ a ∧ r.fst.snd ≼⟦S.g⟧ a ∧ predY q r ≼⟦S.g⟧ a ∧
        S.predF q r (predY q r) ≼⟦S.g⟧ a from
    ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  cases q <;>
    pgrade h.small varying hl.1 hl.2 [h.tuned.ρ, hx, S.strong_eqs, S.weak_eqs]
      unfolding [InBox, enc, predY, predF, H, Scene.h]

private theorem edge {q a b w}
    (hw : S.Follow a b q (S.enc q x) w) :
    S.Edge q x (S.read (!q) w) := by
  unfold Edge
  rw [h.enc_read]
  exact hw.bond

theorem strong_edge (hl : S.Span l) (hx : S.InBox l 1 x) :
    ∃ y, S.Edge true x y ∧ S.InBox l (S.s 0.05) (y - first x) := by
  obtain ⟨w, hw⟩ := h.solver (h.scale hl) (h.predict hl hx true)
  refine ⟨_, h.edge hw, ?_⟩
  pgrade h.small varying hl.1 hl.2 [h.tuned.ρ, hx, hw.y', hw.f, hw.u, hw.v', S.strong_eqs]
    unfolding [InBox, first, read, enc, predY, predF, predU, predV]

theorem weak_edge (hl : S.Span l) (hx : S.InBox l 1 x) :
    ∃ z, S.Edge false x z ∧ S.OutBox l (S.s 0.05) (z - S.last x) := by
  obtain ⟨w, hw⟩ := h.solver (h.scale hl) (h.predict hl hx false)
  refine ⟨_, h.edge hw, ?_⟩
  pgrade h.small varying hl.1 hl.2 [h.tuned.ρ, hx, hw.y', hw.f, hw.u, hw.v', S.weak_eqs]
    unfolding [InBox, OutBox, last, read, enc, predY, predF, predU, predV, H, Scene.h]

theorem span_one : S.Span 1 := by unfold Span; grade h.small []

theorem box_bound (hl : S.Span l) (hx : S.InBox l 1 x) : un x ≼⟦S.g⟧ S.s (-6) := by
  pgrade h.small varying hl.1 hl.2 [hx] unfolding [InBox]

private theorem weak_bound (hl : S.Span l) (hx : S.InBox l 1 x)
    (err : S.OutBox l (S.s 0.05) (z - S.last x)) :
    un z ≼⟦S.g⟧ S.s (-6) := by
  pgrade h.small varying hl.1 hl.2 [hx, err] unfolding [InBox, OutBox, last, H, Scene.h]

end Valid

/-! ### The direct step -/

private theorem Transfer.end_eq {q A} (t : S.Transfer q x z A) :
    S.run q x = z := by
  rw [run, t.eqn, fst_pair]

namespace Valid

variable (h : S.Valid)
include h

private theorem dimer (hl : S.Span l) (hx : S.InBox l 1 x) :
    let z := S.run true x
    ∃ y, S.Transfer true x z (S.edgeMat false y z * S.edgeMat true x y) ∧
      S.InBox l (S.s 0.05) (y - first x) ∧ S.OutBox l (S.s 0.05) (z - S.last (first x)) := by
  obtain ⟨y, a, ha⟩ := h.strong_edge hl hx
  have hy : S.InBox l 1 y := by
    pgrade h.small varying hl.1 hl.2 [hx, ha] unfolding [InBox, first]
  obtain ⟨z, b, hb⟩ := h.weak_edge hl hy
  have t := h.from_dimer (h.box_bound hl hx) (h.weak_bound hl hy hb) a b
  rw [t.end_eq]
  refine ⟨y, t, ha, ?_⟩
  pgrade h.small varying hl.1 hl.2 [hx, ha, hb] unfolding [InBox, OutBox, last, first, H, Scene.h]

/-- Planar direct step in moving windows. -/
theorem window (hl : S.Span l) (hx : S.InBox l 1 x) (q : Bool) :
    (S.tack q).Runs (pair x 0) (pair (S.run q x) 0) ∧
      S.OutBox l (S.s 0.05) (S.run q x - std (aim S.m S.b q) x) := by
  cases q
  · obtain ⟨z, b, hb⟩ := h.weak_edge hl hx
    have t := h.from_weak (h.box_bound hl hx) (h.weak_bound hl hx hb) b
    rw [aim_false, t.end_eq]
    exact ⟨t.toRuns, hb⟩
  · obtain ⟨_, t, _, err⟩ := h.dimer hl hx
    rw [aim_true]
    exact ⟨t.toRuns, err⟩

theorem run_diff (hl : S.Span l) (hx : S.InBox l 1 x) (q : Bool) : UCont 1 (S.run q) x := by
  unfold run; ujet [(h.safe_tack q).diff (h.window hl hx q).1.dom]

end Valid

/-! ### Bounded windows -/

theorem in_one (S : Scene) (hx : un x ≼⟦⊥⟧ 1) : S.InBox 1 1 x := by
  have hx' : un x ≼⟦S.g⟧ 1 := by tide [hx]
  pgrade [hx'] unfolding [InBox]

theorem Valid.compact (h : S.Valid) (hx : un x ≼⟦⊥⟧ 1) (q : Bool) :
    un (S.run q x - std (aim S.m S.b q) x) ≼⟦S.g⟧ S.s 0.01 := by
  have e := (h.window h.span_one (S.in_one hx) q).2
  pgrade h.small [e] unfolding [OutBox]

private theorem Valid.matrix (h : S.Valid) (hx : un x ≼⟦⊥⟧ 1) :
    S.HasMatrix (pack (S.tack true).f) x := by
  obtain ⟨y, t, hy, hz⟩ := h.dimer h.span_one (S.in_one hx)
  have df := (h.safe_tack true).diff t.dom
  refine ⟨df.diff, y, S.run true x, ?_⟩
  rw [df.internal.app_pack]
  have e : un (y - first x) ≺⟦S.g⟧ 1 ∧ un (S.run true x - S.last (first x)) ≺⟦S.g⟧ 1 ∧
      y.fst.fst - x.fst.fst ≼⟦S.g⟧ S.s 0.01 := by
    pgrade h.small [hy, hz] unfolding [InBox, OutBox, first]
  have ey : un (y - first x) ≺⟦⊥⟧ 1 := by tide [e.1]
  have ez : un (S.run true x - S.last (first x)) ≺⟦⊥⟧ 1 := by tide [e.2.1]
  have b : un y ≼⟦⊥⟧ 1 ∧ un (S.run true x) ≼⟦⊥⟧ 1 := by
    pgrade [hx, ey, ez] unfolding [first, last, H, Scene.h]
  exact ⟨b.1, b.2, e.2.2, t.eqn, t.normal⟩

/-- The compact implementation hypotheses, including location at the gate:
use the reversed weak edge entering the state. -/
theorem Valid.onBoard (h : S.Valid) : S.OnBoard where
  runs hx := (h.window h.span_one (S.in_one hx) true).1
  estimate hx := h.compact hx true
  matrix hx := h.matrix hx
  pier {x} hx := by
    have hs : un (swapState x) ≼⟦⊥⟧ 1 := by pgrade [hx] unfolding [swapState]
    obtain ⟨_, b, _⟩ := h.weak_edge h.span_one (S.in_one hs)
    unfold Edge at b
    rw [show S.enc false (swapState x) = _ from S.swap_enc true x] at b
    have n := b.swap.pre_near h
    rw [swapR_swapR] at n
    rw [gate_plane]
    exact n

end Scene

/-! ### Interpolation on probes -/

open Ul
open scoped Gauge Pair
local notation "std" => Ul.std

variable [World]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Gauge.Scale (Ul ℝ)}

theorem Moderate.sub {p q : Ul E → Ul F} {x}
    (hp : Moderate s p x) (hq : Moderate s q x) :
    Moderate s (fun y => p y - q y) x := by
  obtain ⟨a, hp⟩ := hp
  obtain ⟨b, hq⟩ := hq
  have h : s a ≼⟦s.gauge⟧ s b ∨ s b ≼⟦s.gauge⟧ s a := by trop []
  exact h.elim (fun h => ⟨b, (hp.mono h).sub hq⟩) (fun h => ⟨a, hp.sub (hq.mono h)⟩)

theorem Moderate.slope {p : Ul ℝ → Ul E} (hp : Moderate s p 0)
    (hs : s.Small) (a : ℚ) {w} (hw : s a ≼⟦s.gauge⟧ w)
    (hv : ∀ t, t ≺⟦s.gauge⟧ 1 → un (p t) ≼⟦s.gauge⟧ w) :
    un (ud p 0 1) ≼⟦s.gauge⟧ w := by
  obtain ⟨b, hp⟩ := hp
  have e := s.add (b-a) a
  rw [sub_add_cancel] at e
  have h := hp.improve hs (b-a) (by trop [hw, e]) (d := w) (fun t ht => hv t (by trop [ht]))
  simpa only [un_real, abs_one, mul_one] using h.ud_le le_top 1

@[ultra] def probe (x v : Ul E) (t : Ul ℝ) := x + t • v

theorem probe_zero (x v : Ul E) : probe x v 0 = x := by transfer; simp

theorem ud_probe {f : Ul E → Ul F} {x} (hf : UCont 1 f x) (v : Ul E) :
    ud (fun t => f (probe x v t)) 0 1 = ud f x v := by
  have hc : UCont 1 (probe x v) 0 := by unfold probe; ujet
  rw [ud_comp (g := f) (by rw [probe_zero]; exact hf) hc, probe_zero]
  have e : ud (probe x v) 0 1 = v := by
    unfold probe
    udiff
    simp
  rw [e]

end

private theorem slope_real {s : Gauge.Scale (Ul ℝ)} {p : Ul ℝ → Ul ℝ} {c}
    (hp : Good s.gauge ⊤ p 0 (s c)) (hs : s.Small)
    {w} (hw : s 1 ≼⟦s.gauge⟧ w) (hv : ∀ t, t ≺⟦s.gauge⟧ 1 → p t ≼⟦s.gauge⟧ w) :
    ud p 0 1 ≼⟦s.gauge⟧ w :=
  un_le.mp (Moderate.slope ⟨c, hp⟩ hs 1 hw (fun t ht => un_le.mpr (hv t ht)))

namespace Scene

variable {S : Scene} {l : Ul ℝ} {x v : Ul State}

private theorem Valid.slope (h : S.Valid) (hl : S.Span l)
    {p : Ul ℝ → Ul State} (hp : Moderate S.s p 0)
    (hv : ∀ t, t ≺⟦S.g⟧ 1 → S.OutBox l (S.s 0.05) (p t)) :
    S.OutBox l (S.s 0.05) (ud p 0 1) := by
  obtain ⟨_, hp⟩ := hp
  have hw : S.s 1 ≼⟦S.g⟧ S.s 0.05*l ∧ S.s 1 ≼⟦S.g⟧ S.s 0.05*l^(2:ℕ) := by
    grade h.small varying hl.1 hl.2 []
  have hc : UCont 1 p 0 := hp.ucont.of_le le_top
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ud_fst hc, ← ud_fst hc.fst]
    exact slope_real hp.fst.fst h.small hw.1 (fun t ht => (hv t ht).1)
  · rw [← ud_fst hc, ← ud_snd hc.fst]
    exact slope_real hp.fst.snd h.small hw.2 (fun t ht => (hv t ht).2.1)
  · rw [← ud_snd hc, ← ud_fst hc.snd]
    exact slope_real hp.snd.fst h.small hw.2 (fun t ht => (hv t ht).2.2.1)
  · rw [← ud_snd hc, ← ud_snd hc.snd]
    exact slope_real hp.snd.snd h.small hw.1 (fun t ht => (hv t ht).2.2.2)

private theorem Valid.last_plot (h : S.Valid) {p : Ul ℝ → Ul State}
    (hp : Good S.g ⊤ p 0 (S.s (-12))) :
    Moderate S.s (fun t => S.last (p t)) 0 := by
  refine ⟨-24, ?_⟩
  unfold last
  ujet [hp] <;> grade h.small [] unfolding [H, Scene.h]

private theorem Valid.aim_plot (h : S.Valid) {p : Ul ℝ → Ul State}
    (hp : Good S.g ⊤ p 0 (S.s (-6))) (q : Bool) :
    Moderate S.s (fun t => std (aim S.m S.b q) (p t)) 0 := by
  cases q
  · simp only [S.aim_false]
    exact h.last_plot (hp.mono (by grade h.small []))
  · have hp' : Good S.g ⊤ (fun t => first (p t)) 0 (S.s (-12)) := by
      unfold first
      ujet [hp]; grade h.small []
    simp only [S.aim_true]
    exact h.last_plot hp'

/-- Tangent estimate in the same moving windows as `window`. -/
theorem Valid.window_d (h : S.Valid) (hl : S.Span l) (hx : S.InBox l 1 x)
    (hv : S.InBox l 1 v) (q : Bool) :
    S.OutBox l (S.s 0.05) (ud (S.run q) x v - ud (std (aim S.m S.b q)) x v) := by
  have h₁ := h.run_diff hl hx q
  have h₂ : UCont 1 (std (aim S.m S.b q)) x := by
    refine ⟨internal_app _, fun j hj => ?_⟩
    transfer
    exact (aim_smooth ..).contDiffAt.of_le (by exact_mod_cast hj)
  rw [← ud_sub h₁ h₂, ← ud_probe (h₁.sub h₂)]
  have hp : Good S.g ⊤ (probe x v) 0 (S.s (-6)) := by
    unfold probe
    ujet
    tide [h.box_bound hl hx, h.box_bound hl hv]
  have fit t (ht : t ≺⟦S.g⟧ 1) : S.InBox l 1 (probe x v t) := by
    pgrade h.small varying hl.1 hl.2 [hx, hv, ht] unfolding [InBox, probe]
  refine h.slope hl ?_ (fun t ht => (h.window hl (fit t ht) q).2)
  have hp' : Moderate S.s (fun t => pair (probe x v t) (0 : Ul Pair)) 0 := by
    refine ⟨-6, ?_⟩
    ujet [hp]; tide []
  obtain ⟨c, hc⟩ := (h.safe_tack q).plot hp' (fun t ht =>
    (h.window hl (fit t (by tide [ht])) q).1.dom)
  exact Moderate.sub ⟨c, hc.fst⟩ (h.aim_plot hp q)

theorem Valid.compact_d (h : S.Valid) (hx : un x ≼⟦⊥⟧ 1) (hv : un v ≼⟦⊥⟧ 1) (q : Bool) :
    un (ud (S.run q) x v - ud (std (aim S.m S.b q)) x v) ≺⟦⊥⟧ 1 := by
  suffices un (ud (S.run q) x v - ud (std (aim S.m S.b q)) x v) ≺⟦S.g⟧ 1 by tide [this]
  pgrade h.small [h.window_d h.span_one (S.in_one hx) (S.in_one hv) q] unfolding [OutBox]

end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Cone growth through the moving windows

In the escaping cone the limiting polynomial dimer step is dominated by a
quadratic term: height nearly squares, two coordinates are merely linear in
the height, and tangent vectors stay in the cone as well. Use this with
slack, giving a step rule for the actual direct map.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
open U

theorem height_pos {x} (hx : cone x) : 0 < height x := by est [hx.1]

/-- In the cone, with stronger bounds depending on a reference height. -/
def Deep (l : ℝ) (v : State) : Prop :=
  cone v ∧
    v.1.1^2*l ≤ 64*(height v)^2 ∧
    v.2.2^2*l ≤ 64*(height v)^2

/-- Output (`y` and tangent `w`) grows the input `x`. -/
def Rise (x y w : State) : Prop :=
  0.8*(height x)^2 < height y ∧ height y < 1.2*(height x)^2 ∧
    Deep (height y) y ∧ Deep (height y) w

namespace Rise

/-! ### Polar expression

The leading variables are transparent here; flag `k = 1` for point,
`k = 2` to evaluate on tangent. -/

private def Q (v : State) := v.2.2 + height v
private def Z (v : State) := v.1.1 + Q v/2
private def L (v : State) := Z v + v.1.1

private def A (k : ℝ) (x v : State) := v.1.2 - 8*k*x.1.1*v.1.1
private def B (d h : ℝ) (v : State) := 2*v.2.1 - h*Z v - d*v.1.1

private def polar (d h k : ℝ) (x v : State) : State :=
  ((Z v, A k x v - (d+h)*L v + 2*k*(L x * L v)),
    (-(A k x v + B d h v + k*(L x * L v))/2, -Q v))

private def D (m : ℝ) := (m+2)/4
private def H (m b : ℝ) := m*b/2

private theorem value (m b : ℝ) (x) :
    aim m b true x = polar (D m) (H m b) 1 x x := by
  -- keep parentheses in the quadratic term
  have : x.2.2 - 8*x.2.1 = Q x := by unfold Q height; est
  simp only [aim, Function.comp_apply, weak, strong, this, polar, A, D, H, B, L, Z]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl) <;> dsimp only <;> est

private theorem tangent (m b : ℝ) (x v) :
    fderiv ℝ (aim m b true) x v = polar (D m) (H m b) 2 x v := by
  rw [show aim m b true = _ from funext (value m b)]
  unfold polar A B L Z Q height
  fd
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only <;> est

/-! ### Real bounds -/

private def Error (l a : ℝ) (e : State) :=
  |e.1.1| ≤ 0.01*a ∧ |e.1.2| ≤ 0.01*l*a ∧
    |e.2.1| ≤ 0.01*l*a ∧ |e.2.2| ≤ 0.01*a

variable {x v y w : State} {d h k : ℝ}

private theorem Z_le (hv : cone v) : |Z v| ≤ height v := by
  unfold Z Q; est [hv.1, hv.2.2]

private theorem L_le (hv : cone v) :
    0.49*height v ≤ L v ∧ L v ≤ 0.509*height v := by
  unfold L Z Q; constructor <;> est [hv.1, hv.2.2]

private theorem quad (hx : cone x) (hv : cone v) :
    0.24*height x*height v ≤ L x * L v ∧ L x * L v ≤ 0.26*height x*height v := by
  constructor <;> est [L_le hx, L_le hv]

private theorem A_le (hx : cone x) (big : 100000 ≤ height x)
    (hv : cone v) (hk : 1 ≤ k ∧ k ≤ 2) :
    |A k x v| ≤ 0.001*height x*height v := by
  have a : |8*k*x.1.1| ≤ 0.02*height x := by est [hx.1, hk]
  unfold A; est [a, big, hv.1, hv.2.1]

private theorem B_le (hv : cone v) (hd : |d| ≤ 3) (hh : |h| ≤ 3) :
    |B d h v| ≤ 4*height v := by
  have a : |h*Z v| ≤ 3*height v := by est [hh, Z_le hv]
  unfold B
  est [a, hd, hv.1, show height v = -8*v.2.1 from rfl]

private theorem square {t w l a z : ℝ} (hl : 0 < l) (hz : |z| ≤ 2*a)
    (ht : t < 1.2*l^2) (hw : 0.8*l*a < w) :
    z^2*t ≤ 64*w^2 := by
  have u : |z*l| ≤ 3*w := by est [hl, hz, hw]
  est [ht, u]

private theorem growth (hd : |d| ≤ 3) (hh : |h| ≤ 3)
    (hk : 1 ≤ k ∧ k ≤ 2) (hx : cone x) (hv : cone v) (big : 100000 ≤ height x)
    (err : Error (height x) (height v) (w - polar d h k x v)) :
    0.8*height x*height v < height w ∧ height w < k*(1.2*height x*height v) ∧
      ∀ t, t < 1.2*(height x)^2 → Deep t w := by
  rcases err with ⟨ez, ep, en, eq⟩
  simp only [polar, Prod.fst_sub, Prod.snd_sub] at ez ep en eq
  have a := A_le hx big hv hk
  have b := B_le hv hd hh
  have dom := quad hx hv
  have ew : height w = -8*w.2.1 := rfl
  have lo : 0.8*height x*height v < height w := by est [a, b, dom, hk, en, ew, big, height_pos hv]
  refine ⟨lo, ?_, ?_⟩
  · est [a, b, dom, hk, en, ew, big, height_pos hv]
  intro t ht
  have z : |w.1.1| ≤ 2*height v := by est [ez, Z_le hv]
  have q : |w.2.2| ≤ 2*height v := by unfold Q at eq; est [eq, hv.2.2]
  refine ⟨⟨?_, ?_, ?_⟩, square (height_pos hx) z ht lo, square (height_pos hx) q ht lo⟩
  · est [z, big, lo]
  · have c : |(d+h)*L v| ≤ 6*height v := by est [hd, hh, L_le hv]
    est [ep, a, dom, hk, lo, big, c]
  · est [q, big, lo]

private theorem of_error {m b : ℝ} (hp : Soft.Params m b)
    (hx : cone x) (hv : cone v) (big : 100000 ≤ height x)
    (ey : Error (height x) (height x) (y - aim m b true x))
    (ew : Error (height x) (height v) (w - fderiv ℝ (aim m b true) x v)) :
    Rise x y w := by
  rw [value] at ey
  rw [tangent] at ew
  have hd : |D m| ≤ 3 := by unfold D; est [hp.abs_m]
  have hh : |H m b| ≤ 3 := by unfold H; est [hp.abs_m, hp.abs_b]
  obtain ⟨lo, hi, y'⟩ := growth hd hh (by norm_num) hx hx big ey
  obtain ⟨_, _, w'⟩ := growth hd hh (by norm_num) hx hv big ew
  have u : height y < 1.2 * (height x)^2 := by est [hi]
  exact ⟨by est [lo], u, y' _ u, w' _ u⟩

private theorem unscale {l a : ℝ} (hl : 0 < l) (ha : 0 < a) (h : Error l l ((l/a) • v)) :
    Error l a v := by
  rcases h with ⟨b, c, d, e⟩
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at b c d e
  refine ⟨?_, ?_, ?_, ?_⟩
  · est [hl, ha, b]
  · est [hl, ha, c]
  · est [hl, ha, d]
  · est [hl, ha, e]

end Rise

/-! ### Transfer of the growth lemma -/

open Ul
open scoped Gauge Pair
local notation "std" => Ul.std

variable [World]

@[ultra] def high (x : Ul State) := std height x

theorem high_eq (x : Ul State) : high x = -8*x.snd.fst := by transfer; rfl

theorem high_pos {x} (hx : std cone x) : 0 < high x := by
  transfer [hx]
  exact height_pos

theorem high_bound {v} (hv : std cone v) (g : Gauge (Ul ℝ)) :
    un v ≼⟦g⟧ high v := by
  have : un v ≤ 3*high v := by
    transfer [hv]
    intro ⟨z, p, q⟩
    unfold height at *
    simp only [Prod.norm_def, Real.norm_eq_abs]
    est [z, p, q]
  trop [this]

namespace Scene
variable {S : Scene} {x v : Ul State} {l : Ul ℝ}

theorem Span.box (hl : S.Span l) (hx : un x ≼⟦S.g⟧ l) : S.InBox l 1 x := by
  have lo := hl.2
  rw [S.s.zero] at lo
  simp only [un_prod] at hx
  tide [lo, hx] unfolding [InBox]

private theorem Valid.out_error (h : S.Valid) (hl : 0 < l)
    (he : S.OutBox l (S.s 0.05) x) :
    std Rise.Error l l x := by
  have b : |x.fst.fst| ≤ 0.01*l ∧ |x.fst.snd| ≤ 0.01*l*l ∧
      |x.snd.fst| ≤ 0.01*l*l ∧ |x.snd.snd| ≤ 0.01*l := by
    have a : (0.01 : Ul ℝ) = 1/100 := by grade []
    rw [a]
    tide [hl, he, h.small.tiny] unfolding [OutBox]
  transfer [b]
  exact id

/-- The cone step rule for point and tangent. -/
theorem Valid.rise (h : S.Valid) (hx : std cone x) (hv : std cone v)
    (big : 100000 ≤ high x) (hl : S.Span (high x)) :
    std Rise x (S.run true x) (ud (S.run true) x v) := by
  have px := high_pos hx
  have pv := high_pos hv
  have bx := hl.box (high_bound hx S.g)
  have bv : S.InBox (high x) 1 ((high x / high v) • v) :=
    hl.box (by tide [high_bound hv S.g, pv])
  have e := h.out_error px (h.window hl bx true).2
  have e' := h.out_error px (h.window_d hl bx bv true)
  rw [ud_smul_input, ud_smul_input, ← smul_sub] at e'
  generalize S.run true x = y at e ⊢
  generalize ud (S.run true) x v = w at e' ⊢
  have hp := h.params
  transfer [hx, hv, big, px, pv, e, e']
  exact fun hx hv hb px pv e e' => Rise.of_error hp hx hv hb e (Rise.unscale px pv e')

end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
