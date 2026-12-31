module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Trial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Mode responses of the trial cap

PRS I.D. At a frozen station and Fourier–Laplace parameter, we test the
outputs of trial runs on a probe input (a real perturbation),
to extract complex amplitudes for the response to each **effective**
input amplitude. Using `Bench` and `Harness`.

* `Flash` calculus for complex first variations and differentiation
  of variations.
* `Echo`: setup for these experiments; `Probe` at given amplitude
  and phase; `Echo.update` is the linearized bulk update.
* Responses at fitted radius; `Tick.flash` for variation while
  moving the observation (by the fan criterion with two copies of
  the same probe).
* Shear: `Tick.chi`, `Tick.renew`.
* Return to the center-normalized coordinate: `Echo.col`, raw column
  for any effective input; see `Tick.raw_q`, etc. for the secant
  variations. To compare the two trials of a secant here at the
  *same* y, apply shift corrections only to the frozen one. This
  uses through-horizon regularity of the stationary solution.
* Particularly, `Echo.dw`: variation of k', even before solving for
  the bulk input, by an explicit formula. Gives regularity for w
  and detects the input if the height response is known.
* `Echo.horizon_response`, `Echo.detect`.
* Seam conditions, including `Echo.injected`.

Here we work mostly with probes that need not solve any equation:
the secant tests and responses apply even to them. Later `col`
will give weak columns of the linearized homogeneous system
**assuming** linearized fixed point on this side (`M.update e = e.1`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open scoped FilterAll

open Ultra

open Sphere Pace Sphere.Adia Finish
open scoped FastInstances.Normed Swift

/-! ## First variations -/

/-- First-variation test. `d` small step; `ζ` phase (multiplier);
`x` trial output and `y` reference output; `a` frozen output;
`b` complex amplitude. -/
structure Flash (d : Hy ℝ) (ζ : ℂ) (x y : Hy ℝ) (a : ℝ) (b : ℂ) : Prop where
  plus : x ⇢ a
  minus : y ⇢ a
  sec : Pace.sec d x y ⇢ (ζ*b).re

open Complex (I)

lemma re_mul_real (z : ℂ) (x : ℝ) : (z*x).re = z.re*x := by simp

lemma phase_ext {a b : ℂ} (h : ∀ ζ, (ζ*a).re = (ζ*b).re) : a = b := by
  apply Complex.ext
  · simpa using h 1
  · simpa using h (-I)

section

variable {d : Hy ℝ} {ζ : ℂ} {x y X Y : Hy ℝ} {a A : ℝ} {b B : ℂ}

namespace Flash

lemma adjust (h : Flash d ζ x y a b) (ha : a = A) (hb : b = B) :
    Flash d ζ x y A B := ha ▸ hb ▸ h

lemma amp (h : Flash d ζ x y a b) (hb : b = B) :
    Flash d ζ x y a B := hb ▸ h

lemma congr (h : Flash d ζ x y a b) (hx : Ev (x = X)) (hy : Ev (y = Y)) :
    Flash d ζ X Y a b :=
  ⟨h.plus.congr hx, h.minus.congr hy, h.sec.congr
    (filter_all _ => by rw [¡hx, ¡hy])⟩

lemma same (h : x ⇢ a) : Flash d ζ x x a 0 := by
  refine ⟨h, h, ?_⟩
  rw [mul_zero, Complex.zero_re]
  exact (Near.const 0).congr
    (filter_all _ => by rw [Pace.sec, sub_self, smul_zero])

lemma const (r : ℝ) : Flash d ζ r r r 0 := same (.const _)

lemma swap (h : Flash d ζ x y a b) : Flash d ζ y x a (-b) := by
  refine ⟨h.minus, h.plus, ?_⟩
  rw [mul_neg, Complex.neg_re]
  exact h.sec.neg.congr (filter_all _ => by simp only [Pace.sec, ← smul_neg, neg_sub])

lemma trans (h : Flash d ζ x y a b) (k : Flash d ζ y Y a B) :
    Flash d ζ x Y a (b+B) := by
  refine ⟨h.plus, k.minus, ?_⟩
  rw [mul_add, Complex.add_re]
  exact (h.sec.add k.sec).congr
    (filter_all _ => by simp only [Pace.sec, ← smul_add, sub_add_sub_cancel])

lemma add (h : Flash d ζ x y a b) (k : Flash d ζ X Y A B) :
    Flash d ζ (x+X) (y+Y) (a+A) (b+B) := by
  refine ⟨h.plus.add k.plus, h.minus.add k.minus, ?_⟩
  rw [mul_add, Complex.add_re]
  exact (h.sec.add k.sec).congr
    (filter_all _ => by simp only [Pace.sec, ← smul_add, sub_add_sub_comm])

lemma neg (h : Flash d ζ x y a b) : Flash d ζ (-x) (-y) (-a) (-b) := by
  refine ⟨h.plus.neg, h.minus.neg, ?_⟩
  rw [mul_neg, Complex.neg_re]
  exact h.sec.neg.congr (filter_all _ => by simp only [Pace.sec, smul_eq_mul]; ring)

lemma sub (h : Flash d ζ x y a b) (k : Flash d ζ X Y A B) :
    Flash d ζ (x-X) (y-Y) (a-A) (b-B) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : Flash d ζ x y a b) (k : Flash d ζ X Y A B) :
    Flash d ζ (x*X) (y*Y) (a*A) (b*A+B*a) := by
  refine ⟨h.plus.mul k.plus, h.minus.mul k.minus, ?_⟩
  rw [mul_add, ← mul_assoc, ← mul_assoc, Complex.add_re,
    re_mul_real, re_mul_real]
  exact ((h.sec.mul k.plus).add (k.sec.mul h.minus)).congr
    (filter_all _ => by simp only [Pace.sec, smul_eq_mul]; ring)

lemma square (h : Flash d ζ x y a b) :
    Flash d ζ (x^2) (y^2) (a^2) (2*b*a) := by
  simp only [pow_two]
  exact (h.mul h).amp (by ring)

lemma scale (h : Flash d ζ x y a b) (r : ℝ) :
    Flash d ζ (r*x) (r*y) (r*a) (r*b) :=
  ((const r).mul h).amp (by rw [zero_mul, zero_add, mul_comm])

lemma div_const (h : Flash d ζ x y a b) (r : ℝ) :
    Flash d ζ (x/r) (y/r) (a/r) (b/r) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (const r⁻¹)).amp (by rw [zero_mul, add_zero, Complex.ofReal_inv])

lemma map (h : Flash d ζ x y a b) (hd : Ev (d ≠ 0)) {f : ℝ → ℝ} {f'}
    (hf : HasStrictDerivAt f f' a) :
    Flash d ζ (f x) (f y) (f a) (b*f') := by
  have hc := hf.hasDerivAt.continuousAt
  refine ⟨h.plus.map_nhds hc, h.minus.map_nhds hc, ?_⟩
  rw [← mul_assoc, re_mul_real]
  exact limit_sec hd h.plus h.minus h.sec hf

lemma div (h : Flash d ζ x y a b) (k : Flash d ζ X Y A B)
    (hA : A ≠ 0) (hd : Ev (d ≠ 0)) :
    Flash d ζ (x/X) (y/Y) (a/A) (b/A-B*a/(A:ℂ)^2) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (k.map hd (hasStrictDerivAt_inv hA))).amp (by push_cast; ring)

lemma map₂ (h : Flash d ζ x y a b) (k : Flash d ζ X Y A B)
    (hd : Ev (d ≠ 0)) {f : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L (a, A)) :
    Flash d ζ (f (x, X)) (f (y, Y)) (f (a, A)) (b*L (1, 0)+B*L (0, 1)) := by
  have hc := hf.hasFDerivAt.continuousAt
  have hp := h.plus.prodMk k.plus
  have hm := h.minus.prodMk k.minus
  refine ⟨hp.map_nhds hc, hm.map_nhds hc, ?_⟩
  have aux (v w : ℝ) : v*L (1, 0)+w*L (0, 1) = L (v, w) := by
    rw [← smul_eq_mul, ← smul_eq_mul w, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [mul_add, Complex.add_re, ← mul_assoc, ← mul_assoc,
    re_mul_real, re_mul_real, aux]
  exact limit_sec hd hp hm (h.sec.prodMk k.sec) hf

end Flash
end

/-! ### Differentiation, continuity by phases -/

lemma deriv_phase {F : ℝ → ℂ} {b : ℂ} {x : ℝ}
    (h : ∀ ζ, HasDerivAt (fun t => (ζ*F t).re) (ζ*b).re x) :
    HasDerivAt F b x := by
  have h1 : HasDerivAt (fun t => (F t).re) b.re x := by simpa using h 1
  have h2 : HasDerivAt (fun t => (F t).im) b.im x := by simpa using h (-I)
  simpa using h1.ofReal_comp.fun_add (h2.ofReal_comp.mul_const I)

lemma osc_phase {lam a b : ℂ}
    (h : ∀ ζ, HasDerivAt (fun t => (ζ*osc lam t*a).re) (ζ*b).re 0) : -lam*a = b := by
  have d := (osc_deriv lam 0).mul_const a
  rw [osc_zero, one_mul] at d
  exact d.unique (deriv_phase (by simpa only [mul_assoc] using h))

lemma continuous_phase {X : Type} [TopologicalSpace X] {F : X → ℂ} {x : X}
    (h : ∀ ζ, ContinuousAt (fun t => (ζ*F t).re) x) :
    ContinuousAt F x := by
  have h1 : ContinuousAt (fun t => (F t).re) x := by simpa using h 1
  have h2 : ContinuousAt (fun t => (F t).im) x := by simpa using h (-I)
  rw [show F = fun t => (↑(F t).re:ℂ) + (F t).im * I from funext fun t => (Complex.re_add_im _).symm]
  exact (Complex.continuous_ofReal.continuousAt.comp h1).add
    ((Complex.continuous_ofReal.continuousAt.comp h2).mul (continuousAt_const (y := I)))

/-- Transfer at a point with convergence tested on derivatives near it. -/
lemma deriv_shadow {x : ℝ} {f : Hy (ℝ → ℝ)} {F : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ y in 𝓝 x, f y ⇢ F y)
    (hf : ∀ y : Hy ℝ, y ⇢ x → ∃ v : Hy ℝ, v ⇢ a ∧ Ev (HasDerivAt f v y)) :
    HasDerivAt F a x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let g : Hy (ℝ → ℝ) := fun t => f t - t*a
  obtain ⟨S, hS, hs⟩ := exists_set_of_near
    (fun t => DifferentiableAt ℝ g t ∧ ‖deriv g t‖ ≤ ε) (by
      intro t ht
      obtain ⟨v, hv, hd⟩ := hf t ht
      filter_upwards [hd, hv.mem (Metric.closedBall_mem_nhds _ hε)] with i hi hb
      have h₁ : HasDerivAt g (v-a) t :=
        hi.sub (by simpa using (hasDerivAt_id' t).mul_const a)
      exact ⟨h₁.differentiableAt, h₁.deriv.symm ▸ (show ‖v-a‖ ≤ ε by rw [← dist_eq_norm]; exact hb)⟩)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [Metric.ball_mem_nhds x hr, h] with y hy e
  apply (((e.sub h.self_of_nhds).sub (Near.const _)).norm).le (.const _)
  filter_upwards [hs] with i hi
  rw [smul_eq_mul, sub_mul, sub_sub_sub_comm]
  exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hi z (hsub hz)).1)
    (fun z hz => (hi z (hsub hz)).2)
    (Metric.mem_ball_self hr) hy

def Fires (d : Hy ℝ) (f g : Hy (ℝ → ℝ)) (y : Hy ℝ) (b : ℝ) : Prop :=
  ∃ u v : Hy ℝ, sec d u v ⇢ b ∧ Ev (HasDerivAt f u y ∧ HasDerivAt g v y)

lemma Flash.fires {d : Hy ℝ} {ζ : ℂ} {f g : Hy (ℝ → ℝ)} {y u v : Hy ℝ} {a : ℝ} {b : ℂ}
    (h : Flash d ζ u v a b) (hf : Ev (HasDerivAt f u y)) (hg : Ev (HasDerivAt g v y)) :
    Fires d f g y (ζ*b).re :=
  ⟨u, v, h.sec, hf.and hg⟩

/-- Differentiate the variation. -/
lemma deriv_sec {x : ℝ} {F : ℝ → ℝ} {b : ℝ} (d : Hy ℝ) (f g : Hy (ℝ → ℝ))
    (h : ∀ᶠ y in 𝓝 x, sec d (f y) (g y) ⇢ F y)
    (hf : ∀ y : Hy ℝ, y ⇢ x → Fires d f g y b) :
    HasDerivAt F b x := by
  refine deriv_shadow h ?_
  intro y hy
  obtain ⟨u, v, h1, h2⟩ := hf y hy
  exact ⟨_, h1, filter_all _ => ((¡h2).1.sub (¡h2).2).const_mul _⟩

lemma continuous_sec {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {F : X → ℝ} {x : X} (d : Hy ℝ) (f g : Hy (X → ℝ))
    (h : ∀ᶠ y in 𝓝 x, ∀ z : Hy X, z ⇢ y → sec d (f z) (g z) ⇢ F y) :
    ContinuousAt F x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S, hS, he⟩ := exists_set_of_near
    (fun z => dist (sec d (f z) (g z)) (F x) ≤ ε/2)
    (fun z hz => (h.self_of_nhds z hz).mem (Metric.closedBall_mem_nhds _ (half_pos hε)))
  filter_upwards [hS, h] with y hy e
  exact lt_of_le_of_lt (((e _ (.const y)).dist (.const _)).le (.const _)
    (filter_all _ => (¡he) y hy)) (half_lt_self hε)

/-! ## Probe setup -/

structure Echo extends Stern where
  a : ℝ
  lam : ℂ
  mem : a ∈ span
  right : 0 ≤ lam.re

namespace Echo
variable (M : Echo)

def mode : ChannelMode M.toFrame := ⟨M.i, M.a, M.lam, M.mem, M.right⟩

/-- Frozen side. -/
def sh : Shore := M.S M.a

/-- Effective amplitude on this side: bulk and effective controls. -/
abbrev Eff := M.Leaf × M.mode.Ctrl

def gate : M.mode.Map := (M.works.display M.mode).choose

/-- Raw (both sides) to effective. -/
def π : M.Z →ₗ[ℂ] M.Eff := M.mode.proj M.gate

abbrev bench := M.mode.bench

lemma display : Display M.bench M.eye M.π :=
  (M.works.display M.mode).choose_spec.1

lemma response : M.H.Response M.mode M.gate :=
  (M.works.display M.mode).choose_spec.2

lemma π_fst (z : M.Z) : (M.π z).1 = if M.i then z.2.2 else z.2.1 := by
  change (if M.i then LinearMap.snd ℂ _ _ else LinearMap.fst ℂ _ _) z.2 = _
  split <;> rfl

lemma π_snd (z : M.Z) : (M.π z).2 = M.gate z.1 := rfl

def pureLift : M.Leaf →L[ℂ] M.Z := (0 : M.Leaf →L[ℂ] Frame.XC).prod
  ((ContinuousLinearMap.id ..).prod (ContinuousLinearMap.id ..))

lemma pure_proj (x : M.Leaf) : M.π (M.pureLift x) = (x, 0) := by
  refine Prod.ext ((M.π_fst _).trans ?_) ?_
  · split <;> rfl
  · exact map_zero M.gate

/-- Linearized bulk update on all effective amplitudes. -/
def update : M.Eff →L[ℂ] M.Leaf :=
  M.bench.resp M.π M.toFrame.page M.toStern.page

lemma reads_update [Fleet.API] :
    M.bench.Reads M.π M.toFrame.page M.toStern.page M.update :=
  M.display.reads (M.channel_page _) _

lemma compact_update [Fleet.API] : IsCompactOperator (fun x => M.update (x, 0)) := by
  have h := M.reads_update.compact M.c_pos (M.channel_raw (M.channel_page M.a))
  have k := h.comp_clm M.pureLift
  simpa [Function.comp_def, M.pure_proj] using k

/-- Scalar response amplitude (before applying to the
effective input). -/
def amp (f : Cord M.deck M.D → ℝ → ℝ) : M.Eff →L[ℂ] ℂ :=
  M.bench.resp M.π View.scalar (fun p => f (M.cord p))

/-- Height response. -/
def σ := M.amp Cord.h

/-- Approximate lift. `z` needn't be limited. -/
structure Probe (e : M.Eff) (ζ : ℂ) where
  z : Hy M.Z
  lifted : M.π z ⇢ ζ • e

def lift (e : M.Eff) (ζ : ℂ) : M.Probe e ζ :=
  ⟨_, (M.display.lift _).choose_spec⟩

def pureProbe {e : M.Eff} (h : e.2 = 0) (ζ : ℂ) : M.Probe e ζ :=
  ⟨ζ • M.pureLift e.1, by
    simp only [map_smul, M.pure_proj, ← h, Prod.mk.eta]
    exact .const _⟩

namespace Probe

variable {M} {e : M.Eff} {ζ : ℂ} (P : M.Probe e ζ)

def d : Hy ℝ := M.bench.d P.z

def path : Hy M.Path := M.bench.probe P.z

def b : Hy (Cord M.deck M.D) := M.cord P.path

lemma pos : Ev (0 < P.d) := M.bench.pos _

lemma ne : Ev (P.d ≠ 0) := filter_all _ => (¡P.pos).ne'

lemma mark (s : Hy ℝ) : M.scene.Mark P.path s M.a :=
  M.bench.mark P.z s

lemma spun [Fleet.API] : Ev (P.b.Spun M.n) := M.spun (P.mark 0).good

def panel (s : Hy ℝ) : Panel M.scene :=
  M.bench.panels link (fun _ => P.z) (fun _ => s)

/-- Observe at limited time with given multiplier (including the
phase in the probe). -/
structure Tick (s : Hy ℝ) (φ : ℂ) : Prop where
  b : s ≲ 1
  target : Seam.osc M.lam s • M.π P.z ⇢ φ • e

variable {s : Hy ℝ} {φ : ℂ}

lemma tick {t : ℝ} (h : s ⇢ t) : P.Tick s (ζ * osc M.lam t) := by
  have l := h.map_nhds (osc_deriv M.lam t).continuousAt
  refine ⟨h.bS, ?_⟩
  rw [mul_comm, mul_smul]
  exact l.smul P.lifted

lemma start (h : s ⇢ 0) : P.Tick s ζ := by simpa only [osc_zero, mul_one] using P.tick h

lemma here : P.Tick 0 ζ := P.start (.const 0)

namespace Tick
variable {P} (τ : P.Tick s φ)
include τ

lemma panel : M.eye.Fits (P.panel s) :=
  M.display.panels _ _ _ (fun _ => τ.b) _ (fun _ => τ.target)
    (by simp [link])

/-- Secant output for a varying observation near a fixed one. -/
lemma flash {X : Type} [TopologicalSpace X] {x : Hy X} {v : X} {a : ℝ}
    (f : X → Cord M.deck M.D → ℝ → ℝ)
    (h : ∀ (Q : Panel M.scene), Q.a = M.a → M.eye.Fits Q →
      ∀ w : Hy (Tri → X), (∀ i : Tri, w i ⇢ v) →
        Q.Lit a (fun i j => f (w i) (M.cord (Q.u i j)) (Q.s i)))
    (hx : x ⇢ v) :
    Flash P.d φ (f x P.b s) (f x (M.camp M.a) s) a (M.amp (f v) e) := by
  have k Q he hQ := (h Q he hQ _ (fun _ => .const v)).beam
  have c : Channel M.mode.a M.eye (fun p => f v (M.cord p)) :=
    ⟨k, fun Q he hQ _ => ((k Q he hQ).b 0).nearV⟩
  -- Observation right at v reads according to the response.
  have z := M.display.reads c View.scalar _ _ τ.b _ τ.target
  rw [map_smul] at z
  -- Compare x and v in two identical lanes.
  have hw (i : Tri) : (if i = 0 then x else v) ⇢ v := by
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi]
    · simp only [ite_eq_right hi]; exact .const _
  have t := h _ rfl τ.panel _ hw
  exact ⟨t.1 0 true, t.1 0 false, t.beam.pass rfl z⟩

/-- Probe height. -/
lemma height : Flash P.d φ (P.b.h s) M.sh.h M.sh.h (M.σ e) :=
  (τ.flash (fun _ => Cord.h)
    (fun Q he h _ _ => by
      convert M.glows_h.plays.here h using 1
      rw [he]
      rfl)
    (.const (0 : ℝ))).congr (filter_all _ => rfl)
      (filter_all _ => M.camp_h M.mem _)

end Tick
end Probe

/-! ## Coordinates: center-normalized y and fitted x

Henceforth t often denotes a value of y.
-/

def seam : ℝ := M.sh.m

def horizon : ℝ := M.sh.p.c M.i

def o : ℝ := M.sh.o

def r : Radial := M.sh.p.rad M.i

def x (y : ℝ) : ℝ := M.sh.x (y - M.seam)

def y (x : ℝ) : ℝ := M.sh.y x + M.seam

def gap : Set ℝ := Ioo M.deck.left M.deck.right

def lo : ℝ := M.y M.deck.left
def hi : ℝ := M.y M.deck.right

def strip : Set ℝ := Ioo M.lo M.hi

lemma o_pos : 0 < M.o := M.sh.o_pos

lemma y_x (t) : M.y (M.x t) = t := by
  rw [x, y, M.sh.y_x, sub_add_cancel]

lemma x_y (t) : M.x (M.y t) = t := by
  rw [x, y, add_sub_cancel_right, M.sh.x_y]

lemma y_strict : StrictMono M.y := M.sh.y_strict.add_const _

lemma continuous_x : Continuous M.x :=
  M.sh.continuous_x.comp (continuous_id'.sub continuous_const)

lemma y_zero : M.y 0 = M.horizon := by rw [y, M.sh.y_zero]; exact M.sh.base

lemma y_one : M.y 1 = M.seam := by rw [y, M.sh.y_one, zero_add]

lemma x_horizon : M.x M.horizon = 0 := M.y_strict.injective (by rw [M.y_x, M.y_zero])

lemma x_seam : M.x M.seam = 1 := M.y_strict.injective (by rw [M.y_x, M.y_one])

lemma x_ne {t} (h : t ≠ M.horizon) : M.x t ≠ 0 :=
  fun e => h (by rw [← M.y_x t, e, M.y_zero])

lemma open_strip : IsOpen M.strip := isOpen_Ioo

lemma open_gap : IsOpen M.gap := isOpen_Ioo

lemma zero_gap : 0 ∈ M.gap := ⟨M.deck.left_neg, zero_lt_one.trans M.deck.right_gt⟩

lemma one_gap : 1 ∈ M.gap := ⟨M.deck.left_neg.trans zero_lt_one, M.deck.right_gt⟩

lemma gap_deck : M.gap ⊆ M.deck.J := Ioo_subset_Icc_self

lemma deck_near {x : Hy ℝ} {v} (hv : v ∈ M.gap) (hx : x ⇢ v) :
    Ev (x ∈ M.deck.J) :=
  hx.mem (mem_of_superset (M.open_gap.mem_nhds hv) M.gap_deck)

lemma y_strip {x} (h : x ∈ M.gap) : M.y x ∈ M.strip :=
  ⟨M.y_strict h.1, M.y_strict h.2⟩

lemma x_gap {t} (h : t ∈ M.strip) : M.x t ∈ M.gap := by
  constructor <;> rw [← M.y_strict.lt_iff_lt, M.y_x]
  · exact h.1
  · exact h.2

lemma horizon_strip : M.horizon ∈ M.strip := M.y_zero ▸ M.y_strip M.zero_gap

lemma seam_strip : M.seam ∈ M.strip := M.y_one ▸ M.y_strip M.one_gap

lemma horizon_seam : M.horizon < M.seam := by
  rw [← M.y_one, ← M.y_zero]
  exact M.y_strict zero_lt_one

lemma lo_lt : M.lo < -4 := (M.safe M.mem).deep

lemma hi_lt : M.hi < M.sh.p.Y - M.sh.p.c (!M.i) := M.sh.y_dom (M.safe M.mem).high

lemma strip_dom {t} (ht : t ∈ M.strip) :
    t < M.sh.p.Y - M.sh.p.c (!M.i) := ht.2.trans M.hi_lt

lemma chart {t} (ht : t ∈ M.strip) : t - M.seam ∈ M.sh.chart := by
  rw [← M.y_x t, y, add_sub_cancel_right]
  exact (M.safe M.mem).mem (M.gap_deck (M.x_gap ht))

lemma frozen {t} (ht : t ∈ M.strip) : M.r.FrozenAt t :=
  M.sh.valid.frozen _ _ (M.strip_dom ht)

lemma dl {t} (ht : t ∈ M.strip) :
    HasDerivAt M.r.l (M.r.l t ^ 2 - M.r.D t) t :=
  M.sh.valid.dl _ _ (M.strip_dom ht)

lemma k_two {t} (ht : t ∈ M.strip) : ContDiffAt ℝ 2 M.r.k t :=
  M.sh.valid.k_two _ _ (M.strip_dom ht)

lemma χ (x) : M.sh.χ x = M.sh.h * deriv M.r.k (M.y x) := by
  change _ * deriv (fun y => M.r.k (y + M.seam)) _ = _
  rw [deriv_comp_add_const]
  rfl

/-! ## Responses at fitted radius
For R and f, include the constant rescaling toward the
center-normalized gauge of this station.
-/

def fitQ (x : ℝ) := M.amp (fun b s => b.q s x)
def fitK (x : ℝ) := M.amp (fun b s => b.k s x)

def fitR (x : ℝ) := (M.o : ℂ) • M.amp (fun b s => (b.roll s x).1)
def fitL (x : ℝ) := M.amp (fun b s => (b.roll s x).2.1)
def fitP (x : ℝ) := M.amp (fun b s => (b.roll s x).2.2)

def fitF (x z : ℝ) := (M.o : ℂ)⁻¹ • M.amp (fun b s => b.drift.fit s x z)

namespace Probe.Tick
variable {M} {e : M.Eff} {ζ : ℂ} {P : M.Probe e ζ} {s : Hy ℝ} {φ : ℂ} (τ : P.Tick s φ)

section
variable {x : Hy ℝ} {v} (hx : x ⇢ v) (hv : v ∈ M.gap)
include τ hx hv

lemma q : Flash P.d φ (P.b.q s x) (M.r.q (M.y x)) (M.r.q (M.y v)) (M.fitQ v e) := by
  refine (τ.flash (fun t b s => b.q s t) ?_ hx).congr (filter_all _ => rfl)
    (filter_all _ => M.camp_q M.mem s ¡(M.deck_near hv hx))
  intro Q he h w hw
  have l := M.lit_q h .zero hw
  simp only [add_zero] at l
  rw [he, M.camp_q M.mem _ (M.gap_deck hv)] at l
  exact l

lemma k : Flash P.d φ (P.b.k s x) (M.r.k (M.y x)) (M.r.k (M.y v)) (M.fitK v e) := by
  refine (τ.flash (fun t b s => b.k s t) ?_ hx).congr (filter_all _ => rfl)
    (filter_all _ => M.camp_k M.mem s ¡(M.deck_near hv hx))
  intro Q he h w hw
  have l := M.lit_k h .zero hw
  simp only [add_zero] at l
  rw [he, M.camp_k M.mem _ (M.gap_deck hv)] at l
  exact l

variable [Fleet.API]

omit τ hx in
private lemma roll (Q : Panel M.scene) (he : Q.a = M.a) (h : M.eye.Fits Q)
    (w : Hy (Tri → ℝ)) (hw : ∀ i : Tri, w i ⇢ v) :
    Q.Lit (M.sh.triple (M.sh.y v))
      (fun i j => (M.cord (Q.u i j)).roll (Q.s i) (w i)) := by
  have l := M.lit_roll h (fun _ => .const 0) hw (M.gap_deck hv)
  simp only [add_zero, he] at l
  exact l

lemma R :
    Flash P.d φ (M.o * (P.b.roll s x).1) (M.r.R (M.y x))
      (M.r.R (M.y v)) (M.fitR v e) := by
  have l := τ.flash (fun t b s => (b.roll s t).1)
    (fun Q he h w hw => (roll hv Q he h w hw).fst) hx
  have scale (t) : M.o * (M.sh.triple (M.sh.y t)).1 = M.r.R (M.y t) :=
    mul_div_cancel₀ _ M.o_pos.ne'
  exact ((l.scale M.o).adjust (scale _) rfl).congr (filter_all _ => rfl)
    (filter_all _ => by rw [M.camp_roll M.mem _ ¡(M.deck_near hv hx)]; exact scale _)

lemma l : Flash P.d φ (P.b.roll s x).2.1 (M.r.l (M.y x))
    (M.r.l (M.y v)) (M.fitL v e) := by
  have l := τ.flash (fun t b s => (b.roll s t).2.1)
    (fun Q he h w hw => (roll hv Q he h w hw).snd.fst) hx
  exact l.congr (filter_all _ => rfl)
    (filter_all _ => by rw [M.camp_roll M.mem _ ¡(M.deck_near hv hx)]; rfl)

lemma fit_p : Flash P.d φ (P.b.roll s x).2.2 (M.r.P (M.y x))
    (M.r.P (M.y v)) (M.fitP v e) := by
  have l := τ.flash (fun t b s => (b.roll s t).2.2)
    (fun Q he h w hw => (roll hv Q he h w hw).snd.snd) hx
  exact l.congr (filter_all _ => rfl)
    (filter_all _ => by rw [M.camp_roll M.mem _ ¡(M.deck_near hv hx)]; rfl)

lemma f {z : Hy ℝ} {u} (hz : z ⇢ u) (hu : 0 < u) :
    Flash P.d φ (P.b.drift.fit s x z / M.o) (M.r.f (M.y x) z)
      (M.r.f (M.y v) u) (M.fitF v u e) := by
  have l := τ.flash (fun p b s => b.drift.fit s p.1 p.2) (a := M.sh.r.f (M.sh.y v) u)
    (by
      intro Q he h w hw
      have t := M.lit_fit h (fun _ => .const 0)
        ⟨fun i => (hw i).fst, fun i => M.deck_near hv (hw i).fst⟩
        (fun i => (hw i).snd) hu
      simp only [add_zero, he] at t
      exact t)
    (hx.prodMk hz)
  have scale (t r) : M.sh.r.f (M.sh.y t) r / M.o = M.r.f (M.y t) r :=
    mul_div_cancel_left₀ _ M.o_pos.ne'
  exact ((l.div_const M.o).adjust (scale _ _) (by rw [div_eq_inv_mul]; rfl)).congr
    (filter_all _ => rfl)
    (filter_all _ => by rw [M.camp_fit M.mem _ ¡(M.deck_near hv hx)]; exact scale _ _)

end

end Probe.Tick

/-! ## The two sheets, in mode trials
The bulk input and the bulk output. -/

private lemma bulk_sec (z : M.Z) {d s : ℝ} {p q : M.Path}
    (h : sec d (p s) (q s) = M.bench.read z) :
    sec d ((M.cord p).bulk s) ((M.cord q).bulk s) =
      M.toFrame.page.rp ((M.π z).1) := by
  rw [M.π_fst]
  change sec d (M.read₁ M.i (p s).2.2) (M.read₁ M.i (q s).2.2) = _
  cases M.i
  · exact congrArg (fun w => w.2.2.1) h
  · exact congrArg (fun w => w.2.2.2) h

/-- Return to unsheared time. Use clamping just to simplify statements. -/
def unshear (l : M.Leaf) (x : ℝ) : ℂ :=
  osc M.lam (shear M.D 0 x) * l (M.deck.clamp x)

lemma continuous_unshear (l : M.Leaf) : Continuous (M.unshear l) := by
  have h : Continuous (osc M.lam) :=
    continuous_iff_continuousAt.mpr fun _ => (osc_deriv ..).continuousAt
  exact (h.comp (continuous_const.sub
      (continuous_const.mul ((continuous_id'.sub continuous_const).max continuous_const)))).mul
    (l.continuous.comp M.deck.continuous_clamp)

lemma unshear_detect (l : M.Leaf) (h : ∀ x ∈ M.gap, M.unshear l x = 0) : l = 0 := by
  ext x : 1
  have le : M.deck.left < M.deck.right :=
    lt_trans M.zero_gap.1 M.zero_gap.2
  have hx : x.val ∈ closure M.gap := by
    rw [gap, closure_Ioo le.ne]
    exact x.property
  have e : M.unshear l x = 0 :=
    closure_minimal (fun y hy => h y hy) (isClosed_eq (M.continuous_unshear l) continuous_const) hx
  rw [unshear, M.deck.clamp_mem x.property] at e
  exact (mul_eq_zero.mp e).resolve_left (Complex.exp_ne_zero _)

namespace Probe.Tick
variable {M} {e : M.Eff} {ζ : ℂ} {P : M.Probe e ζ} {s : Hy ℝ} {φ : ℂ} (τ : P.Tick s φ)
include τ

lemma bulk :
    sec P.d (P.b.bulk s) ((M.camp M.a).bulk s) ⇢ M.toFrame.page.rp (φ • e.1) := by
  have l := τ.target.fst.map_nhds M.toFrame.page.rp.continuous.continuousAt
  simp only [← map_smul] at l
  have a : After 0 s := .of_sub (by simp only [sub_zero]; exact τ.b)
  exact l.congr (filter_all _ => (M.bulk_sec _ ¡(M.bench.formula a P.z)).symm)

lemma output [Fleet.API] :
    sec P.d (P.b.output s) ((M.camp M.a).output s) ⇢
      M.toFrame.page.rp (φ • M.update e) := by
  rw [← map_smul]
  exact M.reads_update _ _ τ.b _ τ.target

variable {x : Hy ℝ} {v : ℝ} (hx : x ⇢ v)
include hx

lemma shift : P.Tick (shear M.D s x) (φ * osc M.lam (shear M.D 0 v)) := by
  have ht : shear M.D 0 x ⇢ shear M.D 0 v :=
    (Near.const _).sub ((Near.const _).mul ((hx.sub (.const _)).max (.const _)))
  have eq (t x') : shear M.D t x' = t + shear M.D 0 x' := by simp [shear, sub_eq_add_neg]
  conv => lhs; ext; rw [eq]
  refine ⟨τ.b.add ht.bS, ?_⟩
  rw [mul_comm φ, mul_smul]
  exact ((ht.map_nhds (osc_deriv ..).continuousAt).smul τ.target).congr
    (filter_all _ => by rw [osc_add, mul_comm, mul_smul])

variable (hv : v ∈ M.gap)
include hv

lemma sec_χ :
    sec P.d (P.b.χ s x) (M.sh.χ x) ⇢ (φ * M.unshear e.1 v).re := by
  rw [unshear, ← mul_assoc]
  have h := (τ.shift hx).bulk.evalC (hx.map_nhds M.deck.continuous_clamp.continuousAt)
  refine h.congr ?_
  filter_upwards [M.deck_near hv hx] with i hi
  rw [M.deck.clamp_mem hi, P.b.χ_mem _ hi, sh, ← M.camp_χ M.mem s hi,
    (M.camp M.a).χ_mem _ hi]
  rfl

lemma sec_renew [Fleet.API] :
    sec P.d (P.b.renew s x) (M.sh.χ x) ⇢ (φ * M.unshear (M.update e) v).re := by
  rw [unshear, ← mul_assoc]
  have h := (τ.shift hx).output.evalC (hx.map_nhds M.deck.continuous_clamp.continuousAt)
  refine h.congr ?_
  filter_upwards [M.deck_near hv hx, P.spun] with i hi g
  rw [M.deck.clamp_mem hi, sh, ← M.camp_renew M.mem s hi]
  rw [← show _ = P.b.renew s x from g.output_shear s ⟨x, hi⟩,
      ← show _ = (M.camp M.a).renew s x from (M.camp_spun M.mem).output_shear s ⟨x, hi⟩]
  rfl

omit τ hx hv in
private lemma flash_of_sec {u z : Hy ℝ} {a : ℝ} {b : ℂ}
    (h : sec P.d u z ⇢ (φ*b).re) (k : z ⇢ a) : Flash P.d φ u z a b := by
  refine ⟨?_, k, h⟩
  have t : P.d ⇢ 0 := M.bench.small _
  have h₁ := (t.mul h).add k
  rw [zero_mul, zero_add] at h₁
  exact h₁.congr (filter_all _ => by rw [sec, smul_eq_mul, mul_inv_cancel_left₀ ¡P.ne, sub_add_cancel])

lemma chi : Flash P.d φ (P.b.χ s x) (M.sh.χ x) (M.sh.χ v) (M.unshear e.1 v) := by
  apply flash_of_sec (τ.sec_χ hx hv)
  exact (Near.const _).mul ((hx.map_nhds M.sh.continuous_y.continuousAt).map_nhds
    (M.sh.dk_one ((M.safe M.mem).mem (M.gap_deck hv))).continuousAt)

lemma renew [Fleet.API] :
    Flash P.d φ (P.b.renew s x) (M.sh.χ x) (M.sh.χ v) (M.unshear (M.update e) v) :=
  flash_of_sec (τ.sec_renew hx hv) (τ.chi hx hv).minus

end Probe.Tick

/-! ## Unfitting at fixed y -/

/-- Shift correction: variation of the *background* y of the point at
a fixed *trial* y (identifying via x). -/
def shift (t : ℝ) := (-(↑(M.x t)-1 : ℂ)) • M.σ

def unfit (fit : ℝ → M.Eff →L[ℂ] ℂ) (g : ℝ → ℝ) (t : ℝ) :=
  fit (M.x t) + (↑(deriv g t) : ℂ) • M.shift t

def dR (t : ℝ) := M.unfit M.fitR M.r.R t

def u (t : ℝ) := (-(M.r.R t : ℂ)⁻¹) • M.dR t

def v (t : ℝ) := M.unfit M.fitQ M.r.q t

def w (t : ℝ) := M.unfit M.fitK M.r.k t

/-- Perturbation at fixed y. -/
def col (e : M.Eff) : Column where
  u t := M.u t e
  v t := M.v t e
  w t := M.w t e
  d t := M.unfit M.fitL M.r.l t e
  p t := M.unfit M.fitP M.r.P t e
  g t z := M.fitF (M.x t) z e + M.shift t e * Pair.fy M.r t z

lemma u_eq (e : M.Eff) (t : ℝ) : (M.col e).u t = -(M.dR t e / M.r.R t) := by
  rw [div_eq_inv_mul, ← neg_mul]; rfl

/-- k' response, even for non-fixed-point probes. -/
def dw (e : M.Eff) (t : ℝ) : ℂ :=
  M.unshear e.1 (M.x t) / M.sh.h -
    M.σ e * (M.sh.h * deriv M.r.k t) / (M.sh.h:ℂ)^2 +
      M.shift t e * deriv (deriv M.r.k) t

section

private lemma strict
    {f : ℝ → ℝ} {x d} (h : HasStrictDerivAt f d x) :
    HasStrictDerivAt f (deriv f x) x := h.hasDerivAt.deriv.symm ▸ h

variable {t : ℝ} (ht : t ∈ M.strip)
include ht

lemma around : ∀ᶠ x in 𝓝 t, x ∈ M.strip := M.open_strip.mem_nhds ht

lemma strict_q : HasStrictDerivAt M.r.q (deriv M.r.q t) t :=
  strict <| hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((M.around ht).mono fun _ hx => (M.frozen hx).dq) (M.frozen ht).dk.continuousAt.neg

lemma strict_R : HasStrictDerivAt M.r.R (deriv M.r.R t) t :=
  strict <| hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((M.around ht).mono fun _ hx => (M.frozen hx).dR)
    ((M.dl ht).continuousAt.neg.mul (M.frozen ht).dR.continuousAt)

lemma strict_l : HasStrictDerivAt M.r.l (deriv M.r.l t) t := by
  have c := (M.sh.valid.smooth.D _ _ (M.strip_dom ht)).comp
    (continuousAt_const.prodMk (continuousAt_id (x := t)))
  exact strict <| hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    ((M.around ht).mono fun _ hx => M.dl hx)
    (((M.dl ht).continuousAt.pow 2).sub c)

lemma strict_p : HasStrictDerivAt M.r.P (deriv M.r.P t) t :=
  strict <| (hasStrictDerivAt_const t (1 : ℝ)).sub
    ((M.strict_q ht).mul (M.strict_l ht))

lemma f_two {z} (hz : 0 < z) :
    ContDiffAt ℝ 2 (Function.uncurry M.r.f) (t, z) :=
  M.sh.valid.f_two _ _ (M.strip_dom ht) _ hz

end

namespace Probe
variable {M} {e : M.Eff} {ζ : ℂ} (P : M.Probe e ζ)

section
variable [UIdx]

/-- Fitted x (not fifth root) on trial, from center-normalized y. -/
def X (s t : ℝ) := P.b.x s (t-M.seam)

def Q (s t : ℝ) := P.b.pulse.q (s, t-M.seam)
def K (s t : ℝ) := P.b.pulse.k (s, t-M.seam)
def Ky (s t : ℝ) := P.b.pot.ky (s, t-M.seam)

def rad (s t : ℝ) := M.o * P.b.pulse.R (s, t-M.seam)
def l (s t : ℝ) := P.b.pulse.l (s, t-M.seam)
def p (s t : ℝ) := P.b.pulse.P (s, t-M.seam)
def gas (s t z : ℝ) := P.b.drift.f s (t-M.seam) z / M.o
end

variable {s : Hy ℝ} {φ : ℂ}

lemma ready : Ev (P.b.Ready M.n) := M.ready (P.mark 0).good

lemma X_lim {y : Hy ℝ} {t} (hy : y ⇢ t) : P.X s y ⇢ M.x t :=
  M.x_lim (P.mark s) (hy.sub (.const _))

lemma inside {t} (ht : t ∈ M.strip) {y : Hy ℝ} (hy : y ⇢ t) :
    Ev (P.X s y ∈ M.gap) :=
  (P.X_lim hy).mem (M.open_gap.mem_nhds (M.x_gap ht))

namespace Tick
variable {P} (τ : P.Tick s φ) {t : ℝ}
variable (ht : t ∈ M.strip) {y : Hy ℝ} (hy : y ⇢ t)
include τ hy

lemma move :
    Flash P.d φ (M.y (P.X s y)) y t (M.shift t e) := by
  have h := (τ.height.swap.mul (Flash.same ((P.X_lim (s := s) hy).sub (.const 1)))).add
    (.const M.seam)
  have h' := h.adjust (M.y_x t) (B := M.shift t e) (by
    change _ = -(↑(M.x t)-1)*(M.σ e)
    push_cast
    ring)
  exact h'.congr (filter_all _ => rfl) (filter_all _ => by
    change P.b.y s (P.b.x s (y-M.seam)) + M.seam = y
    rw [(¡P.ready).y_x, sub_add_cancel])

lemma unfit {fit : ℝ → M.Eff →L[ℂ] ℂ} {g : ℝ → ℝ} {u : Hy ℝ}
    (h : Flash P.d φ u (g (M.y (P.X s y))) (g (M.y (M.x t))) (fit (M.x t) e))
    (hg : HasStrictDerivAt g (deriv g t) t) :
    Flash P.d φ u (g y) (g t) (M.unfit fit g t e) := by
  rw [M.y_x] at h
  refine (h.trans ((τ.move hy).map P.ne hg)).amp ?_
  rw [mul_comm]
  rfl

include ht

lemma raw_q : Flash P.d φ (P.Q s y) (M.r.q y) (M.r.q t) ((M.col e).v t) :=
  τ.unfit hy (τ.q (P.X_lim hy) (M.x_gap ht)) (M.strict_q ht)

lemma raw_k : Flash P.d φ (P.K s y) (M.r.k y) (M.r.k t) ((M.col e).w t) :=
  τ.unfit hy (τ.k (P.X_lim hy) (M.x_gap ht))
    ((M.k_two ht).hasStrictDerivAt (by decide))

variable [Fleet.API]

lemma raw_R : Flash P.d φ (P.rad s y) (M.r.R y) (M.r.R t) (M.dR t e) :=
  τ.unfit hy (τ.R (P.X_lim hy) (M.x_gap ht)) (M.strict_R ht)

lemma raw_l : Flash P.d φ (P.l s y) (M.r.l y) (M.r.l t) ((M.col e).d t) :=
  τ.unfit hy (τ.l (P.X_lim hy) (M.x_gap ht)) (M.strict_l ht)

lemma raw_p : Flash P.d φ (P.p s y) (M.r.P y) (M.r.P t) ((M.col e).p t) :=
  τ.unfit hy (τ.fit_p (P.X_lim hy) (M.x_gap ht)) (M.strict_p ht)

lemma raw_f {w} (hw : 0 < w) {z : Hy ℝ} (hz : z ⇢ w) :
    Flash P.d φ (P.gas s y z) (M.r.f y z) (M.r.f t w) ((M.col e).g t w) := by
  have h := τ.f (P.X_lim (s := s) hy) (M.x_gap ht) hz hw
  rw [M.y_x] at h
  have k := (τ.move hy).map₂ (.same hz) P.ne
    ((M.f_two ht hw).hasStrictFDerivAt (by decide))
  rw [zero_mul, add_zero] at k
  exact (h.trans k).congr
    (filter_all _ => by rw [X, (¡P.ready).fit_x]; rfl) (filter_all _ => rfl)

omit [Fleet.API] in
private lemma unfit_ky {u : Hy ℝ}
    (h : Flash P.d φ u (M.sh.χ (P.X s y)) (M.sh.χ (M.x t)) (M.unshear e.1 (M.x t))) :
    Flash P.d φ (u/P.b.h s) (deriv M.r.k y) (deriv M.r.k t) (M.dw e t) := by
  have ne := M.sh.h_pos.ne'
  rw [M.χ (M.x t), M.y_x] at h
  have f := h.div τ.height ne P.ne
  rw [mul_div_cancel_left₀ _ ne, Complex.ofReal_mul] at f
  exact (f.congr (filter_all _ => rfl)
    (filter_all _ => by rw [M.χ, mul_div_cancel_left₀ _ ne])).trans
      ((τ.move hy).map P.ne (((M.k_two ht).derivWithin (m := 1) (by decide)).hasStrictDerivAt (by decide)))

omit [Fleet.API] in
lemma raw_ky :
    Flash P.d φ (P.Ky s y) (deriv M.r.k y) (deriv M.r.k t) (M.dw e t) :=
  τ.unfit_ky ht hy (τ.chi (P.X_lim hy) (M.x_gap ht))

/-- Update elicits the same response if linearized fixed point. -/
lemma renew_ky (fix : M.update e = e.1) :
    Flash P.d φ (P.b.renew s (P.X s y) / P.b.h s)
      (deriv M.r.k y) (deriv M.r.k t) (M.dw e t) := by
  apply τ.unfit_ky ht hy
  rw [← fix]
  exact τ.renew (P.X_lim hy) (M.x_gap ht)

end Tick
end Probe

/-! ## The two smoother metric responses and detection -/

variable (e : M.Eff) {t : ℝ}

lemma deriv_v (ht : t ∈ M.strip) : HasDerivAt (M.col e).v (-(M.col e).w t) t := by
  apply deriv_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d (P.Q 0) M.r.q
  · exact (M.around ht).mono fun y hy => (P.here.raw_q hy (.const y)).sec
  · intro y hy
    apply (P.here.raw_k ht hy).neg.fires
    · filter_upwards [P.ready] with i h
      obtain ⟨_, g⟩ := h.good
      exact (g.dq 0 _).comp_sub_const y M.seam
    · exact filter_all _ => (M.frozen ¡(hy.ev (M.around ht))).dq

lemma deriv_w (ht : t ∈ M.strip) : HasDerivAt (M.col e).w (M.dw e t) t := by
  apply deriv_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d (P.K 0) M.r.k
  · exact (M.around ht).mono fun y hy => (P.here.raw_k hy (.const y)).sec
  · intro y hy
    apply (P.here.raw_ky ht hy).fires
    · filter_upwards [P.ready] with i h
      obtain ⟨_, g⟩ := h.good
      exact (g.dk 0 _).comp_sub_const y M.seam
    · exact filter_all _ => (M.frozen ¡(hy.ev (M.around ht))).dk.differentiableAt.hasDerivAt

lemma continuous_shift : Continuous (fun t => M.shift t e) :=
  (((Complex.continuous_ofReal.comp M.continuous_x).sub continuous_const).neg).mul continuous_const

lemma continuous_dw (ht : t ∈ M.strip) : ContinuousAt (M.dw e) t := by
  have h := (M.k_two ht).derivWithin (m := 1) (by decide)
  exact ((((M.continuous_unshear e.1).comp M.continuous_x).continuousAt.div_const _).sub
    ((continuousAt_const.mul (continuousAt_const.mul h.continuousAt.ofReal)).div_const _)).add
      ((M.continuous_shift e).continuousAt.mul
        (h.derivWithin (m := 0) (by decide)).continuousAt.ofReal)

private lemma cd {f g : ℝ → ℂ}
    (h : ∀ y ∈ M.strip, HasDerivAt f (g y) y)
    (k : ∀ y ∈ M.strip, ContinuousAt g y) (ht : t ∈ M.strip) :
    ContDiffAt ℝ 1 f t := by
  apply ContDiffOn.contDiffAt _ (M.open_strip.mem_nhds ht)
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) M.open_strip).mpr
  refine ⟨fun _ hy => (h _ hy).differentiableAt.differentiableWithinAt,
    fun e => by contradiction, contDiffOn_zero.mpr ?_⟩
  exact (continuousOn_of_forall_continuousAt k).congr (fun y hy => (h y hy).deriv)

lemma w_one (ht : t ∈ M.strip) : ContDiffAt ℝ 1 (M.col e).w t :=
  M.cd (fun _ => M.deriv_w e) (fun _ => M.continuous_dw e) ht

lemma v_one (ht : t ∈ M.strip) : ContDiffAt ℝ 1 (M.col e).v t :=
  M.cd (fun _ => M.deriv_v e) (fun _ hy => (M.deriv_w e hy).continuousAt.neg) ht

/-- Variation of the null graph rule. -/
lemma height_rule : -M.lam * M.σ e = -M.fitQ 0 e := by
  apply osc_phase
  intro ζ
  let P := M.lift e ζ
  apply deriv_sec P.d P.b.h (fun _ => M.sh.h)
  · exact .of_forall fun s => (P.tick (.const s)).height.sec
  · intro s hs
    apply ((P.start hs).q (.const 0) M.zero_gap).neg.fires
    · filter_upwards [P.ready] with i h
      rw [P.b.q_root, neg_neg]
      exact h.dh s
    · filter_upwards with i
      rw [M.y_zero]
      have k : M.r.q M.horizon = 0 := M.sh.valid.q_c _
      rw [k, neg_zero]
      exact hasDerivAt_const ..

lemma horizon_response :
    (M.col e).v M.horizon = (M.lam - M.r.k M.horizon) * M.σ e := by
  change M.unfit M.fitQ M.r.q M.horizon e = _
  rw [unfit, shift, M.x_horizon, (M.frozen M.horizon_strip).dq.deriv]
  have k := M.height_rule e
  rw [neg_mul, neg_inj] at k
  simp only [add_apply, smul_apply, smul_eq_mul,
    ← k, Complex.ofReal_neg, Complex.ofReal_zero]
  ring

lemma detect_bulk (hv : (M.col e).v M.horizon = 0)
    (hw : ∀ t ∈ M.strip, (M.col e).w t = 0) : e.1 = 0 := by
  have ne : M.lam - ↑(M.r.k M.horizon) ≠ 0 := by
    have h := M.right
    intro eq
    rw [sub_eq_zero.mp eq, Complex.ofReal_re] at h
    exact (M.sh.valid.k_neg _ _ le_rfl).not_ge h
  rw [M.horizon_response] at hv
  have eq := (mul_eq_zero.mp hv).resolve_left ne
  apply M.unshear_detect
  intro x hx
  have hy := M.y_strip hx
  have d : M.dw e (M.y x) = 0 :=
    (M.deriv_w e hy).unique
      ((hasDerivAt_const ..).congr_of_eventuallyEq
        ((M.around hy).mono fun t ht => hw t ht))
  rw [dw, shift, smul_apply, eq, M.x_y, zero_mul, zero_div, sub_zero, smul_zero, zero_mul, add_zero] at d
  exact (div_eq_zero_iff.mp d).resolve_right (Complex.ofReal_ne_zero.mpr M.sh.h_pos.ne')

/-! ## Seam inputs -/

lemma q_seam : 0 < M.r.q M.seam :=
  M.sh.valid.q_pos _ _ M.horizon_seam (M.strip_dom M.seam_strip)

lemma q0 : M.sh.r.q 0 = M.r.q M.seam := by rw [M.sh.q, zero_add]; rfl
lemma k0 : M.sh.r.k 0 = M.r.k M.seam := by rw [M.sh.k, zero_add]; rfl
lemma l0 : M.sh.r.l 0 = M.r.l M.seam := by rw [M.sh.l, zero_add]; rfl
lemma p0 : M.sh.r.P 0 = M.r.P M.seam := by rw [M.sh.P, zero_add]; rfl
lemma f0 (z) : M.sh.r.f 0 z = M.o * M.r.f M.seam z := by rw [M.sh.f, zero_add]; rfl

namespace Probe
variable {M} {e} {ζ : ℂ} (P : M.Probe e ζ)

section
variable [UIdx]

lemma Q_seam (s) : P.Q s M.seam = P.b.port.q s := by rw [Q, sub_self, P.b.pulse_q_seam]
lemma K_seam (s) : P.K s M.seam = P.b.port.k s := by rw [K, sub_self, P.b.pulse_k_seam]
lemma rad_seam (s) : P.rad s M.seam = M.o * P.b.port.R s := by
  rw [rad, sub_self, P.b.pulse_R_seam]
lemma l_seam (s) : P.l s M.seam = P.b.port.l s := by rw [l, sub_self, P.b.pulse_l_seam]
lemma p_seam (s) : P.p s M.seam = P.b.port.P s := by rw [p, sub_self, P.b.pulse_P_seam]

end

private lemma same (h : Ev (P.z.1 = 0)) :
    Ev (P.b.port.Same (M.camp M.a).port 0) := by
  have k := M.same_port (P.mark 0).good (M.base.still_mark M.mem 0).good
  filter_upwards [h, k] with i h k
  apply k
  intro t _
  let z := osc M.lam (max t M.bench.cut) • P.z
  have hz : z.1 = 0 := by simp [z, h]
  constructor
  · change M.a + P.d • (0:ℝ) = M.a
    rw [smul_zero, add_zero]
  · change (0:Frame.X) + P.d • Frame.controls.rp z.1 = 0
    rw [hz, map_zero, smul_zero, add_zero]

end Probe

variable [Fleet.API]

lemma seam_u : (M.col e).u M.seam = -e.2.1.1 := by
  rw [M.u_eq, neg_inj]
  apply phase_ext
  intro ζ
  let P := M.lift e ζ
  have h := ((P.here.raw_R M.seam_strip (.const _)).div_const M.o).sec
  have k := (M.response _ _ P.lifted).1
  apply h.unique
  change sec P.d (P.b.port.R 0) 1 ⇢ (ζ*e.2.1.1).re at k
  exact k.congr (filter_all _ => by
    rw [P.rad_seam, mul_div_cancel_left₀ _ M.o_pos.ne',
      show M.r.R M.seam = M.o from rfl, div_self M.o_pos.ne'])

lemma seam_p : (M.col e).p M.seam = e.2.1.2 := by
  apply phase_ext
  intro ζ
  let P := M.lift e ζ
  apply (P.here.raw_p M.seam_strip (.const _)).sec.unique
  simp only [Probe.p_seam, ← M.p0]
  exact (M.response _ _ P.lifted).2.1

lemma detect (h : ∀ t ∈ M.strip, (M.col e).Vanish t) :
    e.1 = 0 ∧ e.2.1 = 0 := by
  have hs := h _ M.seam_strip
  refine ⟨M.detect_bulk e (h _ M.horizon_strip).2.1 (fun t ht => (h t ht).2.2.1), ?_⟩
  have hu := hs.1
  rw [M.seam_u, neg_eq_zero] at hu
  exact Prod.ext hu ((M.seam_p e).symm.trans hs.2.2.2.2)

lemma pure_seam (h : e.2 = 0) : (M.col e).Vanish M.seam := by
  have same (ζ : ℂ) : Ev ((M.pureProbe h ζ).b.port.Same (M.camp M.a).port 0) :=
    (M.pureProbe h ζ).same (filter_all _ => smul_zero ζ)
  refine ⟨by rw [M.seam_u, h]; exact neg_zero, ?_, ?_, ?_, by rw [M.seam_p, h]; rfl⟩
  all_goals
    apply phase_ext
    intro ζ
    rw [mul_zero, Complex.zero_re]
    let P := M.pureProbe h ζ
  · apply (P.here.raw_q M.seam_strip (.const _)).sec.unique
    exact (Near.const 0).congr (filter_all _ => by
      rw [P.Q_seam]
      rw [(¡(same ζ)).q, (M.camp_port_q M.mem _).trans M.q0, sec, sub_self, smul_zero])
  · apply (P.here.raw_k M.seam_strip (.const _)).sec.unique
    exact (Near.const 0).congr (filter_all _ => by
      rw [P.K_seam, (¡(same ζ)).k, (M.camp_port_k M.mem _).trans M.k0, sec, sub_self, smul_zero])
  · apply (P.here.raw_l M.seam_strip (.const _)).sec.unique
    exact (Near.const 0).congr (filter_all _ => by
      rw [P.l_seam, (¡(same ζ)).l, (M.camp_port_l M.mem _).trans M.l0, sec, sub_self, smul_zero])

omit [Fleet.API] in
private lemma ratio_deriv (z : ℝ) {q : ℝ} (hq : 0 < q) :
    HasStrictDerivAt (fun t => z * (√(2*t) / √(2*q))) (z / (2*q)) q := by
  have h0 := mul_pos zero_lt_two hq
  have id : HasStrictDerivAt (fun t => t) 1 q := hasStrictDerivAt_id q
  have h := ((((id.const_mul 2).sqrt h0.ne').div_const (√(2*q))).const_mul z)
  rw [mul_div_mul_left _ _ (two_ne_zero' ℝ), div_div,
    Real.mul_self_sqrt h0.le, mul_one_div] at h
  exact h

/-- Injection condition incorporates momentum rescaling. -/
lemma injected : (M.col e).Injected M.r M.seam e.2.2.val := by
  intro z hz
  apply eq_sub_iff_add_eq.mpr
  apply phase_ext
  intro ζ
  let P := M.lift e ζ
  -- Trial momentum w: keep momentum divided by √(2q) fixed.
  let w : Hy ℝ := z * (√(2*P.Q 0 M.seam) / √(2*M.r.q M.seam))
  have m := (P.here.raw_q M.seam_strip (.const _)).map P.ne
    (ratio_deriv z M.q_seam)
  rw [div_self (Real.sqrt_pos.mpr (mul_pos zero_lt_two M.q_seam)).ne', mul_one] at m
  have hw : w ⇢ z := m.plus
  have g := P.here.raw_f M.seam_strip (.const _) hz hw
  -- Add correction for moving momentum on background, so probe slope
  -- uses w on trial but z on background.
  have l := g.trans ((Flash.const M.seam).map₂ m P.ne
    ((M.f_two M.seam_strip hz).hasStrictFDerivAt (by decide)))
  have sec2 := (l.scale M.o).sec
  rw [mul_left_comm ζ, Complex.re_ofReal_mul, zero_mul, zero_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, mul_div_assoc', div_mul_eq_mul_div] at sec2
  -- The same slope, via seam controls.
  have inj : sec P.d (P.b.port.feed (0, z * (√(2*P.b.port.q 0) / √(2*M.sh.r.q 0))))
      (M.sh.r.f 0 z) ⇢ M.o * (ζ * e.2.2.val z).re :=
    (M.response _ _ P.lifted).2.2 z hz
  apply mul_left_cancel₀ M.o_pos.ne'
  apply sec2.unique
  refine inj.congr ?_
  filter_upwards [P.spun, hw.ev (lt_mem_nhds hz)] with i g hi
  rw [M.q0, M.f0, ← P.Q_seam]
  unfold Probe.gas
  rw [sub_self, g.feed _ hi, mul_div_cancel₀ _ M.o_pos.ne']
  rfl

end Echo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
