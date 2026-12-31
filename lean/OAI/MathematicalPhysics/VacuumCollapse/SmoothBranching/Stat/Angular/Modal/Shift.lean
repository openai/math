module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal.Dispersion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum

/-!
# Commuting with generator harmonics

Part of phase division, see `Stat.Angular.ModalAPI`. Here we construct
a symbol for the exact error at specified shift. We prove the jet estimates
on angular windows. This includes spatial composition errors when the
generators depend also on space. We implement the cancellation of original
vertex against normal symbol × gap, and estimate the composition errors
by Taylor expansion to first order and tangency of the joint linear term.

Suppose `d` is a good triad. We also assume each generator has the
standard Fourier decay and synthesis estimates (here `Resolves`,
proved separately), completing `Kit`.

* The explicit symbol `errSym` at total frequency shift `l` uses a
  sum over generator harmonics in `spanSet`. It involves `d.core` at
  shifted frequencies.
* The cost after expansion: `err_expansion`; estimates on remainder
  (`remainder_slow`, `last_jet`), linear term (`first_jet`) and main terms.
* `error_shift`: this whole symbol has angular jet bounds, at price
  gaining the smallest frequency and losing a quadratic polynomial
  of the shift. Similarly `normal_shift` for the normal form itself.
  This criterion (`WarmShift`) also records support and periodicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra Micro Filter
open scoped Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Budget} {x : Hy X}
    {p q r A B D : Hy ℝ}

/-! ## Scaling for rapid decay

On the generator harmonic at wave vector `k`, `D = ⟨k⟩`. Arbitrary powers
of `D` can be absorbed in rapid decay of the amplitude. This allows us to
prove jet bounds with all plot directions slowed by `D⁻¹`.
-/

def slow (D : ℝ) (x y : X) := x + D⁻¹ • y

theorem slow_zero (D : ℝ) (x : X) : slow D x 0 = x := by simp [slow]

theorem slow_steps : Steps b D⁻¹ (slow D x) 0 := by
  unfold Steps slow
  simp only [smul_zero, add_zero, add_sub_cancel_left]
  jgrow [AllJetAt.id (b := b) (x := fun [UIdx] => (0:X)) (by vgrow [])]

section
variable {f : Hy (X → Y)}

theorem slow_jet (hd : 1 ≲[b] D) (h : AllJetAt b A f x) :
    AllJetAt b A (fun y => f (slow D x y)) 0 :=
  (slow_steps.mono (by ugrow [hd])).pull (h.congr_point (.of_forall (slow_zero ..).symm))

theorem Steps.slowed [CompleteSpace Y] (h : Steps b A f x) (hd : 1 ≲[b] D) :
    Steps b (A * D⁻¹) (fun y => f (slow D x y)) 0 := by
  have seg (z : Hy X) (hz : Ev (z ∈ segment ℝ (slow D x 0) (slow D x 0))) :
      AllJetAt b A (fun y => f y - f x) z :=
    h.step.congr_point (by
      simp only [slow_zero, segment_same, Set.mem_singleton_iff] at hz
      exact hz.mono fun e => e.symm)
  have hs : Steps b D⁻¹ (slow D x) 0 := slow_steps
  have j := hs.step.comp_sub_centered (g := fun _ => slow D x 0)
    (hs.mono (by ugrow [hd])).step Steps.const.step seg
  unfold Steps
  simpa only [slow_zero, sub_self, sub_zero] using j

theorem undo_slow (hd : 1 ≲[b] D)
    (h : ∀ n : ℕ, AllJetAt b (A / D^n) (fun y => f (slow D x y)) 0) :
    AllJetAt b A f x := by
  intro n
  let g : Hy (X → Y) := fun y => f (slow D x y)
  let z : Hy (X → X) := fun y => D • (y-x)
  have jz : JetAt b n D z x := by
    simpa only [z, mul_one] using
      (Steps.id (b := b) (x := x)).step.const_smul (c := D) .rfl n
  have jg : JetAt b n (A / D^n) g (z x) := (h n n).congr_point (by simp [z]; exact .of_forall trivial)
  have hn : Ev (D ≠ 0) := by ugrow [hd]
  have jc : JetAt b n A (g ∘ z) x := by
    have le := ((Budget.Bound.const (b := b) (n.factorial:ℝ)).mul_left jg.bound).mul
      ((hd.max jz.bound).pow n)
    have e : Ev (A / D^n * D^n = A) := hn.mono fun e => div_mul_cancel₀ _ (pow_ne_zero n e)
    refine .of_bound (le.trans (by ugrow [e])) ?_
    filter_upwards [jz.cd,jg.cd] with _ jz jg
    exact ⟨jg.comp x jz, jnorm_comp jg jz⟩
  refine jc.congr (hn.mono fun e => Eventually.of_forall fun y => ?_)
  rw [Function.comp_apply]
  unfold g z slow
  rw [inv_smul_smul₀ e, add_sub_cancel]

end

/-! ## Harmonic sums -/

def size (k : Λ 3) := brk (freq k)

theorem size_pos (k : Λ 3) : 0 < size k := brk_pos _

theorem size_one (k : Hy (Λ 3)) (b : Budget) : 1 ≲[b] size k :=
  .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))

theorem size_freq (k : Hy (Λ 3)) (b : Budget) : ‖freq k‖ ≲[b] size k :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _))

theorem size_same (k : Hy (Λ 3)) : size k ≐ 1 + ‖freq k‖ := by
  have h : Ev (size k ≤ 1 + eucl (freq k)) := .of_forall (brk_le_one_add_eucl _)
  ugrow [h, eucl_same (freq k), size_freq k Budget.base, size_one k Budget.base,
    show Ev (0 < size k) from .of_forall (size_pos _)]

theorem size_pay (s : Hy (Finset (Λ 3))) (b : Budget) (A : Hy ℝ) :
    (∑ k ∈ s, |A / size k^4|) ≲[b] A := by
  have h : Ev ((∑ k ∈ s, |A / size k^4|) ≤ |A| * radialC 3 (-4)) := by
    refine .of_forall ?_
    intro
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_sob_le (by norm_num) s) (abs_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sob_apply, Real.rpow_neg (brk_pos _).le, Real.rpow_ofNat, abs_div,
      abs_of_pos (pow_pos (size_pos k) 4), div_eq_mul_inv, size]
  exact (.trans (.of_le (.of_forall (by intros; positivity)) h) (by ugrow []))

theorem jet_harmonics (s : Hy (Finset (Λ 3))) (f : Hy (Λ 3 → X → Y))
    (h : ∀ k : Hy (Λ 3), Ev (k ∈ s) → AllJetAt b (A / size k^4) (f k) x) :
    AllJetAt b A (fun y => ∑ k ∈ s, f k y) x := by
  intro n
  have le : (∑ k ∈ s, jnorm n (f k) x) ≲[b] A :=
    Budget.Bound.trans (GRel.hsum (f := fun k => jnorm n (f k) x)
      (fun k hk => (h k hk n).bound)) (size_pay s b A)
  refine .of_bound le ?_
  have cd : Ev (∀ k ∈ s, ContDiffAt ℝ n (f k) x) :=
    ev_forall.mpr fun k => ev_imp.mpr fun hk => (h k hk n).cd
  exact cd.mono fun h => ⟨ContDiffAt.sum h, jnorm_fun_sum h⟩

attribute [irreducible] size

/-! ## Stability at the minimum angular width -/

variable {t : Hy (X → ℝ)} {z u v : Hy (X → V 3)} {τ ω : Bool}

private theorem before_radial {e : Hy (X → V 3)}
    (hu : Steps b q u x) (ha : Radial b q (fun y => u y + e y) x)
    (he : AllJetAt b (A*q) e x) (small : A ≺[b] 1) :
    Radial b q u x :=
  rad_step hu ha.nz (by vgrow! [ha.size, ha.nz, he.val, small])

theorem Window.vary (w : Window b τ ω q r t z u v x)
    {e g : Hy (X → V 3)} (he : AllJetAt b (A*q) e x) (hg : AllJetAt b (A*r) g x)
    (small : A ≺[b] 1) (le : A ≲[b] (Real.sqrt (min q r))⁻¹) :
    Window b τ ω q r t z (fun y => u y + e y) (fun y => v y + g y) x := by
  refine ⟨w.ht, w.hz, w.hu.plus (.of (he.mono (by ugrow [small]))),
    w.hv.plus (.of (hg.mono (by ugrow [small]))), fun ue vg => ?_⟩
  have ur := before_radial w.hu ue he small
  have vr := before_radial w.hv vg hg small
  have ed : AllJetAt b A (fun y => direction τ (u y + e y) - direction τ (u y)) x :=
    (ue.dir_sub (B := A*q) ur τ (by simpa only [add_sub_cancel_left])).mono (by ugrow [])
  have gd : AllJetAt b A (fun y => direction ω (v y + g y) - direction ω (v y)) x :=
    (vg.dir_sub (B := A*r) vr ω (by simpa only [add_sub_cancel_left])).mono (by ugrow [])
  have mix : AllJetAt b A
      (fun y => (direction τ (u y + e y) - direction ω (v y + g y)) -
        (direction τ (u y) - direction ω (v y))) x :=
    (ed.sub gd).congr (.of_forall (Eventually.of_forall fun _ => sub_sub_sub_comm ..))
  refine (mix.mono (B := width τ ω (min q r) (u x + e x) (v x + g x)) (by
    unfold width; ugrow [le])).add ((w.angle ur vr).mono ?_) |>.congr
      (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
  unfold width
  vgrow! [mix.val, le]

theorem Steps.line {e : Hy Y} (he : ‖e‖ ≲[b] A) (n : Hy ℝ) :
    Steps b A (fun y => y.2 • e) (x,n) := by
  unfold Steps
  simp only [← sub_smul]
  jgrow [(Steps.snd (b := b) (z := (x,n))).step, he]

variable [Freq]

def floorAngle (q r : ℝ) := (Real.sqrt (min q r))⁻¹

theorem Scales.floor_small (s : Scales b p q r) : floorAngle q r ≺[b] 1 := by
  unfold floorAngle
  ugrow [s.big, s.spos]

theorem Window.line (w : Window b τ ω q r t z u v x) (s : Scales b p q r)
    {e g : Hy (V 3)} (he : ‖e‖ ≲[b] floorAngle q r * q) (hg : ‖g‖ ≲[b] floorAngle q r * r)
    (n : Hy ℝ) (h : n ≲[b] 1 ∨
        Steps b (floorAngle q r * q) u x ∧ Steps b (floorAngle q r * r) v x) :
    Window b τ ω q r (fun y => t y.1) (fun y => z y.1)
      (fun y => u y.1 + y.2 • e) (fun y => v y.1 + y.2 • g) (x,n) := by
  rcases h with hn | ⟨hu,hv⟩
  · have hs : AllJetAt b 1 Prod.snd (x,n) := Steps.snd.jet (by change ‖n‖ ≲[b] 1; ugrow [hn])
    exact (w.lift n).vary (by jgrow [he, hs]) (by jgrow [hg, hs]) s.floor_small .rfl
  · exact .micro (w.ht.lift n) (w.hz.lift n)
      ((hu.lift n).plus (.line he n)) ((hv.lift n).plus (.line hg n)) .rfl s.floor_small.bound

/-! ## Derivatives and Taylor remainder of core -/

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {d : Hy (Triad I J K)} {a c : Mode}

def dotCore (d : Triad I J K) (t : ℝ) (z u v : V 3) :=
  deriv (fun y => d.core y z u v) t

theorem dot_jet (h : Triad.Good b a c ω d A)
    (w : Window b c.orient ω d.q d.r t z u v x) :
    AllJetAt b (A/d.s) (fun y => dotCore d (t y) (z y) (u y) (v y)) x := by
  have p := w.lift 0
  have w' : Window b c.orient ω d.q d.r (fun y => t y.1 + y.2) (fun y => z y.1)
      (fun y => u y.1) (fun y => v y.1) (x,(0:ℝ)) :=
    ⟨p.ht.plus .snd, p.hz, p.hu, p.hv, p.angle⟩
  refine (jet_vertical (w'.core_res h).1).congr (.of_forall (Eventually.of_forall fun y => ?_))
  unfold dotCore
  conv_rhs => change deriv (fun s => (fun t => d.core t (z y) (u y) (v y)) (t y + s)) 0
  rw [deriv_comp_const_add (f := fun t => d.core t (z y) (u y) (v y)), add_zero]

/-- Error after affine Taylor in the independent frequencies. -/
def remainder (d : Triad I J K) (e g : V 3) (t : ℝ) (z u v : V 3) :=
  d.core t z (u+e) (v+g) - d.core t z u v - slope d t z u v (0,0,e,g)

theorem taylor_core (h : Triad.Good b a c ω d A)
    (w : Window b c.orient ω d.q d.r t z u v x)
    {e g : Hy (V 3)} (he : ‖e‖ ≲[b] B * (floorAngle d.q d.r * d.q))
    (hg : ‖g‖ ≲[b] B * (floorAngle d.q d.r * d.r)) (hb : Ev (B ≠ 0))
    (range : B ≲[b] 1 ∨
      Steps b (floorAngle d.q d.r * d.q) u x ∧ Steps b (floorAngle d.q d.r * d.r) v x) :
    AllJetAt b (A/d.s * B) (fun y => slope d (t y) (z y) (u y) (v y) (0,0,e,g)) x ∧
    AllJetAt b (A/d.s * B^2) (fun y => remainder d e g (t y) (z y) (u y) (v y)) x := by
  let F : Hy (X × ℝ → TriMatrix I J K) := fun y =>
    d.core (t y.1) (z y.1) (u y.1 + y.2 • B⁻¹ • e) (v y.1 + y.2 • B⁻¹ • g)
  have j (n : Hy ℝ) (hn : n ≲[b] B) : AllJetAt b (A/d.s) F (x,n) :=
    ((w.line (scales h) (e := B⁻¹ • e) (g := B⁻¹ • g)
      (by vgrow [he]) (by vgrow [hg]) n (range.imp_left hn.trans)).core_res h).1
  have eqn : Ev (∀ y, B • deriv (fun s => F (y,s)) 0 =
      slope d (t y) (z y) (u y) (v y) (0,0,e,g)) := by
    filter_upwards [hb, core_diff h] with _ hb h y
    simp only [F]
    rw [(slope_both h ..).deriv, ← map_smul]
    simp [smul_inv_smul₀ hb]
  constructor
  · have k := (jet_vertical (j 0 (by ugrow []))).const_smul (c := B) .rfl
    exact (k.mono (by ugrow [])).congr (eqn.mono fun h => Eventually.of_forall fun y => (h y).symm)
  · refine (jet_taylor j).congr ?_
    filter_upwards [eqn, hb] with _ eqn hb
    refine Eventually.of_forall fun y => ?_
    beta_reduce
    rw [eqn, remainder]
    simp only [F, smul_inv_smul₀ hb, zero_smul, add_zero]

theorem slopes (h : Triad.Good b a c ω d A)
    (w : Window b c.orient ω d.q d.r t z u v x) (e : V 3) :
    AllJetAt b (A/d.s)
      (fun y => slope d (t y) (z y) (u y) (v y) (0,0,e,0)) x ∧
    AllJetAt b (A/d.s * (d.p/d.r))
      (fun y => slope d (t y) (z y) (u y) (v y) (0,0,0,e)) x := by
  have s := scales h
  have hm := s.mini
  constructor
  · have j := (taylor_core h w (B := 1) (e := fun [UIdx] => e) (g := 0)
      (by unfold floorAngle; ugrow [hm]) (by vgrow []) (.of_forall one_ne_zero) (.inl .rfl)).1
    simpa only [mul_one] using j
  · refine (taylor_core h w (B := Real.sqrt (min d.q d.r) / d.r)
      (e := 0) (g := fun [UIdx] => e)
      (by vgrow []) (by unfold floorAngle; ugrow [s.nr, s.spos])
      (by ugrow [s.nr, s.spos]) (.inl (by ugrow [hm, s.spos]))).1.mono ?_
    ugrow [hm, s.sp, s.spos]

/-- This also accounts for empty planes when the output dominates. -/
theorem core_bonus (h : Triad.Good b a c ω d A)
    (w : Window b c.orient ω d.q d.r t z u v x) :
    AllJetAt b (A/d.s * (d.p/d.r))
      (fun y => d.core (t y) (z y) (u y) (v y)) x := by
  by_cases hr : d.r ≲[b] d.p
  · exact (w.core_res h).1.mono (by ugrow [hr, (scales h).nr])
  have k : Ev (∀ y, d.core (t y) (z y) (u y) (v y) = 0) := by
    refine ev_forall.mpr fun y => ?_
    have dark' : Ev (¬Active d (t y) (z y) (u y) (v y)) := by
      refine ev_not.mpr fun hc => ?_
      obtain ⟨f,g,i⟩ := h.vertex.supp hc
      exact hr ((scales h).plane f g i).1
    exact dark'.mono fun hn => (dark hn).1.self_of_nhds
  exact AllJetAt.zero.congr (k.mono fun k => Eventually.of_forall k)

theorem remainder_slow (h : Triad.Good b a c ω d A)
    (w : Window b c.orient ω d.q d.r t z u v x)
    {L : Hy ℝ} (hd : 1 ≲[b] D) (hl : min d.q d.r ≲[b] L)
    {e g : Hy (V 3)} (he : ‖e‖ ≲[b] D * (d.q / L)) (hg : ‖g‖ ≲[b] D * (d.r / L)) :
    AllJetAt b (A/d.s * (D^2/L))
      (fun y =>
        let Y := slow D x y
        remainder d e g (t Y) (z Y) (u Y) (v Y)) 0 := by
  have hs := (scales h).spos
  have w' := w.pull (g := slow D x) (slow_steps.mono (by ugrow [hd]))
    (.of_forall (slow_zero ..).symm)
  refine (taylor_core h w' (B := D * Real.sqrt (min d.q d.r) / L) (e := e) (g := g)
    (by unfold floorAngle; ugrow [hs, he]) (by unfold floorAngle; ugrow [hs, hg])
    (by ugrow [hs, hd, hl]) ?_).2.mono (by ugrow [hs, hl])
  refine or_iff_not_imp_left.mpr fun high => ?_
  have le : D⁻¹ ≲[b] floorAngle d.q d.r := by unfold floorAngle; ugrow [hs, hl, high]
  exact ⟨(w.hu.slowed hd).mono (by ugrow [le]), (w.hv.slowed hd).mono (by ugrow [le])⟩

attribute [irreducible] remainder dotCore

/-! ## Exact error symbol

The vertex at total shift `l`: each composition with a generator is a sum
over a finite set of generator shifts `k`, those allowing the other shift
`l-k` in the window used for the normal symbol. -/

def spanSet (p : ℝ) (l : Λ 3) :=
  (freqBall 3 (Real.sqrt p)).image (l - ·)

omit [Freq] in
theorem mem_span {p : ℝ} {l k : Λ 3} :
    k ∈ spanSet p l ↔ ‖freq (l-k)‖ ≤ Real.sqrt p := by
  rw [spanSet, Finset.mem_image]
  constructor
  · rintro ⟨a,h,rfl⟩
    rw [sub_sub_cancel]
    exact mem_freqBall.mp h
  · exact fun h => ⟨l-k, mem_freqBall.mpr h, sub_sub_cancel ..⟩

def tone (g : Gen) (k : Λ 3) (t : ℝ) (z ξ : V 3) : ℂ :=
  osc k z * analyze (fun x => g t (x,ξ)) k

def album (g : Gen) (p : ℝ) (l : Λ 3) (t : ℝ) (z ξ : V 3) : ℂ :=
  ∑ k ∈ spanSet p l, tone g k t z ξ

def actF (d : Triad I J K) (l k : Λ 3) (t : ℝ) (z u v : V 3) :=
  tone d.f k t z (v-u-freq l) • d.core t z u v

def actG (d : Triad I J K) (k : Λ 3) (t : ℝ) (z u v : V 3) :=
  tone d.g k t z u • d.core t z (u+freq k) v

def actH (d : Triad I J K) (k : Λ 3) (t : ℝ) (z u v : V 3) :=
  tone d.h k t z v • d.core t z u (v-freq k)

def actual (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) :=
  d.m t z (v-u-freq l) u v

def correction (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) :=
  smallShift d.p l • dotCore d t z u v

/-- Symbol on a fixed shift for the error (exact at the corresponding Fourier
coefficient — proved separately). -/
def errSym (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) :=
  actual d l t z u v - correction d l t z u v -
    ∑ k ∈ spanSet d.p l, (actF d l k t z u v + actG d k t z u v - actH d k t z u v)

/-- Bounds needed on the generator harmonics. Decay and approximate
reconstruction (effective at modest shifts). -/
structure Resolves (b : Budget) (p q : Hy ℝ) (g : Hy Gen) : Prop where
  tone_decay {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : Hy (X → ℝ)} {z u : Hy (X → V 3)} {x : Hy X} :
    Steps b 1 t x → Steps b 1 z x → Steps b q u x →
    ∀ (k : Hy (Λ 3)) (n : ℕ),
      AllJetAt b (q / size k^n) (fun y => tone g k (t y) (z y) (u y)) x
  approx {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : Hy (X → ℝ)} {z u : Hy (X → V 3)} {x : Hy X} :
    Steps b 1 t x → Steps b 1 z x → Steps b q u x →
    ∀ l : Hy (Λ 3), AllJetAt b (q * (size l^2 / p))
      (fun y => album g p l (t y) (z y) (u y) - g (t y) (z y,u y)) x

structure Kit (b : Budget) (a c : Mode) (ω : Bool) (d : Hy (Triad I J K)) (A : Hy ℝ) : Prop where
  good : Triad.Good b a c ω d A
  fst : Resolves b d.p d.p d.f
  snd : Resolves b d.p d.q d.g
  out : Resolves b d.p d.r d.h

/-! ### Zeroth, linear, remainder terms of the composition -/

def offsetF (d : Triad I J K) (l : Λ 3) (t : ℝ) (z ξ : V 3) :=
  album d.f d.p l t z (ξ-freq l) - d.f t (z,ξ)

def zeroth (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) :=
  (offsetF d l t z (v-u) + (album d.g d.p l t z u - d.g t (z,u)) -
    (album d.h d.p l t z v - d.h t (z,v))) • d.core t z u v

def firstTone (d : Triad I J K) (k : Λ 3) (t : ℝ) (z u v : V 3) :=
  tone d.g k t z u • slope d t z u v (0,0,freq k,0) +
    tone d.h k t z v • slope d t z u v (0,0,0,freq k)

def lastTone (d : Triad I J K) (k : Λ 3) (t : ℝ) (z u v : V 3) :=
  tone d.g k t z u • remainder d (freq k) 0 t z u v -
    tone d.h k t z v • remainder d 0 (-freq k) t z u v

def firstSum (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) :=
  ∑ k ∈ spanSet d.p l, firstTone d k t z u v

def lastSum (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) :=
  ∑ k ∈ spanSet d.p l, lastTone d k t z u v

attribute [irreducible] tone spanSet

section
omit [Freq]

variable (d : Triad I J K) (l k : Λ 3) (t : ℝ) (z u v : V 3)

theorem tone_expansion :
    actF d l k t z u v + actG d k t z u v - actH d k t z u v =
    (tone d.f k t z (v-u-freq l) + tone d.g k t z u - tone d.h k t z v) •
      d.core t z u v + (firstTone d k t z u v + lastTone d k t z u v) := by
  have n : slope d t z u v (0,0,0,-freq k) = -slope d t z u v (0,0,0,freq k) := by
    rw [← map_neg]
    simp
  rw [actF, actG, actH, firstTone, lastTone, remainder, remainder, add_zero, add_zero,
    n, ← sub_eq_add_neg v]
  simp only [smul_sub, smul_neg, sub_smul, add_smul]
  abel

theorem err_expansion :
    errSym d l t z u v =
    (actual d l t z u v - plane d t z u v) + residue d t z u v -
    zeroth d l t z u v - firstSum d l t z u v - lastSum d l t z u v -
    correction d l t z u v := by
  rw [errSym, zeroth, offsetF, ← add_sub_add_comm, sub_sub_sub_comm,
    sub_smul, ← Triad.gap, residue]
  simp only [tone_expansion, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_sub_distrib,
    album, firstSum, lastSum]
  abel

end

/-! ### First-order sum and tangency -/

def axis (i : Fin 3) : V 3 := Pi.single i 1

def testPair (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) (s : ℝ) :=
  ∑ i : Fin 3, (
    album d.g d.p l t (z+s • axis i) u • slope d t z u v (0,0,axis i,0) +
    album d.h d.p l t (z+s • axis i) v • slope d t z u v (0,0,0,axis i))

section
omit [Freq]

theorem tone_deriv (g : Gen) (k : Λ 3) (t : ℝ) (z u : V 3) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => tone g k t (z+s • axis i) u)
      (Complex.I * tone g k t z u * (freq k i : ℂ)) 0 := by
  have hz : HasDerivAt (fun s : ℝ => z+s • axis i) (axis i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add z
  have ho : HasDerivAt (fun s : ℝ => osc k (z+s • axis i)) (pd i (osc k) z) 0 :=
    ((contDiff_osc k).differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hz (by simp)
  rw [pd_osc] at ho
  unfold tone
  rw [mul_right_comm Complex.I, ← mul_assoc]
  exact ho.mul_const _

private theorem album_deriv [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    (g : Gen) (p : ℝ) (l : Λ 3) (t : ℝ) (z u : V 3) (M : V 3 →ₗ[ℝ] Y) :
    HasDerivAt (fun s : ℝ => ∑ i, album g p l t (z+s • axis i) u • M (axis i))
      (Complex.I • ∑ k ∈ spanSet p l, tone g k t z u • M (freq k)) 0 := by
  simp only [album, Finset.sum_smul, Finset.smul_sum]
  conv => arg 1; ext s; rw [Finset.sum_comm]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hi (i) : HasDerivAt (fun s : ℝ => tone g k t (z+s • axis i) u • M (axis i))
      (Complex.I • tone g k t z u • M (freq k i • axis i)) 0 := by
    have h := (tone_deriv g k t z u i).smul_const (M (axis i))
    have e : (freq k i : ℂ) = freq k i • (1:ℂ) := by simp
    rw [e, mul_smul, mul_smul, smul_assoc, one_smul, ← M.map_smul] at h
    exact h
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i
  have decomp : ∑ i, freq k i • axis i = freq k := by
    ext j
    simp [axis, Finset.sum_apply, Pi.single_apply]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← map_sum, decomp] at h
  exact h

theorem testPair_deriv (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) :
    HasDerivAt (testPair d l t z u v) (Complex.I • firstSum d l t z u v) 0 := by
  let iU : V 3 →ₗ[ℝ] Quad := LinearMap.prod 0 (.prod 0 (.prod .id 0))
  let iV : V 3 →ₗ[ℝ] Quad := LinearMap.prod 0 (.prod 0 (.prod 0 .id))
  let S := (slope d t z u v).toLinearMap
  unfold testPair firstSum firstTone
  simp only [Finset.sum_add_distrib, smul_add]
  exact (album_deriv d.g d.p l t z u (S.comp iU)).add
    (album_deriv d.h d.p l t z v (S.comp iV))

end

attribute [irreducible] album firstSum

section
variable (h : Kit b a c ω d A)
  (w : Window b c.orient ω d.q d.r t z u v x)

namespace Kit
include h w

theorem axis_pair (l : Hy (Λ 3)) (e : V 3)
    {z' : Hy (X → V 3)} (hz : Steps b 1 z' x) (same : Ev (z' x = z x)) :
    AllJetAt b (A/d.s * size l^2)
      (fun y =>
        album d.g d.p l (t y) (z' y) (u y) • slope d (t y) (z y) (u y) (v y) (0,0,e,0) +
        album d.h d.p l (t y) (z' y) (v y) • slope d (t y) (z y) (u y) (v y) (0,0,0,e)) x := by
  obtain ⟨su,sv⟩ := slopes h.good w e
  have u := jet_scale (h.snd.approx w.ht hz w.hu l) su
  have v := jet_scale (h.out.approx w.ht hz w.hv l) sv
  have m := paired h.good e w hz same
  refine ((m.mono (by ugrow [size_one l b])).add
    ((u.mono (by ugrow [(scales h.good).qp])).add (v.mono (by ugrow [])))).congr
      (.of_forall (Eventually.of_forall fun y => ?_))
  beta_reduce
  rw [sub_smul, sub_smul, ← add_sub_add_comm, add_sub_cancel]

theorem first_jet (l : Hy (Λ 3)) :
    AllJetAt b (A/d.s * size l^2)
      (fun y => firstSum d l (t y) (z y) (u y) (v y)) x := by
  have j : AllJetAt b (A/d.s * size l^2)
      (fun y => testPair d l (t y.1) (z y.1) (u y.1) (v y.1) y.2) (x,0) := by
    unfold testPair
    exact .sum fun i _ => h.axis_pair (w.lift 0) l (axis i)
      ((w.hz.lift 0).plus (.line (.const _) 0)) (.of_forall (by intro; simp))
  have k := (jet_vertical j).map (ContinuousLinearMap.lsmul ℝ ℂ Complex.I⁻¹)
  refine k.congr (.of_forall (Eventually.of_forall fun y => ?_))
  change _ = Complex.I⁻¹ • deriv (testPair d l (t y) (z y) (u y) (v y)) 0
  rw [(testPair_deriv ..).deriv, inv_smul_smul₀ Complex.I_ne_zero]

end Kit

/-! ### Taylor remainder sum -/

namespace Kit
include h w

private theorem pay_last {q : Hy ℝ} {g : Hy Gen} (hg : Resolves b d.p q g)
    {ξ : Hy (X → V 3)} (hs : Steps b q ξ x)
    (hl : min d.q d.r ≲[b] q)
    (k : Hy (Λ 3)) (e f : Hy (V 3))
    (he : ‖e‖ ≲[b] size k * (d.q / q)) (hf : ‖f‖ ≲[b] size k * (d.r / q)) :
    AllJetAt b (A/d.s / size k^4) (fun y =>
      tone g k (t y) (z y) (ξ y) • remainder d e f (t y) (z y) (u y) (v y)) x := by
  have hd := size_one k b
  refine undo_slow hd (fun n => ?_)
  have j := remainder_slow h.good w hd hl he hf
  have c := hg.tone_decay w.ht w.hz hs k (n+6)
  simp only [pow_add] at c
  exact (jet_scale (slow_jet hd c) j).mono (by ugrow [])

theorem last_jet (l : Hy (Λ 3)) :
    AllJetAt b (A/d.s) (fun y => lastSum d l (t y) (z y) (u y) (v y)) x := by
  have s := scales h.good
  refine jet_harmonics _ (fun k y => lastTone d k (t y) (z y) (u y) (v y)) (fun k _ => ?_)
  exact (h.pay_last w h.snd w.hu s.sq k (freq k) 0
    (by ugrow [s.nq, size_freq k b]) (by vgrow [])).sub
    (h.pay_last w h.out w.hv s.sr k 0 (-freq k)
      (by vgrow []) (by vgrow [s.nr, size_freq k b]))

end Kit

/-! ### Zeroth order -/

omit [Freq] in
theorem move_left [CompleteSpace Y] (hp : Ev (p ≠ 0)) (l : Hy (Λ 3))
    (F : Hy (X → V 3 → Y))
    (h : ∀ (r : Hy ℝ) (e : Hy (X × ℝ → V 3)), Steps b p e (x,r) →
      AllJetAt b A (fun y => F y.1 (e y)) (x,r))
    (ξ : Hy (X → V 3)) (hξ : Steps b p ξ x) :
    AllJetAt b (A * (size l/p)) (fun y => F y (ξ y - freq l) - F y (ξ y)) x := by
  let R : Hy ℝ := size l/p
  have le : ‖R⁻¹ • freq l‖ ≲[b] p := by unfold R; vgrow [size_freq l b]
  have j := jet_sub (t := R) fun r _ => h r _ ((hξ.lift r).sub (.line le r))
  have hr : Ev (R ≠ 0) := by unfold R; ugrow [hp, size_one l b]
  exact j.congr (hr.mono fun hr => Eventually.of_forall fun y => by
    simp only [smul_inv_smul₀ hr, zero_smul, sub_zero])

namespace Kit
include h w

variable (dep : Steps b d.p v x)
include dep

theorem actual_jet (l : Hy (Λ 3)) :
    AllJetAt b (A/d.s * size l) (fun y =>
      actual d l (t y) (z y) (u y) (v y) - plane d (t y) (z y) (u y) (v y)) x := by
  have s := scales h.good
  have j := move_left s.np l (fun y ξ => d.m (t y) (z y) ξ (u y) (v y))
    (fun r _ he => m_jet h.good (w.ht.lift r) (w.hz.lift r) he (w.hu.lift r) (w.hv.lift r))
    _ (dep.sub (w.hu.mono s.qp))
  exact j.mono (by unfold Triad.s; ugrow [s.sp, s.spos])

theorem offset_jet (l : Hy (Λ 3)) :
    AllJetAt b (size l^2) (fun y => offsetF d l (t y) (z y) (v y-u y)) x := by
  have s := scales h.good
  have hu := dep.sub (w.hu.mono s.qp)
  have move := move_left s.np l (fun y ξ => d.f (t y) (z y,ξ))
    (fun r _ he => gen_jet h.good.fst s.np (w.ht.lift r) (w.hz.lift r) he) _ hu
  have recov := h.fst.approx w.ht w.hz (hu.sub (.const (c := freq l))) l
  unfold offsetF
  exact ((recov.mono (by ugrow [])).add (move.mono (by ugrow [size_one l b]))).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

theorem zeroth_jet (l : Hy (Λ 3)) :
    AllJetAt b (A/d.s * size l^2) (fun y => zeroth d l (t y) (z y) (u y) (v y)) x := by
  have u := h.snd.approx w.ht w.hz w.hu l
  have v := h.out.approx w.ht w.hz w.hv l
  have s := scales h.good
  have j := jet_scale ((h.offset_jet w dep l).add (u.mono (by ugrow [s.qp]))) (w.core_res h.good).1
  have k := jet_scale v (core_bonus h.good w)
  exact ((j.mono (by ugrow [])).sub (k.mono (by ugrow []))).congr
    (.of_forall (Eventually.of_forall fun _ => sub_smul ..))

end Kit
end

attribute [irreducible] zeroth offsetF firstTone lastTone lastSum

/-! ## Full symbol estimates -/

/-- Corresponding shift symbol of the normal form itself. -/
def normalSym (d : Triad I J K) (l : Λ 3) (t : ℝ) (z u v : V 3) :=
  smallShift d.p l • d.core t z u v

/-- Symbol criterion at fixed total shift. The estimate is for all ordinary
window plots. We impose one extra condition when the output scale dominates:
vary `v` at most at scale `p`. -/
structure WarmShift (b : Budget) (τ ω : Bool) (p q r A : Hy ℝ)
    (l : Hy (Λ 3)) (c : Hy (Symbol Y)) : Prop where
  per : Ev (∀ t u v, TPer (fun z => c t z u v))
  supp ⦃t : Hy ℝ⦄ ⦃z u v : Hy (V 3)⦄ :
    Ev (c t z u v ≠ 0) → ‖v-u-freq l‖ ≐[b] p ∧ ‖u‖ ≐[b] q ∧ ‖v‖ ≐[b] r
  good {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : Hy (X → ℝ)} {z u v : Hy (X → V 3)} {x : Hy X} :
    Window b τ ω q r t z u v x → Steps b p v x →
    AllJetAt b (A * size l^2) (fun y => c (t y) (z y) (u y) (v y)) x

/-! ### Periodicity -/

omit [Freq] [Fintype I] [Fintype J] [Fintype K] in
theorem tone_per (g : Gen) (k : Λ 3) (t : ℝ) (z u : V 3) (j : Λ 3) :
    tone g k t (z + grid j) u = tone g k t z u := by
  unfold tone
  rw [tper_osc]

section
variable (h : Triad.Good b a c ω d A)
include h

theorem core_per :
    Ev (∀ t u v, TPer (fun z => d.core t z u v)) := by
  filter_upwards [h.vertex.per, h.fst.per, h.snd.per, h.out.per] with _ m f g k t u v z j
  unfold TPer at m f g k
  simp only [Triad.core, Triad.gap, m, f, g, k]

theorem dot_per :
    Ev (∀ t u v, TPer (fun z => dotCore d t z u v)) :=
  (core_per h).mono fun g t u v z k => by
    unfold TPer at g
    simp only [dotCore,g]

theorem err_per (l : Hy (Λ 3)) :
    Ev (∀ t u v, TPer (fun z => errSym d l t z u v)) := by
  filter_upwards [h.vertex.per, core_per h, dot_per h] with _ m c e t u v z j
  unfold TPer at m c e
  simp only [errSym, correction, actual, actF, actG, actH, tone_per, m,c,e]

end

/-! ### Support -/

section

omit [Freq] in
theorem tone_supp {g : Hy Gen} (hg : GenGood b q g) {k : Hy (Λ 3)} {t : Hy ℝ}
    {z u : Hy (V 3)} (hn : Ev (tone g k t z u ≠ 0)) :
    ‖u‖ ≐[b] q := by
  have e : Ev (∃ x, g t (x,u) ≠ 0) := by
    refine hn.mono fun hn => ?_
    by_contra! off
    have zero : (fun x => g t (x,u)) = 0 := funext off
    exact hn (by simp only [tone, zero, map_zero, Pi.zero_apply, mul_zero])
  obtain ⟨x,hx⟩ := ev_exists.mp e
  exact hg.supp hx

def Band (b : Budget) (d : Hy (Triad I J K)) (l : Hy (Λ 3)) (u v : Hy (V 3)) : Prop :=
  ‖v-u-freq l‖ ≐[b] d.p ∧ ‖u‖ ≐[b] d.q ∧ ‖v‖ ≐[b] d.r

variable (h : Triad.Good b a c ω d A) {t : Hy ℝ} {z u v : Hy (V 3)}
    {k l : Hy (Λ 3)}
include h

theorem actual_supp (hn : Ev (actual d l t z u v ≠ 0)) : Band b d l u v :=
  h.vertex.supp (hn.mono fun h => subset_tsupport _ h)

theorem active_band (ha : Ev (Active d t z u v))
    (hl : Ev (‖freq l‖ ≤ Real.sqrt d.p)) :
    Band b d l u v := by
  obtain ⟨f,g,i⟩ := h.vertex.supp ha
  exact ⟨by vgrow! [hl, f, h.hp.large, h.hp.pos, h.budget], g,i⟩

theorem core_band (hl : Ev (‖freq l‖ ≤ Real.sqrt d.p))
    (hn : Ev (d.core t z u v ≠ 0)) : Band b d l u v :=
  active_band h (hn.mono fun h => of_not_not fun ha => h ((dark ha).1.self_of_nhds)) hl

theorem correction_supp (hn : Ev (correction d l t z u v ≠ 0)) : Band b d l u v := by
  have hl : Ev (‖freq l‖ ≤ Real.sqrt d.p) :=
    hn.mono fun h => of_not_not fun w => h (by rw [correction, smallShift, ite_eq_right w, zero_smul])
  have e : Ev (∃ t, d.core t z u v ≠ 0) := by
    refine hn.mono fun h => ?_
    by_contra! off
    exact h (by simp [correction, dotCore, off])
  obtain ⟨t,ht⟩ := ev_exists.mp e
  exact core_band h hl ht

theorem normal_supp (hn : Ev (normalSym d l t z u v ≠ 0)) : Band b d l u v := by
  have hl : Ev (‖freq l‖ ≤ Real.sqrt d.p) :=
    hn.mono fun h => of_not_not fun w => h (by rw [normalSym, smallShift, ite_eq_right w, zero_smul])
  exact core_band h hl (hn.mono fun h w => h (by rw [normalSym,w,smul_zero]))

theorem actF_supp (hk : Ev (k ∈ spanSet d.p l)) (hn : Ev (actF d l k t z u v ≠ 0)) :
    Band b d l u v ∧ ‖v-u-freq (l-k)‖ ≐[b] d.p := by
  obtain ⟨f,g,i⟩ := core_band h (hk.mono fun h => mem_span.mp h)
    (show Ev (d.core t z u v ≠ 0) from hn.mono fun h w => h (by rw [actF,w,smul_zero]))
  exact ⟨⟨tone_supp h.fst (k := k) (t := t) (z := z)
    (hn.mono fun h w => h (by rw [actF,w,zero_smul])),g,i⟩,f⟩

theorem actG_supp (hk : Ev (k ∈ spanSet d.p l)) (hn : Ev (actG d k t z u v ≠ 0)) :
    Band b d l u v ∧ ‖u+freq k‖ ≐[b] d.q := by
  obtain ⟨f,g,i⟩ := core_band h (hk.mono fun h => mem_span.mp h)
    (show Ev (d.core t z (u+freq k) v ≠ 0) from hn.mono fun h w => h (by rw [actG,w,smul_zero]))
  have fix (u v e f : V 3) : v - (u + e) - (f - e) = v-u-f := by abel
  simp only [freq_sub, fix] at f
  exact ⟨⟨f,tone_supp h.snd (k := k) (t := t) (z := z)
    (hn.mono fun h w => h (by rw [actG,w,zero_smul])),i⟩,g⟩

theorem actH_supp (hk : Ev (k ∈ spanSet d.p l)) (hn : Ev (actH d k t z u v ≠ 0)) :
    Band b d l u v ∧ ‖v-freq k‖ ≐[b] d.r := by
  obtain ⟨f,g,i⟩ := core_band h (hk.mono fun h => mem_span.mp h)
    (show Ev (d.core t z u (v-freq k) ≠ 0) from hn.mono fun h w => h (by rw [actH,w,smul_zero]))
  have fix (u v e f : V 3) : v-e-u-(f-e) = v-u-f := by abel
  simp only [freq_sub, fix] at f
  exact ⟨⟨f,g,tone_supp h.out (k := k) (t := t) (z := z)
    (hn.mono fun h w => h (by rw [actH,w,zero_smul]))⟩,i⟩

omit h [Freq] in
private theorem ev_zero {α : Type} [Zero α] {x : Hy α}
    (h : ¬Ev (x ≠ 0)) : Ev (x = 0) :=
  (ev_not.mpr h).mono fun h => not_ne_iff.mp h

theorem err_supp (hn : Ev (errSym d l t z u v ≠ 0)) : Band b d l u v := by
  by_contra miss
  have fa : Ev (actual d l t z u v = 0) := ev_zero fun e => miss (actual_supp h e)
  have fc : Ev (correction d l t z u v = 0) := ev_zero fun e => miss (correction_supp h e)
  have fk : Ev (∀ k ∈ spanSet d.p l,
      actF d l k t z u v = 0 ∧ actG d k t z u v = 0 ∧ actH d k t z u v = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hk =>
      (ev_zero fun e => miss (actF_supp h hk e).1).and
      ((ev_zero fun e => miss (actG_supp h hk e).1).and
        (ev_zero fun e => miss (actH_supp h hk e).1))
  refine ev_not.mp hn ?_
  filter_upwards [fa, fc, fk] with _ fa fc fk
  rw [errSym, fa, fc, Finset.sum_eq_zero, sub_zero, sub_zero]
  exact fun k hk => by rw [(fk k hk).1,(fk k hk).2.1,(fk k hk).2.2, add_zero, sub_zero]

end

/-! ### Conclusion -/

omit [Freq] in
private theorem masked {f : Hy (X → Y)} [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    (h : AllJetAt b A f x) (p : Hy ℝ) (l : Hy (Λ 3)) :
    AllJetAt b (A * size l^2) (fun y => smallShift p l • f y) x := by
  have le : ‖smallShift p l‖ ≲[b] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro
      unfold smallShift
      split <;> simp))
  exact (jet_scale (.const le) h).mono (by ugrow [size_one l b])

theorem actual_shift (h : Triad.Good b a c ω d A) (l : Hy (Λ 3)) :
    WarmShift b c.orient ω d.p d.q d.r A l (actual d l) := by
  refine ⟨h.vertex.per.mono (fun g t _ _ => g t _ _ _), fun _ _ _ _ => actual_supp h, ?_⟩
  intro _ _ _ t z u v x w dep
  exact (m_jet h w.ht w.hz ((dep.sub (w.hu.mono (scales h).qp)).sub .const)
    w.hu w.hv).mono (by ugrow [size_one l b])

theorem normal_shift (h : Triad.Good b a c ω d A) (l : Hy (Λ 3)) :
    WarmShift b c.orient ω d.p d.q d.r (A/d.s) l (normalSym d l) := by
  refine ⟨?_, fun _ _ _ _ => normal_supp h, ?_⟩
  · exact (core_per h).mono fun g t u v z k =>
      congrArg (smallShift d.p l • ·) (g t u v z k)
  · intro _ _ _ t z u v x w _
    exact masked (w.core_res h).1 d.p l

theorem error_shift (h : Kit b a c ω d A) (l : Hy (Λ 3)) :
    WarmShift b c.orient ω d.p d.q d.r (A/d.s) l (errSym d l) := by
  refine ⟨err_per h.good l, fun _ _ _ _ => err_supp h.good, ?_⟩
  intro _ _ _ t z u v x w dep
  have low : A/d.s ≲[b] A/d.s * size l^2 := by ugrow [size_one l b]
  simp only [err_expansion]
  refine .sub (.sub (.sub (.sub (.add ?_ (((w.core_res h.good).2).mono low))
    (h.zeroth_jet w dep l)) (h.first_jet w l)) ((h.last_jet w l).mono low))
    (masked (dot_jet h.good w) d.p l)
  exact (h.actual_jet w dep l).mono (by ugrow [size_one l b])

attribute [irreducible] actual normalSym correction actF actG actH errSym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.Modal
