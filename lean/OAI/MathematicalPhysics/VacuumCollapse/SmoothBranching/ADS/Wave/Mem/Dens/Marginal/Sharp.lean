module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal.Second
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian.Interval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Using the spectral gap on the ruling Hessian: sharp marginals

Reflecting proof, ADS hcell. Besides positivity in the stress bracket,
record some regularity consequences of this bounded multiplier.
The estimates will be used both for stress and to bound second
differences of density along the great circle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open ZoomCalc Ultra Hart Reel Pack Finset Hessian
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

/-- Propagation by a Fourier multiplier in the gap interval. No regularity in the
multiplier itself is needed. -/
structure RangeMap (m : K → K) (f g : Wire) : Prop where
  src : Edge f
  tgt : Edge g
  mode {i} : IntK i → hat g i = m i • hat f i
  gap {i} : IntK i → hat f i ≠ 0 → m i ∈ Set.Icc 0.01 2

variable {m : K → K} {f g : Wire}

def cell (f : Wire) (i : K) := (conj (hat f i)*hat f i).re

theorem cell_nonneg (f : Wire) (i) : 0 ≤ cell f i := by
  rw [cell, mul_comm, KC.mul_conj, KC.ofK_re]
  exact KC.normSq_nonneg _

namespace RangeMap

variable {u v : Wire}

theorem sub (h : RangeMap m f g) (k : RangeMap m u v) : RangeMap m (f-u) (g-v) where
  src := h.src.sub k.src
  tgt := h.tgt.sub k.tgt
  mode i := by rw [hat_sub, hat_sub, h.mode i, k.mode i, smul_sub]
  gap {r} i a := by
    rw [hat_sub] at a
    by_cases e : hat f r = 0
    · exact k.gap i (fun s => a (by rw [s, e, sub_self]))
    · exact h.gap i e

theorem smul (c : K) (h : RangeMap m f g) : RangeMap m (c • f) (c • g) where
  src := h.src.smul c
  tgt := h.tgt.smul c
  mode i := by rw [hat_smul, hat_smul, h.mode i, smul_comm]
  gap i a := h.gap i (fun b => a (by rw [hat_smul, b, smul_zero]))

end RangeMap

theorem shift_edge (h : Edge f) (x) : Edge (slide f x) := by
  refine ⟨?_, h.periodic.translate x⟩
  obtain ⟨p, r⟩ := h.smooth
  refine ⟨p, ((LiftsOn.id.add (.const x)).post h.lifts), fun y _ a d c => ?_⟩
  exact r.hol (y+x) trivial (d.add (.const x)) (fun _ s => mem_disc.mpr (by
    simpa using mem_disc.mp (c s)))

section
variable [IntegrationTheory]

theorem hat_shift (h : Edge f) (x) {r} (i : IntK r) :
    hat (slide f x) r = KC.phase (r*x) * hat f r :=
  modeZ_translate h.periodic_coe h.lifts.ofK x i

namespace RangeMap

theorem shift (h : RangeMap m f g) (x) : RangeMap m (slide f x) (slide g x) where
  src := shift_edge h.src x
  tgt := shift_edge h.tgt x
  mode i := by rw [hat_shift h.tgt x i, hat_shift h.src x i, h.mode i, mul_smul_comm]
  gap i a := h.gap i (fun b => a (by rw [hat_shift h.src x i, b, mul_zero]))

theorem hop' (h : RangeMap m f g) (x) : RangeMap m (hop x f) (hop x g) := by
  have e (v : Wire) : hop x v = slide v x-v-(v-slide v (-x)) := by
    funext y; simp only [hop, Pi.sub_apply, slide, ← sub_eq_add_neg]; karith
  rw [e, e]
  exact ((h.shift x).sub h).sub (h.sub (h.shift (-x)))

end RangeMap

variable [FourierTheory]

theorem RangeMap.uniq {v} (h : RangeMap m f g) (k : RangeMap m f v) : g = v :=
  h.tgt.ext k.tgt (fun _ i => (h.mode i).trans (k.mode i).symm)

theorem RangeMap.slope' [KCartDiff] [ArcTheory] (h : RangeMap m f g) :
    RangeMap m (slope f) (slope g) where
  src := h.src.deriv
  tgt := h.tgt.deriv
  mode i := by rw [h.tgt.hat_slope i, h.src.hat_slope i, h.mode i, mul_smul_comm]
  gap i a := h.gap i (fun b => a (by rw [h.src.hat_slope i, b, mul_zero]))

theorem cell_int (h : Edge f) : IntegrableZ (cell f) gridZ :=
  h.integrable_hat (h.lift_hat.conj.mul h.lift_hat).re
    (fun _ b => by rw [cell, b, mul_zero, KC.zero_re])

theorem cross_int (h : Edge f) (k : Edge g) :
    IntegrableZ (fun r => |r| * (conj (hat f r) * hat g r).re) gridZ :=
  k.integrable_hat (LiftsOn.id.abs.mul (h.lift_hat.conj.mul k.lift_hat).re)
    (fun _ b => by rw [b, mul_zero, KC.zero_re, mul_zero])

variable [GenericTheory]

theorem cell_total (h : Edge f) : span f ^ 2 = integralZ gridZ (cell f) := by
  rw [span_sq h.lifts]
  simp only [sq]
  exact h.parseval h

theorem RangeMap.span' (h : RangeMap m f g) : span g ≤ 2*span f := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (span_nonneg _))
  rw [mul_pow, cell_total h.src, cell_total h.tgt, ← integralZ_const_mul]
  apply integralZ_mono (cell_int h.tgt) (?_)
  · intro r a
    have i := cartInt_k.mp a
    by_cases e : hat f r = 0
    · simp [cell, h.mode i, e]
    have k := h.gap i e
    have z : cell g r = (m r)^2*cell f r := by
      rw [cell, h.mode i, show conj (m r • hat f r) = m r • conj (hat f r)
        from by rw [KC.smul_def, map_mul, KC.conj_ofK, KC.smul_def], smul_mul_assoc, mul_smul_comm,
        KC.smul_re, KC.smul_re, sq, mul_assoc]
      rfl
    rw [z]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by karith [k.1]) k.2 2) (cell_nonneg _ _)
  · exact (cell_int h.src).const_smul ((2:K)^2)

theorem RangeMap.bracket (h : RangeMap m f g) :
    beat f g ∈ Set.Icc (0.01*beat f f) (2*beat f f) := by
  rw [h.src.beat_eq h.tgt, h.src.beat_eq h.src, ← integralZ_const_mul, ← integralZ_const_mul]
  have v (r) (a : r ∈ gridZ.set) :
      |r| * (conj (hat f r)*hat g r).re ∈
        Set.Icc (0.01*(|r| * cell f r)) (2*(|r| * cell f r)) := by
    have i := cartInt_k.mp a
    rw [h.mode i, mul_smul_comm, KC.smul_re, mul_left_comm _ (m r)]
    by_cases e : hat f r = 0
    · simp [cell, e]
    have z := mul_nonneg (abs_nonneg r) (cell_nonneg f r)
    exact ⟨mul_le_mul_of_nonneg_right (h.gap i e).1 z, mul_le_mul_of_nonneg_right (h.gap i e).2 z⟩
  exact ⟨integralZ_mono ((cross_int h.src h.src).const_smul (0.01:K)) (cross_int h.src h.tgt)
    (fun _ a => (v _ a).1), integralZ_mono (cross_int h.src h.tgt)
      ((cross_int h.src h.src).const_smul (2:K)) (fun _ a => (v _ a).2)⟩

theorem poincare (h : Edge f) (z : avg f = 0) : span f ^ 2 ≤ beat f f := by
  rw [cell_total h, h.beat_eq h]
  apply integralZ_mono (cell_int h) (cross_int h h)
  intro r a
  have i := cartInt_k.mp a
  rcases lt_trichotomy r 0 with e|rfl|e
  · apply le_mul_of_one_le_left (cell_nonneg ..)
    rw [abs_of_neg e]
    karith [i.add_one_le .zero e]
  · simp [cell, hat_zero, z]
  · apply le_mul_of_one_le_left (cell_nonneg ..)
    rw [abs_of_pos e]
    karith [IntK.zero.add_one_le i e]

end

theorem real_le {x y : ℝ} (h : x ≤ y) : K.real x ≤ K.real y :=
  (Reads.real _).le (.real _) (.of_forall h)

theorem pi_range : K.pi ∈ Set.Icc 3 4 :=
  ⟨by
    have h : (3:ℝ) ≤ Real.pi := by
      have k := Real.sin_le (show 0 ≤ Real.pi/6 from by positivity)
      rw [Real.sin_pi_div_six] at k
      linarith only [k]
    simpa only [map_ofNat] using! real_le h,
   by simpa only [map_ofNat] using! real_le Real.pi_le_four⟩

theorem edge_ribbon (h : Edge f) : ∃ w, Ribbon w f := by
  obtain ⟨w, k⟩ := h.smooth
  exact ⟨_, h.periodic, h.lifts, fun x => k.hol x trivial⟩

theorem of_ribbon {p} (h : Ribbon p f) : Edge f :=
  ⟨⟨p, h.lifts.restrict _, fun x _ => h.hol x⟩, h.periodic⟩

theorem span_abs : span (fun t => |f t|) = span f := by simp [span]

section
variable [GenericTheory] [IntegrationTheory]

theorem saw_upper (l : Lifts f) (p : PeriodicAngle f) (x) :
    saw f x ≤ 4 * ∫ᶻ t, |f t| ∂circleZ := by
  have v : Lifts _ := ((LiftsOn.const x).add LiftsOn.id).post l
  rw [← circleZ_translate' x (p.post _) l.abs, ← integralZ_const_mul]
  apply integralZ_mono (clint ((LiftsOn.id.sub (.const _)).mul v))
    (clint ((LiftsOn.const _).mul v.abs))
  rw [circleZ_set]
  intro t a
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by
    rw [abs_le]; constructor <;> karith [pi_range.2, a.1, a.2]) (abs_nonneg _)

variable [ArcTheory] [RibbonTheory]

/-- One-dimensional interpolation by a primitive. -/
theorem interpolate (h : Edge f) (x) :
    f x ^ 2 ≤ span f ^ 2 + 8*span f*span (slope f) := by
  obtain ⟨p, r⟩ := edge_ribbon h
  have a := (r.mul r).saw_difZ x
  have e : (fun t => difZ (fun s => f s * f s) t 1) = fun t => 2*(f t * slope f t) :=
    funext fun t => ((h.has t).mul (h.has t)).difZ.trans (by karith)
  rw [e] at a
  have l := rslope r
  have s := saw_upper ((LiftsOn.const (2:K)).mul (r.lifts.mul l.lifts))
    ((PeriodicAngle.const _).mul (r.periodic.mul l.periodic)) x
  rw [a] at s
  simp only [abs_mul, show |(2:K)| = 2 by norm_num, integralZ_const_mul] at s
  rw [span_sq h.lifts]
  have b := le_trans (le_abs_self _) (cs r.lifts.abs l.lifts.abs)
  rw [span_abs, span_abs] at b
  simp only [sq]
  karith [s, b]

theorem bound_self (h : Edge f) {M} (a : span f ≤ M) (b : span (slope f) ≤ M) (x) :
    |f x| ≤ 3*M := by
  have p := (span_nonneg _).trans a
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) p), sq_abs]
  karith [interpolate h x, pow_le_pow_left₀ (span_nonneg _) a 2, mul_le_mul a b (span_nonneg _) p]

end

/-- L², first derivative and second differences. -/
structure Clip (M : K) (f : Wire) : Prop where
  edge : Edge f
  size : span f ≤ M
  deriv : span (slope f) ≤ M
  hop_size {a} : 0 ≤ a → span (hop a f) ≤ M*K.sqrt (a^3)

variable {M N : K}

namespace Clip

theorem nonneg (h : Clip M f) : 0 ≤ M := (span_nonneg _).trans h.size

theorem mono (h : Clip M f) (e : M ≤ N) : Clip N f :=
  ⟨h.edge, h.size.trans e, h.deriv.trans e,
    fun a => (h.hop_size a).trans (mul_le_mul_of_nonneg_right e (K.sqrt_nonneg _))⟩

variable [ArcTheory]

theorem smul (x : K) (h : Clip M f) : Clip (|x| * M) (x • f) := by
  refine ⟨h.edge.smul x, by rw [span_smul]; gcongr; exact h.size, ?_, ?_⟩
  · rw [show slope (x • f) = x • slope f from funext fun t => ((h.edge.has t).const_smul x).difZ,
      span_smul]
    exact mul_le_mul_of_nonneg_left h.deriv (abs_nonneg _)
  · intro a p
    rw [show hop a (x • f) = x • hop a f by
      funext t; simp only [hop, Pi.smul_apply, smul_eq_mul]; karith, span_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.hop_size p) (abs_nonneg _)

theorem neg (h : Clip M f) : Clip M (-f) := by simpa using h.smul (-1)

omit [ArcTheory] in
theorem const (x : K) : Clip |x| (fun _ => x) := by
  refine ⟨.const _, (span_const _).le, ?_, ?_⟩
  · rw [show slope (fun _ => x) = 0 from funext fun _ => (HasDifZ.const _).difZ, span_zero]
    exact abs_nonneg _
  · intro a _
    rw [show hop a (fun _ => x) = 0 by funext; simp [hop], span_zero]
    exact mul_nonneg (abs_nonneg _) (K.sqrt_nonneg _)

variable [GenericTheory] [IntegrationTheory] [KCartDiff]

theorem add (h : Clip M f) (k : Clip N g) : Clip (M+N) (f+g) := by
  refine ⟨h.edge.add k.edge,
    (span_add h.edge.lifts k.edge.lifts).trans (add_le_add h.size k.size), ?_, ?_⟩
  · rw [show slope (f+g) = slope f+slope g from funext fun t =>
      ((h.edge.has t).add (k.edge.has t)).difZ]
    exact (span_add h.edge.deriv.lifts k.edge.deriv.lifts).trans (add_le_add h.deriv k.deriv)
  · intro a p
    rw [show hop a (f+g) = hop a f+hop a g by
      funext; simp only [hop, Pi.add_apply]; karith, add_mul]
    exact (span_add (hop_lift h.edge.lifts _) (hop_lift k.edge.lifts _)).trans
      (add_le_add (h.hop_size p) (k.hop_size p))

theorem sub (h : Clip M f) (k : Clip N g) : Clip (M+N) (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem nc' (h : Clip M f) : Clip (2*M) (nc f) := by
  have e := cs h.edge.lifts (LiftsOn.const (1:K))
  rw [span_const, abs_one, mul_one] at e
  simp only [mul_one] at e
  exact (h.sub (const (avg f))).mono (by unfold avg; karith [e, h.size])

theorem map [FourierTheory] (h : Clip M f) (k : RangeMap m f g) : Clip (2*M) g := by
  have p : (0:K) ≤ 2 := by norm_num
  refine ⟨k.tgt, k.span'.trans (mul_le_mul_of_nonneg_left h.size p),
    k.slope'.span'.trans (mul_le_mul_of_nonneg_left h.deriv p), ?_⟩
  intro a e
  rw [mul_assoc]
  exact (k.hop' a).span'.trans (mul_le_mul_of_nonneg_left (h.hop_size e) p)

variable [RibbonTheory]

omit [KCartDiff] in
theorem value (h : Clip M f) (x) : |f x| ≤ 3*M := bound_self h.edge h.size h.deriv x

theorem of_bend (h : Edge f) (v : ∀ x, |f x| ≤ M)
    (s : ∀ x, |slope f x| ≤ M) (b : bend f ≤ M) :
    Clip (2*M) f := by
  have p := (abs_nonneg _).trans (v 0)
  have e : M ≤ 2*M := by karith [p]
  refine ⟨h, (span_le h.lifts v).trans e, (span_le h.deriv.lifts s).trans e, ?_⟩
  intro a g
  obtain ⟨_, r⟩ := edge_ribbon h
  apply le_of_sq_le_sq _ (mul_nonneg (p.trans e) (K.sqrt_nonneg _))
  rw [mul_pow, K.sq_sqrt (pow_nonneg g 3), span_sq (hop_lift h.lifts _), sq (2*M)]
  exact (hop_sq_le r s g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b.trans e) (p.trans e)) (pow_nonneg g 3))

end Clip

/-- Input with controlled second variation. -/
structure Roll (M : K) (f : Wire) : Prop where
  edge : Edge f
  value (x) : |f x| ≤ M
  deriv (x) : |slope f x| ≤ M
  turn : bend f ≤ M

namespace Roll
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [KCartDiff]

theorem clip [RibbonTheory] (h : Roll M f) : Clip (2*M) f :=
  Clip.of_bend h.edge h.value h.deriv h.turn

omit [KCartDiff] in
theorem nc' (h : Roll M f) : Roll (2*M) (nc f) := by
  have e : M ≤ 2*M := by karith [(abs_nonneg _).trans (h.value 0)]
  have d : slope (nc f) = slope f := funext fun t => by
    simpa only [sub_zero] using! ((h.edge.has t).sub (.const (avg f))).difZ
  refine ⟨h.edge.sub (.const _), ?_, ?_, ?_⟩
  · have a := cs h.edge.lifts (LiftsOn.const (1:K))
    rw [span_const, abs_one, mul_one] at a
    simp only [mul_one] at a
    intro x
    rw [nc, two_mul]
    exact (abs_sub ..).trans (add_le_add (h.value _) (a.trans (span_le h.edge.lifts h.value)))
  · rw [d]; exact fun _ => (h.deriv _).trans e
  · rw [bend, d]; exact h.turn.trans e

theorem square (h : Roll M f) : Roll (4*M^2) (fun x => f x^2) := by
  have p := (abs_nonneg _).trans (h.value 0)
  have l : Edge (fun x => f x^2) := by simp only [sq]; exact h.edge.mul h.edge
  have d : slope (fun x => f x^2) = fun x => 2*(f x*slope f x) := funext fun t => by
    simp only [sq]
    exact ((h.edge.has t).mul (h.edge.has t)).difZ.trans (by karith)
  refine ⟨l, fun x => ?_, fun x => ?_, ?_⟩
  · rw [abs_pow]
    karith [pow_le_pow_left₀ (abs_nonneg _) (h.value x) 2, sq_nonneg M]
  · rw [d]
    simp only [abs_mul, show |(2:K)| = 2 by norm_num]
    karith [mul_le_mul (h.value x) (h.deriv x) (abs_nonneg _) p, sq_nonneg M]
  · have a (x) : |slope (slope (fun x => f x^2)) x| ≤
        2*(M^2+ M* |slope (slope f) x|) := by
      rw [d]
      change |difZ (fun x => (2:K) • (f x*slope f x)) x 1| ≤ _
      rw [(((h.edge.has x).mul (h.edge.deriv.has x)).const_smul (2:K)).difZ]
      rw [smul_eq_mul, abs_mul, show |(2:K)| = 2 by norm_num]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_mul, sq]
      exact add_le_add (mul_le_mul (h.deriv x) (h.deriv x) (abs_nonneg _) p)
        (mul_le_mul_of_nonneg_right (h.value x) (abs_nonneg _))
    have k := integralZ_mono (clint l.deriv.deriv.lifts.abs)
      (clint ((LiftsOn.const (2:K)).mul ((LiftsOn.const (M^2)).add
        ((LiftsOn.const M).mul h.edge.deriv.deriv.lifts.abs)))) (fun x _ => a x)
    rw [integralZ_const_mul, integralZ_add, circleZ_const, integralZ_const_mul] at k
    change bend _ ≤ 2*(M^2+M*bend f) at k
    karith [k, mul_le_mul_of_nonneg_left h.turn p]

end Roll

open Angle

section
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [KCartDiff] [RibbonTheory]

omit [KCartDiff] in
theorem Clip.zyg_add (h : Clip M f) (l : Lifts g) (k : Zyg M g)
    (a : 10*M ≤ N) :
    Zyg N (f+g) := by
  have p := h.nonneg
  refine ⟨fun x => ?_, fun t pt lt => ?_⟩
  · rw [Pi.add_apply]
    apply (abs_add_le ..).trans
    karith [a, h.value x, k.value x, p]
  · have b := k.diff t pt lt
    rw [box_hop, ← span_sq (hop_lift l _)] at b
    have s : 0 ≤ t^3 := pow_nonneg pt.le _
    have u : span (hop t g) ≤ M*K.sqrt (t^3) := by
      apply le_of_sq_le_sq _ (mul_nonneg p (K.sqrt_nonneg _))
      rw [mul_pow, K.sq_sqrt s]
      exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (by karith [pi_range.1])) b
    rw [box_hop, ← span_sq (hop_lift (show Lifts (f+g) from h.edge.lifts.add l) _),
      show hop t (f+g) = hop t f+hop t g by funext; simp only [hop, Pi.add_apply]; karith]
    have v := (span_add (hop_lift h.edge.lifts t) (hop_lift l t)).trans
      (add_le_add (h.hop_size pt.le) u)
    rw [← two_mul, ← mul_assoc] at v
    have w := pow_le_pow_left₀ (span_nonneg _) v 2
    rw [mul_pow _ (K.sqrt _), K.sq_sqrt s] at w
    refine (mul_le_mul (show 2*K.pi ≤ 8 by karith [pi_range.2]) w (sq_nonneg _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ s
    karith [sq_nonneg M, pow_le_pow_left₀ (by karith [p]) a 2]

end

section
variable [ArcTheory] [RibbonTheory] [GenericTheory] [IntegrationTheory]
  {V : Wire}

theorem slide_stream {x} {a} (v : Soft V) (z : Arc a)
    (d : Set.MapsTo a delta (disc 2 x)) (n) : Streamer n (fun t => slide V (a t)) := by
  refine ⟨fun _ => CV.shift v.toCanvas _, fun φ => ?_⟩
  have b : 1-a₀ ≤ 2 := by price []
  have r : Arc (fun t => V (φ+a t)-V (φ+x)) :=
    (v.ribbon.hol (φ+x) ((Arc.const φ).add z) (fun _ c => mem_disc.mpr
      (by simpa using (mem_disc.mp (d c)).mono b))).sub (.const _)
  have p (t) (c : t ∈ delta) : Price 2 (V (φ+a t)-V (φ+x)) := by
    obtain ⟨u, _, e⟩ := chordZ v.ribbon.lifts (rhas v.ribbon) (φ+x) (φ+a t)
    rw [e, add_sub_add_left_eq_sub]
    kgrow [(speed v.ribbon u).trans v.curve, mem_disc.mp (d c)]
  have l : Fog haze n 1 (fun t => V (φ+a t)-V (φ+x)) :=
    fog_scalar_iff.mpr ⟨r, fun _ c => by kgrow [p _ c], fun i _ => by kgrow [r.price_coeffZ p i]⟩
  exact (l.add (.constK (v.size _))).congr (fun _ _ => sub_add_cancel _ (V (φ+x)))

theorem scented {m n : ℕ} {F : Wire → Wire}
    (s : Scent m n M F) (v : Soft V) : Ribbon 2 (F V) := by
  have u : CV V := v.toCanvas
  have e x : F (slide V x) 0 = F V x := by rw [s.slide u, zero_add]
  refine ⟨?_, ?_, fun x _ a d =>
    (s.fog (slide_stream v a d m) 0).arc.congr (fun _ _ => e _)⟩
  · intro x i b
    have t : slide V (2*K.pi*i) = V := funext fun _ => v.ribbon.periodic _ b
    rw [← s.slide u, t]
  · exact (s.joint (fun x _ => u.shift x)
      ((LiftsOn.id.snd.add LiftsOn.id.fst).post v.ribbon.lifts) 0).congr (fun _ _ => e _)

end

variable [Selection] [Limit] [Hart.Theory]

def gapMap (p : Reel) (r : K) := 1/4 - notch p r
def gap (p : Reel) (χ : Wire) := ((1/4):K) • χ - chime p χ

theorem L_eq (p : Reel) (χ) :
    partL p χ = (4:K) • (gain p • χ - gap (anchor p) χ) := by
  funext φ
  simp only [partL, gap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; karith

omit [Selection] [Limit] [Hart.Theory] in
theorem Q_eq (χ : Wire) :
    partQ χ = (3:K) • nc (fun x => χ x^2) := rfl

/-- Reference with the gap estimate. -/
structure Stable (p : Reel) : Prop where
  map {χ} : Pitch χ → Edge χ → RangeMap (gapMap p) χ (gap p χ)

variable {p q : Reel}

section
variable [IntegrationTheory] [Loom] [Stages] [GenericTheory] [QuadTheory] [KIPTheory]
  [SobTheory] [ForceTheory] [Point.Spectral] [Point.Kernel] [CLogTheory] [ArcTheory]
  [ElemTheory] [TransferTheory] [FilterTheory] [FourierTheory]

theorem stable (h : Stock p) (n : Level p) : Stable p where
  map k e := by
    refine ⟨e, (e.smul _).sub (h.edge n k e), ?_, ?_⟩
    · intro r i
      rw [gap, hat_sub, hat_smul, h.multiplier n k i, gapMap, sub_smul]
    · intro r i nz
      apply h.interval _ n
      exact not_not.mp (fun j => nz (hat_off k.lifts k.periodic k.zero k.half i j))

theorem stable_anchor (h : Good p) : Stable (anchor p) :=
  stable (anchor_stock h) rfl

end

variable [IntegrationTheory] [ArcTheory] [GenericTheory] [RibbonTheory] {V : Wire}

omit [Selection] [Limit] [Hart.Theory] [IntegrationTheory] [ArcTheory] [GenericTheory] [RibbonTheory] in
theorem cv_edge (v : CV V) : Edge (nc V) :=
  (of_ribbon v.ribbon).sub (.const _)

theorem Stable.cv (s : Stable q) (v : CV V) :
    RangeMap (gapMap q) (nc V) (gap q (nc V)) :=
  s.map (cv_pitch v) (cv_edge v)

variable [KCartDiff]

omit [Selection] [Limit] [Hart.Theory] in
theorem Roll.quad (r : Roll M V) :
    Clip (200*M^2) (partQ (nc V)) :=
  (r.nc'.square.clip.nc'.smul (3:K)).mono (by rw [show |(3:K)| = 3 by norm_num]; karith [sq_nonneg M])

variable [FourierTheory]

theorem Clip.lead' (s : Stable (anchor p)) (v : CV V) (r : Roll M V) :
    Clip (4*(|gain p| * (4*M) + 2*(4*M)) + 200*M^2) (lead p V) := by
  have x : Clip (4*M) (nc V) := r.clip.nc'.mono (by karith)
  have y := ((x.smul (gain p)).sub (x.map (s.cv v))).smul (4:K)
  rw [show |(4:K)| = 4 by norm_num] at y
  rw [lead, L_eq]
  exact y.add r.quad

omit [KCartDiff] in
theorem Stable.rise (s : Stable q) (v : CV V) {a : K} {W} (w : CV W)
    (e : nc W = a • nc V) :
    gap q (nc W) = a • gap q (nc V) :=
  (s.cv w).uniq (e.symm ▸ (s.cv v).smul a)

omit [Selection] [Limit] [Hart.Theory] [IntegrationTheory] [ArcTheory] [GenericTheory] [RibbonTheory] [KCartDiff] [FourierTheory] in
theorem nc_smul (x : K) (f : Wire) : nc (x • f) = x • nc f := by
  have e : avg (x • f) = x*avg f := integralZ_const_mul ..
  funext φ
  simp only [nc, e, Pi.smul_apply, smul_eq_mul, mul_sub]

omit [Selection] [Limit] [Hart.Theory] [IntegrationTheory] [ArcTheory] [GenericTheory] [RibbonTheory] [KCartDiff] [FourierTheory] in
theorem quad_smul (x : K) (f : Wire) : partQ (x • f) = x^2 • partQ f := by
  rw [Q_eq, Q_eq, show (fun t => (x • f) t^2) = x^2 • (fun t => f t^2) from
    funext fun _ => mul_pow .., nc_smul, smul_comm]

omit [KCartDiff] in
theorem lead_deriv (s : Stable (anchor p)) (v : CV V) (φ) :
    HasDifZ (fun t => lead p (puff V t) φ) 0 1
      (lead p V φ + partQ (nc V) φ) := by
  have d : HasDifZ (fun t:K => 1+t) 0 1 1 := by
    simpa using (HasDifZ.const (1:K)).add (HasDifZ.id (x := (0:K)) (v := 1))
  refine (((d.mul (.const (partL p (nc V) φ))).add
    ((d.mul d).mul (.const (partQ (nc V) φ)))).congr_value ?_).congr (near_delta.mono ?_)
  · simp only [lead, Pi.add_apply]; karith
  · intro t a
    dsimp
    have e : nc (puff V t) = (1+t) • nc V := nc_smul ..
    rw [lead, L_eq, L_eq, s.rise v (v.puff' a) e, e, quad_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    karith

variable [Loom] [Stages] [TransferTheory] [FilterTheory] [ElemTheory]

omit [KCartDiff] in
/-- The marginal equals the leading term up to a longitude-BV
remainder, small on the second-order scale. Subtracting its Euler
derivative leaves only (minus) the quadratic piece up to small
error. -/
theorem residual (h : Good p) (s : Stable (anchor p)) (z : p.ζ ≲ₖ[haze] 1) (v : Soft V) :
    Fret haze 2 nu (p.k^2 • singing p V - lead p V) ∧
    Fret haze 2 nu (p.k^2 • (singing p V - Dens.gust (singing p) V) + partQ (nc V)) := by
  have r := scent h z 3
  have a := r.fret (by decide) v (scented r v)
  refine ⟨a, ?_⟩
  have b := r.gust'
  have e : rest p V - Dens.gust (rest p) V =
      p.k^2 • (singing p V - Dens.gust (singing p) V) + partQ (nc V) := by
    funext φ
    have t : HasDifZ (fun x => rest p (puff V x) φ) 0 1 (Dens.gust (rest p) V φ) :=
      (r.arc v.toCanvas φ).hasDifZ zero_mem_delta 1
    have g := t.add (lead_deriv s v.toCanvas φ)
    have j : p.k^2 ≠ 0 := pow_ne_zero _ h.k_ne
    simp only [rest, sub_add_cancel] at g
    have m := (g.const_smul (p.k^2)⁻¹).difZ
    simp only [smul_eq_mul, inv_mul_cancel_left₀ j] at m
    change Dens.gust (singing p) V φ = _ at m
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m]
    rw [mul_sub, mul_inv_cancel_left₀ j, rest]
    karith
  rw [← e]
  exact a.sub (b.fret le_rfl v (scented b v))

end

/-!
### Sharp longitude bounds at the endpoints on the marginal and its variation

`gain` may be large at vertical endpoints. Our estimates cover those
as well as horizontal (or bridge) endpoints; `ceiling` uses a case
split. The profile in the lead is paid for by the tiny size `hush`,
and the residuals have an extra logarithmic gain regardless.
-/

open ZoomCalc Ultra Hart Reel Pack Finset Hessian Angle WGeo Tone

variable [Request] [Design] [Block]

/-- Size of the external profile. -/
def hush : K := K.real (20000*p₀)

theorem small : 0 ≤ K.real (10000*p₀) ∧ K.real (10000*p₀) ≤ hush :=
  ⟨by simpa only [map_zero] using real_le (x := 0) (y := 10000*p₀) (by price []),
   real_le (by price [])⟩

theorem hush_nonneg : 0 ≤ hush := small.1.trans small.2

theorem hush_bound : hush ≤ 1 / 10^90 := by
  have t : 20000*p₀ ≤ 1 / 10^90 := by price []
  simpa only [map_div₀, map_one, map_pow, map_ofNat] using! real_le t

theorem hush_le : hush ≤ 1 := hush_bound.trans (by norm_num)

theorem number_pos : (0:K) < ADS.c 10.9 :=
  Nat.cast_pos.mpr (c_pos (by decide +kernel))

theorem hush_slot : 10^120*hush ≤ 1 / ADS.c 10.9 := by
  have t : 10^120 * (20000*p₀) ≤ 1 / ADS.c 10.9 := by price []
  unfold hush
  simpa only [map_mul, map_pow, map_ofNat, map_div₀, map_one, map_natCast] using real_le t

theorem slot_pos : 0 < slot := one_div_pos.mpr (mul_pos number_pos K.logSize_pos)

theorem nu_slot : nu ^ 2 ≐ₖ[haze] slot := by
  unfold nu slot
  kgrow [number_pos, K.logSize_pos]

section
variable [Book] [Loom] [Prime] [Cusp]

theorem e_roll {s} (a : |s| ≤ 1) : Roll hush (E s) where
  edge := of_ribbon (Cusp.ribbon a)
  value x := (Cusp.value a x).trans small.2
  deriv x := (Cusp.slope a x).trans ((mul_le_of_le_one_right small.1 a).trans small.2)
  turn := (Cusp.variation a).trans (mul_le_of_le_one_right hush_nonneg a)

variable [Selection] [Limit] [Hart.Theory] [Through] [Deck] [ArcTheory] [RibbonTheory]

theorem hue_roll {p} (h : Good p) : Roll (2*hush) p.hue := by
  have r := e_roll h.s_abs
  have k : |p.σ⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr h.sig_pos), inv_le_iff_one_le_mul₀' h.sig_pos]
    karith [h.mass.1]
  rw [h.hue_eq]
  refine ⟨r.edge.smul _, fun x => ?_, fun x => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul k (r.value _) (abs_nonneg _) (by norm_num)
  · rw [show slope (p.σ⁻¹ • E p.s) x = p.σ⁻¹*slope (E p.s) x from
      ((r.edge.has x).const_smul p.σ⁻¹).difZ, abs_mul]
    exact mul_le_mul k (r.deriv _) (abs_nonneg _) (by norm_num)
  · rw [bend_smul (Cusp.ribbon h.s_abs)]
    exact mul_le_mul_of_nonneg k r.turn (abs_nonneg _) hush_nonneg

end

theorem gain_alt (p : Reel) :
    gain p = p.j*p.k/2 + p.Λ*p.j^2/4 := by
  unfold gain k; karith

variable [Selection] [Limit] [Hart.Theory] {p : Reel}

omit [Limit] [Hart.Theory] in
theorem ping_pos (h : Good p) : 0 < ping p := inv_pos.mpr (sq_pos_of_ne_zero h.k_ne)

omit [Limit] [Hart.Theory] in
theorem vertical (h : Good p) (e : p.w = mon (-1+a₀/2)) :
    ping p*(|gain p|+2)*K.logSize ≤ 10^100 := by
  have g : gain p ≲ₖ[haze] p.k := by
    rw [gain_alt]; kgrow [h.imbal, h.Λ_pos, h.k_large, h.j_small]
  have k : ping p*(|gain p|+2)*K.logSize ≺ₖ[haze] (10:K)^100 := by
    unfold ping; kgrow [g, h.high_vert e, h.k_large]
  exact (le_abs_self _).trans ((k.lt).le.trans_eq (abs_of_pos (by positivity)))

/-- At all allowed endpoints, after multiplying by the inverse frequency square. -/
theorem ceiling (h : Good p) {vert} (f : p.Finish vert) :
    ping p*(|gain p|+2)*K.logSize ≤ 10^100 := by
  rcases f.2 with a|⟨_, _, b, c, _⟩
  · exact vertical h a.1
  have t := h.Λ_pos
  have x := (le_div_iff₀ (K.sqrt_pos.mpr t)).mp b.1
  have y := pow_le_pow_left₀ (mul_nonneg (by norm_num) (K.sqrt_nonneg _)) x 2
  rw [mul_pow, K.sq_sqrt t.le] at y
  have l : p.Λ ≤ 10^14*p.k^2 := by karith [y]
  have j : p.Λ*p.j^2 ≤ 10^54 := by
    have d := pow_le_pow_left₀ (abs_nonneg _) c 2
    rw [sq_abs] at d
    karith [d, mul_le_mul_of_nonneg_right l (sq_nonneg p.j)]
  have g : |gain p|+2 ≤ 10^54 := by
    rw [gain_alt, ← le_sub_iff_add_le, abs_le]
    constructor <;> karith [j, mul_nonneg t.le (sq_nonneg p.j), (abs_le.mp c).1, (abs_le.mp c).2]
  rw [ping, mul_assoc, inv_mul_le_iff₀ (sq_pos_of_ne_zero h.k_ne)]
  have d : K.logSize ≤ 10^15*p.k^2 := by karith [l, h.Λ_lo, t]
  karith [mul_le_mul g d K.logSize_pos.le (by positivity), sq_nonneg p.k]

def tempo (p : Reel) := 1000*(|gain p|+2)*hush

omit [Selection] [Limit] [Hart.Theory] in
theorem tempo_play (p : Reel) :
    let m := 2*hush
    4*(|gain p| * (4*m) + 2*(4*m)) + 200*m^2 ≤ tempo p ∧ 200*m^2 ≤ tempo p := by
  dsimp only [tempo]
  constructor <;> karith [hush_nonneg, mul_le_mul_of_nonneg_right hush_le hush_nonneg,
    mul_nonneg (abs_nonneg (gain p)) hush_nonneg]

theorem tempo_slot (h : Good p) {vert} (f : p.Finish vert) :
    |ping p| *tempo p ≤ slot / 10 := by
  rw [abs_of_pos (ping_pos h), le_div_iff₀ (by norm_num), slot, ← div_div,
    le_div_iff₀ K.logSize_pos, tempo]
  karith [hush_slot, hush_nonneg, mul_le_mul_of_nonneg_right (ceiling h f) hush_nonneg]

omit [Limit] [Hart.Theory] in
theorem repose (h : Good p) : nu*ping p ≺ₖ[haze] slot/10 := by
  unfold ping
  kgrow [h.inv_nu, h.cost_nu, h.cost_small, nu_slot, slot_pos]

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [RibbonTheory]

/-- Small BV remainder plus clipped leading term. -/
theorem zyg (h : Good p) {vert} (f : p.Finish vert) {v w b : Wire}
    (vv : Fret haze 2 (nu*ping p) (v-w)) (u : Fret haze 2 nu (p.k^2 • w-b))
    (c : Clip (tempo p) b) : Zyg slot v := by
  have r : Fret haze 2 (nu*ping p) (v-ping p • b) := by
    refine (vv.add (u.mul (.const .rfl))).eq (fun φ => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ping]
    rw [mul_comm _ (p.k^2)⁻¹, mul_sub, inv_mul_cancel_left₀ (pow_ne_zero _ h.k_ne)]
    karith
  have l := (c.smul (ping p)).mono (tempo_slot h f)
  simpa only [add_sub_cancel] using l.zyg_add r.lifts
    (r.zyg (div_pos slot_pos (by norm_num)) (repose h)) (N := slot) (by karith)

variable [Book] [Loom] [Prime] [Cusp] [Through] [Deck] [Stages]
  [TransferTheory] [FilterTheory] [ElemTheory] [FourierTheory] [KCartDiff]

theorem sharp (h : Good p) (s : Stable (anchor p)) {vert} (f : p.Finish vert) :
    Sharp p := by
  have r := hue_roll h
  have v := h.soft
  have e := residual h s f.1.up v
  exact ⟨zyg h f (by unfold raw; rw [sub_self]; exact .zero) e.1
      ((Clip.lead' s v.toCanvas r).mono (tempo_play p).1),
    fun _ a => zyg h f a (by rw [sub_neg_eq_add]; exact e.2)
      (r.quad.neg.mono (tempo_play p).2)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Marginal
