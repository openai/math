module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic

/-!
# Exact calculus of normal forms

Compiler for spectral wires, part I (Cn2–5). In exact arithmetic, on
internally smooth data. A normal form (NF) is a finitely supported sum of
terms:
* At each of the four inputs, a temporal cutoff-moment, power `p.1 i`.
* Spectral quartic product, also times a centered frequency power `p.2`.
* Warp (affine in temporal).
* Mask multiplication (temporal).

See `Frame.term`. Everything except the powers and mask is global (the same
across terms). We apply a small *discount* `t` per power; relative to
`Frame.term`, the actual term evaluation has factor `t^(deg p)`. This lets us
bypass a filtered-ring bookkeeping of costs: atomic scalars of the compiler
will all be of unit cost or better, but final terms of high degree can still
be thrown away.

Part II of the file is an algebraic compiler, including its principal
symbol rule.

The two principal commutation formulas are implemented as NF operations:
* `clock`: multiplying by rescaled temporal variable.
* `pitch`: multiplying by rescaled centered frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open MeasureTheory
open scoped ContDiff ComplexConjugate

/-- Table entry in the compiler. -/
abbrev Form := Powers →₀ Mask

/-! ## Commutation operators -/

def raise (p : Powers) (i : Fin 4) : Powers :=
  (p.1 + Pi.single i 1, p.2)

def lower (p : Powers) : Powers := (p.1, p.2-1)
def higher (p : Powers) : Powers := (p.1, p.2+1)

structure Clock where
  selfWt : ℂ
  raiseWt : Fin 4 → ℂ
  lowerWt : ℂ

structure Pitch where
  selfWt : ℂ
  higherWt : ℂ
  diffWt : ℂ

def clock (C : Clock) (a : Form) : Form :=
  a.sum fun p m =>
      C.selfWt • Finsupp.single p m
    + (∑ i, C.raiseWt i • Finsupp.single (raise p i) m)
    + (C.lowerWt * p.2) • Finsupp.single (lower p) m

def pitch (P : Pitch) (k : ℕ) (a : Form) : Form :=
  a.sum fun p m =>
      P.selfWt • Finsupp.single p m
    + P.higherWt • Finsupp.single (higher p) m
    + P.diffWt • Finsupp.single p (Mask.diff k m)

def times (m : Mask) (a : Form) : Form :=
  a.sum fun p n => Finsupp.single p (m * n)

structure OK (k : ℕ) (m : Mask) : Prop extends Fit k m where
  constant : k = 0 → ∃ z : ℂ, m = z • (1 : Mask)

def Good (k : ℕ) (a : Form) : Prop := ∀ p, OK k (a p)

/-! ## Algebra closure

We set this up for ordinary NF coefficients depending on arbitrary data in
`Ω` varying **independently** within a fixed recipe. `V` will be the
ring of polynomials with integer coefficients in given atoms, as functions
of the data and a real evaluation point. The recipe may use masks whose jets
(both charts) at the point have values in the ring.

Later we appeal to finite sums/products, distributed, without needing any
complexity control on the polynomials.
-/

variable {Ω : Type}

abbrev RingAt (Ω : Type) := Subring (Ω → Spec1)

def scalars (V : RingAt Ω) : Subring (Ω → ℂ) :=
  V.comap
    { toFun := fun f w _ => f w
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

structure CanFun (V : RingAt Ω) (f : Ω → Spec1) : Prop where
  smooth (w : Ω) : ContDiff ℝ ∞ (f w)
  jet (j : ℕ) : (fun w => iteratedDeriv j (f w)) ∈ V

structure CanMask (V : RingAt Ω) (k : ℕ) (m : Ω → Mask) : Prop where
  ok (w : Ω) : OK k (m w)
  left : CanFun V (fun w => (m w).1)
  right : CanFun V (fun w => (m w).2)

structure Can (V : RingAt Ω) (k : ℕ) (a : Ω → Form) : Prop where
  small : ∃ s : Finset Powers, ∀ w, (a w).support ⊆ s
  entry (p : Powers) : CanMask V k (fun w => a w p)

section Algebra

variable {V : RingAt Ω}

namespace CanFun

variable {f g : Ω → Spec1}

private theorem atPoint (hf : CanFun V f) (w : Ω) {j : ℕ} {x : ℝ} :
    ContDiffAt ℝ j (f w) x :=
  ((hf.smooth w).of_le (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffAt

theorem add (hf : CanFun V f) (hg : CanFun V g) : CanFun V (f+g) := by
  refine ⟨fun w => (hf.smooth w).add (hg.smooth w), fun j => ?_⟩
  convert V.add_mem (hf.jet j) (hg.jet j) using 1
  funext w x
  exact iteratedDeriv_add (hf.atPoint w) (hg.atPoint w)

theorem neg (hf : CanFun V f) : CanFun V (-f) := by
  refine ⟨fun w => (hf.smooth w).neg, fun j => ?_⟩
  convert V.neg_mem (hf.jet j) using 1
  funext w x
  exact iteratedDeriv_neg j (f w) x

theorem mul (hf : CanFun V f) (hg : CanFun V g) : CanFun V (f*g) := by
  refine ⟨fun w => (hf.smooth w).mul (hg.smooth w), fun j => ?_⟩
  convert V.sum_mem (t := Finset.range (j+1)) (fun i _ =>
    V.mul_mem (V.mul_mem (natCast_mem V (j.choose i)) (hf.jet i)) (hg.jet (j-i))) using 1
  funext w x
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.natCast_apply]
  exact iteratedDeriv_mul (hf.atPoint w) (hg.atPoint w)

theorem const {c : Ω → ℂ} (hc : c ∈ scalars V) : CanFun V (fun w _ => c w) := by
  refine ⟨fun _ => contDiff_const, fun j => ?_⟩
  cases j
  · simp only [iteratedDeriv_zero]
    exact hc
  · convert V.zero_mem using 1
    funext w x
    simp [iteratedDeriv_const]

theorem diff (hf : CanFun V f) : CanFun V (fun w => deriv (f w)) :=
  ⟨fun w => (by apply ContDiff.deriv'; simpa using hf.smooth w),
   fun j => by simpa only [iteratedDeriv_succ'] using hf.jet (j+1)⟩

theorem arg_ok (hv : (fun _ => arg) ∈ V) : CanFun V (fun _ => arg) := by
  refine ⟨fun _ => Complex.ofRealCLM.contDiff, fun j => ?_⟩
  cases j with
  | zero => simpa only [iteratedDeriv_zero]
  | succ j =>
    have e : deriv arg = fun _ => (1 : ℂ) := by funext x; exact (Complex.ofRealCLM.hasDerivAt (x := x)).deriv
    simp only [iteratedDeriv_succ', e]
    exact (const (scalars V).one_mem).jet j

end CanFun

variable {k l : ℕ} {m n : Ω → Mask}

namespace CanMask

theorem zero : CanMask V k (fun _ => 0) := by
  have h := CanFun.const (scalars V).zero_mem
  exact ⟨fun _ => ⟨Fit.zero, fun _ => ⟨0, (zero_smul ..).symm⟩⟩, h, h⟩

theorem one : CanMask V 0 (fun _ => 1) := by
  have h := CanFun.const (scalars V).one_mem
  exact ⟨fun _ => ⟨Fit.one, fun _ => ⟨1, (one_smul ..).symm⟩⟩, h, h⟩

theorem add (hm : CanMask V k m) (hn : CanMask V k n) :
    CanMask V k (fun w => m w + n w) := by
  refine ⟨fun w => ⟨(hm.ok w).toFit.add (hn.ok w).toFit, fun hk => ?_⟩,
    hm.left.add hn.left, hm.right.add hn.right⟩
  obtain ⟨y, hy⟩ := (hm.ok w).constant hk
  obtain ⟨z, hz⟩ := (hn.ok w).constant hk
  exact ⟨y+z, by rw [add_smul, hy, hz]⟩

theorem smul (hm : CanMask V k m) {c : Ω → ℂ} (hc : c ∈ scalars V) :
    CanMask V k (fun w => c w • m w) := by
  have h := CanFun.const hc
  refine ⟨fun w => ⟨(hm.ok w).toFit.smul _, fun hk => ?_⟩, h.mul hm.left, h.mul hm.right⟩
  obtain ⟨y, hy⟩ := (hm.ok w).constant hk
  exact ⟨_, by rw [hy, smul_smul]⟩

theorem mul (hm : CanMask V k m) (hn : CanMask V l n) :
    CanMask V (k+l) (fun w => m w * n w) := by
  refine ⟨fun w => ⟨(hm.ok w).toFit.mul (hn.ok w).toFit, fun hk => ?_⟩,
    hm.left.mul hn.left, hm.right.mul hn.right⟩
  obtain ⟨y, hy⟩ := (hm.ok w).constant (by omega)
  obtain ⟨z, hz⟩ := (hn.ok w).constant (by omega)
  exact ⟨y*z, by rw [hy, hz, smul_mul_assoc, one_mul, smul_smul]⟩

theorem diff (hv : (fun _ => arg) ∈ V) (hm : CanMask V k m) :
    CanMask V k (fun w => Mask.diff k (m w)) := by
  have v := CanFun.arg_ok hv
  have hk : (fun _ => (k : ℂ)) ∈ scalars V := by
    simpa [Pi.natCast_def] using natCast_mem (scalars V) k
  refine ⟨fun w => ⟨(hm.ok w).toFit.diff, fun h => ?_⟩, hm.left.diff,
    v.neg.mul (((CanFun.const hk).mul hm.right).add (v.mul hm.right.diff))⟩
  obtain ⟨z, hz⟩ := (hm.ok w).constant h
  refine ⟨0, ?_⟩
  rw [hz, h]
  ext <;> simp [Mask.diff, Pi.one_def, Pi.smul_def]

end CanMask

namespace Can

variable {a b : Ω → Form}

theorem good (ha : Can V k a) (w : Ω) : Good k (a w) := fun p => (ha.entry p).ok w

theorem zero : Can V k (fun _ => 0) :=
  ⟨⟨∅, by simp⟩, fun _ => CanMask.zero⟩

theorem single (hm : CanMask V k m) (p : Powers) :
    Can V k (fun w => Finsupp.single p (m w)) := by
  refine ⟨⟨{p}, fun _ => Finsupp.support_single_subset⟩, fun p' => ?_⟩
  by_cases hp : p = p'
  · simpa only [hp, Finsupp.single_eq_same]
  · simp only [Finsupp.single_apply, hp, ite_false]
    exact CanMask.zero

theorem add (ha : Can V k a) (hb : Can V k b) :
    Can V k (fun w => a w + b w) := by
  obtain ⟨s, hs⟩ := ha.small
  obtain ⟨t, ht⟩ := hb.small
  exact ⟨⟨s ∪ t, fun w =>
    Finsupp.support_add.trans (Finset.union_subset_union (hs w) (ht w))⟩,
    fun p => (ha.entry p).add (hb.entry p)⟩

theorem smul (ha : Can V k a) {c : Ω → ℂ} (hc : c ∈ scalars V) :
    Can V k (fun w => c w • a w) := by
  obtain ⟨s, hs⟩ := ha.small
  exact ⟨⟨s, fun w => Finsupp.support_smul.trans (hs w)⟩, fun p => (ha.entry p).smul hc⟩

theorem sum {ι : Type*} {s : Finset ι} {x : Ω → ι → Form}
    (h : ∀ i ∈ s, Can V k (fun w => x w i)) :
    Can V k (fun w => ∑ i ∈ s, x w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem bind (ha : Can V k a) {f : Ω → Powers → Mask → Form}
    (h0 : ∀ w p, f w p 0 = 0)
    (hf : ∀ p, Can V l (fun w => f w p (a w p))) :
    Can V l (fun w => (a w).sum (f w)) := by
  obtain ⟨s, hs⟩ := ha.small
  simp only [Finsupp.sum_of_support_subset _ (hs _) _ (fun p _ => h0 _ p)]
  exact sum (fun p _ => hf p)

theorem mul (hm : CanMask V k m) (ha : Can V l a) :
    Can V (k+l) (fun w => times (m w) (a w)) :=
  ha.bind (by simp) (fun p => single (hm.mul (ha.entry p)) _)

end Can

structure CanClock (V : RingAt Ω) (C : Ω → Clock) : Prop where
  selfWt : (fun w => (C w).selfWt) ∈ scalars V
  raiseWt (i : Fin 4) : (fun w => (C w).raiseWt i) ∈ scalars V
  lowerWt : (fun w => (C w).lowerWt) ∈ scalars V

structure CanPitch (V : RingAt Ω) (P : Ω → Pitch) : Prop where
  selfWt : (fun w => (P w).selfWt) ∈ scalars V
  higherWt : (fun w => (P w).higherWt) ∈ scalars V
  diffWt : (fun w => (P w).diffWt) ∈ scalars V

theorem Can.clock {a : Ω → Form} {C : Ω → Clock}
    (ha : Can V k a) (hc : CanClock V C) :
    Can V k (fun w => clock (C w) (a w)) := by
  unfold NF.clock
  refine ha.bind (by simp) (fun p => ?_)
  have he := single (ha.entry p)
  refine (((he p).smul hc.selfWt).add (sum (fun i _ => (he _).smul (hc.raiseWt i)))).add
    ((he _).smul ?_)
  simpa [Pi.mul_def, Pi.natCast_def] using
    (scalars V).mul_mem hc.lowerWt (natCast_mem (scalars V) p.2)

theorem diff_zero (k : ℕ) : Mask.diff k 0 = 0 := by
  ext <;> simp [Mask.diff]

theorem Can.pitch {a : Ω → Form} {P : Ω → Pitch}
    (ha : Can V k a) (hp : CanPitch V P) (hv : (fun _ => arg) ∈ V) :
    Can V k (fun w => pitch (P w) k (a w)) := by
  unfold NF.pitch
  refine ha.bind (by simp [diff_zero]) (fun p => ?_)
  have he := single (ha.entry p)
  exact (((he p).smul hp.selfWt).add ((he _).smul hp.higherWt)).add
    ((single ((ha.entry p).diff hv) _).smul hp.diffWt)

end Algebra

theorem Good.can {a : Form} {k : ℕ} (h : Good k a) :
    Can ⊤ k (fun _ : Unit => a) :=
  ⟨⟨_, fun _ => Finset.Subset.refl _⟩,
    fun p => ⟨fun _ => h p, ⟨fun _ => (h p).smooth, fun _ => trivial⟩,
      ⟨fun _ => (h p).smooth_out, fun _ => trivial⟩⟩⟩

theorem Good.pitch {a : Form} {k : ℕ} (h : Good k a) (P : Pitch) :
    Good k (pitch P k a) := by
  have hp : CanPitch ⊤ (fun _ : Unit => P) := ⟨trivial, trivial, trivial⟩
  exact (h.can.pitch hp trivial).good ()

theorem Good.clock {a : Form} {k : ℕ} (h : Good k a) (C : Clock) :
    Good k (clock C a) := by
  have hc : CanClock ⊤ (fun _ : Unit => C) := ⟨trivial, fun _ => trivial, trivial⟩
  exact (h.can.clock hc).good ()

/-! ## Evaluation

Package frame, input and discount into one argument. -/

structure Setup extends Frame where
  f : Fin 4 → Spec1
  t : ℝ

namespace Setup

structure Valid (s : Setup) : Prop where
  wave : 0 < s.h
  waveIn : 0 < s.hIn
  aperIn (i : Fin 4) : 0 < s.HIn i
  span : 0 < s.span
  slope : 0 < 1+s.d
  rapid (i : Fin 4) : Rapid (s.f i)
  pos : 0 < s.t

variable (s : Setup)

def signed (i : Fin 4) : ℂ ≃ₐ[ℝ] ℂ :=
  if i < 2 then .refl else Complex.conjAe

theorem quad_eq (z : Fin 4 → ℂ) : quad z = ∏ i, signed i (z i) := by
  simp [Fin.prod_univ_four, quad, signed]

@[simp] theorem signed_real (i : Fin 4) (a : ℝ) : signed i a = (a : ℂ) :=
  (signed i).commutes a

def slot (i : Fin 4) (n : ℕ) : Spec1 := mask s.hIn (s.HIn i) (moment n) (s.f i)

def leaf (i : Fin 4) (n : ℕ) : Spec1 :=
  (s.t : ℂ)^n • fun q => signed i (s.slot i n q)

def bw : ℂ := (s.t : ℂ) / s.span

def freq : Spec1 := s.bw • (arg - 1)

def pre (p : Powers) : Spec1 := s.freq ^ p.2 * ∏ i, s.leaf i (p.1 i)

def label (u : ℝ) : ℝ := (1+s.d)*u + s.ξ

def cell (p : Powers) : Mask →ₗ[ℂ] Spec1 where
  toFun m u := m.1 (u/s.H) * syn s.h (s.pre p) (s.label u)
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

/-- Temporal. -/
def time : Form →ₗ[ℂ] Spec1 := Finsupp.lsum ℂ s.cell

/-- Spectral. -/
def eval : Form →ₗ[ℂ] Spec1 := proj s.h ∘ₗ s.time

theorem eval_apply (a : Form) : s.eval a = proj s.h (s.time a) := rfl

theorem time_single (p : Powers) (m : Mask) : s.time (Finsupp.single p m) = s.cell p m :=
  Finsupp.lsum_single ..

theorem time_sum (a : Form) : s.time a = ∑ p ∈ a.support, s.cell p (a p) := rfl

theorem cell_apply (p : Powers) (m : Mask) (u : ℝ) :
    s.cell p m u = m.1 (u/s.H) * syn s.h (s.pre p) (s.label u) := rfl

attribute [irreducible] eval time cell

theorem time_mul (m : Mask) (a : Form) (u : ℝ) :
    s.time (times m a) u = m.1 (u/s.H) * s.time a u := by
  rw [time_sum s a]
  simp [times, Finsupp.sum, time_single, cell_apply, Finset.mul_sum, mul_assoc]

theorem warp_pre (p : Powers) :
    warp s.h s.d s.ξ (s.pre p) =
      (s.t : ℂ)^(deg p) • s.toFrame.pulse p s.f := by
  rw [Frame.pulse, ← map_smul]
  congr 1
  funext q
  have e : s.freq q = (s.t : ℂ) * s.toFrame.X q := by
    simp [freq, bw, Frame.X, arg]
    ring
  simp only [pre, leaf, slot, quad_eq, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply,
    Pi.smul_apply, smul_eq_mul, e, mul_pow, Finset.prod_mul_distrib, deg, pow_add,
    Finset.prod_pow_eq_pow_sum]
  ring

def width := (∑ i, 2*s.HIn i) * (s.h/s.hIn)

def radius := (s.width+|s.ξ|)/(1+s.d)

namespace Valid

variable {s} (hs : s.Valid)
include hs

theorem slot_pulse (i : Fin 4) (n : ℕ) : Pulse s.hIn (2*s.HIn i) (s.slot i n) :=
  (hs.rapid i).pulse_moment _ (hs.aperIn i) n

theorem leaf_pulse (i : Fin 4) (n : ℕ) : Pulse s.hIn (2*s.HIn i) (s.leaf i n) := by
  unfold leaf signed
  refine Pulse.smul ?_ _
  split
  · exact hs.slot_pulse i n
  · exact (hs.slot_pulse i n).conjugate hs.waveIn

theorem pre_pulse (p : Powers) : Pulse s.h s.width (s.pre p) := by
  refine Pulse.rescale ?_ hs.waveIn hs.wave
  rw [pre]
  induction p.2 with
  | zero =>
    rw [pow_zero, one_mul, Fin.prod_univ_four, Fin.sum_univ_four]
    have a (i) := hs.leaf_pulse i (p.1 i)
    exact (((a 0).mul hs.waveIn (a 1)).mul hs.waveIn (a 2)).mul hs.waveIn (a 3)
  | succ n ih =>
    rw [pow_succ', mul_assoc, freq, smul_mul_assoc, sub_mul, one_mul, sub_eq_add_neg,
      ← neg_one_smul ℂ]
    exact ((ih.arg_mul hs.waveIn).add (ih.smul _)).smul _

theorem pre_rapid (p : Powers) : Rapid (s.pre p) :=
  (hs.pre_pulse p).rapid hs.wave

theorem cell_smooth (p : Powers) {m : Mask} (hm : ContDiff ℝ ∞ m.1) :
    ContDiff ℝ ∞ (s.cell p m) := by
  rw [funext (cell_apply s p m)]
  exact (hm.comp (by fun_prop)).mul
    (((hs.pre_rapid p).syn_smooth _).comp (by unfold label; fun_prop))

theorem cell_warp (p : Powers) (m : Mask) (u : ℝ) :
    s.cell p m u = m.1 (u/s.H) * syn s.h (warp s.h s.d s.ξ (s.pre p)) u := by
  rw [cell_apply, syn_warp (hs.pre_rapid p).integrable _ hs.slope]
  rfl

theorem ev_single (p : Powers) (m : Mask) :
    s.eval (Finsupp.single p m) =
      s.toFrame.term p ((s.t : ℂ)^(deg p) • m) s.f := by
  rw [eval_apply, time_single, Frame.term, mask_apply]
  congr 1
  funext u
  rw [hs.cell_warp, warp_pre]
  simp
  ring

theorem time_supp (a : Form) (u : ℝ) (hu : s.radius < |u|) :
    s.time a u = 0 := by
  rw [time_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  rw [hs.cell_warp, ((hs.pre_pulse p).alter hs.wave hs.slope _).supp hs.wave u hu, mul_zero]

variable {k : ℕ} {a : Form}

theorem smooth (ha : Good k a) : ContDiff ℝ ∞ (s.time a) := by
  rw [time_sum]
  rw [funext (fun u => Finset.sum_apply u a.support (fun p => s.cell p (a p)))]
  exact ContDiff.sum (fun p _ => hs.cell_smooth p (ha p).smooth)

theorem pulse (ha : Good k a) : Pulse s.h s.radius (s.eval a) :=
  ⟨_, hs.smooth ha, hs.time_supp a, (eval_apply ..).symm⟩

theorem syn_eval (ha : Good k a) : syn s.h (s.eval a) = s.time a := by
  rw [eval_apply]
  exact syn_proj_compact hs.wave (hs.smooth ha) (compact_of_supp (hs.time_supp a))

end Valid

/-! ## Pitch -/

def tuning (W : ℝ) : Pitch where
  selfWt := s.d / (W : ℂ)
  higherWt := (1+s.d) * s.bw⁻¹ / W
  diffWt := (s.h/Complex.I) * (s.H : ℂ)⁻¹ / W

namespace Valid

variable {s} (hs : s.Valid)
include hs

theorem arg_pre (p : Powers) :
    arg * s.pre p = s.pre p + s.bw⁻¹ • s.pre (higher p) := by
  have hb : s.bw ≠ 0 := by simp [bw, hs.pos.ne', hs.span.ne']
  have e : s.pre (higher p) = s.bw • ((arg - 1) * s.pre p) := by
    simp [pre, higher, freq, pow_succ', mul_assoc]
  rw [e, inv_smul_smul₀ hb, sub_mul, one_mul]
  abel

open Complex (I)

theorem dcell (p : Powers) (k : ℕ) {m : Mask} (hm : ContDiff ℝ ∞ m.1) (u : ℝ) :
    deriv (s.cell p m) u =
      (s.H : ℂ)⁻¹ * s.cell p (Mask.diff k m) u +
      (I/s.h) * ((1+s.d) * (s.cell p m u + s.bw⁻¹ * s.cell (higher p) m u)) := by
  have e : HasDerivAt s.label (1+s.d) u := by
    simpa only [mul_one] using! ((hasDerivAt_id' u).const_mul (1+s.d)).add_const s.ξ
  have a := (((hs.pre_rapid p).syn_smooth s.h).differentiable (by simp) _).hasDerivAt.scomp u e
  have b := (hm.differentiable (by simp) _).hasDerivAt.scomp u ((hasDerivAt_id' u).div_const s.H)
  have c := b.mul a
  rw [deriv_syn (hs.pre_rapid p), hs.arg_pre] at c
  rw [show (m.1 ∘ fun x => x/s.H) * (syn s.h (s.pre p)) ∘ s.label = s.cell p m from
    (funext (cell_apply s p m)).symm] at c
  rw [c.deriv]
  simp [cell_apply, Mask.diff, Complex.real_smul]
  ring

theorem time_pitch (W : ℝ) {k : ℕ} {a : Form} (ha : Good k a) :
    s.time (pitch (s.tuning W) k a) =
      (W : ℂ)⁻¹ • ((s.h/I) • deriv (s.time a) - s.time a) := by
  have hh : (s.h : ℂ) ≠ 0 := by exact_mod_cast hs.wave.ne'
  funext u
  rw [time_sum s a]
  simp only [pitch, Finsupp.sum, map_sum, map_add, map_smul, time_single,
    Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tuning]
  rw [deriv_sum (fun p _ => (hs.cell_smooth p (ha p).smooth).differentiable (by simp) _),
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [hs.dcell p k (ha p).smooth, mul_add (↑s.h/I), ← mul_assoc _ (I/s.h),
    div_mul_div_cancel₀ Complex.I_ne_zero, div_self hh]
  ring

theorem eval_pitch (W : ℝ) {k : ℕ} {a : Form} (ha : Good k a) (q : ℝ) :
    s.eval (pitch (s.tuning W) k a) q = (q-1)/(W : ℂ) * s.eval a q := by
  rw [eval_apply, hs.time_pitch W ha, ← hs.syn_eval ha,
    ← syn_arg_mul ((hs.pulse ha).rapid hs.wave) hs.wave.ne', map_smul, map_sub,
    ((hs.pulse ha).arg_mul hs.wave).restore hs.wave, (hs.pulse ha).restore hs.wave]
  simp [arg]
  ring

end Valid

/-! ## Clock -/

def rise (i : Fin 4) : ℂ :=
  signed i (-Complex.I/s.hIn * s.HIn i) / s.t

def tempo (T : ℝ) : Clock :=
  let a : ℂ := (T : ℂ)⁻¹ * (1+s.d)⁻¹
  let b := a * (Complex.I * s.h)
  ⟨-(a * s.ξ), fun i => b * s.rise i, b * s.bw⟩

namespace Valid

variable {s} (hs : s.Valid)
include hs

theorem leaf_deriv (i : Fin 4) (n : ℕ) (q : ℝ) :
    deriv (s.leaf i n) q = s.rise i * s.leaf i (n+1) q := by
  let L := (signed i).toLinearMap.toContinuousLinearMap
  have h := ((hs.slot_pulse i n).smooth.differentiable (by simp) q).hasDerivAt
  have d := ((L.hasFDerivAt.comp_hasDerivAt q h).const_mul ((s.t : ℂ)^n)).deriv
  rw [show deriv (s.leaf i n) q = (s.t : ℂ)^n * signed i (deriv (s.slot i n) q) from d]
  simp only [rise, leaf, slot, (hs.rapid i).deriv_moment hs.waveIn (hs.aperIn i),
    Pi.smul_apply, smul_eq_mul, pow_succ', map_mul]
  have ht : (s.t : ℂ) ≠ 0 := by exact_mod_cast hs.pos.ne'
  rw [mul_assoc (s.t : ℂ), ← mul_assoc (_ / (s.t : ℂ)), div_mul_cancel₀ _ ht]
  ring

theorem pre_deriv (p : Powers) :
    deriv (s.pre p) =
      (∑ i, s.rise i • s.pre (raise p i)) + (s.bw * p.2) • s.pre (lower p) := by
  funext q
  have hf : HasDerivAt s.freq s.bw q := by
    have h : HasDerivAt arg 1 q := Complex.ofRealCLM.hasDerivAt
    simpa only [mul_one] using! (h.sub_const 1).const_mul s.bw
  have hl (i : Fin 4) : DifferentiableAt ℝ (s.leaf i (p.1 i)) q :=
    (hs.leaf_pulse i _).smooth.differentiable (by simp) _
  simp only [pre, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Finset.prod_apply, lower, raise]
  rw [deriv_mul ((hf.pow _).differentiableAt) (DifferentiableAt.finsetProd
        (fun i _ => hl i)),
    (hf.pow _).deriv, deriv_finsetProd (fun i _ => hl i), add_comm, Finset.prod_apply,
    Pi.pow_apply, Finset.mul_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (by rw [smul_eq_mul]; ring)
  rw [hs.leaf_deriv, ← Finset.prod_erase_mul _ _ hi]
  simp only [Pi.single_eq_same, smul_eq_mul]
  rw [Finset.prod_congr (s₁ := Finset.univ.erase i) (g := fun j =>
    s.leaf j (p.1 j + (Pi.single i 1 : Fin 4 → ℕ) j) q) rfl (fun j hj => by
      rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero])]
  ring

open Complex (I)

theorem pre_ibp (p : Powers) (v : ℝ) :
    (∑ i, s.rise i * syn s.h (s.pre (raise p i)) v)
       + (s.bw * p.2) * syn s.h (s.pre (lower p)) v
      = (-I/s.h) * (v * syn s.h (s.pre p) v) := by
  have h := congrArg (fun f => syn s.h f v) ((hs.pre_pulse p).deriv_eq hs.wave)
  simpa [hs.pre_deriv, ((hs.pre_pulse p).syn_mask hs.wave
    (show ContDiff ℝ ∞ arg from Complex.ofRealCLM.contDiff) 1), arg] using h

theorem cell_tempo (p : Powers) (m : Mask) (u T : ℝ) :
    (s.tempo T).selfWt * s.cell p m u +
      (∑ i, (s.tempo T).raiseWt i * s.cell (raise p i) m u)
      + ((s.tempo T).lowerWt * p.2) * s.cell (lower p) m u =
    ((u : ℂ)/T) * s.cell p m u := by
  let a := (T : ℂ)⁻¹ * (1+s.d)⁻¹
  let b := a * (I * s.h)
  change -(a*s.ξ) * s.cell p m u + (∑ i, (b * s.rise i) * s.cell (raise p i) m u)
    + ((b*s.bw) * p.2) * s.cell (lower p) m u = _
  simp only [cell_apply]
  rw [add_assoc, Finset.sum_congr (g := fun i =>
    (b * m.1 (u/s.H)) * (s.rise i * syn s.h (s.pre (raise p i)) (s.label u))) rfl
      (fun i _ => by ring), ← Finset.mul_sum]
  rw [show (b*s.bw)*p.2 * (m.1 (u/s.H) * syn s.h (s.pre (lower p)) (s.label u)) =
       (b * m.1 (u/s.H)) * ((s.bw*p.2) * syn s.h (s.pre (lower p)) (s.label u)) by ring,
      ← mul_add, hs.pre_ibp]
  generalize syn s.h (s.pre p) (s.label u) = z
  unfold b a label
  push_cast
  have hd : (1+s.d : ℂ) ≠ 0 := by exact_mod_cast hs.slope.ne'
  have hh : (s.h : ℂ) ≠ 0 := by exact_mod_cast hs.wave.ne'
  field_simp
  rw [Complex.I_sq]
  ring

theorem time_clock (a : Form) (T u : ℝ) :
    s.time (clock (s.tempo T) a) u = ((u : ℂ)/T) * s.time a u := by
  rw [time_sum s a]
  simp [clock, Finsupp.sum, time_single, Finset.mul_sum, hs.cell_tempo]

end Valid

end Setup

/-! ## Iterates -/

instance : Zero Clock := ⟨⟨0,0,0⟩⟩
instance : Zero Pitch := ⟨⟨0,0,0⟩⟩

def clocks (C : Clock) (n : ℕ) : Form → Form := (clock C)^[n]

def pitches (P : Pitch) (k n : ℕ) : Form → Form := (pitch P k)^[n]

variable {V : RingAt Ω} {k : ℕ}

theorem Can.clocks {a : Ω → Form} {C : Ω → Clock}
    (ha : Can V k a) (hc : CanClock V C) (n : ℕ) :
    Can V k (fun w => clocks (C w) n (a w)) := by
  unfold NF.clocks
  induction n with
  | zero => exact ha
  | succ _ ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.clock hc

theorem Can.pitches {a : Ω → Form} {P : Ω → Pitch}
    (ha : Can V k a) (hp : CanPitch V P) (hv : (fun _ => arg) ∈ V) (n : ℕ) :
    Can V k (fun w => pitches (P w) k n (a w)) := by
  unfold NF.pitches
  induction n with
  | zero => exact ha
  | succ _ ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.pitch hp hv

theorem Good.pitches {a : Form} (ha : Good k a) (P : Pitch) (n : ℕ) :
    Good k (pitches P k n a) := by
  unfold NF.pitches
  induction n with
  | zero => exact ha
  | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.pitch P

@[simp] theorem clock_none (a : Form) : clock 0 a = 0 := by
  simp [clock, show (0 : Clock) = ⟨0,0,0⟩ from rfl]

@[simp] theorem pitch_none (a : Form) : pitch 0 k a = 0 := by
  simp [pitch, show (0 : Pitch) = ⟨0,0,0⟩ from rfl]

theorem clocks_none (a : Form) (n : ℕ) : clocks 0 n a = if n = 0 then a else 0 := by
  cases n <;> simp [clocks, Function.iterate_succ_apply']

theorem pitches_none (a : Form) (n : ℕ) : pitches 0 k n a = if n = 0 then a else 0 := by
  cases n <;> simp [pitches, Function.iterate_succ_apply']

@[simp] theorem times_apply (m : Mask) (a : Form) (p : Powers) :
    times m a p = m * a p := by
  simp [times, Finsupp.sum, Finsupp.single_apply]
  intro h
  rw [h, mul_zero]

namespace Setup

theorem Valid.time_clocks {s : Setup} (hs : s.Valid) (a : Form) (n : ℕ) (T u : ℝ) :
    s.time (clocks (s.tempo T) n a) u = ((u : ℂ)/T)^n * s.time a u := by
  unfold clocks
  induction n with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply', hs.time_clock, ih, pow_succ', mul_assoc]

theorem Valid.eval_pitches {s : Setup} (hs : s.Valid) {a : Form} (ha : Good k a)
    (n : ℕ) (W q : ℝ) :
    s.eval (pitches (s.tuning W) k n a) q = ((q-1)/(W : ℂ))^n * s.eval a q := by
  induction n with
  | zero => simp [pitches]
  | succ n ih =>
    rw [pitches, Function.iterate_succ_apply']
    change s.eval (pitch _ _ (pitches _ k n a)) q = _
    rw [hs.eval_pitch W (ha.pitches _ _), ih, pow_succ', mul_assoc]

/-- Setup before warp. -/
def straight (s : Setup) : Setup := { s with d := 0, ξ := 0 }

theorem Valid.straight {s : Setup} (hs : s.Valid) : s.straight.Valid :=
  ⟨hs.wave, hs.waveIn, hs.aperIn, hs.span, by simp [Setup.straight], hs.rapid, hs.pos⟩

@[simp] theorem label_straight (s : Setup) (u : ℝ) : s.straight.label u = u := by
  simp [label, straight]

theorem time_straight (s : Setup) {a : Form} (ha : Good 0 a) (u : ℝ) :
    s.straight.time a (s.label u) = s.time a u := by
  simp only [time_sum, Finset.sum_apply, cell_apply, label_straight]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  obtain ⟨z,hz⟩ := (ha p).constant rfl
  rw [hz]
  rfl

theorem Valid.straight_unit {s : Setup} (hs : s.Valid) (p : Powers) :
    s.straight.eval (Finsupp.single p 1) = s.pre p := by
  rw [eval_apply, time_single]
  change proj s.h _ = _
  rw [show s.straight.cell p 1 = syn s.h (s.pre p) by
    funext u; rw [cell_apply, label_straight]
    exact one_mul _, (hs.pre_pulse p).restore hs.wave]

end Setup

/-! ## The initial quartic

In the projection of the WKB quartic we'll encounter a polynomial in
four independent phase coordinates times a product of four tagged signals
(each tag index counts a power of centered frequency). Here we compile
the resulting spectral operation into a form, before warp. Instead
of writing binomial formulas we commute one frequency at a time,
in any order (thus `List` of slot numbers).
-/

structure Chord where
  note : Pitch
  scale : Fin 4 → ℂ
  bracket : Fin 4 → ℂ

abbrev Counts := Fin 4 → ℕ

def drop (a : Counts) (i : Fin 4) : Counts :=
  fun l => if l = i then a i - 1 else a l

def run (C : Chord) : List (Fin 4) → Counts → Form
  | [], a => (∏ i, C.scale i ^ a i) • Finsupp.single (a,0) 1
  | i :: l, a =>
    pitch C.note 0 (run C l a) + (C.bracket i * a i) • run C l (drop a i)

/-- Use any ordering with the requested counts. -/
def slots (j : Counts) : List (Fin 4) :=
  ((Finset.univ : Finset (Fin 4)).val.bind (fun i => Multiset.replicate (j i) i)).toList

@[simp] theorem slots_count (j : Counts) (i : Fin 4) :
    (slots j).count i = j i := by
  rw [← Multiset.coe_count, slots, Multiset.coe_toList, Multiset.count_bind]
  change (∑ b, Multiset.count i (Multiset.replicate (j b) b)) = _
  simp [Multiset.count_replicate]

@[simp] theorem slots_nil (j : Counts) : slots j = [] ↔ j = 0 := by
  constructor
  · intro h
    funext i
    rw [← slots_count j i, h]
    simp
  · rintro rfl
    simp [slots]

def playChord (C : Chord) (a j : Counts) : Form := run C (slots j) a

instance : Zero Chord := ⟨⟨0,0,0⟩⟩

theorem chord_none (a j : Counts) :
    playChord 0 a j = if a = 0 ∧ j = 0 then Finsupp.single 0 1 else 0 := by
  simp only [playChord, ← slots_nil j]
  cases slots j with
  | nil =>
    simp only [run, show (0 : Chord) = ⟨0,0,0⟩ from rfl, Pi.zero_apply, and_true]
    by_cases h : a = 0
    · subst a
      simp
      rfl
    · have : ∃ i, a i ≠ 0 := by
        by_contra! H
        exact h (funext H)
      obtain ⟨i,hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), zero_smul, ite_eq_right h]
  | cons => simp [run, show (0 : Chord) = ⟨0,0,0⟩ from rfl]

structure CanChord (V : RingAt Ω) (C : Ω → Chord) : Prop where
  arg_mem : (fun _ => arg) ∈ V
  note : CanPitch V (fun w => (C w).note)
  scale (i : Fin 4) : (fun w => (C w).scale i) ∈ scalars V
  bracket (i : Fin 4) : (fun w => (C w).bracket i) ∈ scalars V

theorem CanChord.run {C : Ω → Chord} (h : CanChord V C) (l : List (Fin 4)) (a : Counts) :
    Can V 0 (fun w => run (C w) l a) := by
  induction l generalizing a with
  | nil =>
    simp only [NF.run]
    refine (Can.single CanMask.one _).smul ?_
    convert (scalars V).prod_mem (t := Finset.univ)
      (fun i _ => (scalars V).pow_mem (h.scale i) (a i)) using 1
    funext w
    simp
  | cons i l ih =>
    simp only [NF.run]
    refine ((ih a).pitch h.note h.arg_mem).add ((ih _).smul ?_)
    simpa only [Pi.mul_def, Pi.natCast_def] using
      (scalars V).mul_mem (h.bracket i) (natCast_mem (scalars V) (a i))

theorem CanChord.play {C : Ω → Chord} (h : CanChord V C) (a j : Counts) :
    Can V 0 (fun w => playChord (C w) a j) :=
  h.run _ _

theorem run_good (C : Chord) (l : List (Fin 4)) (a : Counts) :
    Good 0 (run C l a) := by
  have h : CanChord ⊤ (fun _ : Unit => C) :=
    ⟨trivial, ⟨trivial,trivial,trivial⟩, fun _ => trivial, fun _ => trivial⟩
  exact (h.run l a).good ()

open Complex (I)

def offset (W : ℝ) : Spec1 := fun q => (q-1)/(W : ℂ)

theorem pulse_offset {h L : ℝ} {f : Spec1} (hh : 0 < h) (hf : Pulse h L f) (W : ℝ) :
    Pulse h L (offset W * f) := by
  rw [show offset W * f = (W : ℂ)⁻¹ • (arg * f + (-1 : ℂ) • f) by
    funext; simp [arg, offset]; ring]
  exact ((hf.arg_mul hh).add (hf.smul _)).smul _

theorem syn_offset {h : ℝ} {f : Spec1} (hh : 0 < h) (hf : Rapid f) (W u : ℝ) :
    syn h (offset W * f) u =
      ((h/I) * deriv (syn h f) u - syn h f u) / W := by
  rw [show offset W * f = (W : ℂ)⁻¹ • (arg * f - f) by
    funext; simp [arg, offset]; ring,
    map_smul, map_sub, syn_arg_mul hf hh.ne']
  simp; ring

namespace Setup

variable (s : Setup)

def chords (T W : ℝ) : Chord where
  note := s.straight.tuning W
  scale i := s.HIn i / (T : ℂ) / s.t
  bracket i := signed i (I*s.hIn / (T : ℂ) / W)

def tap (W : ℝ) (i : Fin 4) (j : ℕ) : Spec1 :=
  offset W ^ j * s.slot i 0

def hit (T W : ℝ) (i : Fin 4) (a j : ℕ) : Spec1 :=
  mask s.hIn T (arg^a) (s.tap W i j)

theorem tap_succ (W : ℝ) (i : Fin 4) (j : ℕ) :
    s.tap W i (j+1) = offset W * s.tap W i j := by
  rw [tap, pow_succ', mul_assoc, tap]

namespace Valid

variable {s} (hs : s.Valid) (T W : ℝ)
include hs

theorem tap_pulse (i : Fin 4) (j : ℕ) :
    Pulse s.hIn (2*s.HIn i) (s.tap W i j) := by
  induction j with
  | zero =>
    simpa only [tap, pow_zero, one_mul] using hs.slot_pulse i 0
  | succ j ih =>
    rw [tap_succ]
    exact pulse_offset hs.waveIn ih _

theorem hit_pulse (i : Fin 4) (a j : ℕ) :
    Pulse s.hIn (2*s.HIn i) (s.hit T W i a j) :=
  (hs.tap_pulse W i j).masked hs.waveIn (Complex.ofRealCLM.contDiff.pow a) T

theorem syn_hit (i : Fin 4) (a j : ℕ) :
    syn s.hIn (s.hit T W i a j) =
      (fun u : ℝ => ((u : ℂ)/T)^a) * syn s.hIn (s.tap W i j) := by
  have hm : ContDiff ℝ ∞ (arg^a) := Complex.ofRealCLM.contDiff.pow a
  rw [hit, (hs.tap_pulse W i j).syn_mask hs.waveIn hm]
  simp [arg]

theorem hit_step (i : Fin 4) (a j : ℕ) :
    s.hit T W i a (j+1) = offset W * s.hit T W i a j +
      ((I*s.hIn / T / W)*a) • s.hit T W i (a-1) j := by
  have hl := hs.hit_pulse T W i a j
  rw [← (hs.hit_pulse T W i a (j+1)).restore hs.waveIn,
      ← ((pulse_offset hs.waveIn hl W).add
        ((hs.hit_pulse T W i (a-1) j).smul _)).restore hs.waveIn, map_add, map_smul]
  congr 1
  have ht := (hs.tap_pulse W i j).rapid hs.waveIn
  funext u
  have hp := ((Complex.ofRealCLM.hasDerivAt (x := u)).div_const (T : ℂ)).pow a
  change HasDerivAt (fun u : ℝ => ((u : ℂ)/T)^a) (a*(u/T)^(a-1)*(1/T : ℂ)) u at hp
  rw [hs.syn_hit, Pi.mul_apply, tap_succ, syn_offset hs.waveIn ht, Pi.add_apply,
      syn_offset hs.waveIn (hl.rapid hs.waveIn), hs.syn_hit, hs.syn_hit,
      (hp.mul ((ht.syn_smooth s.hIn).differentiable (by simp) u).hasDerivAt).deriv]
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Complex.div_I]
  ring

theorem hit_base (i : Fin 4) (a : ℕ) :
    s.hit T W i a 0 = ((s.HIn i : ℂ)/T)^a • s.slot i a := by
  rw [hit, tap, pow_zero, one_mul, slot, slot,
      mask_apply, (hs.rapid i).syn_moment hs.waveIn (hs.aperIn i),
      mask_apply, ← map_smul]
  congr 1
  funext u
  have hh : (s.HIn i : ℂ) ≠ 0 := by exact_mod_cast (hs.aperIn i).ne'
  simp [arg, moment]
  rw [show (u : ℂ)/T = (s.HIn i / (T : ℂ)) * (u/(s.HIn i : ℂ)) by field_simp,
      mul_pow, mul_assoc]
  rw [mul_assoc _ (win _)]

theorem eval_run (l : List (Fin 4)) (a : Counts) (q : ℝ) :
    s.straight.eval (run (s.chords T W) l a) q =
      ∏ i, signed i (s.hit T W i (a i) (l.count i) q) := by
  induction l generalizing a with
  | nil =>
    rw [run, map_smul, hs.straight_unit, pre]
    simp only [Pi.smul_apply, Finset.prod_apply, smul_eq_mul, pow_zero,
      one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [hs.hit_base, leaf, chords]
    rw [← mul_assoc, ← mul_pow, div_mul_cancel₀]
    exact_mod_cast hs.pos.ne'
  | cons i l ih =>
    have hi := Finset.mem_univ i
    rw [run, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (s.chords T W).note = s.straight.tuning W from rfl,
        hs.straight.eval_pitch W (run_good _ _ _), ih, ih]
    let z := ∏ k ∈ Finset.univ.erase i, signed k (s.hit T W k (a k) (l.count k) q)
    have factor (b : Counts) (r : List (Fin 4)) (ha : ∀ k, k ≠ i → b k = a k)
        (hr : ∀ k, k ≠ i → r.count k = l.count k) :
        (∏ k, signed k (s.hit T W k (b k) (r.count k) q)) =
          z * signed i (s.hit T W i (b i) (r.count i) q) := by
      rw [← Finset.prod_erase_mul _ _ hi]
      congr 1
      refine Finset.prod_congr rfl (fun k hk => ?_)
      have ne := (Finset.mem_erase.mp hk).1
      rw [ha k ne, hr k ne]
    rw [factor a l (by simp) (by simp),
      factor (drop a i) l (fun k hk => by simp [drop,hk]) (by simp),
      factor a (i::l) (by simp) (fun k hk => by simp [Ne.symm hk])]
    simp [drop, hs.hit_step, chords, offset]
    ring

/-- Signature for the projection at the gate. -/
theorem eval_chord (a j : Counts) (q : ℝ) :
    s.straight.eval (playChord (s.chords T W) a j) q =
      quad fun i =>
        proj s.hIn ((fun u : ℝ => ((u : ℂ)/T)^(a i)) * syn s.hIn (s.tap W i (j i))) q := by
  rw [playChord, hs.eval_run, quad_eq]
  simp [hit, mask_apply, arg]

end Valid
end Setup

/-! ## Collection of terms -/

theorem expand {t : Finset Powers} {a : Form} (ha : a.support ⊆ t) :
    a = ∑ p ∈ t, Finsupp.single p (a p) := by
  simpa using Finsupp.sum_of_support_subset a ha Finsupp.single (by simp)

theorem Setup.Valid.expand_eval {s : Setup} (hs : s.Valid) {t : Finset Powers} {a : Form}
    (ha : a.support ⊆ t) :
    s.eval a =
      ∑ p ∈ t, s.toFrame.term p ((s.t : ℂ)^(deg p) • a p) s.f := by
  nth_rw 1 [expand ha]
  simp [hs.ev_single]

theorem Setup.expand_time (s : Setup) {t : Finset Powers} {a : Form}
    (ha : a.support ⊆ t) :
    s.time a = ∑ p ∈ t, s.cell p (a p) := by
  nth_rw 1 [expand ha]
  simp [time_single]

theorem Setup.Valid.expand_time {s : Setup} (hs : s.Valid) {t : Finset Powers} {a : Form}
    (ha : a.support ⊆ t) (u : ℝ) :
    s.time a u =
      ∑ p ∈ t, ((s.t : ℂ)^(deg p) • a p).1 (u/s.H) *
        syn s.h (s.toFrame.pulse p s.f) u := by
  rw [s.expand_time ha, Finset.sum_apply]
  simp [hs.cell_warp, warp_pre, mul_left_comm, mul_assoc]

attribute [irreducible] clocks pitches playChord times

end

/-!
# A polynomial compiler

Compiler for spectral wires, part II (Cn4–5, Co4). This is the algebraic
part of the gate-and-wire rule. Fixed discrete pattern, varying scalar
and mask data, one route and one input-channel tuple at a time.

Indexing convention: state `n` is **after** the passage numbered `n`
(0-based). Link `n` lies between passage `n` and passage `n+1`.

Data:
* `gate`: gate moments from the quartic polynomial.
* `coil`: passage projection coefficients.
* `film`: junction moments (masks, wide ones already Taylor expanded).
* Commutation scalars.

We will use:
* Polynomial dependence of everything: in particular, unit bounds and
  Lipschitz estimates will reduce to the same for the data.
* The exact leading rule. At certain principal data we get a pure matrix
  product and the mask train. This includes the first moment effect at
  one dark link.

This part involves no estimates or limiting arguments.
-/

open EAlg

abbrev Mono := Multiset (Fin 3)
abbrev Strike := Counts × Counts
/-- Time and frequency orders respectively. -/
abbrev Orders := ℕ × ℕ
abbrev Mat := Matrix SymIx SymIx ℂ

structure Pattern where
  xs : Finset Mono
  strikes : Finset Strike
  coils : Finset Orders
  films : Finset Orders
  /-- Shell exponent contributed by a link. -/
  skin : ℕ → ℕ

namespace Pattern

variable (p : Pattern)

def load (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, p.skin i

theorem load_succ (n : ℕ) : p.load (n+1) = p.skin n + p.load n := by
  rw [load, Finset.sum_range_succ, add_comm]
  rfl

end Pattern

structure Data where
  chord : Chord
  clock : ℕ → Clock
  pitch : ℕ → Pitch
  gate : Mono → Strike → Ten ℂ
  coil : ℕ → Mono → Mono → Orders → Mat
  film : ℕ → Mono → Orders → Mask

abbrev State := Mono → Ten Form

namespace Pattern

variable (p : Pattern) (d : Data)

open Classical in
/-- Sanitize, to treat polynomial dependence on a fixed type of data
while always producing valid masks. -/
def guard (n : ℕ) (m : Mask) : Mask := if OK (p.skin n) m then m else 0

theorem guard_ok (n : ℕ) (m : Mask) : OK (p.skin n) (p.guard n m) := by
  unfold guard
  split_ifs with h
  · exact h
  · exact ⟨Fit.zero, fun _ => ⟨0, (zero_smul ..).symm⟩⟩

theorem guard_good {n : ℕ} {m : Mask} (h : OK (p.skin n) m) : p.guard n m = m := ite_eq_left h

def layer (n : ℕ) (x : Mono) (t : Orders) := p.guard n (d.film n x t)

/-- Gate spatial moments in NF. -/
def launch : State := fun x i =>
  ∑ s ∈ p.strikes, d.gate x s i • playChord d.chord s.1 s.2

/-- Lens spatial moments in NF. -/
def exposeLink (n : ℕ) (f : State) : State := fun x i =>
  ∑ y ∈ p.xs, ∑ t ∈ p.films, times (p.layer d n (x+y) t)
    (clocks (d.clock (n+1)) t.1 (pitches (d.pitch n) (p.load n) t.2 (f y i)))

/-- Projection into transverse polynomial using the passage matrix. -/
def post (n : ℕ) (f : State) : State := fun b i =>
  ∑ x ∈ p.xs, ∑ t ∈ p.coils, ∑ j, d.coil n x b t i j •
    clocks (d.clock n) t.1 (pitches (d.pitch n) (p.load n) t.2 (f x j))

def state : ℕ → State
  | 0 => p.post d 0 (p.launch d)
  | n+1 => p.post d (n+1) (p.exposeLink d n (state n))

/-- General spatial moment before projection. -/
def source : ℕ → State
  | 0 => p.launch d
  | n+1 => p.exposeLink d n (p.state d n)

theorem project (n : ℕ) : p.state d n = p.post d n (p.source d n) := by cases n <;> rfl

/-! ## Polynomial dependence -/

abbrev Probe := Data → Spec1

/-- Coordinates of commutation weights. A finite family at each step. -/
inductive Tap
  | sh | raise (i : Fin 4) | lower
  | det | up | diff
  | initDet | initUp | initDiff | wrap (i : Fin 4) | cut (i : Fin 4)
  deriving Fintype

def weight (n : ℕ) : Tap → ℂ
  | .sh => (d.clock n).selfWt
  | .raise i => (d.clock n).raiseWt i
  | .lower => (d.clock n).lowerWt
  | .det => (d.pitch n).selfWt
  | .up => (d.pitch n).higherWt
  | .diff => (d.pitch n).diffWt
  | .initDet => d.chord.note.selfWt
  | .initUp => d.chord.note.higherWt
  | .initDiff => d.chord.note.diffWt
  | .wrap i => d.chord.scale i
  | .cut i => d.chord.bracket i

/-- Pick one of the two charts. -/
def side (right : Bool) (m : Mask) : Spec1 := if right then m.2 else m.1

/-- The atoms in a compilation through `last` (inclusive). -/
def atoms (last : ℕ) : Set Probe :=
  {f |
   f = (fun _ => arg) ∨
   (∃ n ≤ last, ∃ a, f = fun d _ => weight d n a) ∨
   (∃ x ∈ p.xs, ∃ s ∈ p.strikes, ∃ i, f = fun d _ => d.gate x s i) ∨
   (∃ n ≤ last, ∃ x ∈ p.xs, ∃ b ∈ p.xs, ∃ t ∈ p.coils,
      ∃ i j, f = fun d _ => d.coil n x b t i j) ∨
   (∃ n < last, ∃ x ∈ p.xs, ∃ y ∈ p.xs, ∃ t ∈ p.films, ∃ r j,
      f = fun d => iteratedDeriv j (side r (p.layer d n (x+y) t)))}

def known (last : ℕ) : RingAt Data := Subring.closure (p.atoms last)

def Compiled (last n : ℕ) (f : Data → State) : Prop :=
  ∀ x ∈ p.xs, ∀ i, Can (p.known last) (p.load n) (fun d => f d x i)

section Compiled

variable {last n : ℕ}

theorem known_arg : (fun _ => arg) ∈ p.known last :=
  Subring.subset_closure (Or.inl rfl)

theorem known_weight (h : n ≤ last) (a : Tap) :
    (fun d => weight d n a) ∈ scalars (p.known last) := by
  change (fun d _ => weight d n a) ∈ p.known last
  exact Subring.subset_closure (.inr (.inl ⟨n,h,a,rfl⟩))

theorem can_clock (h : n ≤ last) :
    CanClock (p.known last) (fun d => d.clock n) :=
  ⟨p.known_weight h .sh, fun i => p.known_weight h (.raise i), p.known_weight h .lower⟩

theorem can_pitch (h : n ≤ last) :
    CanPitch (p.known last) (fun d => d.pitch n) :=
  ⟨p.known_weight h .det, p.known_weight h .up, p.known_weight h .diff⟩

theorem can_launch : p.Compiled last 0 p.launch := by
  have w := p.known_weight (Nat.zero_le last)
  have chord : CanChord (p.known last) Data.chord :=
    ⟨p.known_arg, ⟨w .initDet, w .initUp, w .initDiff⟩, fun i => w (.wrap i), fun i => w (.cut i)⟩
  intro x hx i
  rw [show p.load 0 = 0 by simp [load]]
  unfold launch
  refine Can.sum (fun s hs => (chord.play ..).smul ?_)
  change (fun d _ => d.gate x s i) ∈ p.known last
  exact Subring.subset_closure (.inr (.inr (.inl ⟨x,hx,s,hs,i,rfl⟩)))

variable {f : Data → State}

theorem can_post (h : n ≤ last) (hf : p.Compiled last n f) :
    p.Compiled last n (fun d => p.post d n (f d)) := by
  intro b hb i
  unfold post
  refine Can.sum fun x hx => Can.sum fun t ht => Can.sum fun j _ => ?_
  refine (((hf x hx j).pitches (p.can_pitch h) p.known_arg _).clocks (p.can_clock h) _).smul ?_
  change (fun d _ => d.coil n x b t i j) ∈ p.known last
  exact Subring.subset_closure (.inr (.inr (.inr (.inl ⟨n,h,x,hx,b,hb,t,ht,i,j,rfl⟩))))

theorem can_layer (h : n < last) {x y : Mono} (hx : x ∈ p.xs) (hy : y ∈ p.xs)
    {t : Orders} (ht : t ∈ p.films) :
    CanMask (p.known last) (p.skin n) (fun d => p.layer d n (x+y) t) := by
  have ok (d) : OK _ (p.layer d n (x+y) t) := p.guard_ok ..
  have jet (r j) : (fun d => iteratedDeriv j (side r (p.layer d n (x+y) t))) ∈ p.known last :=
    Subring.subset_closure (.inr (.inr (.inr (.inr ⟨n,h,x,hx,y,hy,t,ht,r,j,rfl⟩))))
  exact ⟨ok, ⟨fun d => (ok d).smooth, jet false⟩, ⟨fun d => (ok d).smooth_out, jet true⟩⟩

theorem can_link (h : n < last) (hf : p.Compiled last n f) :
    p.Compiled last (n+1) (fun d => p.exposeLink d n (f d)) := by
  intro x hx i
  rw [load_succ]
  unfold exposeLink
  refine Can.sum fun y hy => Can.sum fun t ht => ?_
  exact Can.mul (p.can_layer h hx hy ht)
    (((hf y hy i).pitches (p.can_pitch h.le) p.known_arg _).clocks (p.can_clock h) _)

theorem can_state (h : n ≤ last) :
    p.Compiled last n (fun d => p.state d n) := by
  induction n with
  | zero => exact p.can_post h p.can_launch
  | succ n ih => exact p.can_post h (p.can_link h (ih (Nat.le_of_succ_le h)))

theorem can_source (h : n ≤ last) :
    p.Compiled last n (fun d => p.source d n) := by
  cases n with
  | zero => exact p.can_launch
  | succ n => exact p.can_link h (p.can_state (Nat.le_of_succ_le h))

end Compiled

/-! ## Principal data -/

open scoped Matrix

/--
Per-link data at principal order.

The mask train (and any charge) is factored off as `paint`.
Thus `tau` is typically the delta at zero (with ordinary zeroth
moments included in `paint`).
-/
structure Tint where
  source : Ten ℂ
  paint : ℕ → Mask
  tau : ℕ → Mono → ℂ

def bar (r : Tint) (n : ℕ) := ∏ i ∈ Finset.range n, r.paint i

/-- Conditions of exact reduction to matrix dynamics with link data `r`.
We ask the layer equation only on monomials actually used. -/
structure Centered (last : ℕ) (r : Tint) : Prop where
  zero_mem : 0 ∈ p.xs
  strike_mem : 0 ∈ p.strikes
  coil_mem : 0 ∈ p.coils
  film_mem : 0 ∈ p.films
  chord : d.chord = 0
  clock (n : ℕ) : d.clock n = 0
  pitch (n : ℕ) : d.pitch n = 0
  gate : ∀ x ∈ p.xs, d.gate x 0 = if x = 0 then r.source else 0
  layer : ∀ n < last, ∀ x ∈ p.xs, ∀ y ∈ p.xs,
    p.layer d n (x+y) 0 = r.tau n (x+y) • r.paint n

def block (n : ℕ) (x b : Mono) : Mat := d.coil n x b 0

def front (r : Tint) : ℕ → Mono → Ten ℂ
  | 0, b => block d 0 0 b *ᵥ r.source
  | n+1, b => ∑ x ∈ p.xs, block d (n+1) x b *ᵥ ∑ y ∈ p.xs, r.tau n (x+y) • front r n y

def dot (r : Tint) (n : ℕ) : Form := Finsupp.single 0 (bar r n)

namespace Centered

variable {p d} {r : Tint} {last : ℕ}

private theorem blend (r : Tint) (n : ℕ) (c z : ℂ) :
    times (c • r.paint n) (z • dot r n) = (c * z) • dot r (n+1) := by
  simp [times, dot, bar, Finset.prod_range_succ, Finsupp.smul_single, smul_smul]
  rw [mul_comm (r.paint n)]

private theorem flat (k : ℕ) (t : Orders) (a : Form) :
    clocks 0 t.1 (pitches 0 k t.2 a) = if t = 0 then a else 0 := by
  simp [clocks_none, pitches_none, Prod.ext_iff, ← ite_and]

variable (h : p.Centered d last r)
include h

theorem launch {x : Mono} (hx : x ∈ p.xs) (i) :
    p.launch d x i = (if x = 0 then r.source else 0 : Ten ℂ) i • dot r 0 := by
  rw [Pattern.launch, Finset.sum_eq_single_of_mem 0 h.strike_mem]
  · simp [h.gate _ hx, h.chord, chord_none, dot, bar]
  · intro s _ hs
    have : ¬ (s.1 = 0 ∧ s.2 = 0) := fun e => hs (Prod.ext e.1 e.2)
    rw [h.chord, chord_none, ite_eq_right this, smul_zero]

theorem post (n : ℕ) (f : State) (g : Mono → Ten ℂ)
    (hfg : ∀ x ∈ p.xs, ∀ i, f x i = g x i • dot r n) (b i) :
    p.post d n f b i = (∑ x ∈ p.xs, block d n x b *ᵥ g x) i • dot r n := by
  rw [Pattern.post, Finset.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [h.clock, h.pitch, flat]
  rw [Finset.sum_eq_single_of_mem 0 h.coil_mem]
  · simp only [↓reduceIte, hfg x hx, smul_smul, ← Finset.sum_smul]
    rfl
  · intro t _ ht
    simp [ht]

theorem result (n : ℕ) (hn : n ≤ last) (b i) :
    p.state d n b i = p.front d r n b i • dot r n := by
  induction n generalizing b i with
  | zero =>
    rw [state, h.post _ _ (fun x => if x = 0 then r.source else 0)
      (fun _ hx => h.launch hx), front, Finset.sum_eq_single_of_mem 0 h.zero_mem]
    · rw [ite_eq_left rfl]
    · intro x _ hx
      simp [hx]
  | succ n ih =>
    rw [state, front]
    refine h.post _ _ _ (fun x hx j => ?_) b i
    rw [exposeLink, Finset.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [h.clock, h.pitch, flat]
    rw [Finset.sum_eq_single_of_mem 0 h.film_mem]
    · rw [ite_eq_left rfl, h.layer n hn x hx y hy, ih (Nat.le_of_succ_le hn)]
      exact blend ..
    · intro t _ ht
      simp [ht, times]

end Centered

/-! ### Matrix dynamics with one dark link -/

/-- Delta at zero. -/
def clear (x : Mono) : ℂ := if x = 0 then 1 else 0

/-- First transverse coordinate (index 0 is time). -/
def spot : Mono := {1}

def shaded (z w : ℂ) (x : Mono) : ℂ :=
  (if x = 0 then z else 0) + (if x = spot then w else 0)

/-- Apply matrices in order of increasing time. -/
def push (M : ℕ → Mat) (v : Ten ℂ) : ℕ → Ten ℂ
  | 0 => v
  | n+1 => M n *ᵥ push M v n

def plain (n : ℕ) := block d n 0 0

/-- Through a dark link. Last two matrices composed in time order,
with the pair derivative included. -/
def pair (k : ℕ) (z w : ℂ) : Mat :=
  z • (plain d (k+1) * plain d k) +
    w • (block d (k+1) spot 0 * plain d k + plain d (k+1) * block d k 0 spot)

def merged (k : ℕ) (z w : ℂ) (n : ℕ) : Mat :=
  if n = k then pair d k z w else if n = k+1 then 1 else plain d n

private theorem root (F : Mono → Mat) (v : Ten ℂ) (s : Mono) (hs : s ∈ p.xs) :
    ∑ x ∈ p.xs, F x *ᵥ (if x = s then v else 0) = F s *ᵥ v := by
  rw [Finset.sum_eq_single_of_mem s hs, ite_eq_left rfl]
  intro x _ h
  simp [h]

section Front

variable {p} {r : Tint} (hz : 0 ∈ p.xs)
include hz

theorem step_clear {n : ℕ} (ht : r.tau n = clear) (b : Mono) :
    p.front d r (n+1) b = block d (n+1) 0 b *ᵥ p.front d r n 0 := by
  rw [front, ht, ← p.root (fun x => block d (n+1) x b) _ 0 hz]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp [clear, and_comm (a := x = 0), ite_and, ite_smul, hz]

theorem front_plain (n : ℕ) (ht : ∀ i < n, r.tau i = clear) (M : ℕ → Mat)
    (hM : ∀ i < n, plain d i = M i) (b : Mono) :
    p.front d r n b = block d n 0 b *ᵥ push M r.source n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [step_clear d hz (ht _ (by omega)),
      ih (fun _ hi => ht _ (by omega)) (fun _ hi => hM _ (by omega)), push, ← hM n (by omega)]
    rfl

variable {k : ℕ} {z w : ℂ} (hs : spot ∈ p.xs)
include hs

omit hz hs in
private theorem split_shade (x y : Mono) :
    shaded z w (x+y) =
      (if y = 0 then if x = 0 then z else 0 else 0) +
        ((if y = 0 then if x = spot then w else 0 else 0) +
         (if y = spot then if x = 0 then w else 0 else 0)) := by
  have hn : (0 : Mono) ≠ spot := by simp [spot]
  by_cases hy : y = 0
  · simp [shaded, hy, hn]
  by_cases hx : x = 0
  · simp [shaded, hx, hy]
  have ne : x + y ≠ spot := by
    intro h
    have := congrArg Multiset.card h
    simp [spot] at this
    rw [← Multiset.card_eq_zero] at hx hy
    omega
  simp [shaded, ne, hx, hy]

theorem step_shaded (v : Ten ℂ)
    (prev : ∀ b, p.front d r k b = block d k 0 b *ᵥ v)
    (ht : r.tau k = shaded z w) :
    p.front d r (k+1) 0 = pair d k z w *ᵥ v := by
  rw [front, ht]
  simp only [split_shade, prev, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', hz, hs, ↓reduceIte, Matrix.mulVec_add]
  simp only [p.root _ _ _ hz, p.root _ _ _ hs]
  simp only [pair, plain, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, smul_add]

theorem front_shaded (last : ℕ) (hk : k < last)
    (hc : ∀ i < last, i ≠ k → r.tau i = clear)
    (ht : r.tau k = shaded z w) :
    p.front d r last 0 = push (merged d k z w) r.source (last+1) := by
  let M := merged d k z w
  change _ = push M _ _
  induction last, hk using Nat.le_induction with
  | base =>
    rw [push, push, show M (k+1) = 1 by simp [M,merged], Matrix.one_mulVec,
        show M k = pair d k z w by simp [M,merged]]
    apply step_shaded d hz hs _ _ ht
    apply front_plain d hz k (fun _ hi => hc _ (by omega) hi.ne)
    intro i hi
    simp [M, merged, hi.ne, show i ≠ k+1 by omega]
  | succ i hi ih =>
    rw [push, step_clear d hz (hc i (by omega) (by omega)), ih (fun _ h => hc _ (by omega))]
    rw [show M (i+1) = plain d (i+1) by
      simp [M, merged, show i+1 ≠ k from by omega, show i ≠ k from by omega]]
    rfl

end Front

variable {p d} {r : Tint} {last : ℕ}

theorem Centered.clear_result (h : p.Centered d last r)
    (ht : ∀ i < last, r.tau i = clear) (j) :
    p.state d last 0 j = push (plain d) r.source (last+1) j • dot r last := by
  rw [h.result last le_rfl, front_plain d h.zero_mem last ht (plain d) (fun _ _ => rfl)]
  rfl

theorem Centered.shaded_result (h : p.Centered d last r)
    (hs : spot ∈ p.xs) {k : ℕ} {z w : ℂ} (hk : k < last)
    (hc : ∀ i < last, i ≠ k → r.tau i = clear)
    (ht : r.tau k = shaded z w) (j) :
    p.state d last 0 j = push (merged d k z w) r.source (last+1) j • dot r last := by
  rw [h.result last le_rfl, front_shaded d h.zero_mem hs last hk hc ht]

/-! ## Exact evaluations -/

section Exact

variable (p d)

theorem state_good (n : ℕ) {x : Mono} (hx : x ∈ p.xs) (i) :
    Good (p.load n) (p.state d n x i) :=
  (p.can_state le_rfl x hx i).good d

theorem source_good (n : ℕ) {x : Mono} (hx : x ∈ p.xs) (i) :
    Good (p.load n) (p.source d n x i) :=
  (p.can_source le_rfl x hx i).good d

variable {s : Setup}

theorem eval_launch (hs : s.Valid) {T W : ℝ}
    (hc : d.chord = s.chords T W) (x i q) :
    s.straight.eval (p.source d 0 x i) q =
      ∑ z ∈ p.strikes, d.gate x z i * quad (fun j =>
        proj s.hIn ((fun u : ℝ => ((u : ℂ)/T)^(z.1 j)) *
          syn s.hIn (s.tap W j (z.2 j))) q) := by
  simp [source, launch, hc, hs.eval_chord]

/-- New setup, old setup, and the reading label. -/
def shiftOK (n : ℕ) (s r : Setup) (v u : ℝ) : Prop :=
  (r = s ∧ v = u) ∨ (r = s.straight ∧ v = s.label u ∧ p.load n = 0)

private theorem time_pitches (hs : s.Valid) {n : ℕ} {r : Setup} {v u : ℝ}
    (shift : p.shiftOK n s r v u) {a : Form} (ha : Good (p.load n) a)
    (W : ℝ) (j : ℕ) :
    s.time (pitches (r.tuning W) (p.load n) j a) u =
      syn r.h (offset W ^ j * r.eval a) v := by
  have hr : r.Valid := shift.elim (fun h => h.1.symm ▸ hs) (fun h => h.1.symm ▸ hs.straight)
  rw [show offset W ^ j * r.eval a = r.eval (pitches (r.tuning W) (p.load n) j a) from
    funext fun q => (hr.eval_pitches ha j W q).symm]
  have hg := ha.pitches (r.tuning W) j
  rw [hr.syn_eval hg]
  rcases shift with ⟨rfl,rfl⟩ | ⟨rfl,rfl,h0⟩
  · rfl
  · rw [h0] at hg ⊢
    exact (s.time_straight hg _).symm

theorem time_link (hs : s.Valid) {n : ℕ} {r : Setup} {v u T W : ℝ}
    (shift : p.shiftOK n s r v u) (hc : d.clock (n+1) = s.tempo T)
    (hp : d.pitch n = r.tuning W) (x i) :
    s.time (p.source d (n+1) x i) u =
      ∑ y ∈ p.xs, ∑ t ∈ p.films,
        ((u : ℂ)/T)^t.1 * (p.layer d n (x+y) t).1 (u/s.H) *
          syn r.h (offset W ^ t.2 * r.eval (p.state d n y i)) v := by
  simp only [source, exposeLink, map_sum, Finset.sum_apply, Setup.time_mul,
    hc, hp, hs.time_clocks]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun t _ => ?_
  rw [time_pitches p hs shift (p.state_good d n hy i), ← mul_assoc]
  rw [mul_comm _ (((u : ℂ)/T)^t.1)]

theorem time_state (hs : s.Valid) {n : ℕ} {T W : ℝ}
    (hc : d.clock n = s.tempo T) (hp : d.pitch n = s.tuning W)
    (b i v) :
    s.time (p.state d n b i) v =
      ∑ x ∈ p.xs, ∑ t ∈ p.coils, ∑ j,
        d.coil n x b t i j *
          (((v : ℂ)/T)^t.1 *
            syn s.h (offset W ^ t.2 * s.eval (p.source d n x j)) v) := by
  rw [project, post]
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    hc, hp, hs.time_clocks]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [p.time_pitches hs (.inl ⟨rfl,rfl⟩) (p.source_good d n hx j)]

end Exact

attribute [irreducible] state source

end Pattern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.NF
