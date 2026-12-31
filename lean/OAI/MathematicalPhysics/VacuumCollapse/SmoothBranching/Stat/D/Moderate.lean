module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LinePoly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Defs

/-!
# The moderate error interface on the cylinder

V.D7–9. Between the construction of statistical waves and the final
iteration to solve the nonlinear equation, we isolate what is needed of
those waves to control the moderate-frequency part of the error.
`Allowed` parametrizes the low to moderately high input corrections;
`Yield` records success of the wave construction, with a test by any
of a class of penalties certifying that the error (including mean stress
cancellations) has small size. The iteration uses a penalty based on
splitting the error and estimating in gauges for forcing and metric.

Included first is a finite interpolation device used to control
derivatives in auxiliary parameters by values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

section Stable

variable {E : Hy (Type*)} {F : Hy (Type*)}
    [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]

/-- Stability under bounded linear combinations, sufficient to
interpolate polynomial curves of standard degree. -/
structure Stable (b : Budget) (P : Family E → Prop) : Prop where
  zero : P 0
  congr {x y : Family E} : P x → Ev (x = y) → P y
  add {x y : Family E} : P x → P y → P (x + y)
  smul {a : Hy ℝ} {x : Family E} : a ≲[b] 1 → P x → P (a • x)

namespace Stable

variable {b : Budget} {P : Family E → Prop} {x y : Family E} (h : Stable b P)
include h

theorem const_smul (a : ℝ) (hx : P x) : P (a • x) :=
  h.smul (b.bound_one.mpr (b.const _)) hx

theorem neg (hx : P x) : P (-x) := by
  simpa only [neg_one_smul] using h.const_smul (-1) hx

theorem sub (hx : P x) (hy : P y) : P (x - y) := by
  simpa only [sub_eq_add_neg] using h.add hx (h.neg hy)

theorem sum {ι : Type*} {s : Finset ι} {f : Family (ι → E)}
    (hf : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact h.add (hf _ (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

variable {f : Family (ℝ → E)} {n : ℕ}

theorem coeff (hf : Ev (Curve n f)) (hp : ∀ t : ℝ, P (f t)) (k : ℕ) :
    P (Curve.coeff k f) :=
  h.congr (h.sum fun _ _ => h.const_smul _ (hp _))
    (hf.mono fun hi => (hi.interp (Curve.grid_injective n) k).symm)

theorem linDiff {g : Family (F → E)} {x y : Family F} (hg : Ev (LinePoly n g))
    (hp : ∀ t : ℝ, P (g (x + t • y))) :
    P (SmoothBranching.linDiff g x y) :=
  h.coeff (hg.mono fun hi => hi.line x y) hp 1

theorem eval {a : Hy ℝ} (hf : Ev (Curve n f)) (hp : ∀ t : ℝ, P (f t))
    (ha : a ≲[b] 1) : P (f a) := by
  refine h.congr ?_ (hf.mono fun hi => (hi.eval a).symm)
  exact h.sum fun j _ => h.smul (by simpa only [one_pow] using ha.pow j.val) (h.coeff hf hp j)

theorem step {a : Hy ℝ} (hf : Ev (Curve n f)) (hp : ∀ t : ℝ, P (f t))
    (ha : a ≲[b] 1) :
    ∃ x : Family E, P x ∧ Ev (f a = f 0 + a • x) := by
  refine ⟨_, h.sum (s := Finset.univ) fun (j : Fin n) _ =>
    h.smul (by simpa only [one_pow] using ha.pow j.val)
      (h.coeff hf hp (j.val + 1)), ?_⟩
  refine hf.mono fun hi => ?_
  conv_lhs => rw [hi.eval a]
  rw [Fin.sum_univ_succ, Fin.val_zero, hi.coeff_zero, pow_zero, one_smul, Finset.smul_sum]
  simp only [Fin.val_succ, pow_succ', mul_smul]

theorem slope {a : Hy ℝ} (hf : Ev (Curve n f)) (hp : ∀ t : ℝ, P (f t))
    (ha : a ≲[b] 1) :
    P (a⁻¹ • (f a - f 0)) := by
  by_cases e : Ev (a = 0)
  · exact h.congr h.zero (e.mono fun e => by rw [e, sub_self, smul_zero])
  obtain ⟨x, hx, hf⟩ := h.step hf hp ha
  refine h.congr hx ?_
  filter_upwards [ev_not.mpr e, hf] with _ e hf
  rw [hf, add_sub_cancel_left, inv_smul_smul₀ e]

end Stable

theorem stable_gbound {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    {p : Family (Gauge E)} (hp : EvValid p) (r : Hy ℝ) :
    Stable b (fun x => GBound R p x r) where
  zero := hp.zero
  congr := GBound.congr
  add := hp.add
  smul ha hx := by simpa only [one_mul] using hp.smul ha hx

end Stable

/-! ## Input and residue -/

/-- Macro gas stress with its linear response to a low variation. -/
def mist (d : Core) (w : Tensor) (H : Launch) : Tensor :=
  Gas.stressSeed d.1 + Gas.dStressSeed d.1 (w, H)

def fog (N ag : ℝ) (d : Core) (p : Parts) : Tensor :=
  mist d (Parts.lo N ag p) p.2

/-- Moderate residual. Here `p` supplies the metric and launch corrections in
the allotted range; `x` is the candidate statistical wave. Higher-order terms
will be treated as errors when compared with the full nonlinear equation. -/
def residue (N ag : ℝ) (d : Core) (p : Parts) (x : Tensor) : Tensor :=
  let h := Parts.v N p + x
  fog N ag d p + lhs d x + quadOp d h h + cubicOp d h h h

variable [Freq]
local notation "N" => Freq.N

/-- Requirements on a metric correction slot of frequency q (a dyadic
frequency in the input array). -/
structure Slot (d : Hy Core) (δ : ℝ) (q : Hy ℝ) (v : Hy Tensor) : Prop where
  bundle : CBundle True q v
  slice : CSlice subpow v (radius N δ * q ^ (-1 - sExp))
  eqn : CSlice subpow (lhs d v) (radius N δ * q ^ dExp)

/-- Requirements on the moderate-frequency input corrections, through cutoff `B`. -/
structure Allowed (d : Hy Core) (δ : ℝ) (B : Hy ℝ) (p : Hy Parts) : Prop where
  launch : LightCost subpow p.2 (radius N δ)
  slot ⦃i : Hy ℕ⦄ : Ev (i ∈ blocks N) → Slot d δ (dyFreq i) (p.1 i)
  stop : Ev (∀ i, B < dyFreq i → p.1 i = 0)

theorem Allowed.mono {d : Hy Core} {δ : ℝ} {B B' : Hy ℝ} {p : Hy Parts}
    (hp : Allowed d δ B p) (h : Ev (B ≤ B')) :
    Allowed d δ B' p where
  launch := hp.launch
  slot := hp.slot
  stop := by
    filter_upwards [hp.stop, h] with _ hp h i hi using hp i (h.trans_lt hi)

theorem Allowed.top {d : Hy Core} {δ : ℝ} {B : Hy ℝ} {p : Hy Parts}
    (hp : Allowed d δ B p) (h : SlotCut δ B) :
    Allowed d δ (topFreq N δ) p :=
  hp.mono (h.mono And.right)

/-! ## Penalty -/

/-- A notion of cost for residual fields, allowing subpower losses. It
accepts direct estimates and estimates by splitting (“packet”). Requiring
a field to pass at a given cost for every such penalty allows us to track
the estimates without choosing a specific splitting at this stage. -/
structure Penalty (d : Hy Core) (B : Hy ℝ) where
  Cost (f : Hy Tensor) (A : Hy ℝ) : Prop
  zero {A : Hy ℝ} : Cost 0 A
  congr {f g : Hy Tensor} {A : Hy ℝ} : Cost f A → Ev (f = g) → Cost g A
  add {f g : Hy Tensor} {A : Hy ℝ} : Cost f A → Cost g A → Cost (f + g) A
  trans {f : Hy Tensor} {A A' : Hy ℝ} : Cost f A → A ≲ₛ A' → Cost f A'
  smul {f : Hy Tensor} {a c A : Hy ℝ} : a ≲ₛ c → Cost f A → Cost (a • f) (c * A)
  sum {I : Hy Type} [Micro.Testable I] {s : Family (Finset I)} {f : Family (I → Tensor)}
      {A : Hy ℝ} :
    ↑s.card ≲ₛ 1 → (∀ i : Family I, Ev (i ∈ s) → Cost (f i) A) → Cost (∑ i ∈ s, f i) A
  direct {q A : Hy ℝ} {f : Hy Tensor} :
    Scale q → q ≲ₛ B → Tame A → CLow q f → CSlice subpow f (A * q ^ (-sExp)) → Cost f A
  gradient {A : Hy ℝ} {f : Hy Tensor} :
    Tame A → CLow N f → CSlice subpow f A →
      (∀ i : Fin 4, CSlice subpow (Cyl.rpd i f) A) → Cost f A
  packet {q A : Hy ℝ} {f b : Hy Tensor} :
    High q → q ≲ₛ B → Tame A →
    CPacket q f → CSlice subpow f (A * q ^ dExp) →
    CLow q b → CSlice subpow b (A * q ^ (-1 - sExp)) →
    CLow q (f - lhs d b) → CSlice subpow (f - lhs d b) (A * q ^ (-sExp)) →
    Cost f A

namespace Penalty

variable {d : Hy Core} {B : Hy ℝ} (π : Penalty d B) {A : Hy ℝ} {f g : Hy Tensor}

theorem stable (A : Hy ℝ) : Stable subpow (fun f => π.Cost f A) where
  zero := π.zero
  congr := π.congr
  add := π.add
  smul ha hx := by simpa only [one_mul] using π.smul ha hx

theorem neg (h : π.Cost f A) : π.Cost (-f) A := (π.stable A).neg h

theorem sub (hf : π.Cost f A) (hg : π.Cost g A) : π.Cost (f - g) A :=
  (π.stable A).sub hf hg

theorem const_smul (a : ℝ) (hf : π.Cost f A) : π.Cost (a • f) A :=
  (π.stable A).const_smul a hf

/-- If values (relative to some baseline f) along a line through `x`, with an amplified
tangent `y'`, pass at cost A, then the derivative on `y = a • y'` saves the same factor `a`. -/
theorem linDiff {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {g : Family (E → Tensor)} {x y y' : Family E} {a : Hy ℝ} {n : ℕ}
    (hg : Ev (LinePoly n g))
    (hc : ∀ t : ℝ, π.Cost (g (x + t • y') - f) A)
    (hy : Ev (y = a • y')) :
    π.Cost (SmoothBranching.linDiff g x y) (a * A) := by
  have hc' := (π.stable A).linDiff (g := fun z => g z + -f)
    (hg.mono fun hi => hi.add (.const _))
    (by simpa only [sub_eq_add_neg] using hc)
  refine π.congr (π.smul (.refl _) hc') ?_
  filter_upwards [hg, hy] with _ hg hy
  rw [hy, hg.diff_smul, linDiff_add, linDiff_const, add_zero]

/-- Secant version of `linDiff`. -/
theorem step {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {g : Family (E → Tensor)} {x y y' : Family E} {a : Hy ℝ} {n : ℕ}
    (hg : Ev (LinePoly n g))
    (hc : ∀ t : ℝ, π.Cost (g (x + t • y') - f) A)
    (hy : Ev (y = a • y')) (ha : a ≲ₛ 1) :
    π.Cost (g (x + y) - g x) (a * A) := by
  obtain ⟨w, hw, e⟩ := (π.stable A).step (hg.mono fun hi => (hi.sub (.const _)).line x y') hc ha
  refine π.congr (π.smul (.refl _) hw) ?_
  filter_upwards [e, hy] with _ e hy
  rw [hy]
  rw [zero_smul, add_zero] at e
  rw [← sub_sub_sub_cancel_right _ _ f, e, add_sub_cancel_left]

end Penalty

/-! ## Successful waves -/

/-- Estimates at a single input and a single realization. Here `x` is the
whole statistical wave, `A` its leading wave on this correction input,
`A₀` the leading wave at zero input. -/
structure Yield (d : Hy Core) (ag δ : ℝ) (B : Hy ℝ) (p : Hy Parts)
    (x A A₀ : Hy Tensor) : Prop where
  packet : CPacket N A
  amplitude : CNice subpow N N⁻¹ A
  eqn : CNice subpow N 1 (lhs d A)
  rest : CNice subpow N (N ^ (-1.6 : ℝ)) (x - A)
  jump : CNice subpow N (N ^ (-1 - δ / 2)) (A - A₀)
  pass : CLow N (fog N ag d p) → ∀ π : Penalty d B,
    π.Cost (residue N ag d p x) (radius N δ * N ^ (-δ / 2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
