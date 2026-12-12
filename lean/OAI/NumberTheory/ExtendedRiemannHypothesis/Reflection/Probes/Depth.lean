module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra

/-!
# Depth calculus for radial probes

Interface to the depth rules of ERH, ch. 14 (radial probes),
Definition `t:probe-def`. We expose an *algebra model* rather than a
derivation language:

* Splitting is internal to this algebra; no need to keep track of
  successive algebra extensions.
* We require splits only of genuine signals. This suffices here.
* A depth bound passed to the API can be an arbitrary function (not
  necessarily PL or nonnegative). In the semantics we implement,
  realizing `Has x f` to precision ε uses a PL witness dominating
  `f` and 0 up to ε (or the realized signal is zero). This
  allows, e.g., using crude, discontinuous lower bounds in the infimal
  convolution rule.

See the probe-cost interface and its implementation for how this is tied
to actual pressure and finite priced tensors.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

/-- A depth model on signals over labels `E`, for prime `q`. The rules
are all lower bounds for depth. `v.mono h` / `v.add w` etc. are available
for `v`, `w` proofs of `Has`. Note `mul`, `pow` are hypotheses here: they
need not be obvious from the algebraic structure. -/
structure Depth (q : ℕ) (E : Type) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra (ZMod q) A]
  [nontrivial : Nontrivial A]
  /-- Interpret a genuine signal in this model. -/
  ι : (E → ZMod q) →ₐ[ZMod q] A
  /-- `Has x f`: signal `x` has depth at least `f`. -/
  Has : A → (Plane → ℝ) → Prop
  zero (f) : Has 0 f
  bottom (x) : Has x 0
  mono {x f g} : Has x f → (∀ P, g P ≤ f P) → Has x g
  sup {x f g} : Has x f → Has x g → Has x (fun P ↦ max (f P) (g P))
  add {x y f g} : Has x f → Has y g → Has (x + y) (fun P ↦ min (f P) (g P))
  smul {x f} : Has x f → ∀ c : ZMod q, Has (c • x) f
  mul {x y f g h} : Has x f → Has y g →
    (∀ U V, h (U + V) ≤ f U + g V) → Has (x * y) h
  pow {x f} : Has x f → ∀ j : ℕ, Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
  /-- Split a genuine signal adding two PL penalties to its current depth,
  so long as at each point at least one penalty is nonpositive. -/
  split {x f} : Has (ι x) f → ∀ g h : PL, (∀ P, min (g P) (h P) ≤ 0) →
    ∃ y, Has y (fun P ↦ f P + g P) ∧ Has (ι x - y) (fun P ↦ f P + h P)

namespace Depth

attribute [instance] ring algebra nontrivial

variable {q : ℕ} {E : Type} {d : Depth q E}

instance [Fact q.Prime] : CharP d.A q :=
  charP_of_injective_algebraMap (algebraMap (ZMod q) d.A).injective q

variable {x y : d.A} {f g h : Plane → ℝ}

namespace Has

theorem mono (v : d.Has x f) (h : ∀ P, g P ≤ f P) : d.Has x g := d.mono v h

theorem sup (v : d.Has x f) (w : d.Has x g) : d.Has x (fun P ↦ max (f P) (g P)) := d.sup v w

theorem nonneg (v : d.Has x f) : d.Has x (fun P ↦ max (f P) 0) := v.sup (d.bottom _)

theorem add (v : d.Has x f) (w : d.Has y g) : d.Has (x + y) (fun P ↦ min (f P) (g P)) :=
  d.add v w

theorem add_same (v : d.Has x f) (w : d.Has y f) : d.Has (x + y) f := by
  simpa only [min_self] using v.add w

theorem smul (v : d.Has x f) (c : ZMod q) : d.Has (c • x) f := d.smul v c

theorem neg (v : d.Has x f) : d.Has (-x) f := by simpa using v.smul (-1)

theorem sub (v : d.Has x f) (w : d.Has y g) : d.Has (x - y) (fun P ↦ min (f P) (g P)) := by
  simpa only [sub_eq_add_neg] using v.add w.neg

theorem sub_same (v : d.Has x f) (w : d.Has y f) : d.Has (x - y) f := by
  simpa only [min_self] using v.sub w

theorem mul (v : d.Has x f) (w : d.Has y g)
    (b : ∀ U V, h (U + V) ≤ f U + g V) : d.Has (x * y) h := d.mul v w b

theorem pow (v : d.Has x f) (j : ℕ) :
    d.Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := d.pow v j

end Has

theorem sum {i : Type*} {s : Finset i} {x : i → d.A}
    (h : ∀ a ∈ s, d.Has (x a) f) : d.Has (∑ a ∈ s, x a) f :=
  Finset.sum_induction x (d.Has · f) (fun _ _ ↦ Has.add_same) (d.zero f) h

/-- Combine finitely many lower bounds on one signal. -/
theorem cover_finset {i : Type*} {s : Finset i} {g : i → Plane → ℝ}
    (h : ∀ a ∈ s, d.Has x (g a))
    (hbound : ∀ P, 0 < f P → ∃ a ∈ s, f P ≤ g a P) : d.Has x f := by
  have : Nonempty {v // d.Has x v} := ⟨⟨_, d.bottom x⟩⟩
  have dir : Directed (· ≤ ·) (fun v : {v // d.Has x v} ↦ v.val) :=
    fun v w ↦ ⟨⟨_, v.2.sup w.2⟩, le_sup_left, le_sup_right⟩
  obtain ⟨v, hv⟩ := dir.finite_le (fun a : s ↦ ⟨_, h _ a.2⟩)
  refine v.2.nonneg.mono fun P ↦ ?_
  rcases le_or_gt (f P) 0 with hf | hf
  · exact le_max_of_le_right hf
  · obtain ⟨a, ha, hga⟩ := hbound P hf
    exact le_max_of_le_left (hga.trans (hv ⟨a, ha⟩ P))

end Depth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
