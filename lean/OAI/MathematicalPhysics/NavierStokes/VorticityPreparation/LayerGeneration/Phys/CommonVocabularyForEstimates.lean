module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
import OAI.Analysis.Calculus.JointSpatial.Calculus
import OAI.Analysis.Fourier.RectangularTorus.Lattice


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Phys

/-- The current time interval, typically one piece of the construction. -/
structure Segment where
  a : ℝ
  b : ℝ

namespace Segment

def I (s : Segment) := Icc s.a s.b

def stop (s : Segment) (t : ℝ) : Segment := ⟨s.a, t⟩

structure Good (s : Segment) : Prop where
  lo : 0 ≤ s.a
  le : s.a ≤ s.b
  hi : s.b ≤ 1

end Segment

/-!
## Three impulse passengers

Through the purification and fast motion. We keep each evolution
global in space, and have a choice of impulse gauges (Lie/Cartan).
Either way the curl solves vorticity transport-diffusion by the full
drift. This allows us to assign pieces to different charts without
having to prove that the diffusion stays in the chart. A parting or
regrouping of passengers doesn't change the total vorticity.
-/

/-- Time-dependent vector field (physical coordinates). -/
abbrev VF (K : Type) := ℝ → R3 → V 3 K

/-- Single passenger with vorticity. -/
structure Cargo (K : Type) where
  m : VF K
  w : VF K

/-- Group active, spectator, pilot together. -/
structure Stack (K : Type) where
  A : Cargo K
  S : Cargo K
  P : Cargo K

section
variable {K : Type} [RCLike K]

def Stack.m (s : Stack K) := s.A.m + s.S.m + s.P.m
def Stack.w (s : Stack K) := s.A.w + s.S.w + s.P.w
def Stack.total (s : Stack K) : Cargo K := ⟨s.m, s.w⟩

namespace Cargo

variable (c : Cargo K)

/-- Velocity induced at BS length `L` (typically also the period). -/
def u (L : ℝ) : VF K := fun t => biotSavart L (c.w t)

structure Reg (k : ℕ) (L : ℝ) (I : Set ℝ) : Prop where
  m : CxPer k L c.m I
  w : CxPer k L c.w I
  curl_eq : ∀ t ∈ I, curl (c.m t) = c.w t

/-- Homogeneous impulse equation for the full drift. -/
structure Lie (ν : K) (v : VF K) (I : Set ℝ) : Prop where
  m : Impulses (fun _ => ν) v 0 c.m I
  w : VorticityEquation (fun _ => ν) v 0 c.w I

/-- Remove the self-velocity from the Lie derivative; retain its
Cartan response. Useful for stability in strong stretching. -/
structure Cartan (ν : K) (v : VF K) (L : ℝ) (I : Set ℝ) : Prop where
  m : Impulses (fun _ => ν) (v - c.u L) (fun t x => cross (c.u L t x) (c.w t x)) c.m I
  w : VorticityEquation (fun _ => ν) v 0 c.w I

def Box (t : ℝ) (x : R3) (M W : ℝ) : Prop :=
  ‖c.m t x‖ ≤ M ∧ ‖c.w t x‖ ≤ W

def High (t : ℝ) (k : ℕ) (M : ℝ) : Prop :=
  bcNorm k (c.m t) ≤ M ∧ bcNorm k (c.w t) ≤ M

end Cargo

namespace Stack

variable (s : Stack K)

structure Reg (k : ℕ) (L : ℝ) (I : Set ℝ) : Prop where
  A : s.A.Reg k L I
  S : s.S.Reg k L I
  P : s.P.Reg k L I

structure Low (t : ℝ) (M : ℝ) : Prop where
  A (x) : s.A.Box t x M M
  S (x) : s.S.Box t x M M
  P (x) : s.P.Box t x M M

structure High (t : ℝ) (k : ℕ) (M : ℝ) : Prop where
  A : s.A.High t k M
  S : s.S.High t k M
  P : s.P.High t k M

end Stack
end

/-!
## Continuity bookkeeping for bootstrap arguments

Prove improved bounds on prefixes on which weaker bounds are known.
To bootstrap need the improved bounds to imply the weaker ones
"with buffer". Topological formulation to automate the continuity
step when the bounds are complicated.
-/

open Filter Topology
variable {X : Type*} [TopologicalSpace X]

/-- Closure of `P` contained in interior of `Q`, all relative to `I`. -/
def Buffer (I : Set X) (P Q : X → Prop) : Prop :=
  ∀ x ∈ I, (∃ᶠ y in 𝓝[I] x, P y) → ∀ᶠ y in 𝓝[I] x, Q y

namespace Buffer

variable {I : Set X} {P Q P' Q' : X → Prop}

lemma self (h : Buffer I P Q) {x} (hx : x ∈ I) (hp : P x) : Q x :=
  (h x hx (fun he => he.self_of_nhdsWithin hx hp)).self_of_nhdsWithin hx

lemma and (h : Buffer I P Q) (h' : Buffer I P' Q') :
    Buffer I (fun x => P x ∧ P' x) (fun x => Q x ∧ Q' x) :=
  fun x hx hp =>
    (h x hx (hp.mono fun _ => And.left)).and (h' x hx (hp.mono fun _ => And.right))

lemma mono (h : Buffer I P Q) (hp : ∀ x ∈ I, P' x → P x)
    (hq : ∀ x ∈ I, Q x → Q' x) : Buffer I P' Q' :=
  fun x hx hh =>
    let f := h x hx ((hh.and_eventually self_mem_nhdsWithin).mono fun x' a => hp x' a.2 a.1)
    (f.and self_mem_nhdsWithin).mono fun x' a => hq x' a.2 a.1

lemma le {f r s : X → ℝ} (hf : ContinuousOn f I)
    (hr : ContinuousOn r I) (hs : ContinuousOn s I)
    (hlt : ∀ x ∈ I, r x < s x) :
    Buffer I (fun x => f x ≤ r x) (fun x => f x ≤ s x) := by
  intro x hx h
  have hle := le_of_tendsto_of_tendsto_of_frequently (hf x hx) (hr x hx) h
  exact ((hf x hx).eventually_lt (hs x hx) (hle.trans_lt (hlt x hx))).mono fun _ => le_of_lt

/-- Combining region and target buffers lets us express improvements
which are required only on a specified region. The stronger assertion
should apply on the larger region. -/
lemma conditional (h : Buffer I P Q) (r : Buffer I Q' P') :
    Buffer I (fun x => P' x → P x) (fun x => Q' x → Q x) := by
  intro x hx hp
  by_cases hq : ∃ᶠ y in 𝓝[I] x, Q' y
  · exact (h x hx ((hp.and_eventually (r x hx hq)).mono fun _ t => t.1 t.2)).mono
      fun _ p _ => p
  · exact (not_frequently.mp hq).mono fun _ hn h => (hn h).elim

lemma finite {Y : Type*} [Finite Y] {p q : Y → X → Prop} (h : ∀ y, Buffer I (p y) (q y)) :
    Buffer I (fun x => ∀ y, p y x) (fun x => ∀ y, q y x) :=
  fun x hx hp => eventually_all.mpr fun y => h y x hx (hp.mono fun _ a => a y)

lemma less {f : X → ℝ} (hc : ContinuousOn f I) {a b : ℝ} (hab : a < b) :
    Buffer I (fun x => f x ≤ a) (fun x => f x ≤ b) :=
  Buffer.le hc continuousOn_const continuousOn_const (fun _ _ => hab)

lemma more {f : X → ℝ} (hc : ContinuousOn f I) {a b : ℝ} (hab : a < b) :
    Buffer I (fun x => b ≤ f x) (fun x => a ≤ f x) := by
  simpa using Buffer.less hc.neg (neg_lt_neg hab)

/-- Bootstrap a weak bound `q` to a bound `p` on an interval. -/
lemma boot {a b : ℝ} {p q : ℝ → Prop} (h : Buffer (Icc a b) p q)
    (init : q a)
    (step : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, q u) → p t) :
    ∀ t ∈ Icc a b, p t := by
  refine fun t ht => step t ht fun u hu => ?_
  by_contra hn
  let S := {z ∈ Icc a b | ¬ q z}
  let c := sInf S
  have hb : BddBelow S := ⟨a, fun _ hz => hz.1.1⟩
  have hc : c ∈ closure S :=
    csInf_mem_closure ⟨u, ⟨hu.1, hu.2.trans ht.2⟩, hn⟩ hb
  have hi : c ∈ Icc a b :=
    closure_minimal (fun _ hz => hz.1) isClosed_Icc hc
  -- Near the infimum of the bad set: frequent failure of q, but also
  -- frequent p (use step just before), contradicting the buffer.
  have ff : ∃ᶠ z in 𝓝[Icc a b] c, ¬ q z := frequently_nhdsWithin_iff.mpr
    ((mem_closure_iff_frequently.mp hc).mono fun _ hz => ⟨hz.2, hz.1⟩)
  refine ff ((h c hi ?_).mono fun _ => not_not.mpr)
  by_cases he : a = c
  · have hp := step c hi (by rw [← he]; simpa)
    exact fun he => he.self_of_nhdsWithin hi hp
  · have hm : c ∈ closure (Ico a c) := by rw [closure_Ico he]; exact ⟨hi.1, le_rfl⟩
    refine frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp hm).mono fun z hz => ?_)
    have hz' : z ∈ Icc a b := ⟨hz.1, hz.2.le.trans hi.2⟩
    refine ⟨step z hz' (fun y hy => ?_), hz'⟩
    by_contra hny
    exact (hy.2.trans_lt hz.2).not_ge (csInf_le hb ⟨⟨hy.1, hy.2.trans hz'.2⟩, hny⟩)

end Buffer

/-- Quantify a periodic condition in the physical workspace. -/
lemma Buffer.torus {L} {I : Set ℝ} {p q : ℝ → R3 → Prop}
    (hl : 0 < L) (h : Buffer (I ×ˢ (univ : Set R3)) (Function.uncurry p) (Function.uncurry q))
    (per : ∀ t ∈ I, IsPer L (q t)) :
    Buffer I (fun t => ∀ x, p t x) (fun t => ∀ x, q t x) := by
  intro t ht hf
  let K := closure (perBox L : Set R3)
  have all : ∀ᶠ z in 𝓝[I] t ×ˢ 𝓝ˢ K, q z.1 z.2 := by
    refine (isCompact_closure_perBox L).mem_prod_nhdsSet_of_forall fun x _ => ?_
    specialize h (t, x) ⟨ht, trivial⟩
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h
    refine h (fun he => hf ?_)
    exact he.curry.mono fun _ h' hp => h'.self_of_nhds (hp x)
  filter_upwards [all.curry, self_mem_nhdsWithin] with s hq hs x
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hl x
  rw [← (per s hs).perShift x k]
  exact hq.self_of_nhdsSet _ (subset_closure hk)

lemma Buffer.norm {L} {I : Set ℝ} {a b : ℝ → ℝ} {k}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → R3 → E}
    (hl : 0 < L) (h : CxPer k L f I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I) (lt : ∀ t ∈ I, a t < b t) :
    Buffer I (fun t => ∀ x, ‖f t x‖ ≤ a t) (fun t => ∀ x, ‖f t x‖ ≤ b t) :=
  Buffer.torus hl
    (Buffer.le h.continuousOn.norm (ha.comp continuousOn_fst (fun _ p => p.1))
      (hb.comp continuousOn_fst (fun _ p => p.1)) (fun _ p => lt _ p.1))
    (fun t ht i x => by rw [h.per t ht i x])

end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
