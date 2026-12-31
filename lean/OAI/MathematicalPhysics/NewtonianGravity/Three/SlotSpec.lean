module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Range
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Crossing
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two.Final

/-- A single step, in the comparison dynamics (isolated triple). -/
structure Move (d : ℕ) where
  /-- The isolated arrow. -/
  iso : Arr d
  /-- Direction of physical time (true for strictly positive). -/
  forward : Bool
  /-- Inputs where we require the step (automatically also on a buffer). -/
  dom : Set (Loc d)

instance (d : ℕ) : Inhabited (Move d) := ⟨⟨1, true, ∅⟩⟩

/-- Realization of a move in the full system. -/
structure Realization (D : Dim) where
  /-- Full map between sections (in their dimensionless coordinates). -/
  F : D.Args → D.Box
  /-- Hamiltonian for variation of δ (on the input side). -/
  G : D.Args → ℝ
  /-- Triple factor of the leading harmonic. -/
  h : ℕ → Loc D.d → ℂ

instance (D : Dim) : Inhabited (Realization D) := ⟨⟨0, 0, 0⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Specification of a slot family

`SlotSpec` is used as follows:

* Fix knobs k, an exponent u, layout I, and sequences (indexed by n for
  L = 2^n) of moves, section parametrizations, and proposed realizations.
* `.good`: Fix any compact environment for the inputs and base. For all large
  n, slot assertions hold for all arguments with the field parameters near
  zero, at or near any input of a move; widths L^(-u).
* `.est`: Analytic estimates of order L^u there. To allow much larger variation
  in the base, we give estimates upon precomposition with any test which
  respects the widths in the small variables.
* `.harmonic`: Analytic estimate on the leading harmonic.
* `.predict`: Small-rate prediction.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two.Final Filter
open scoped Topology

variable {D : Dim}

/-- Vary U. -/
def Slot.setU (a : D.Args) (U : V D.d →L[ℝ] V D.d) : D.Args :=
  (((a.1.lam, U, a.1.delta), a.1.2), a.2)

/-- Tangent varying δ at unit speed. -/
def Slot.delta (D : Dim) : D.Args :=
  (((0, 0, 1), 0), 0)

section
open Harmonic
open scoped FastNormed

/-- Test with a purely horizontal field. -/
def Slot.flat (a : D.Args) (z : ℂ) : D.Args :=
  Slot.setU a (horiz a.2.1.2 z 0)

lemma Harmonic.analytic_flat {d} (w : Spinor d) :
    AnalyticAt ℝ (fun z => horiz w z 0) 0 := by
  have hi : AnalyticAt ℝ (fun z => z) (0 : ℂ) := analyticAt_id
  have h := AnalyticAt.ngClm (hi.prod
    (analyticAt_const (v := (0 : ℝ)))) (axial d)
  exact AnalyticAt.ngClmComp analyticAt_const (AnalyticAt.ngClmComp h analyticAt_const)

lemma Slot.analytic_flat (a : D.Args) :
    AnalyticAt ℝ (Slot.flat a) 0 := by
  have h := Harmonic.analytic_flat a.2.1.2
  exact ((analyticAt_const.prod (h.prod analyticAt_const)).prod analyticAt_const).prod
    analyticAt_const

lemma Slot.flat_zero {a : D.Args} (hu : a.1.U = 0) : Slot.flat a 0 = a := by
  rw [Slot.flat, horiz_zero, ← hu]; rfl

end

namespace Realization

variable (r : Realization D)

/-- Update section coordinates, keeping the parameters (field, weights, energy) unchanged. -/
def out (a : D.Args) : D.Args := (a.1, r.F a)

/-- At an argument with field parameters zero, test the interaction
with a purely horizontal tide matrix. -/
def sample (a : D.Args) (z : ℂ) : ℂ :=
  r.G (Slot.flat a z)

open scoped FastNormed in
lemma analytic_sample {a : D.Args} (hu : a.1.U = 0) (hg : AnalyticAt ℝ r.G a) :
    AnalyticAt ℝ (r.sample a) 0 :=
  (Complex.ofRealCLM.analyticAt _).comp (hg.comp_of_eq (Slot.analytic_flat a) (Slot.flat_zero hu))

end Realization

namespace Slot

/-- The conclusions at one argument in the validity range of a slot.

For variation of a box tangent, use the tangent `(0,v)` to argument space.
The parameters are fixed, except δ in `variation`: varying δ, the map F
has infinitesimal generator given by the Hamiltonian G on the **input**
section (precomposition). -/
structure At (I : D.Idx) (cost : ℝ) (src dst : Crossing D) (m : Move D.d)
    (r : Realization D) (a : D.Args) : Prop where
  analytic_F : AnalyticAt ℝ r.F a
  analytic_G : AnalyticAt ℝ r.G a
  src_mem : a ∈ src.dom
  dst_mem : r.out a ∈ dst.dom
  cmp_valid : LiftOK I m.iso src.prim dst.prim a
  cmp (h : a.1.delta = 0) : r.F a = fullLift I m.iso dst.prim a
  pass (hp : Phys a.1) :
    D.Pass I (a.1.w.mass I) a.1.lam cost m.forward (src.emb a) (dst.emb (r.out a))
  src_stick (hp : Phys a.1) :
    dist (D.sticking I (a.1.w.mass I) a.1.lam (src.emb a)) a.2.1.1 ≤ a.1.lam * cost
  preserves (hl : a.1.lam ≠ 0) (v w : D.Box) :
    fullForm I dst.prim (r.out a) (fderiv ℝ r.F a (0, v)) (fderiv ℝ r.F a (0, w)) =
      fullForm I src.prim a v w
  variation (hl : a.1.lam ≠ 0) (v : D.Box) :
    fullForm I dst.prim (r.out a) (fderiv ℝ r.F a (delta D)) (fderiv ℝ r.F a (0, v)) =
      fderiv ℝ r.G a (0, v)
  zero (h : a.1.U = 0) : r.G a = 0
  d_zero (h : a.1.U = 0) : fderiv ℝ r.G a = 0
  extreme {j : ℕ} (hj : 2 ≤ j) (h : a.1.1 = 0) :
    Harmonic.dz^[j] (r.sample a) 0 / j.factorial =
      (a.1.sc I a.2.1.1 : ℂ) * r.h j (a.loc I) * (a.1.cf I a.2.1).scene.moment j

/-- Input within the range requested. -/
structure Valid (I : D.Idx) (K : D.Env) (radius : ℝ)
    (m : Move D.d) (a : D.Args) : Prop where
  env : (a.1, a.2.1) ∈ K
  field : ‖a.1.1‖ ≤ radius
  loc : a.loc I ∈ Metric.thickening radius m.dom

/-- The pointwise assertions in one slot. -/
structure Good (I : D.Idx) (K : D.Env) (radius cost : ℝ)
    (src dst : Crossing D) (m : Move D.d) (r : Realization D) : Prop where
  point {a} (ha : Valid I K radius m a) : At I cost src dst m r a
  equivariant (g : D.Symmetry) {a} (ha : Valid I K radius m a)
      (hb : Valid I K radius m (g.vargs a)) :
    r.F (g.vargs a) = g.vbox (r.F a) ∧ r.G (g.vargs a) = g.action * r.G a

/-- A test of the anisotropic (widened base and parameter) analytic estimates.
A single such test can already request uniform estimates on all diagrams
in a family. -/
structure Test (u : ℝ) (I : D.Idx) (K : D.Env) (m : ℕ → Move D.d)
    {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter ι) (n : ι → ℕ) (x : ι → E) (b : ι → ℝ) (a : ι → E → D.Args) : Prop where
  tendsto : Tendsto n l atTop
  valid : ∀ᶠ i in l, Valid I K (scaleL (n i) ^ (-u)) (m (n i)) (a i (x i))
  env : AEst l x b (fun i z => ((a i z).1, (a i z).2.1)) 1
  field : AEst l x b (fun i z => (a i z).1.1) (fun i => scaleL (n i) ^ (-u))
  loc : AMov l x b (fun i z => (a i z).loc I) (fun i => scaleL (n i) ^ (-u))

/-- Relation for prediction. -/
def Query (u : ℝ) (I : D.Idx) (K : D.Env)
    (m : ℕ → Move D.d) (r : ℕ → Realization D)
    (n : ℕ) (_ : Unit) (a : D.Args) (y : D.Box × ℝ) : Prop :=
  Valid I K (scaleL n ^ (-u)) (m n) a ∧
  y = ((r n).F a, (r n).G a)

end Slot

/-- Specification for realizing a sequence of slots.
Used with valid crossings (`Crossing.Valid`). -/
structure SlotSpec (k : Knobs) (u : ℝ) (I : D.Idx)
    (src dst : ℕ → Crossing D) (m : ℕ → Move D.d) (r : ℕ → Realization D) : Prop where
  good {K} (hK : Dim.Bounded I K) :
    ∀ᶠ n in atTop, Slot.Good I K (scaleL n ^ (-u)) (scaleL n ^ u)
      (src n) (dst n) (m n) (r n)
  est {K} (hK : Dim.Bounded I K) {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {l : Filter ι} {n x b} {a : ι → E → D.Args}
      (ha : Slot.Test u I K m l n x b a) :
    AEst l x b (fun i z => (r (n i)).F (a i z)) (fun i => scaleL (n i) ^ u) ∧
    AEst l x b (fun i z => (r (n i)).G (a i z)) (fun i => scaleL (n i) ^ u)
  error {K} (hK : Dim.Bounded I K) {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {l : Filter ι} {n x b} {a : ι → E → D.Args}
      (ha : Slot.Test u I K m l n x b a)
      (hp : ∀ᶠ i in l, ∀ z, (a i z).1 = D.physical (n i) (a i z).1.w (a i z).1.e) :
    AEst l x b (fun i z => (r (n i)).F (a i z) -
      fullLift I (m (n i)).iso (dst (n i)).prim (a i z)) (fun i => scaleL (n i) ^ (u - 3))
  emb {K} (hK : Dim.Bounded I K) {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {l : Filter ι} {n x b} {a : ι → E → D.Args}
      (ha : Slot.Test u I K m l n x b a)
      (hp : ∀ᶠ i in l, ∀ z, (a i z).1 = D.physical (n i) (a i z).1.w (a i z).1.e) :
    AEst l x b (fun i z => (src (n i)).emb (a i z)) (fun i => scaleL (n i) ^ (u + 1))
  harmonic (j : ℕ) (hj : 2 ≤ j) :
    ∀ᶠ n in atTop, ∀ x ∈ Metric.thickening (scaleL n ^ (-u)) (m n).dom,
      ABound (scaleL n ^ (-u)) ((r n).h j) x (scaleL n ^ (u * (j + 1)))
  predict {K} (hK : Dim.Bounded I K) :
    NC.Predict (k.lo 28500) (k.hi 28500) 100 (Slot.Query u I K m r)

open Asymptotics

/-- Additional estimate for a long slot (call with a parabolic excursion).
The triple factor for each required harmonic is of the order of the j-th power of
the excursion radius times the excursion duration. Requested on specified inputs s. -/
def Slot.LargeMoments {d : ℕ} (k : Knobs) (M : ℕ)
    (s : ℕ → Set (Loc d)) (h : ℕ → ℕ → Loc d → ℂ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ M →
    ∀ {ι : Type} {l : Filter ι} {n : ι → ℕ} {x : ι → Loc d}, Tendsto n l atTop →
      (∀ᶠ i in l, x i ∈ s (n i)) →
      (fun i => h (n i) j (x i)) =Θ[l] (fun i => scaleL (n i) ^ (k.ρ * (j + 1.5)))

abbrev Slot.Amplified (k : Knobs) (M : ℕ) (s : ℕ → Set (Loc D.d))
    (r : ℕ → Realization D) :=
  Slot.LargeMoments k M s (fun n => (r n).h)

namespace Harmonic

/-- Yaw phase of horizontal harmonics. -/
def phase (j : ℕ) (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ) ^ j

lemma norm_phase (j : ℕ) (θ : ℝ) : ‖phase j θ‖ = 1 := by
  rw [phase, norm_pow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]

lemma phase_theta {ι : Type} {l : Filter ι} {f : ι → ℂ} (j : ℕ) (θ : ι → ℝ) :
    (fun i => f i * phase j (θ i)) =Θ[l] f := by
  exact .of_norm_eventuallyEq_norm (.of_forall fun _ => by simp [norm_phase])

end Harmonic

/-! ### Monotonicity at fixed index -/

namespace Slot

variable {I : D.Idx} {K : D.Env}

lemma Valid.mono {m : Move D.d} {a} {r r' : ℝ}
    (h : Valid I K r m a) (hle : r ≤ r') : Valid I K r' m a :=
  ⟨h.env, h.field.trans hle, Metric.thickening_mono hle _ h.loc⟩

lemma Good.weaken {src dst : Crossing D} {m : Move D.d} {r : Realization D} {u u' c c' : ℝ}
    (h : Good I K u c src dst m r) (hu : u' ≤ u) (hc : c ≤ c') :
    Good I K u' c' src dst m r where
  point ha :=
    let h' := h.point (ha.mono hu)
    { h' with
      pass := fun hp => (h'.pass hp).mono hc
      src_stick := fun hp =>
        (h'.src_stick hp).trans (mul_le_mul_of_nonneg_left hc hp.1.le) }
  equivariant g := fun ha hb => h.equivariant g (ha.mono hu) (hb.mono hu)

end Slot

end OAI.MathematicalPhysics.NewtonianGravity.Three
