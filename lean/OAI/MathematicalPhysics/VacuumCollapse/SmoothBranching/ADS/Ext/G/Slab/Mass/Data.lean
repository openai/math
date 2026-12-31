module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.Bubble

/-!
# Preparing a normalized test for AF positivity

We organize the argument for `Mass.Theory` around L² envelopes on a
single normalized state (`Frame`), with approximate equations in L².
The freedom to subtract constants in normalizing is important;
we cut these off arbitrarily far out.

Main criterion here: `Frame.criterion`. The rest of the positivity
proof works with `Prepared` states and obtains the two rigidity
conclusions `Restored`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix TensorRing.Gen Ultra.Grow

open Filter MeasureTheory Topology Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Normalized state -/

/-- Data for the energy argument. -/
structure Frame where
  u : FieldPair
  v : X3 → ℝ
  Y : X3 → X3

def tr (A : M3) : ℝ := A.trace / 3

def dvg (T : X3 → M3) (x : X3) : X3 :=
  fun i => ∑ j, D T x j j i

def lap (v : X3 → ℝ) (x : X3) : ℝ := ∑ i, D (D v) x i i

def shear (B : I3 → X3) : M3 := Matrix.of fun i j => B i j + B j i

/-- Shear of a pure gauge, tracefree part. -/
def T₀ (Y : X3 → X3) (x : X3) : M3 := tf (shear (D Y x))
def s₀ (Y : X3 → X3) (x : X3) : ℝ := tr (shear (D Y x))

/-- This field occurs naturally in the boundary flux, and we normalize
translations to make it mean zero in the fill. -/
def G₀ (Y : X3 → X3) (x : X3) : X3 :=
  Y x + (fun i => D Y x i ⬝ᵥ x) - s₀ Y x • x

namespace Frame

section
variable (a : Frame)

def y (x : X3) : Smear := (a.v x, a.Y x)
def p (x : X3) : M3 := (a.u x).2
def V : X3 → M3 := strip a.u

/-- Tracefree part of the spatial variation, after adding the gauge. -/
def T (x : X3) : M3 := tf (a.V x) + T₀ a.Y x

/-- Remaining third-trace. -/
def s (x : X3) : ℝ := tr (a.V x) + s₀ a.Y x

structure Good : Prop where
  u : PairTest far a.u
  v : Test Set.univ a.v
  Y : Test Set.univ a.Y

structure OK : Prop extends Good a where
  mean_v : (∫ x in fill, a.v x) = 0
  mean_G : (∫ x in fill, G₀ a.Y x) = 0

end

section
variable (a : Hy Frame) (x : Hy X3) (t : Hy ℝ)

def Faint : Prop :=
  (‖a.V x‖ ≺₀ t * R x) ∧ (‖D a.V x‖ ≺₀ t) ∧ (‖a.p x‖ ≺₀ t)

/-- Sample hypotheses at L² scale t. -/
structure Sample : Prop where
  ok : Ev a.OK
  v : (a.v x ≲ t * R x ^ 2) ∧ (‖D a.v x‖ ≲ t * R x) ∧ (‖D (D a.v) x‖ ≲ t)
  Y : (‖a.Y x‖ ≲ t * R x ^ 2) ∧ (‖D a.Y x‖ ≲ t * R x) ∧ (‖D (D a.Y) x‖ ≲ t)
  V : (‖a.V x‖ ≲ t * R x) ∧ (‖D a.V x‖ ≲ t)
  p : ‖a.p x‖ ≲ t
  faint : Ev (x ∈ fill) → Faint a x t
  div : ‖dvg a.T x‖ ≺₀ t
  lap : lap a.v x - ψ x ^ 3 * (a.p x).trace / 2 ≺₀ t

/-- The state is ready for the energy argument. -/
structure Prepared : Prop where
  ok : Ev a.OK
  pool : Pool (Sample a)
  quiet : Quiet a.u

/-- Additional hypothesis for exterior rigidity. -/
structure Dust : Prop where
  v : (a.v x ≺₀ t * R x ^ 2) ∧ (‖D a.v x‖ ≺₀ t * R x) ∧ (‖D (D a.v) x‖ ≺₀ t)
  Y : (‖a.Y x‖ ≺₀ t * R x ^ 2) ∧ (‖D a.Y x‖ ≺₀ t * R x) ∧ (‖D (D a.Y) x‖ ≺₀ t)

def LapseOut : Prop :=
  (a.v x ≺₀ t) ∧ (‖D a.v x‖ ≺₀ t) ∧ (‖D (D a.v) x‖ ≺₀ t)

def ShearOut : Prop :=
  (‖T₀ a.Y x‖ ≺₀ t) ∧ (‖D (T₀ a.Y) x‖ ≺₀ t) ∧
  (s₀ a.Y x ≺₀ t) ∧ (‖D (s₀ a.Y) x‖ ≺₀ t) ∧ (‖G₀ a.Y x‖ ≺₀ t)

/-- Required rigidity conclusions. -/
structure Restored : Prop where
  inside : Pool fun z b => Ev (z ∈ fill) → LapseOut a z b ∧ ShearOut a z b
  whole : Pool (Dust a) → Pool (Faint a)

end

end Frame

/-! ## Some tensor and calculus tools -/

theorem change_grad {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U f p d e}
    (h : Stencil (A := A) U f p d) (eq : ∀ x ∈ U, ∀ i, d x i = e x i) :
    Stencil U f p e :=
  ⟨h.fine, fun _ hx i => (h.pd_eq hx i).trans (eq _ hx i), h.supported⟩

theorem stencil_tr {U} {A : X3 → M3} (h : Test U A) :
    Stencil U (fun x => tr (A x)) true (fun x i => tr (D A x i)) := by
  m_simp [tr]
  stencil [h]

theorem tf_add (A B : M3) : tf (A+B) = tf A + tf B := by simpa using tf_mix A B 1

theorem tf_adjust (A : M3) (c : ℝ) : tf (A + c • (1 : M3)) = tf A := by
  ext i j
  m_simp [tf, ↓reduceIte]
  tensor_ring!

theorem tr_add (A B : M3) : tr (A+B) = tr A + tr B := by
  rw [tr, Matrix.trace_add, add_div]; rfl

theorem tr_adjust (A : M3) (c : ℝ) : tr (A + c • (1 : M3)) = tr A + c := by
  m_simp [tr, ↓reduceIte]
  tensor_ring!

theorem join_split {A : M3} (h : A.IsSymm) : tf A + tr A • (1 : M3) = A := by
  ext i j
  m_simp [tf, tr]
  tensor_ring! [h.apply]

theorem join_shear (B : I3 → X3) :
    tf (shear B) + tr (shear B) • (1 : M3) = shear B :=
  join_split (by ext; exact add_comm ..)

theorem join₀ (Y : X3 → X3) (x : X3) :
    T₀ Y x + s₀ Y x • (1 : M3) = shear (D Y x) := join_shear _

section
variable {U} {Y : X3 → X3} (h : Test U Y)
include h

theorem stencil_shear : Stencil U (fun x => shear (D Y x)) true
    (fun x i => shear (D (D Y) x i)) := by
  unfold shear
  stencil [h]

theorem stencil_T₀ : Stencil U (T₀ Y) true (fun x i => tf (shear (D (D Y) x i))) :=
  stencil_tf (stencil_shear h)

theorem stencil_s₀ : Stencil U (s₀ Y) true (fun x i => tr (shear (D (D Y) x i))) := by
  unfold s₀ tr
  m_simp []
  stencil [stencil_shear h]

theorem test_G₀ : Test U (G₀ Y) := by
  unfold G₀ dotProduct
  stencil [h, stencil_s₀ h]

omit h in
theorem join₀_D (h : Test Set.univ Y) (x : X3) (i : I3) :
    D (T₀ Y) x i + D (s₀ Y) x i • (1 : M3) = shear (D (D Y) x i) := by
  rw [(stencil_T₀ h).eval trivial, (stencil_s₀ h).eval trivial]
  exact join_shear _

end

/-- Invert the differentiated symmetrization. -/
def invert (A : I3 → M3) (b : X3) : I3 → I3 → X3 :=
  fun i j k =>
    (A i j k + A j i k - A k i j +
      (1 : M3) j k * b i + (1 : M3) i k * b j - (1 : M3) i j * b k) / 2

theorem curv_Y {Y} (h : Test Set.univ Y) (x : X3) :
    D (D Y) x = invert (D (T₀ Y) x) (D (s₀ Y) x) := by
  rw [(stencil_T₀ h).eval trivial, (stencil_s₀ h).eval trivial]
  ext i j k
  m_simp [invert, tf, tr, shear]
  tensor_ring! [fun r s t => congrFun (D_comm (x := x) h.smooth.contDiffAt r s) t]

/-! ## Geometry and estimates -/

theorem af (x : X3) : x ∈ ball 0 := by simp [ball, z]
theorem af_sub {U} : U ⊆ ball 0 := fun x _ => af x

theorem geom (x : Hy X3) : (1 ≲ R x) ∧ (‖x‖ ≲ R x) ∧
    Ev (ℓ 0 x = R x) ∧ (ψ x ≐ 1) ∧ (‖D ψ x‖ ≲ 1 / R x ^ 2) := by
  have h := local_bound (m := 0) (x := x) (by ugrow []) (.of_forall (af x))
  exact ⟨h.2.1, h.2.2.1, .of_forall (by intro i; simp [ℓ, z]), ψ_bound x, Dψ_bound x⟩

namespace Frame

namespace Good

variable {a} (h : Good a)
include h

theorem pair : PairTest (ball 0) a.u := h.u.mono af_sub
theorem p : Test far a.p := h.u.toTest.snd

theorem strip_stencil :
    Stencil Set.univ a.V true (fun x i =>
      (-4 / ψ x ^ 5 * D ψ x i) • (a.u x).1 +
      (ψ x ^ 4)⁻¹ • D (fun z => (a.u z).1) x i) :=
  (stencil_ψ4 _).smul (.of_test (h.u.toTest.fst.mono (Set.subset_univ _)))

theorem far_V : Test far a.V :=
  ((stencil_ψ4 _).smul (.of_test h.u.toTest.fst)).test

theorem V : Test Set.univ a.V := h.strip_stencil.test

theorem symm (x) : (a.V x).IsSymm := (h.u.sym x).1.smul _

theorem y : Test Set.univ a.y := h.v.prod h.Y

theorem T₀_test : Test Set.univ (T₀ a.Y) := (stencil_T₀ h.Y).test
theorem s₀_test : Test Set.univ (s₀ a.Y) := (stencil_s₀ h.Y).test

theorem T_stencil :
    Stencil Set.univ a.T true (fun x i => tf (D a.V x i) + D (T₀ a.Y) x i) :=
  (stencil_tf (.of_test h.V)).add (.of_test h.T₀_test)

theorem s_stencil :
    Stencil Set.univ a.s true (fun x i => tr (D a.V x i) + D (s₀ a.Y) x i) :=
  (stencil_tr h.V).add (.of_test h.s₀_test)

theorem T : Test Set.univ a.T := h.T_stencil.test
theorem s : Test Set.univ a.s := h.s_stencil.test

theorem recover (x : X3) :
    a.V x = a.T x + a.s x • (1 : M3) - shear (D a.Y x) ∧
    D a.V x = fun i => D a.T x i + D a.s x i • (1 : M3) - shear (D (D a.Y) x i) := by
  have e : a.V = fun x => a.T x + a.s x • (1 : M3) - shear (D a.Y x) := by
    funext x
    rw [Frame.T, Frame.s, add_smul, add_add_add_comm, join_split (h.symm x), join₀,
      add_sub_cancel_right]
  rw [e]
  constructor
  · rfl
  · apply usingStencil Set.univ (fun x => a.T x + a.s x • (1 : M3) - shear (D a.Y x))
    · stencil [h.T, h.s, stencil_shear h.Y]
    intro t
    rw [t.eval trivial]
    simp

theorem pack (x : X3) :
    a.y x = (a.v x, a.Y x) ∧
    D a.y x = (fun i => (D a.v x i, D a.Y x i)) ∧
    D (D a.y) x = fun i j => (D (D a.v) x i j, D (D a.Y) x i j) := by
  have e : D a.y = fun x i => (D a.v x i, D a.Y x i) :=
    funext fun x => ((Stencil.of_test h.v).pair (.of_test h.Y)).eval trivial
  rw [e]
  refine ⟨rfl, rfl, ?_⟩
  apply usingStencil Set.univ (fun x i => (D a.v x i, D a.Y x i))
  · stencil [h.v, h.Y]
  exact fun t => t.eval trivial

/-- Gauging residual. -/
theorem equation (x : X3) :
    gauge 0 a.u x - elliptic 0 a.y x =
      (lap a.v x - ψ x ^ 3 * (a.p x).trace / 2, (2:ℝ)⁻¹ • dvg a.T x) := by
  have e : a.T = fun z => gaugeArg a.u z + (2:ℝ) • strain 0 1 a.y z := by
    funext z
    rw [Frame.T, Frame.V, strip, gaugeArg, tf_smul]
    congr 1
    ext i j
    m_simp [strain, lead, (h.pack z).2.1, T₀, shear, tf, sq]
    tensor_ring!
  apply usingStencil Set.univ (fun z => gaugeArg a.u z + (2:ℝ) • strain 0 1 a.y z)
  · stencil [(stencil_gaugeArg (h.u.toTest.mono (Set.subset_univ _))).test,
      (stencil_strain af_sub 1 h.y).test]
  intro t
  rw [gauge_eq, elliptic]
  unfold dvg
  rw [e, t.eval trivial, (h.pack x).2.2]
  apply Prod.ext
  · simp only [Prod.fst_sub, lap, lead, Frame.p]
    m_simp [sq]
    tensor_ring!
  · ext i
    simp only [Prod.snd_sub]
    m_simp [divW, lead, sq]
    tensor_ring!

end Good

end Frame

theorem tf_tr_bounds (A : Hy M3) (B : Hy (I3 → M3)) :
    (‖tf A‖ ≲ ‖A‖) ∧ (tr A ≲ ‖A‖) ∧
    (‖fun i => tf (B i)‖ ≲ ‖B‖) ∧ (‖fun i => tr (B i)‖ ≲ ‖B‖) := by
  m_simp [tf, tr]
  slab_bound []

theorem pure_bounds {Y : Hy (X3 → X3)} (h : Ev (Test Set.univ Y)) (x : Hy X3) :
    (‖T₀ Y x‖ ≲ ‖D Y x‖) ∧ (s₀ Y x ≲ ‖D Y x‖) ∧
    (‖D (T₀ Y) x‖ ≲ ‖D (D Y) x‖) ∧ (‖D (s₀ Y) x‖ ≲ ‖D (D Y) x‖) := by
  refine ⟨?_, ?_, ?_⟩
  · m_simp [T₀, tf, shear]; slab_bound []
  · m_simp [s₀, tr, shear]; slab_bound []
  · have e := h.mono fun g => (stencil_T₀ g).eval (Set.mem_univ x)
    have f := h.mono fun g => (stencil_s₀ g).eval (Set.mem_univ x)
    m_simp [tf, tr, shear] at e f
    slab_bound [e, f]

namespace Frame

variable {a : Hy Frame} {x : Hy X3} {t : Hy ℝ}

private theorem Good.diff_D {b} (h : Good b) (z : X3) :
    D b.T z - D (T₀ b.Y) z = (fun i => tf (D b.V z i)) ∧
    D b.s z - D (s₀ b.Y) z = (fun i => tr (D b.V z i)) := by
  rw [h.T_stencil.eval trivial, h.s_stencil.eval trivial]
  exact ⟨funext fun i => add_sub_cancel_right .., funext fun i => add_sub_cancel_right ..⟩

namespace Sample

variable (h : Sample a x t)
include h

private theorem compare :
    (‖a.T x - T₀ a.Y x‖ ≲ ‖a.V x‖) ∧
    (a.s x - s₀ a.Y x ≲ ‖a.V x‖) ∧
    (‖D a.T x - D (T₀ a.Y) x‖ ≲ ‖D a.V x‖) ∧
    (‖D a.s x - D (s₀ a.Y) x‖ ≲ ‖D a.V x‖) := by
  have b := tf_tr_bounds (a.V x) (D a.V x)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Frame.T, add_sub_cancel_right] using b.1
  · simpa only [Frame.s, add_sub_cancel_right] using b.2.1
  · vgrow [b.2.2, h.ok.mono (fun g => (g.diff_D x).1), h.ok.mono (fun g => (g.diff_D x).2)]

theorem pure_size :
    (‖T₀ a.Y x‖ ≲ t * R x) ∧ (s₀ a.Y x ≲ t * R x) ∧
    (‖D (T₀ a.Y) x‖ ≲ t) ∧ (‖D (s₀ a.Y) x‖ ≲ t) := by
  ugrow [pure_bounds (h.ok.mono fun g => g.Y) x, h.Y]

theorem size :
    (‖a.T x‖ ≲ t * R x) ∧ (a.s x ≲ t * R x) ∧
    (‖D a.T x‖ ≲ t) ∧ (‖D a.s x‖ ≲ t) := by
  vgrow! [h.compare, h.pure_size, h.V]

theorem near_pure (hx : Ev (x ∈ fill)) :
    (‖a.T x - T₀ a.Y x‖ ≺₀ t) ∧ (a.s x - s₀ a.Y x ≺₀ t) ∧
    (‖D a.T x - D (T₀ a.Y) x‖ ≺₀ t) ∧
    (‖D a.s x - D (s₀ a.Y) x‖ ≺₀ t) := by
  ugrow [h.compare, (h.faint hx).1, (h.faint hx).2.1, fill_bound hx]

theorem div_pure (hx : Ev (x ∈ fill)) : ‖dvg (T₀ a.Y) x‖ ≺₀ t := by
  have e : Ev (dvg (T₀ a.Y) x = dvg a.T x -
      fun i => ∑ j, (D a.T x - D (T₀ a.Y) x) j j i) := by
    refine .of_forall ?_
    intro z
    ext i
    m_simp [dvg]
    tensor_ring!
  slab_bound [e, h.div, (h.near_pure hx).2.2.1]

end Sample

/-! ## Comparison with original norms -/

private theorem Good.strip_D {b} (h : Good b) (z : X3) :
    D b.V z = (fun i => (-4 / ψ z ^ 5 * D ψ z i) • (b.u z).1) +
      (ψ z ^ 4)⁻¹ • D (fun r => (b.u r).1) z := h.strip_stencil.eval trivial

private theorem phase_size (g : Ev a.Good) (x : Hy X3) :
    ‖a.V x‖ / R x + ‖D a.V x‖ + ‖a.p x‖ ≐ ‖yval 0 a.u x‖ := by
  have e : Ev (a.V x = (ψ x ^ 4)⁻¹ • (a.u x).1) := .of_forall rfl
  unfold p yval
  slab_bound! [geom x, Ev.of_forall (R_pos x), e, g.mono fun h => h.strip_D x]

theorem phase_tiny (g : Ev a.Good) :
    Faint a x t ↔ (‖yval 0 a.u x‖ ≺₀ t) := by
  unfold Faint
  constructor <;> intro h <;> ugrow [phase_size g x, h, geom x, Ev.of_forall (R_pos x)]

private theorem aux_size (ξ : Hy Smearing) (x : Hy X3) :
    size2 0 ξ x ≐ ‖ξ x‖ / R x ^ 2 + ‖D ξ x‖ / R x + ‖D (D ξ) x‖ := by
  unfold size2 hval
  slab_bound [geom x, Ev.of_forall (R_pos x)]

private theorem Good.extract {b} (h : Good b) (z : X3) :
    D b.v z = (fun i => (D b.y z i).1) ∧
    D b.Y z = (fun i => (D b.y z i).2) ∧
    D (D b.v) z = (fun i j => (D (D b.y) z i j).1) ∧
    D (D b.Y) z = (fun i j => (D (D b.y) z i j).2) := by
  rw [(h.pack z).2.2, (h.pack z).2.1]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem aux_first (g : Ev a.Good) (x : Hy X3) :
    (a.v x ≲ size2 0 a.y x * R x ^ 2) ∧
    (‖a.Y x‖ ≲ size2 0 a.y x * R x ^ 2) ∧
    (‖D a.v x‖ ≲ size2 0 a.y x * R x) ∧ (‖D a.Y x‖ ≲ size2 0 a.y x * R x) := by
  slab_bound [aux_size a.y x, Ev.of_forall (R_pos x),
    g.mono (fun h => (h.pack x).1), g.mono (fun h => (h.extract x).1),
    g.mono (fun h => (h.extract x).2.1)]

private theorem aux_second (g : Ev a.Good) (x : Hy X3) :
    (‖D (D a.v) x‖ ≲ size2 0 a.y x) ∧ (‖D (D a.Y) x‖ ≲ size2 0 a.y x) := by
  slab_bound [aux_size a.y x, Ev.of_forall (R_pos x),
    g.mono (fun h => (h.extract x).2.2.1), g.mono (fun h => (h.extract x).2.2.2)]

private theorem dusty (g : Ev a.Good) (h : size2 0 a.y x ≺₀ t) : Dust a x t := by
  constructor <;> ugrow [aux_first g x, aux_second g x, h]

private theorem sampling (ha : Ev a.OK)
    (hy : size2 0 a.y x ≲ t) (hu : ‖yval 0 a.u x‖ ≲ t)
    (faint : Ev (x ∈ fill) → (‖yval 0 a.u x‖ ≺₀ t))
    (eqn : ‖gauge 0 a.u x - elliptic 0 a.y x‖ ≺₀ t) :
    Sample a x t := by
  have g := ha.mono fun h => h.toGood
  have p := phase_size g x
  have e := g.mono fun h => h.equation x
  exact ⟨ha, by ugrow [aux_first g x, aux_second g x, hy],
    by ugrow [aux_first g x, aux_second g x, hy],
    by ugrow [p, hu, Ev.of_forall (R_pos x)],
    by ugrow [p, hu, Ev.of_forall (R_pos x)],
    fun hx => (phase_tiny g).mpr (faint hx),
    by vgrow [eqn, e], by vgrow [eqn, e]⟩

private theorem penalty_pool {u : Hy FieldPair} (hu : Ev (PairTest (ball 0) u))
    (h : penaltyRaw 0 u u ≺ 1) :
    Pool fun x t => Ev (x ∈ fill) → (‖yval 0 u x‖ ≺₀ t) := by
  let f : Hy (X3 → ℝ) := fun x => ydot (yval 0 u x) (yval 0 u x)
  pool_with [Pool.of_lone (f := fill.indicator f)
    (hu.mono fun g => (dotY.test (test_yval g.toTest) (test_yval g.toTest)).integrable.indicator
      fill_compact.measurableSet)
    (.of_forall (Set.indicator_nonneg (fun _ _ => dotY.nonneg _)))]
  intro x t e hx
  simp only [integral_indicator fill_compact.measurableSet] at e
  change fill.indicator f x ≲ penaltyRaw 0 u u * t ^ 2 at e
  have r : Ev (fill.indicator f x = ydot (yval 0 u x) (yval 0 u x)) :=
    hx.mono fun g => Set.indicator_of_mem g f
  ugrow [r, dotY.size (yval 0 u x), e, h]

/-! ## Translation normalization -/

private def center (b : Frame) : Smear := (bulk b.v, bulk (G₀ b.Y))

private def translation (χ : X3 → ℝ) (c : Smear) : Smearing :=
  fun x => χ x • c

private def normalize (b : Frame) (χ : X3 → ℝ) : Frame where
  u := b.u
  v x := b.v x - χ x * (center b).1
  Y x := b.Y x - χ x • (center b).2

section
variable {b : Frame} {χ : X3 → ℝ}
variable (h : Good b) (k : Test Set.univ χ) (one : ∀ x ∈ fill, χ =ᶠ[𝓝 x] 1)

/-- On the fill we have a pure translation. -/
private structure Shift (b n : Frame) : Prop where
  value : ∀ x ∈ fill, b.y x = n.y x + center b
  first : ∀ x ∈ fill, D b.y x = D n.y x
  second : ∀ x ∈ fill, D (D b.y) x = D (D n.y) x

include h k one

omit k in
private theorem shift_normalize : Shift b (normalize b χ) := by
  let n := normalize b χ
  have e (x : X3) (hx : x ∈ fill) :
      n.y =ᶠ[𝓝 x] (fun z => b.y z - center b) := by
    filter_upwards [one x hx] with z hz
    change (b.v z - _, b.Y z - _) = _
    rw [hz, Pi.one_apply, one_mul, one_smul]
    rfl
  have r (x : X3) (hx : x ∈ fill) : D n.y =ᶠ[𝓝 x] D b.y := by
    filter_upwards [(e x hx).eventually_nhds] with z hz
    rw [D_congr hz, ((Stencil.of_test h.y).sub (.const _ _)).eval trivial]
    simp

  exact ⟨fun x hx => (eq_sub_iff_add_eq.mp (e x hx).self_of_nhds).symm,
    fun x hx => (r x hx).self_of_nhds.symm, fun x hx => (D_congr (r x hx)).symm⟩

private theorem normalize_ok : (normalize b χ).OK := by
  have sh := shift_normalize h one
  let n := normalize b χ
  have g : Good n := by
    refine ⟨h.u, ?_, ?_⟩ <;> dsimp [n, normalize] <;> stencil [h.v, h.Y, k]
  refine ⟨g, ?_, ?_⟩
  · refine (setIntegral_congr_fun fill_compact.measurableSet ?_).trans (bulk_mean h.v.fine)
    intro x hx
    exact (congrArg Prod.fst (eq_sub_iff_add_eq.mpr (sh.value x hx).symm))
  · refine (setIntegral_congr_fun fill_compact.measurableSet ?_).trans
      (bulk_mean (test_G₀ h.Y).fine)
    intro x hx
    have v : n.Y x = b.Y x - bulk (G₀ b.Y) :=
      congrArg Prod.snd (eq_sub_iff_add_eq.mpr (sh.value x hx).symm)
    have d : D n.Y x = D b.Y x := by
      rw [(g.extract x).2.1, (h.extract x).2.1, sh.first x hx]
    change G₀ n.Y x = _
    simp only [G₀, s₀]
    rw [d, v]
    abel

omit one
omit h in
private theorem translation_stencil (c : Smear) :
    Stencil Set.univ (translation χ c) true (fun x i => D χ x i • c) :=
  change_grad ((Stencil.of_test k).smul (.const _ _)) (by simp)

omit h in
private theorem translation_second (c : Smear) (z : X3) :
    D (D (translation χ c)) z = fun i j => D (D χ) z i j • c := by
  rw [show D (translation χ c) = _ from funext fun x => (translation_stencil k c).eval (Set.mem_univ x)]
  apply usingStencil Set.univ (fun x j => D χ x j • c)
  · stencil [k]
  intro s
  rw [s.eval trivial]
  simp

private theorem normalized (z : X3) :
    let n := normalize b χ
    let w := translation χ (center b)
    n.y z = b.y z - w z ∧
    D n.y z = D b.y z - D w z ∧
    D (D n.y) z = D (D b.y) z - D (D w) z ∧
    gauge 0 n.u z - elliptic 0 n.y z =
      (gauge 0 b.u z - elliptic 0 b.y z) + elliptic 0 w z := by
  intro n w
  have t : Test Set.univ w := (translation_stencil k _).test
  have e : n.y = b.y - w := rfl
  rw [e, (line_D _).sub h.y t, (line_D _).sub h.y.der t.der,
    (line_elliptic af_sub).sub h.y t, Pi.sub_apply (elliptic 0 b.y)]
  exact ⟨rfl, rfl, rfl, by rw [show n.u = b.u from rfl]; abel⟩

end

private theorem elliptic_hess {w : Hy Smearing} (k : Ev (Test Set.univ w)) (x : Hy X3) :
    ‖elliptic 0 w x‖ ≲ ‖D (D w) x‖ := by
  have e : Ev (D (strain 0 1 w) x = fun l =>
      tf (Matrix.of fun i j => (D (D w) x l i).2 j)) := by
    filter_upwards [k] with r h
    have z : lead 0 = 0 := by ext; simp [lead]
    rw [(stencil_strain af_sub 1 h).eval trivial, z, D_zero]
    simp
  have b : ‖D (strain 0 1 w) x‖ ≲ ‖D (D w) x‖ := by
    m_simp [tf] at e
    slab_bound [e]
  unfold elliptic divW
  m_simp [lead, sq]
  slab_bound [b]

theorem G_bound (Y : Hy (X3 → X3)) (x : Hy X3) :
    ‖G₀ Y x‖ ≲ ‖Y x‖ + ‖D Y x‖ * ‖x‖ := by
  m_simp [G₀, s₀, tr, shear]
  slab_bound []

private def CutBounds (χ : Hy (X3 → ℝ)) (x : Hy X3) (t : Hy ℝ) : Prop :=
  (χ x ≲ t * R x ^ 2) ∧ (‖D χ x‖ ≲ t * R x) ∧ (‖D (D χ) x‖ ≺₀ t)

private theorem translation_bounds {χ : Hy (X3 → ℝ)} (k : Ev (Test Set.univ χ))
    (b : CutBounds χ x t) (c : Hy Smear) :
    (‖translation χ c x‖ ≲ t * ‖c‖ * R x ^ 2) ∧
    (‖D (translation χ c) x‖ ≲ t * ‖c‖ * R x) ∧
    (‖D (D (translation χ c)) x‖ ≺₀ t * ‖c‖) := by
  unfold CutBounds at b
  constructor
  · unfold translation
    slab_bound [b]
  · slab_bound [b, k.mono (fun h => (translation_stencil h c).eval (Set.mem_univ x)),
      k.mono (fun h => translation_second h c x)]

private theorem size_normalize (g : Ev a.Good) {χ : Hy (X3 → ℝ)}
    (k : Ev (Test Set.univ χ)) (b : CutBounds χ x t) :
    size2 0 (normalize a χ).y x ≲ |size2 0 a.y x| + |t| * ‖center a‖ := by
  have e := (g.and k).mono fun h => normalized h.1 h.2 x
  vgrow [aux_size a.y x, aux_size (normalize a χ).y x, Ev.of_forall (R_pos x),
    translation_bounds k b (center a),
    e.mono (fun h => h.1), e.mono (fun h => h.2.1), e.mono (fun h => h.2.2.1)]

/-! ### Preparing a frame

Here `Original` has the hypotheses of `Theory`. We normalize then
feed to the energy argument, viewed here as an implication
`Prepared → Restored`.
-/

structure Original (a : Hy Frame) : Prop where
  good : Ev a.Good
  phase : ‖(yCore 0).ι a.u‖ ≲ 1
  cost : cost 0 a.y ≲ 1
  pen : penaltyRaw 0 a.u a.u ≺ 1
  eqn : ltwo (gauge 0 a.u - elliptic 0 a.y) ≺ 1
  moments : ‖moments a.y‖ ≺ 1
  quiet : Quiet a.u

namespace Original

variable (o : Original a)
include o

private theorem aux_pool :
    Pool fun x t => size2 0 a.y x ≲ Slab.cost 0 a.y * t := by
  pool_with [cost_pool (o.good.mono fun g => g.y.mono af_sub)]
  intro x t h
  ugrow [h, geom x]

private theorem bounded : ‖center a‖ ≲ 1 := by
  have u : ‖bulk a.v‖ ≲ 1 := by
    apply bulk_bound
    pool_with [o.aux_pool]
    intro x t h hx
    ugrow [h, o.cost, aux_first o.good x, fill_bound hx]
  have w : ‖bulk (G₀ a.Y)‖ ≲ 1 := by
    apply bulk_bound
    pool_with [o.aux_pool]
    intro x t h hx
    ugrow [h, o.cost, aux_first o.good x, fill_bound hx, G_bound a.Y x]
  unfold center
  vgrow [u, w]

private theorem eqn_pool :
    Pool fun x t => ‖gauge 0 a.u x - elliptic 0 a.y x‖ ≺₀ t := by
  pool_with [Pool.ltwo_bound (o.good.mono fun g =>
    ((test_gauge (m := 0) .rfl g.pair.toTest).sub'
      (test_elliptic .rfl (g.y.mono af_sub))).norm_sq)]
  intro x t h
  rw [show (fun [UIdx] => ‖gauge 0 a.u x - elliptic 0 a.y x‖) =
    fun [UIdx] => ‖(gauge 0 a.u - elliptic 0 a.y) x‖ from rfl]
  ugrow [h, o.eqn]

private theorem prepare {χ : Hy (X3 → ℝ)} (k : Ev (Test Set.univ χ))
    (C : Pool (CutBounds χ)) (ok : Ev (normalize a χ).OK) :
    Prepared (normalize a χ) := by
  refine ⟨ok, ?_, o.quiet⟩
  have p := o.good.mono (fun g => g.pair)
  pool_with [C, y_pool p, penalty_pool p o.pen, o.aux_pool, o.eqn_pool]
  intro x t b u f y e
  refine sampling ok ?_ ?_ f ?_
  · ugrow [size_normalize o.good k b, y, o.cost, o.bounded]
  · change ‖yval 0 a.u x‖ ≲ t
    ugrow [u, o.phase]
  · vgrow [e, (o.good.and k).mono (fun h => (normalized h.1 h.2 x).2.2.2),
      elliptic_hess (k.mono (fun h => (translation_stencil h (center a)).test)) x,
      (translation_bounds k b (center a)).2.2, o.bounded]

end Original

/-! ## Rigidity in the fill and removal of normalizations

When we have controlled gauging fields up to rigid motion,
the moments will pin that down too.
-/

private def rot (b : Frame) (z : X3) : X3 := whirlL (D b.y z)

private theorem rot_stencil {b} (g : Good b) :
    Stencil Set.univ (rot b) true (fun z i => whirlL (D (D b.y) z i)) :=
  (Stencil.of_test g.y.der).clm _

private theorem spin_whirl (d : I3 → Smear) (i j : I3) :
    spinL (whirlL d) i j = ((d j).2 i - (d i).2 j) / 2 := by
  change spin (whirl d) i j = _
  fin_cases i <;> fin_cases j <;> simp [spin, whirl] <;> ring

private theorem spin_rot {b} (g : Good b) (z : X3) (i j : I3) :
    spinL (rot b z) i j = (D b.Y z j i - D b.Y z i j) / 2 := by
  rw [rot, spin_whirl, (g.pack z).2.1]

private theorem der_via_rot {b} (g : Good b) (z : X3) :
    D b.Y z = fun i j =>
      (T₀ b.Y z i j + s₀ b.Y z * (1 : M3) i j) / 2 + spinL (rot b z) j i := by
  ext i j
  rw [spin_rot g]
  m_simp [T₀, s₀, shear, tr, tf]
  tensor_ring!

private def leftover (b : Frame) (z : X3) : X3 :=
  G₀ b.Y z + (s₀ b.Y z / 2) • z - (2:ℝ)⁻¹ • (T₀ b.Y z).mulVec z

private theorem leftover_eq {b} (g : Good b) (z : X3) :
    b.Y z - (spinL (rot b z)).mulVec z = leftover b z := by
  ext i
  m_simp [leftover, G₀, spin_rot g, T₀, s₀, shear, tr, tf]
  tensor_ring!

private def offset (b n : Frame) : Modes := (center b, bulk (rot n))

private theorem Shift.mode {b n} (s : Shift b n) (g : Good n) {z} (hz : z ∈ fill) :
    modeDensity b.y z - offset b n =
      ((n.v z, leftover n z), rot n z - bulk (rot n)) := by
  rw [modeDensity, offset, s.value z hz, s.first z hz, ← leftover_eq g z]
  apply Prod.ext
  · apply Prod.ext
    · exact add_sub_cancel_right ..
    · change n.Y z + (center b).2 - (spinL (rot n z)).mulVec z - (center b).2 = _
      dsimp; abel
  · rfl

private theorem ShearOut.left_small (sh : ShearOut a x t) (hx : Ev (x ∈ fill)) :
    ‖leftover a x‖ ≺₀ t := by
  unfold ShearOut at sh
  unfold leftover
  vgrow [fill_bound hx, sh, mulVec_bound (T₀ a.Y x) x]

private theorem hess_small (g : Ev a.Good) (l : LapseOut a x t) (sh : ShearOut a x t) :
    ‖D (D a.y) x‖ ≺₀ t := by
  have m : ‖D (D a.Y) x‖ ≺₀ t := by
    have e := g.mono fun h => curv_Y h.Y x
    unfold invert at e
    slab_bound [e, sh.2.1, sh.2.2.2.1]
  slab_bound [m, l.2.2, g.mono fun h => (h.pack x).2.2]

private theorem rot_flat (g : Ev a.Good) (r : Restored a) :
    Pool fun x t => Ev (x ∈ fill) → ‖rot a x - bulk (rot a)‖ ≺₀ t := by
  refine vector_flat (g.mono fun h => (rot_stencil h).fine) ?_
  pool_with [r.inside]
  intro x t h hx
  slab_bound [hess_small g (h hx).1 (h hx).2,
    g.mono (fun h => (rot_stencil h).eval (Set.mem_univ x))]

private theorem field_small (g : Ev a.Good) (l : LapseOut a x t) (sh : ShearOut a x t)
    (hx : Ev (x ∈ fill)) (k : ‖rot a x‖ ≺₀ t) :
    (‖a.y x‖ ≺₀ t) ∧ (‖D a.y x‖ ≺₀ t) := by
  have f := g.mono fun h => leftover_eq h x
  constructor
  · unfold y
    vgrow! [f, k, l.1, sh.left_small hx, mulVec_bound (spinL (rot a x)) x, fill_bound hx]
  · have m : ‖D a.Y x‖ ≺₀ t := by
      slab_bound [g.mono (fun h => der_via_rot h x), sh.1, sh.2.2.1, k]
    slab_bound [m, l.2.1, g.mono fun h => (h.pack x).2.1]

private theorem probe_diff {b} (g : Good b) (c : Modes) :
    moments b.y - c = (volume.real probeBall)⁻¹ •
      ∫ z in probeBall, (modeDensity b.y z - c) := by
  rw [integral_sub (test_modeDensity g.y).integrable.integrableOn
    (continuous_const.continuousOn.integrableOn_compact probeBall_compact),
    moments_eq, smul_sub, setIntegral_const, inv_smul_smul₀ probe_volume_pos.ne']

section
variable (o : Original a) {n : Hy Frame} (g : Ev n.Good)
  (r : Restored n)
include o g r

private theorem offset_small (s : Ev (Shift a n)) :
    (‖center a‖ ≺₀ 1) ∧ (‖bulk (rot n)‖ ≺₀ 1) := by
  have e := o.good.mono fun h => probe_diff h (offset a n)
  have u : ‖∫ z in probeBall, (modeDensity a.y z - offset a n)‖ ≺₀ 1 := by
    apply probe_tiny
    pool_with [r.inside, rot_flat g r]
    intro x t h k hx
    have w := (s.and (g.and hx)).mono fun l => l.1.mode l.2.1 l.2.2
    vgrow [w, k hx, (h hx).1.1, (h hx).2.left_small hx]
  have t : ‖offset a n‖ ≺₀ 1 := by vgrow! [e, u, o.moments]
  unfold offset at t
  vgrow [t]

private theorem inside_small (s : Ev (Shift a n)) :
    inside2 0 a.y ≺₀ 1 := by
  have c := offset_small o g r s
  apply Pool.ltwo_little
  pool_with [Pool.compact fill_compact, rot_flat g r, r.inside]
  intro x t tl k h
  rcases caseEv (x ∈ fill) with hx|hx
  · have w : ‖rot n x‖ ≺₀ t := by vgrow! [k hx, c, tl hx]
    have tny := field_small g (h hx).1 (h hx).2 hx w
    have ht := hess_small g (h hx).1 (h hx).2
    have b : size2 0 a.y x ≺₀ t := by
      vgrow [tny, ht, aux_size a.y x, fill_bound hx, tl hx, c,
        (s.and hx).mono (fun l => l.1.value x l.2),
        (s.and hx).mono (fun l => l.1.first x l.2),
        (s.and hx).mono (fun l => l.1.second x l.2)]
    ugrow [b, hx.mono (fun h => Set.indicator_of_mem h (size2 0 a.y))]
  · ugrow [hx.mono (fun h => Set.indicator_of_notMem h (size2 0 a.y))]

end

private theorem ycore_tiny (g : Ev a.Good) (p : Pool (Faint a)) :
    ‖(yCore 0).ι a.u‖ ≺ 1 := by
  have h : ltwo (yval 0 a.u) ≺₀ 1 := by
    apply Pool.ltwo_little
    pool_with [p]
    intro x t f
    ugrow [(phase_tiny g).mp f]
  ugrow [h, y_size (g.mono fun l => l.pair)]

private theorem conclude (run : ∀ {b}, Prepared b → Restored b) (o : Original a) :
    (inside2 0 a.y ≺ 1) ∧ ((cost 0 a.y ≺ 1) → (‖(yCore 0).ι a.u‖ ≺ 1)) := by
  obtain ⟨χ, k, one, C⟩ := remote
  have sh := (o.good.and one).mono fun l => shift_normalize l.1 l.2
  have ok := (o.good.and (k.and one)).mono fun l => normalize_ok l.1 l.2.1 l.2.2
  have g := ok.mono fun l => l.toGood
  have r := run (o.prepare k C ok)
  refine ⟨by ugrow [inside_small o g r sh], fun h =>
    ycore_tiny (a := normalize a χ) g (r.whole ?_)⟩
  pool_with [C, o.aux_pool]
  intro x t b y
  refine dusty g ?_
  ugrow [size_normalize o.good k b, y, h, offset_small o g r sh]

/-- Criterion for the AF positivity estimate: rigidity for prepared frames. -/
theorem criterion (run : ∀ {b}, Prepared b → Restored b) : Theory where
  positivity u ξ hu hw p c f e m q := by
    let b : Hy Frame := ⟨u, fun x => (ξ x).1, fun x => (ξ x).2⟩
    refine conclude run (a := b) ⟨?_, p, c, f, e, m, q⟩
    filter_upwards [hu, hw] with i h k
    exact ⟨h, k.fst.mono (Set.subset_univ _), k.snd.mono (Set.subset_univ _)⟩

end Frame

/-! ## Radial geometry

We have an inner and outer calculation to match at the
interface `rad = edge`. We smoothly extend radial coefficients
from `shell` all the way in; the formulas for their derivatives
are used only on the shell.
-/

def shell : Set X3 := {x | 1.5 < rad x}

def ρ (x : X3) : ℝ := (softRad x)⁻¹
def μ (x : X3) : ℝ := ρ x / 2
def n (x : X3) : X3 := ρ x • x
/-- Log derivative of μ on shell. -/
def β (x : X3) : X3 := -ρ x • n x

/-- Value of μ on interface. -/
def Q : ℝ := edge⁻¹ / 2

theorem Q_window : 0.26794 < Q ∧ Q < 0.26795 := by
  have p := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have e : Q = 2 - Real.sqrt 3 := by
    unfold Q
    field_simp [edge_pos.ne']
    unfold edge
    nlinarith
  rw [e]
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

theorem shell_open : IsOpen shell := isOpen_lt continuous_const rad_cont

theorem shell_sub : shell ⊆ punctured := by
  rintro x (h : 1.5 < rad x) (e : x = 0)
  rw [e, rad_zero] at h
  norm_num at h

theorem far_sub : far ⊆ shell := fun _ h => lt_trans (by norm_num : (1.5:ℝ) < 1.85) h

variable {x : X3}

theorem outer_far (hx : edge ≤ rad x) : x ∈ far := edge_window.1.trans_le hx

theorem soft_pos (x : X3) : 0 < softRad x := one_pos.trans_le (softRad_ge x)
theorem ρ_pos (x : X3) : 0 < ρ x := inv_pos.mpr (soft_pos x)
theorem ρ_le (x : X3) : ρ x ≤ 1 := inv_le_one_of_one_le₀ (softRad_ge x)
theorem μ_pos (x : X3) : 0 < μ x := half_pos (ρ_pos x)
theorem μ_le (x : X3) : μ x ≤ 1/2 := by unfold μ; gcongr; exact ρ_le _

theorem soft_shell (hx : x ∈ shell) : softRad x = rad x := softRad_eq (le_of_lt hx)

theorem ψ_eq (x : X3) : ψ x = 1 + μ x := by
  simp [ψ, μ, ρ, div_eq_mul_inv]

theorem μ_q (hx : x ∈ shell) : μ x = q x := by
  unfold μ ρ q
  rw [soft_shell hx]
  ring

theorem outer_μ (hx : edge ≤ rad x) : μ x ≤ Q := by
  unfold μ Q ρ
  rw [soft_shell (far_sub (outer_far hx))]
  gcongr
  exact edge_pos

theorem ρ_edge (hx : rad x = edge) : ρ x = edge⁻¹ := by
  rw [ρ, soft_shell (far_sub (outer_far hx.ge)), hx]

theorem μ_edge (hx : rad x = edge) : μ x = Q := by rw [μ, Q, ρ_edge hx]

theorem n_sq (hx : x ∈ shell) : ∑ i, n x i * n x i = 1 := by
  change n x ⬝ᵥ n x = 1
  rw [n, smul_dotProduct, dotProduct_smul, ← rad_sq, ←soft_shell hx, ρ,
    smul_eq_mul, smul_eq_mul]
  field_simp [(soft_pos x).ne']

theorem smooth_ρ : ContDiff ℝ ∞ ρ := smooth_softRad.inv (fun x => (soft_pos x).ne')
theorem smooth_μ : ContDiff ℝ ∞ μ := smooth_ρ.div_const 2
theorem smooth_n : ContDiff ℝ ∞ n := smooth_ρ.smul contDiff_id
theorem smooth_β : ContDiff ℝ ∞ β := smooth_ρ.neg.smul smooth_n

theorem soft_stencil : Stencil shell softRad false n := by
  refine ⟨.of smooth_softRad, fun x hx => ?_, by simp⟩
  have e : softRad =ᶠ[𝓝 x] rad :=
    (shell_open.eventually_mem hx).mono fun _ h => soft_shell h
  have d := stencil_rad (U:=shell) (fun _ h => rad_pos (shell_sub h))
  change ∀ i, D softRad x i = _
  rw [D_congr e, d.eval hx, n, ρ, soft_shell hx]
  intro i
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem ρ_stencil : Stencil shell ρ false (fun x i => -(ρ x ^ 2 * n x i)) := by
  apply change_grad (soft_stencil.inv (fun _ _ => (soft_pos _).ne'))
  simp [ρ, inv_pow]

theorem μ_stencil : Stencil shell μ false (fun x i => μ x * β x i) := by
  refine change_grad (ρ_stencil.div_const 2) (fun x _ i => ?_)
  m_simp [μ, β]
  ring

theorem ψ_stencil : Stencil shell ψ false (fun x i => μ x * β x i) := by
  rw [funext ψ_eq]
  exact change_grad ((Stencil.const _ _).add μ_stencil) (by simp)

theorem Dq (hx : x ∈ shell) : D q x = μ x • β x :=
  (D_congr ((shell_open.eventually_mem hx).mono fun _ h => (μ_q h).symm)).trans
    (μ_stencil.eval hx)

theorem n_stencil : Stencil shell n false
    (fun x i j => ρ x * ((1 : M3) i j - n x i * n x j)) := by
  refine change_grad (ρ_stencil.smul (.coord _)) (fun x _ i => ?_)
  ext j
  m_simp [n]
  tensor_ring!

theorem β_stencil : Stencil shell β false
    (fun x i j => 2 * β x i * β x j - ρ x ^ 2 * (1 : M3) i j) := by
  refine change_grad (ρ_stencil.neg.smul n_stencil) (fun x _ i => ?_)
  ext j
  m_simp [β]
  tensor_ring!

theorem β_sq (hx : x ∈ shell) : ∑ i, β x i * β x i = ρ x ^ 2 := by
  m_simp [β]
  tensor_ring! [n_sq hx]

theorem local_size {A : Type} [NormedAddCommGroup A] {f : X3 → A}
    (h : Continuous f) {x : Hy X3} (hx : Ev (x ∈ fill)) :
    ‖f x‖ ≲ 1 := by
  obtain ⟨c, hc⟩ := fill_compact.exists_bound_of_continuousOn h.continuousOn
  ugrow [hx.mono (fun q => hc x q)]

theorem out_far {x : Hy X3} (hx : Ev (x ∉ fill)) : Ev (x ∈ far) :=
  hx.mono (fun h => outer_far (le_of_not_ge h))

private theorem soft_size (x : Hy X3) : softRad x ≐ R x := by
  rcases caseEv (x ∈ fill) with h|h
  · ugrow [fill_bound h, local_size smooth_softRad.continuous h,
      Ev.of_forall (softRad_ge x)]
  · ugrow [(out_far h).mono (fun k => soft_shell (far_sub k)), rad_bound x,
      Ev.of_forall (softRad_ge x)]

theorem radial (x : Hy X3) :
    (ρ x ≐ 1 / R x) ∧ (μ x ≐ 1 / R x) ∧ (‖n x‖ ≲ 1) ∧ (‖β x‖ ≲ 1 / R x) := by
  unfold μ β n ρ
  vgrow [soft_size x, geom x]

theorem radial_D (x : Hy X3) :
    (‖D ρ x‖ ≲ 1 / R x ^ 2) ∧ (‖D μ x‖ ≲ 1 / R x ^ 2) ∧
    (‖D n x‖ ≲ 1 / R x) ∧ (‖D β x‖ ≲ 1 / R x ^ 2) := by
  rcases caseEv (x ∈ fill) with h|h
  · ugrow [fill_bound h, local_size (cont (Fine.of smooth_ρ).der) h,
      local_size (cont (Fine.of smooth_μ).der) h,
      local_size (cont (Fine.of smooth_n).der) h,
      local_size (cont (Fine.of smooth_β).der) h]
  · have s := (out_far h).mono (fun k => far_sub k)
    slab_bound [radial x, s.mono (fun k => ρ_stencil.eval k),
      s.mono (fun k => μ_stencil.eval k), s.mono (fun k => n_stencil.eval k),
      s.mono (fun k => β_stencil.eval k)]

/-- Switch on the lapse, shift and inverted-side gauging fields. -/
def gate (x : X3) : ℝ :=
  Real.smoothTransition ((x ⬝ᵥ x - (1.6:ℝ)^2) * 2)

theorem gate_smooth : ContDiff ℝ ∞ gate := by
  have h : Fine Set.univ (fun x => x ⬝ᵥ x) := by unfold dotProduct; stencil []
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_iff_contDiffAt.mpr (fun z => h z trivial)).sub contDiff_const).mul contDiff_const)

theorem gate_out (hx : x ∉ shell) : gate =ᶠ[𝓝 x] 0 := by
  have h : rad x ≤ 1.5 := not_lt.mp hx
  filter_upwards [rad_cont.continuousAt.eventually
    (gt_mem_nhds (show rad x < 1.6 by linarith))] with z hz
  apply Real.smoothTransition.zero_of_nonpos
  rw [← rad_sq]
  nlinarith [rad_nonneg z]

theorem gate_in (hx : x ∈ far) : gate =ᶠ[𝓝 x] 1 := by
  filter_upwards [rad_cont.continuousAt.eventually (lt_mem_nhds hx)] with z hz
  apply Real.smoothTransition.one_of_one_le
  rw [← rad_sq]
  nlinarith

theorem gate_size (x : Hy X3) : (gate x ≲ 1) ∧ (‖D gate x‖ ≲ 1 / R x) := by
  rcases caseEv (x ∈ fill) with h|h
  · ugrow [local_size gate_smooth.continuous h,
      local_size (cont (Fine.of gate_smooth).der) h, fill_bound h]
  · have g := (out_far h).mono (fun k => gate_in k)
    have e : Ev (gate x = 1) := g.mono (fun k => k.self_of_nhds)
    have d : Ev (D gate x = 0) :=
      g.mono (fun k => (D_congr k).trans ((Stencil.const _ _).eval (Set.mem_univ x)))
    vgrow [e, d]

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : X3 → A}

def switchOn (f : X3 → A) (x : X3) : A := gate x • f x

theorem switch_stencil (hf : Test Set.univ f) :
    Stencil Set.univ (switchOn f) true (fun x i => D gate x i • f x + gate x • D f x i) :=
  (Stencil.of_global _ gate_smooth).smul (.of_test hf)

theorem switch_test (hf : Test Set.univ f) : Test shell (switchOn f) := by
  refine { (switch_stencil hf).test with sub := ?_ }
  intro x hx
  by_contra hs
  exact notMem_tsupport_iff_eventuallyEq.mpr
    ((gate_out hs).mono (fun z hz => by rw [switchOn, hz, Pi.zero_apply, zero_smul]; rfl)) hx

theorem switch_far (f : X3 → A) (hx : x ∈ far) : switchOn f =ᶠ[𝓝 x] f :=
  (gate_in hx).mono (fun z hz => by rw [switchOn, hz, Pi.one_apply, one_smul])

end

/-! ## Separating the energy argument

Momentum and metric audits are independent. Both yield
nonnegativity in the L² pool. Together with `Quiet` for a single
test, that means the equality conditions for both audits hold.
-/

def Price {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (F : Hy (X3 → A)) (x : Hy X3) (t : Hy ℝ) : Prop :=
  (‖F x‖ ≲ t * R x) ∧ (‖D F x‖ ≲ t)

theorem switch_price {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : Hy (X3 → A)} (hf : Ev (Test Set.univ F)) {x t}
    (h : Price F x t) : Price (switchOn F) x t := by
  unfold Price at *
  constructor
  · unfold switchOn
    vgrow [gate_size x, h]
  · slab_bound [gate_size x, h, geom x, hf.mono (fun g => (switch_stencil g).eval (Set.mem_univ x))]

namespace Frame

def momentValue (a : Frame) (X : X3 → X3) : ℝ :=
  kinetic a.u - shift a.u X

def metricValue (a : Frame) : ℝ :=
  flatEnergy 1 (fun x => a.V x - switchOn a.s x • (1 : M3) + strainFlat 1 a.Y x) -
  flatEnergy q (fun x => a.V x + (switchOn a.s x / q x) • (1 : M3) +
    strainFlat q (switchOn a.Y) x)

variable {a : Hy Frame}

def MomentBill (a : Hy Frame) : Prop :=
  ∃ X : Hy (X3 → X3), Ev (Test shell X) ∧ Pool (Price X) ∧
  ∃ P, Audit (a.momentValue X) P ∧ (Pool P →
    (Pool fun x t => Ev (x ∈ fill) → LapseOut a x t) ∧
    (Pool (Dust a) → Pool fun x t => ‖a.p x‖ ≺₀ t))

def MetricBill (a : Hy Frame) : Prop :=
  ∃ P, Audit a.metricValue P ∧ (Pool P →
    (Pool fun x t => Ev (x ∈ fill) → ShearOut a x t) ∧
    (Pool (Dust a) → Pool fun x t => (‖a.V x‖ ≺₀ t * R x) ∧ (‖D a.V x‖ ≺₀ t)))

private theorem allowance (ha : Prepared a) {X : Hy (X3 → X3)}
    (k : Ev (Test shell X)) (h : Pool (Price X)) :
    max (a.metricValue + a.momentValue X) 0 ≺ 1 := by
  let ξ : Hy Smearing := fun x => (switchOn a.s x, X x)
  have g := ha.ok.mono fun b => switch_test b.s
  have s : Ev (Test punctured ξ) :=
    (g.and k).mono fun l => (l.1.prod l.2).mono shell_sub
  have b : ltwo (hval 0 ξ) ≲ 1 := by
    apply Pool.ltwo
    pool_with [ha.pool, h]
    intro x t m n
    have p : Price (switchOn a.s) x t :=
      switch_price (ha.ok.mono fun b => b.s) (by unfold Price; ugrow [m.size])
    have e := (g.and k).mono fun l =>
      ((Stencil.of_test (l.1.mono (Set.subset_univ _))).pair
        (.of_test (l.2.mono (Set.subset_univ _)))).eval (Set.mem_univ x)
    unfold Price at p n
    unfold hval ξ
    slab_bound [e, p, n, geom x]
  unfold momentValue
  simp only [← add_sub_assoc]
  exact ha.quiet ξ a.Y (switchOn a.Y) s
    (ha.ok.mono fun b => b.Y)
    (ha.ok.mono fun b => (switch_test b.Y).mono shell_sub)
    (by ugrow [b, h_size (s.mono fun l => l.mono af_sub)])

theorem restore (ha : Prepared a) (h : MomentBill a) (k : MetricBill a) : Restored a := by
  obtain ⟨X, xt, xp, P, m, l⟩ := h
  obtain ⟨Z, n, r⟩ := k
  have c := (n.add m).settle (allowance ha xt xp)
  obtain ⟨u, v⟩ := l (c.mono fun _ _ w => w.2)
  obtain ⟨s, t⟩ := r (c.mono fun _ _ w => w.1)
  constructor
  · pool_with [u, s]
    exact fun _ _ f g hx => ⟨f hx, g hx⟩
  · intro d
    pool_with [v d, t d]
    exact fun _ _ f g => ⟨g.1, g.2, f⟩

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass
