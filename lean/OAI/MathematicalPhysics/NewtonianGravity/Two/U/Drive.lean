module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Spec
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Duplicate
import OAI.MathematicalPhysics.NewtonianGravity.Directional
import OAI.MathematicalPhysics.NewtonianGravity.Convergence

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

open Filter Stage
open scoped Topology ContDiff

/-! ### Derivative packaging -/

/-- Point and two directions. -/
structure Probe (E : Type) where
  z : E
  u : E
  v : E

private theorem nz : (ω : ℕ∞ω) ≠ 0 := WithTop.top_ne_coe
private theorem ni : (ω : ℕ∞ω) ≠ ∞ := WithTop.top_ne_coe

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Probe

variable (P : Probe E)

def first (f : E → ℝ) := fderiv ℝ f P.z P.u

def tangent (f : E → ℝ) (z : E) := fderiv ℝ f z P.v

def mixed (f : E → ℝ) := P.first (P.tangent f)

/-- Value and derivatives along the probe. -/
private structure Jet (f : E → ℝ) (x a y b : ℝ) : Prop where
  smooth : ContDiffAt ℝ ω f P.z
  value : f P.z = x
  du : Dx P.z P.u f a
  dv : Dx P.z P.v f y
  dm : Dx P.z P.u (P.tangent f) b


private theorem jet {f : E → ℝ} (hf : ContDiffAt ℝ ω f P.z) :
    P.Jet f (f P.z) (P.first f) (P.tangent f P.z) (P.mixed f) :=
  ⟨hf, rfl, Dx.fderiv (hf.differentiableAt nz) _, Dx.fderiv (hf.differentiableAt nz) _,
    Dx.fderiv (((hf.fderiv_right le_top).clm_apply contDiffAt_const).differentiableAt nz) _⟩

private theorem fixed (c : ℝ) : P.Jet (fun _ => c) c 0 0 0 :=
  ⟨contDiffAt_const, rfl, Dx.const .., Dx.const ..,
    (Dx.const ..).congr_of_eventuallyEq (Eventually.of_forall fun _ => (Dx.const ..).eq)⟩

private theorem lin (L : E →L[ℝ] ℝ) : P.Jet L (L P.z) (L P.u) (L P.v) 0 :=
  ⟨L.contDiff.contDiffAt, rfl, Dx.clm .., Dx.clm ..,
    (Dx.const ..).congr_of_eventuallyEq (Eventually.of_forall fun _ => (Dx.clm ..).eq)⟩

variable {P} {f g : E → ℝ} {x a y b w c z d : ℝ}

private theorem Jet.add (hf : P.Jet f x a y b) (hg : P.Jet g w c z d) :
    P.Jet (fun t => f t + g t) (x+w) (a+c) (y+z) (b+d) := by
  refine ⟨hf.smooth.add hg.smooth, congrArg₂ (·+·) hf.value hg.value,
    hf.du.add hg.du, hf.dv.add hg.dv, (hf.dm.add hg.dm).congr_of_eventuallyEq ?_⟩
  filter_upwards [hf.smooth.eventually ni, hg.smooth.eventually ni] with t i j
  exact ((Dx.fderiv (i.differentiableAt nz) _).add (Dx.fderiv (j.differentiableAt nz) _)).eq

private theorem Jet.sub (hf : P.Jet f x a y b) (hg : P.Jet g w c z d) :
    P.Jet (fun t => f t - g t) (x-w) (a-c) (y-z) (b-d) := by
  refine ⟨hf.smooth.sub hg.smooth, congrArg₂ (·-·) hf.value hg.value,
    hf.du.sub hg.du, hf.dv.sub hg.dv, (hf.dm.sub hg.dm).congr_of_eventuallyEq ?_⟩
  filter_upwards [hf.smooth.eventually ni, hg.smooth.eventually ni] with t i j
  exact ((Dx.fderiv (i.differentiableAt nz) _).sub (Dx.fderiv (j.differentiableAt nz) _)).eq

private theorem Jet.mul (hf : P.Jet f x a y b) (hg : P.Jet g w c z d) :
    P.Jet (fun t => f t * g t) (x*w) (a*w+x*c) (y*w+x*z) ((b*w+y*c)+(a*z+x*d)) := by
  have fy : P.tangent f P.z = y := hf.dv.eq
  have gz : P.tangent g P.z = z := hg.dv.eq
  have fx := hf.value
  have gw := hg.value
  subst x w y z
  refine ⟨hf.smooth.mul hg.smooth, rfl, hf.du.mul hg.du, hf.dv.mul hg.dv,
    ((hf.dm.mul hg.du).add (hf.du.mul hg.dm)).congr_of_eventuallyEq ?_⟩
  filter_upwards [hf.smooth.eventually ni, hg.smooth.eventually ni] with t i j
  exact ((Dx.fderiv (i.differentiableAt nz) _).mul (Dx.fderiv (j.differentiableAt nz) _)).eq

private theorem Jet.germ (hf : P.Jet f x a y b) (e : g =ᶠ[𝓝 P.z] f) :
    P.Jet g x a y b :=
  ⟨hf.smooth.congr_of_eventuallyEq e, e.self_of_nhds.trans hf.value,
    hf.du.congr_of_eventuallyEq e, hf.dv.congr_of_eventuallyEq e,
    hf.dm.congr_of_eventuallyEq (e.eventuallyEq_nhds.mono fun _ h =>
      DFunLike.congr_fun h.fderiv_eq _)⟩

theorem zero : P.first (fun _ => 0) = 0 ∧ P.mixed (fun _ => 0) = 0 :=
  ⟨(P.fixed 0).du.eq, (P.fixed 0).dm.eq⟩

theorem conv [FiniteDimensional ℝ E] {F : ℕ → E → ℝ} (h : CConv ω atTop P.z F f) :
    Tendsto (fun k => P.first (F k)) atTop (𝓝 (P.first f)) ∧
      Tendsto (fun k => P.mixed (F k)) atTop (𝓝 (P.mixed f)) := by
  have one {G : ℕ → E → ℝ} {g : E → ℝ} (c : CConv ω atTop P.z G g) (u : E) :=
    (c.fderiv (k' := ω) le_top).clm_apply (cConv_const (tendsto_const_nhds (x := u)))
  exact ⟨(one h P.u).tendsto_center, (one (one h P.v) P.u).tendsto_center⟩

def response (P : Probe E) (X : E → Q) := P.first fun z => X z 0

def interaction (P : Probe E) (X : E → Q) := P.mixed fun z => X z 0

/-- A position input: duplicated value and an axis derivative. -/
structure Snap (P : Probe E) (X : E → Q) (x v : ℝ) : Prop where
  smooth : ContDiffAt ℝ ω X P.z
  value (j) : X P.z j = x
  zero : P.tangent (fun z => X z 0) P.z = 0
  one : P.tangent (fun z => X z 1) P.z = v

variable {X : E → Q} {v : ℝ}

private theorem Snap.left (h : P.Snap X x v) :
    P.Jet (fun z => X z 0) x (P.response X) 0 (P.interaction X) := by
  rw [← h.value 0, ← h.zero]
  exact P.jet (cdQ_iff.mp h.smooth _)

private theorem Snap.right (h : P.Snap X x v) :
    P.Jet (fun z => X z 1) x (P.first (fun z => X z 1)) v (P.mixed (fun z => X z 1)) := by
  rw [← h.value 1, ← h.one]
  exact P.jet (cdQ_iff.mp h.smooth _)

end Probe

/-! ### Variation law in a local Euler equation -/

variable {n : ℕ}

/-- Residual at an interior site, X position there, Y incoming,
Z outgoing (orientation rev). Also the momentum gap at a cut
for the default orientation. -/
def euler (D : Dyn n) (i : ZMod n) (rev : Bool) (X Y Z : Q) : Q :=
  D.grad i X + D.edgeMix (!rev) i Y + D.edgeMix rev i Z

/-- Earlier of the two neighbors (first one if walking forward). -/
def past (rev : Bool) (y z : ℝ) := if rev then z else y

namespace Probe

/-- First and mixed variation formulas for the residual in coordinate zero.
Vary site and edge data to get the first response;
vary the coupling to get the mixed response. -/
def Rule (P : Probe E) (D : E → Dyn n) (a t : ZMod n → ℝ) (c b : ℝ) : Prop :=
  ∀ ⦃X Y Z : E → Q⦄ ⦃R : E → ℝ⦄ ⦃x v y w z u : ℝ⦄,
    P.Snap X x v → P.Snap Y y w → P.Snap Z z u →
    ∀ (i : ZMod n) (rev : Bool),
    (∀ s, R s = euler (D s) i rev (X s) (Y s) (Z s) 0) →
    (b = 0 → P.first R =
      2*x * P.response X - a i + (P.response Y + t (edge (!rev) i)*y) +
        (P.response Z + t (edge rev i)*z)) ∧
    P.mixed R = 2*x * P.interaction X + P.interaction Y + P.interaction Z
      - c*v + b*(v + past rev w u)

private structure Entry (P : Probe E) (D : E → Dyn n) (A : ℝ)
    (a t : ZMod n → ℝ) (c b : ℝ) : Prop where
  site (i) : P.Jet (fun s => (D s).A i) A (a i) 0 0
  wt (i) : P.Jet (fun s => (D s).wt i) 1 (t i) 0 0
  cs : P.Jet (fun s => (D s).c) 0 c 0 0
  bs : P.Jet (fun s => (D s).b) 0 b 0 0

namespace Entry

variable {P : Probe E} {D : E → Dyn n} {A : ℝ} {a t : ZMod n → ℝ} {c b : ℝ}
variable {X : E → Q} {x v : ℝ}

private theorem grad (h : P.Entry D A a t c b) (hx : P.Snap X x v) (i : ZMod n) :
    P.Jet (fun s => (D s).grad i (X s) 0) (x*x - A)
      (2*x * P.response X - a i + b*x) 0
      (2*x * P.interaction X + c*(-v) + b*v) := by
  have l := hx.left
  have r := hx.right
  have e := (((l.mul l).sub (h.site i)).add (h.cs.mul (l.sub r))).add (h.bs.mul r)
  have m (y : ℝ) : y*x + x*y = 2*x*y := by rw [mul_comm y, two_mul, add_mul]
  simp only [zero_mul, mul_zero, add_zero, zero_add, zero_sub, sub_zero, sub_self, m] at e
  simp only [Dyn.grad, PiLp.add_apply, PiLp.sub_apply, sqs_apply, sq]
  exact e

private def off (rev : Bool) (s : ℝ) := if rev then s else 0

private theorem link (h : P.Entry D A a t c b)
    (hx : P.Snap X x v) (i : ZMod n) (rev : Bool) :
    P.Jet (fun s => (D s).edgeMix rev i (X s) 0) x
      (t (edge rev i)*x + P.response X + off rev (b*x)) 0
      (P.interaction X + off rev (b*v)) := by
  have l := (h.wt (edge rev i)).mul hx.left
  simp only [zero_mul, mul_zero, one_mul, zero_add] at l
  cases rev with
  | false =>
    rw [off, off, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, add_zero, add_zero]
    exact l
  | true =>
    have w := l.add (h.bs.mul hx.right)
    simp only [zero_mul, zero_add, add_zero] at w
    exact w

private theorem rule (h : P.Entry D A a t c b) : P.Rule D a t c b := by
  intro X Y Z R x v y w z u hx hy hz i rev hr
  have j := (((h.grad hx i).add (h.link hy i (!rev))).add (h.link hz i rev)).germ
    (Eventually.of_forall hr)
  constructor
  · rintro rfl
    have no (r : Bool) : off r 0 = 0 := by cases r <;> rfl
    refine j.du.eq.trans ?_
    rw [zero_mul, zero_mul, zero_mul, no, no, add_zero, add_zero, add_zero,
      add_comm (_ * y), add_comm (_ * z)]
  · refine j.dm.eq.trans ?_
    rw [sub_eq_add_neg, mul_neg, mul_add]
    cases rev <;> dsimp [off, past] <;> rw [add_zero] <;> ac_rfl

end Entry
end Probe

abbrev Room (n : ℕ) := Par n × Q

def other : Q := !₂[0,1]

/-- Measure derivative along parameter change and along second position. -/
def test (A q : ℝ) (w : Par n) : Probe (Room n) :=
  ⟨(base n A, diag q), (w,0), (0, other)⟩

def synchronous (m : Mode) (σ : ℝ) := if m = .stagger then 0 else σ
def staggered (m : Mode) (σ : ℝ) := if m = .stagger then σ else 0

section

variable [NeZero n]

def System (m : Mode) (s : Room n) : Dyn n := m.dyn s.1

theorem rule (m : Mode) (A q : ℝ) (a t : ZMod n → ℝ) (σ : ℝ)
    (ha : m = .mirror → ∀ i, a i = a 0)
    (ht : (m = .stagger ∨ m = .sync) → ∀ i, t i = 0) :
    (test A q ((a,t),σ)).Rule (System m) a t (synchronous m σ) (staggered m σ) := by
  let P := test A q ((a,t),σ)
  let par := ContinuousLinearMap.fst ℝ (Par n) Q
  let old := (ContinuousLinearMap.fst ℝ (Par0 n) ℝ).comp par
  let aa := (ContinuousLinearMap.fst ℝ _ _).comp old
  let tt := (ContinuousLinearMap.snd ℝ _ _).comp old
  have p2 := P.lin ((ContinuousLinearMap.snd ℝ _ _).comp par)
  refine Probe.Entry.rule (A := A) ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · dsimp only [System, Mode.dyn]
    split
    · rename_i e
      rw [ha e i]
      exact P.lin ((ContinuousLinearMap.proj 0).comp aa)
    · exact P.lin ((ContinuousLinearMap.proj i).comp aa)
  · have j : P.Jet (fun s => (System m s).t i) 1 (t i) 0 0 := by
      dsimp only [System, Mode.dyn]
      split
      · rename_i e
        rw [ht e i]
        exact P.fixed _
      · exact P.lin ((ContinuousLinearMap.proj i).comp tt)
    exact j.germ ((coeff_fst (n := n) m A (diag q)).eventually.mono
      fun _ h => Dyn.wt_eq _ h.good i)
  · dsimp only [System, Mode.dyn, synchronous]
    split
    · exact P.fixed _
    · exact p2
  · dsimp only [System, Mode.dyn, staggered]
    split
    · exact p2
    · exact P.fixed _

variable {A q : ℝ}

theorem base_snap {X : Room n → Q} (c : ContDiffAt ℝ ω X (base n A, diag q))
    {f : ℝ → ℝ} (e : ∀ᶠ x in 𝓝 (diag q), ∀ j, X (base n A, x) j = f (x j))
    {v : ℝ} (d : HasDerivAt f v q) (w : Par n) :
    (test A q w).Snap X (f q) v := by
  have turn (j : Fin 2) :
      (test A q w).tangent (fun z => X z j) (test A q w).z = other j * v := by
    have h := ((cdQ_iff.mp c j).differentiableAt nz).hasFDerivAt.comp (diag q)
      (hasFDerivAt_prodMk_right (base n A) (diag q))
    exact DFunLike.congr_fun (h.unique
      ((d.hasFDerivAt.comp _ (coord j).hasFDerivAt).congr_of_eventuallyEq
        (e.mono fun _ r => r j))) other
  exact ⟨c, e.self_of_nhds, (turn 0).trans (zero_mul _), (turn 1).trans (one_mul _)⟩

theorem response_center (w : Par n) :
    (test A q w).response Prod.snd = 0 ∧ (test A q w).interaction Prod.snd = 0 :=
  let j := (test A q w).lin ((coord 0).comp (ContinuousLinearMap.snd ℝ (Par n) Q))
  ⟨j.du.eq, j.dm.eq⟩

end

/-- Interpret mixed probe reading as variation in the position derivative. -/
theorem probe_curried {f : E → Q → Q} {x : E} {q : Q}
    (c : ContDiffAt ℝ ω (Function.uncurry f) (x,q)) (w : E) :
    (Probe.mk (x,q) (w,0) (0,other)).mixed (fun z => f z.1 z.2 0) =
      fderiv ℝ (fun p => fderiv ℝ (f p) q) x w other 0 := by
  let P : Probe (E × Q) := ⟨(x,q),(w,0),(0,other)⟩
  have dm := (P.jet (cdQ_iff.mp c 0)).dm.comp (f := fun p => (p,q)) ((Dx.id x w).prodMk (Dx.const x w q))
  have g := Dx.fderiv ((ContDiffAt.fderiv (g := fun _ => q) c contDiffAt_const le_top).differentiableAt nz) w
  refine dm.eq.symm.trans (((g.clm_comp
    ((coord 0).comp (ContinuousLinearMap.apply ℝ Q other))).congr_of_eventuallyEq ?_).eq)
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (c.eventually ni)] with p hp
  have s := (hp.differentiableAt nz)
  have v := Dx.fderiv s (0,other)
  exact (v.clm_comp (coord 0)).eq.trans (congrArg (coord 0)
    (v.comp (f := fun y => (p,y)) ((Dx.const q other p).prodMk (Dx.id q other))).eq.symm)

/-! ### Applying the probes along duplicated orbits -/

open Scalar Transmit

section

variable (D : Dyn n) (i : ZMod n)

private theorem euler_add (rev : Bool) (X Y Z : Q) :
    euler D i rev X Y Z =
      (D.half i X + D.edgeMix (!rev) i Y) + (D.half i X + D.edgeMix rev i Z) := by
  have e : D.half i X + D.half i X = D.grad i X := by
    rw [Dyn.half, ← add_smul, add_halves, one_smul]
  rw [euler, ← e, add_assoc]
  ac_rfl

private theorem walk_euler (rev : Bool) (z : P4) (j : ℕ) :
    0 = euler D (i + sign rev (j+1)) rev
      (D.walk rev i (j+1) z).1 (D.walk rev i j z).1 (D.walk rev i (j+2) z).1 := by
  have ineq := ((D.hop_eq_iff rev (i + sign rev j)
    (D.walk rev i j z) (D.walk rev i (j+1) z)).mp rfl).2
  have out := ((D.hop_eq_iff rev (i + sign rev (j+1))
    (D.walk rev i (j+1) z) (D.walk rev i (j+2) z)).mp rfl).1
  rw [add_assoc, ← sign_add] at ineq
  rw [euler_add, ← ineq, ← out, side_not, neg_add_cancel]

private theorem cut_euler (x a b : Q) :
    a - b = euler D i false x (D.walk true i 1 (x,b)).1 (D.walk false i 1 (x,a)).1 := by
  rw [Dyn.walk_one, Dyn.walk_one, euler_add]
  have l := ((D.hop_eq_iff true i (x,b) _).mp rfl).1
  have r := ((D.hop_eq_iff false i (x,a) _).mp rfl).1
  exact (add_comm a (-b)).trans (congrArg₂ (·+·) l r)

private theorem walk_phase [NeZero n] (rev : Bool) (z : P4) (k r : ℕ) :
    D.walk rev i (n*k+r) z = D.walk rev i r ((D.enter i).symm
      ((either rev D.full)^[k] (D.enter i z))) := by
  have shift : sign rev (n*k) = (0:ZMod n) := by
    cases rev
    · rw [sign_false, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · rw [sign_true, Nat.cast_mul, ZMod.natCast_self, zero_mul, neg_zero]
  rw [either_full, ← (D.enter_walk rev i).iterate_right k, Equiv.symm_apply_apply,
    D.walk_add, Equiv.trans_apply, shift, add_zero, D.walk_mul]

end

variable [NeZero n]

private theorem bounded_rows {x : ℕ → ℝ}
    (h : ∀ r : Fin n, ∃ y, Tendsto (fun k => x (n*k+r)) atTop (𝓝 y)) : Bounded x := by
  have b (r : Fin n) : Bounded (fun k => x (n*k+r)) := by
    obtain ⟨_, t⟩ := h r
    obtain ⟨B, hb⟩ := t.abs.bddAbove_range
    exact ⟨B, fun k => hb ⟨k, rfl⟩⟩
  choose B hB using b
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  refine ⟨M, fun j => ?_⟩
  let r : Fin n := ⟨j%n, Nat.mod_lt _ (NeZero.pos _)⟩
  rw [← Nat.div_add_mod j n]
  exact (hB r _).trans (hM ⟨r, rfl⟩)

namespace Kit

variable {m : Mode} {A : ℝ} (K : Kit m n A) (i : ZMod n)

/-- Positions on either half-orbit of the joint pair. -/
def seq (C : Joint) (d : Bool) (j : ℕ) (s : Room n) :=
  ((System m s).walk d i j (s.2, (K.arm i C d).v s.1 s.2)).1

/-- First coordinate of momentum gap. -/
def reading (C : Joint) (s : Room n) := (K.pair i C).gap s.1 s.2 0

theorem seq_euler (C : Joint) (d : Bool) (j : ℕ) (s : Room n) :
    0 = euler (System m s) (i + sign d (j+1)) d
      (K.seq i C d (j+1) s) (K.seq i C d j s) (K.seq i C d (j+2) s) 0 :=
  congrArg (coord 0) (walk_euler ..)

theorem gap_euler (C : Joint) (s : Room n) :
    K.reading i C s =
      euler (System m s) i false
        (K.seq i C false 0 s) (K.seq i C true 1 s) (K.seq i C false 1 s) 0 :=
  congrArg (coord 0) (cut_euler ..)

variable {C : Joint} (hc : Meets A C)
include hc

private theorem seq_smooth (d : Bool) (j : ℕ) :
    ContDiffAt ℝ ω (K.seq i C d j) (base n A, diag C.q) :=
  ((coeff_fst m A _).walk d i j (contDiffAt_snd.prodMk (K.arm_branch i hc d).smooth)).fst

private theorem seq_at (d : Bool) (j : ℕ) :
    ∀ᶠ x in 𝓝 (diag C.q), ∀ l, K.seq i C d j (base n A,x) l =
      position A (C.halfGraph d) j (x l) := by
  have e := K.arm_ref i hc d
  rw [show K.saddle.p0 = base n A from rfl] at e
  filter_upwards [e] with x h l
  dsimp only [seq, System]
  rw [h]
  have u := walk_slice m A d i l j (x, orientGraph d (C.halfGraph d) x)
  rw [slice_graph] at u
  exact congrArg Prod.fst u

/-- On each phase subsequence we have smooth convergence of positions,
by saddle convergence followed by a finite walk. -/
private theorem seq_conv (d : Bool) (r : ℕ) :
    ∃ limit, CConv ω atTop (base n A, diag C.q) (fun k => K.seq i C d (n*k+r)) limit := by
  have c := (K.T.branch (K.arm_branch i hc d)).orbit
  have f := coeff_fst (n := n) m A (K.saddle.o (base n A))
  have cd := (f.walk d i r (f.enter_inv i contDiffAt_snd)).fst
  refine ⟨_, ((cConv_id.fst.prodMk c).post (cConv_fixed (cd.eventually ni))).congr
    (Eventually.of_forall fun z => congrArg Prod.fst (walk_phase ..)) .rfl⟩

theorem seq_bounds (w : Par n) (d : Bool) :
    Bounded (fun j => (test A C.q w).response (K.seq i C d j)) ∧
      Bounded (fun j => (test A C.q w).interaction (K.seq i C d j)) := by
  choose l c using K.seq_conv i hc d
  have t (r : Fin n) := Probe.conv (P := test A C.q w) ((c r).clm (coord 0))
  exact ⟨bounded_rows (n := n) (fun r => ⟨_, (t r).1⟩), bounded_rows (n := n) (fun r => ⟨_, (t r).2⟩)⟩

def coupling (C : Joint) : ℝ :=
  fderiv ℝ (fun p => fderiv ℝ ((K.pair i C).gap p) (diag C.q)) (base n A)
    (0,1) other 0

theorem mixed_eq :
    (test A C.q (0,1)).mixed (K.reading i C) = K.coupling i C :=
  probe_curried (K.gap_smooth i hc) _

theorem reading_smooth :
    ContDiffAt ℝ ω (K.reading i C) (base n A, diag C.q) :=
  cdQ_iff.mp (K.gap_smooth i hc) 0

end Kit

namespace Sample.Certified

variable {m : Mode} {X T : Sample} {asym : Bool} (h : X.Certified asym T)
variable (K : Kit m n X.A) (i : ZMod n)

include h in
theorem snap (r : Bool) (w : Par n) (d : Bool) (j : ℕ) :
    (test X.A X.q w).Snap (K.seq i (X.contact r) d j) (X.x (r ^^ d) j) (X.v (r ^^ d) j) := by
  have hc := (h.touch K.scalar r).toMeets
  have e : (X.contact r).halfGraph d = X.graph (r ^^ d) := by cases d <;> cases r <;> rfl
  have u := K.seq_at i hc d j
  rw [e] at u
  rw [← h.position_center]
  exact base_snap (K.seq_smooth i hc d j) u (h.position_deriv _ _) w

/-! ### Displacement reading -/

omit [NeZero n] in
private theorem site (d : Bool) (j : ℕ) : (siteAt d j : ZMod n) = Stage.sign d j := by
  cases d
  · simp only [siteAt, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, sign_false]
  · simp only [siteAt, ↓reduceIte, Int.cast_neg, Int.cast_natCast, sign_true]

omit [NeZero n] in
private theorem link (d : Bool) (j : ℕ) :
    i + (edgeAt d j : ZMod n) = edge d (i + Stage.sign d j) := by
  cases d
  · simp only [edgeAt, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, sign_false, edge_false]
  · simp only [edgeAt, ↓reduceIte, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      Int.cast_one, sign_true, edge_true, add_sub_assoc]

private theorem solve {a b c u v w : ℝ}
    (e : 0 = a-u + (b+v) + (c+w)) : a+b+c = u-v-w := by
  rw [← sub_eq_zero, sub_sub, e]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  ac_rfl

include h

/-- Near-vanishing detected by the stencils, given vanishing of the
momentum gap variation. -/
theorem small (r : Bool) {a t : ZMod n → ℝ}
    (ha : m = .mirror → ∀ j, a j = a 0)
    (ht : (m = .stagger ∨ m = .sync) → ∀ j, t j = 0)
    (zero : (test X.A X.q ((a,t),0)).first (K.reading i (X.contact r)) = 0)
    {H : ℝ} (hH : 0 ≤ H) (aH : ∀ j, |a j| ≤ H) (tH : ∀ j, |t j| ≤ H) :
    |(T.V r).op a i - (T.W r).op t i| ≤ 1e-5*H := by
  let P := test X.A X.q ((a,t),0)
  have snap := h.snap K i r ((a,t),0)
  let y := fun d j => P.response (K.seq i (X.contact r) d j)
  have c (d) : P.response (K.seq i (X.contact r) d 0) = 0 := (response_center _).1
  have b : staggered m 0 = 0 := ite_self ..
  have g := rule m X.A X.q a t 0 ha ht
  rw [Stencil.op_apply, Stencil.op_apply]
  refine h.reading (y := y) hH (fun _ => aH _) (fun _ => tH _) (fun d => ?_) ?_
  · refine ⟨c d, (K.seq_bounds i (h.touch K.scalar r).toMeets _ d).1, fun j => ?_⟩
    have e := (g (snap d (j+1)) (snap d j) (snap d (j+2)) _ d (K.seq_euler i _ d j)).1 b
    unfold Stencil.lift
    rw [site, link, link, ← edge_next d (i + Stage.sign d j), add_assoc, ← sign_add]
    exact solve ((Probe.zero (P := P)).1.symm.trans e)
  · have e := (g (snap false 0) (snap true 1) (snap false 1) i false
      (K.gap_euler i (X.contact r))).1 b
    rw [zero, c, mul_zero, zero_sub, add_assoc] at e
    unfold force Stencil.lift
    rw [Int.cast_zero, add_zero, link, link, Stage.sign_zero, Stage.sign_zero, add_zero, add_comm]
    exact (neg_add_eq_zero.mp e.symm).symm

/-! ### Coupling -/

private structure Change (X : Sample) (r : Bool) (c b k : ℝ) (y : Bool → ℕ → ℝ) : Prop where
  center (d) : y d 0 = 0
  bound (d) : Bounded (y d)
  interior (d j) : row (diagonal (X.x (r ^^ d))) (y d) j =
    let v := X.v (r ^^ d)
    c * v (j+1) - b * (v (j+1) + past d (v j) (v (j+2)))
  center_gap : k = y true 1 + y false 1 - c + b * (1 + X.v (r ^^ true) 1)

private theorem change_witness (r : Bool) :
    ∃ y, Change X r (synchronous m 1) (staggered m 1) (K.coupling i (X.contact r)) y := by
  let P := test X.A X.q (((0,0):Par0 n),1)
  have snap := h.snap K i r (0,1)
  have c (d) : P.interaction (K.seq i (X.contact r) d 0) = 0 := (response_center _).2
  have g := rule m X.A X.q (0 : ZMod n → ℝ) 0 1 (fun _ _ => rfl) (fun _ _ => rfl)
  have hc := (h.touch K.scalar r).toMeets
  refine ⟨fun d j => P.interaction (K.seq i (X.contact r) d j), c,
    fun d => (K.seq_bounds i hc _ d).2, fun d j => ?_, ?_⟩
  · have e := (g (snap d (j+1)) (snap d j) (snap d (j+2)) _ d (K.seq_euler i _ d j)).2
    dsimp only
    rw [← sub_eq_zero, sub_sub_eq_add_sub, add_sub_right_comm]
    exact e.symm.trans (Probe.zero (P := P)).2
  · have e := (g (snap false 0) (snap true 1) (snap false 1) i false
      (K.gap_euler i (X.contact r))).2
    rw [v_zero, mul_one, c, mul_zero, zero_add] at e
    exact (K.mixed_eq i hc).symm.trans e

variable {r : Bool} {k : ℝ} {y : Bool → ℕ → ℝ}

private theorem synchronous_neg (g : Change X r 1 0 k y) : k < 0 := by
  have m (d) : |y d 1| ≤ 0.09 := by
    refine jacobi_bound (g.bound d) (h.strong (r ^^ d))
      (by rw [g.center, abs_zero]; norm_num) (fun j => ?_) _
    rw [g.interior]
    dsimp only
    rw [one_mul, zero_mul, sub_zero]
    exact (h.v_hi _ _).trans (by norm_num)
  rw [g.center_gap, zero_mul, add_zero]
  exact sub_neg.mpr (((le_abs_self _).trans (abadd (m _) (m _))).trans_lt (by norm_num))

private theorem staggered_pos (g : Change X r 0 1 k y) : 0 < k := by
  have m (d) : |y d 1| ≤ past d 0.59 0.18 := by
    refine jacobi_bound (g.bound d) (h.strong (r ^^ d)) ?_ (fun j => ?_) _
    · rw [g.center, abs_zero]
      cases d <;> norm_num [past]
    rw [g.interior]
    dsimp only
    rw [zero_mul, one_mul, zero_sub, abs_neg]
    cases d
    · exact (abadd (h.v_hi _ _) (h.v_bound _ j)).trans (by norm_num [past])
    · exact (abadd (h.v_hi _ _) (h.v_hi _ (j+1))).trans (by norm_num [past])
  rw [g.center_gap, sub_zero, one_mul, add_left_comm]
  have u := (abs_le.mp (abadd (abadd (m true) (m false)) (h.v_hi (r ^^ true) 0))).1
  exact lt_of_lt_of_le (by norm_num [past]) (add_le_add_right u _)

theorem coupling_ne (r : Bool) : K.coupling i (X.contact r) ≠ 0 := by
  obtain ⟨_, g⟩ := h.change_witness K i r
  unfold synchronous staggered at g
  split at g
  · exact (h.staggered_pos g).ne'
  · exact (h.synchronous_neg g).ne

private theorem same {k' : ℝ} {z : Bool → ℕ → ℝ}
    (g : Change X r 1 0 k y) (g' : Change X false 1 0 k' z) : k = k' := by
  have e (d) : y d = z (r ^^ d) := by
    refine row_inj (g.bound d) (g'.bound _) (h.strong (r ^^ d))
      ((g.center d).trans (g'.center _).symm) (fun j => ?_)
    have w := g'.interior (r ^^ d) j
    rw [Bool.false_xor] at w
    rw [g.interior, w]
    simp only [zero_mul]
  rw [g.center_gap, g'.center_gap, e, e, zero_mul, zero_mul]
  cases r
  · rfl
  · rw [add_comm (z _ _)]
    rfl

theorem coupling_eq (r : Bool) (hm : m ≠ .stagger) :
    K.coupling i (X.contact r) = K.coupling 0 (X.contact false) := by
  obtain ⟨_, g⟩ := h.change_witness K i r
  obtain ⟨_, g'⟩ := h.change_witness K 0 false
  rw [synchronous, staggered, ite_eq_right hm, ite_eq_right hm] at g g'
  exact h.same g g'

end Sample.Certified
end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

/-!
## Assembling contacts for each arrow
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

section

open Filter Scalar Stage
open scoped Topology ContDiff

/-! ### Contact placement for each arrow -/

variable {m M : Mode} {n N : ℕ}

/-- One extra slot if producing a free stage. -/
abbrev extra (M : Mode) := Fin (if M = .free then 1 else 0)

/-- Slots: direct contacts in independent phases; and possibly a mirror. -/
abbrev Slots (m : Mode) (n : ℕ) (M : Mode) := Sites m n ⊕ extra M

abbrev Placement (m : Mode) (n : ℕ) (M : Mode) (N : ℕ) :=
  Sites M N ≃ Slots m n M

def site (m : Mode) (i : ZMod n) : Sites m n :=
  if h : m = .mirror then ⟨0, .inr rfl⟩ else ⟨i, .inl h⟩

theorem retract (s : Sites m n) : site m s = s := by
  rw [site]
  split
  · rename_i h
    exact Subtype.ext ((s.property.resolve_left (not_not.mpr h)).symm)
  · rfl

theorem cardinal [NeZero n] :
    Fintype.card (Sites m n) = if m = .mirror then 1 else n := by
  split
  · rename_i h
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0, .inr rfl⟩, fun s =>
      Subtype.ext (s.property.resolve_left (not_not.mpr h))⟩
  · rename_i h
    exact (Fintype.card_congr (show Sites m n ≃ ZMod n from
      ⟨Subtype.val, fun i => ⟨i, .inl h⟩, fun _ => rfl, fun _ => rfl⟩)).trans (ZMod.card n)

def placement [NeZero n] [NeZero N] (p : Arrow m n M N) : Placement m n M N :=
  Fintype.equivOfCardEq (by
    rw [cardinal, Fintype.card_sum, cardinal, Fintype.card_fin]
    cases p <;> rfl)

theorem initial (p : Arrow m n M N) (h : m = .stagger ∨ m = .sync) : M ≠ .free := by
  cases p
  · decide
  · decide
  · rcases h with _|_ <;> contradiction
  · rcases h with _|_ <;> contradiction

theorem length_one (p : Arrow m n M N) (h : M ≠ .free) : n = 1 := by
  cases p <;> first | rfl | exact (h rfl).elim

theorem length_two (p : Arrow m n M N) (h : m = .mirror) : n = 2 := by
  cases p <;> first | contradiction | rfl

def asym (M : Mode) := decide (M = .free)

theorem length_many (p : Arrow m n M N) (h : asym M = true) : 2 ≤ n := by
  cases p <;> first | assumption | exact le_rfl | contradiction

def index : Slots m n M → ZMod n
  | .inl s => s
  | .inr _ => 0

def mirrored : Slots m n M → Bool
  | .inl _ => false
  | .inr _ => true

def mark (X : Sample) (s : Slots m n M) := X.contact (mirrored s)

theorem single (p : Arrow m n M N) (h : M ≠ .free) (s : Slots m n M) :
    s = .inl ⟨0, .inr rfl⟩ := by
  obtain rfl := length_one p h
  cases s with
  | inl s => exact congrArg _ (Subtype.ext (Subsingleton.elim ..))
  | inr j =>
    exact (Nat.not_lt_zero _ (j.isLt.trans_eq (ite_eq_right h))).elim

/-! ### Parameters to test -/

variable (e : Placement m n M N)

def varySites : (Sites M N → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun w i := w (e.symm (.inl (site m i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extraPoint (h : M = .free) : extra M := ⟨0, by rw [ite_eq_left h]; decide⟩

def varyEdge : (Sites M N → ℝ) →ₗ[ℝ] ℝ :=
  if h : M = .free then LinearMap.proj (e.symm (.inr (extraPoint h))) else 0

theorem separate {w : Sites M N → ℝ}
    (a : varySites e w = 0) (z : varyEdge e w = 0) : w = 0 := by
  funext s
  obtain ⟨b | j,rfl⟩ := e.symm.surjective s
  · have r : w (e.symm (.inl (site m b))) = 0 := congrFun a b
    rwa [retract] at r
  · by_cases h : M = .free
    · have u : j = extraPoint h :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (j.isLt.trans_eq (ite_eq_left h))))
      rw [varyEdge, dite_eq_left h] at z
      rw [u]
      exact z
    · exact (Nat.not_lt_zero _ (j.isLt.trans_eq (ite_eq_right h))).elim

variable [NeZero n] [NeZero N]

def vary (T : Sample) : (Sites M N → ℝ) →ₗ[ℝ] Par0 n :=
  (varySites e).prod ((varyEdge e).smulRight ((T.V false).op (Stencil.delta n)))

variable {X T : Sample} (K : Kit m n X.A)
variable (p : Arrow m n M N) (h : X.Certified (asym M) T)

/- If the first variations at all our contact slots vanish, the test
direction vanishes. -/
omit [NeZero N] in
include p h in
theorem detect (w : Sites M N → ℝ)
    (zero : ∀ s : Slots m n M, (test X.A X.q (vary e T w,0)).first
      (K.reading (index s) (mark X s)) = 0) : w = 0 := by
  let a := varySites e w
  let z := varyEdge e w
  let t := (vary e T w).2
  have et : t = z • (T.V false).op (Stencil.delta n) := rfl
  have ez (l : M ≠ .free) : z = 0 := by
    unfold z
    rw [varyEdge, dite_eq_right l]
    rfl
  have ha (l : m = .mirror) (i) : a i = a 0 :=
    congrArg (fun s => w (e.symm (.inl s)))
      (show site m i = site m (0 : ZMod n) by rw [site, site, dite_eq_left l, dite_eq_left l])
  have ht (l : m = .stagger ∨ m = .sync) (i) : t i = 0 := by
    rw [et, ez (initial p l), zero_smul]
    rfl
  refine And.elim (separate e) (h.checked.detect (m = .mirror) (length_two p) (length_many p) et
    (fun u => ez (of_decide_eq_false u)) ha ?_)
  intro H hH aH tH
  constructor
  · intro i l
    have hi : m ≠ .mirror ∨ i = 0 := by
      by_cases eq : m = .mirror
      · exact .inr (l eq)
      · exact .inl eq
    exact h.small K i false ha ht (zero (.inl ⟨i, hi⟩)) hH aH tH
  · intro asy
    exact h.small K 0 true ha ht (zero (.inr (extraPoint (of_decide_eq_true asy)))) hH aH tH

/-! ### Contacts -/

def slot (i : ZMod N) := e (site M i)

def atSite (i : ZMod N) := K.arm (index (slot e i)) (mark X (slot e i))

def data : Contacts m n M N where
  A := X.A
  S := K.saddle
  q := diag X.q
  g := (X.contact false).quad
  h := K.coupling 0 (X.contact false)
  phase i := index (slot e i)
  v i d := (atSite e K i d).v
  a i := gain X.A (index (slot e i)) (mark X (slot e i))

def rates (v : Par0 n) (s : Sites M N) :=
  let r := slot e s
  (test X.A X.q (v,0)).first (K.reading (index r) (mark X r))

include h

theorem response (v : Par0 n) :
    fderiv ℝ (data e K).displacements (data e K).S.p0.1 v = rates e K v := by
  refine (Dx.pi (a := fun s u => (data e K).displacements u s) (fun s => ?_)).eq
  let r := slot e s
  have dif := (K.reading_smooth (index r)
    (C := mark X r) (h.touch K.scalar _).toMeets).differentiableAt (by simp)
  exact (Dx.fderiv dif _).comp (f := fun u => ((u,0), diag X.q))
    (((Dx.id _ v).prodMk (Dx.const ..)).prodMk (Dx.const ..))

include p in
theorem rank :
    Function.Surjective (fderiv ℝ (data e K).displacements (data e K).S.p0.1) := by
  let L := fderiv ℝ (data e K).displacements (data e K).S.p0.1
  let R := L.toLinearMap.comp (vary e T)
  have ker (w) (hw : R w = 0) : w = 0 := by
    have val := (response e K h (vary e T w)).symm.trans hw
    refine detect e K p h w (fun s => ?_)
    have hz := congrFun val (e.symm s)
    simpa only [rates, slot, retract, Equiv.apply_symm_apply, Pi.zero_apply] using hz
  have sur : Function.Surjective R :=
    LinearMap.surjective_of_injective (fun _ _ E => sub_eq_zero.mp
      (ker _ (by rw [map_sub, E, sub_self])))
  intro w
  obtain ⟨z, hz⟩ := sur w
  exact ⟨vary e T z, hz⟩

omit [NeZero N] in
theorem dense {y : ℝ} (hy : y ≠ 0) (hp : M ≠ .free → 0 < y) :
    y ∈ closure (data e K).factors := by
  have t := (h.touch K.scalar false).dense K.scalar
    (Nat.mul_pos (NeZero.pos n) (Nat.succ_pos 1)) hy
  rw [pow_mul, Density.scaled, mem_closure_iff_frequently] at t
  have near : ∀ᶠ x in 𝓝 y, M ≠ .free → 0 < x := by
    by_cases l : M = .free
    · exact Eventually.of_forall fun _ h => (h l).elim
    · exact (lt_mem_nhds (hp l)).mono fun _ w _ => w
  refine mem_closure_iff_frequently.mpr ((t.and_eventually near).mono ?_)
  rintro _ ⟨⟨_, ⟨C, hc, hc', rfl⟩, k, rfl⟩, w⟩
  refine ⟨K.pair 0 C, C.factor X.A, k, ?_, rfl⟩
  refine {
    transverse := K.transverse 0 hc
    factor := K.pair_beta hc
    chart := funext fun p => (m.dyn p).enter_zero
    center := swap_diag _
    momentum := K.arm_swap 0 hc.toMeets false
    symmetric := fun _ => K.arm_zero 0 hc.toMeets (congrFun hc' _) false
    ne := hc.factor_ne K.scalar
    pos := fun hm => pos_of_mul_pos_right (w hm)
      (zpow_pos (pow_pos (pow_pos h.band.rate_pos _) _) k).le }

omit [NeZero n] [NeZero N] in
theorem zero_value (hm : M ≠ .free) (r : Bool) :
    (X.contact r).f X.q = (X.contact r).g X.q := by
  have a : asym M = false := decide_eq_false hm
  change X.graph _ _ = X.graph _ _
  rw [h.graph_center, h.graph_center]
  cases r
  · rw [Bool.not_false, h.symmetric a]
  · rw [Bool.not_true, h.symmetric a]

include p

omit [NeZero N] in
theorem coupling (s : Slots m n M) :
    K.coupling (index s) (mark X s) = K.coupling 0 (X.contact false) := by
  by_cases hm : m = .stagger
  · rw [single p (initial p (.inl hm)) s]
    rfl
  · exact h.coupling_eq K _ (mirrored s) hm

theorem good : (data e K).Good := by
  let i (j) := index (slot e j)
  let C (j) := mark X (slot e j)
  have contact (j) : Touch X.A (C j) := h.touch K.scalar _
  have same (hm : M ≠ .free) (j) : slot e j = slot e 0 :=
    (single p hm _).trans (single p hm _).symm
  have start := h.touch K.scalar false
  refine {
    valid := K.valid
    block := K.block
    p0_eq := rfl
    f_eq := rfl
    branch := fun j => K.arm_branch (i j) (contact j).toMeets
    center := swap_diag _
    momentum := fun j => K.arm_swap (i j) (contact j).toMeets
    symmetric := fun hm j => K.arm_zero (i j) (contact j).toMeets (zero_value h hm _)
    same := fun hm j => ?_
    same_a := fun hm j => ?_
    value := fun j => K.gap_value (i j) (contact j).toMeets
    slope := fun j => (K.gap_slope (i j) (contact j).toMeets).trans
      (by rw [(contact j).slope]; exact zero_smul ℝ (1 : Transmit.Op Q))
    quadratic := fun j d => (K.gap_second (i j) (contact j).toMeets d).trans ?_
    coupling := fun j => coupling K p h (slot e j)
    amp_slope := fun j => K.arm_amp (i j) (contact j).toMeets
    g_pos := start.quad_pos K.scalar
    h_ne := h.coupling_ne K 0 false
    a_neg := fun j d => gain_neg h.band (contact j) d (i j)
    rank := rank e K p h
    dense := dense e K h
    crossings := fun j d {_} hs => K.crossings (i j) (contact j) d hs
    high := ⟨_, _, fun rev => K.port_zero_phase rev (plus X.A (dark X.A)),
      fun rev _ => K.high_target rev, fun _ => high_spec K.scalar⟩ }
  · exact congrArg (fun s => K.arm (index s) (mark X s)) (same hm j)
  · exact congrArg (fun s => gain X.A (index s) (mark X s)) (same hm j)
  · have q : (C j).quad = (X.contact false).quad := by
      unfold C mark Joint.quad
      rw [Sample.contact_gap]
      rfl
    rw [q]
    rfl

end

public theorem drive (T : Transmit.Transmission) : DriveSpec := by
  intro m n M N _ _ p
  obtain ⟨_, checked⟩ := exists_checked_sample (asym M)
  obtain ⟨X, h⟩ := checked.certify
  obtain ⟨K⟩ := kit T m n h.band
  exact ⟨_, good (placement p) K p h⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive
