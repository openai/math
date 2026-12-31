module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.LayerReadouts
import OAI.Analysis.AsymptoticField.MotionOperators


open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

open SymbolAlgebra MovingDomain Set
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

local notation "ST" => 𝓡 × AsymptoticVector3
variable {w : World I} {J : ℕ} {s : Score w J}

/-!
## Putting natural fields into symbols
-/

section

/-- On the workspace, it suffices to check all phase offsets. -/
theorem Phase.all_samples (φ : Phase w) {P : Pt I → Prop}
    (h : ∀ b, ∀ p ∈ w.U ×ˢ w.W, P (p.1, p.2, φ.theta p.2 + b)) :
    ∀ p ∈ w.S, P p := by
  rintro ⟨t, x, θ⟩ hp
  simpa using h (θ - φ.theta x) (t, x) ⟨hp.1, hp.2.1⟩

namespace World

namespace OK

variable (hw : w.OK)
include hw

theorem nice_writeV {f u} (h : ∀ p ∈ w.S, A.vec (w.here p) u = f p) :
    w.Nice f ∧ w.writeV f = u :=
  have hn := (hw.nice_vec u).congr hw fun _ hp => (h _ hp).symm
  ⟨hn, hw.vec_ext fun _ hp => (hw.writeV_apply hn hp).trans (h _ hp).symm⟩

theorem nice_writeM {f u} (h : ∀ p ∈ w.S, A.mat (w.here p) u = f p) :
    w.Nice f ∧ w.writeM f = u :=
  have hn := (hw.nice_mat u).congr hw fun _ hp => (h _ hp).symm
  ⟨hn, hw.mat_ext fun _ hp => (hw.writeM_apply hn hp).trans (h _ hp).symm⟩

end OK
end World

namespace Score

namespace OK

variable (hs : s.OK)
include hs

theorem pref_tag (f n) : DifferentialLayer.VPred (s.stack.pref n) (s.tag f) :=
  hs.world.pref_aside_vec s n _

variable {f : ST → AsymptoticVector3} {u : DifferentialLayer.Vec w.Sym}

/-- Recognize a root position or velocity symbol by all its sections. -/
theorem tag_eq (h : ∀ b, s.RepV b u f) :
    s.tag f = u :=
  (hs.world.nice_writeV (s.phase.all_samples (P := fun p =>
    A.vec (w.here p) u = aside (s.d0 • f) p) h)).2

theorem tagFrame_eq (h : ∀ b, s.RepV b u f) :
    s.tagFrame f = DifferentialLayer.jacobian s.stack.dx u :=
  (hs.world.nice_writeM (s.phase.all_samples (P := fun p =>
    A.mat (w.here p) (DifferentialLayer.jacobian s.stack.dx u) = aside (s.jacScale ∘ frame f) p)
      (fun b _ hp => (h b).jac hs hp))).2

theorem tag_zero : s.tag 0 = 0 :=
  hs.tag_eq fun _ _ _ => by rw [A.vec_zero, Pi.zero_apply, smul_zero]

theorem tag_rep (hf : w.Nice (aside f)) : ∀ b, s.RepV b (s.tag f) f := by
  have h (b) : s.RepV b ((A.const s.d0 : w.Sym) • w.writeV (aside f)) f := by
    intro p hp
    rw [Phase.seat, A.vec_smul, A.const_apply,
        hs.world.writeV_apply hf ⟨hp.1, hp.2, trivial⟩]
    rfl
  rwa [hs.tag_eq h]

theorem jac_tag (hf : w.Nice (aside f)) :
    DifferentialLayer.jacobian s.stack.dx (s.tag f) = s.tagFrame f :=
  (hs.tagFrame_eq (hs.tag_rep hf)).symm

theorem physical_tag (hf : w.Nice (aside f)) :
    EqOn (s.physical (s.tag f)) (aside f) w.S :=
  fun _ hp => s.phase.all_samples (P := fun p => s.physical (s.tag f) p = aside f p)
    (fun b _ hq => (hs.repV _ _).unique hs (hs.tag_rep hf b) hq) _ hp

theorem lay (z) (hf : w.Nice (aside f)) (j) :
    EqOn (s.lay z f j) (s.physical (s.stack.traj z (s.tag f) j)) w.S := by
  intro p hp
  rw [Glue.traj_eq, Score.lay, Pi.add_apply, ← hs.physical_tag hf hp]
  simp only [physical, w.padV_add, Pi.add_apply, smul_add]

theorem rep_lay (z) (hf : w.Nice (aside f)) (j b) :
    s.RepV b (s.stack.traj z (s.tag f) j) (sample s.phase.theta b (s.lay z f j)) :=
  (hs.repV _ _).congr fun _ hp => hs.lay z hf j ⟨hp.1, hp.2, trivial⟩

end OK
end Score
end

/-!
## Aligned roots
-/

section

namespace Score

/-- Diagonal $dD$. -/
def gain (s : Score w J) : AsymptoticMatrix3 :=
  Matrix.diagonal (fun j => s.d0 * s.diag j)

theorem jacScale_eq (s : Score w J) (F) : s.jacScale F = F * s.gain :=
  Matrix.ext fun _ _ => by rw [gain, Matrix.mul_diagonal, mul_comm]; rfl

namespace OK

variable (hs : s.OK)
include hs

theorem gain_det : s.gain.det = 1 := by
  have hd := hs.d0.ne'
  simp [gain, Matrix.det_diagonal, Fin.prod_univ_three, diag]
  field_simp

theorem jacScale_det (F) : (s.jacScale F).det = F.det := by
  rw [jacScale_eq, Matrix.det_mul, hs.gain_det, mul_one]

theorem seat_ext {f g : w.Sym}
    (e : ∀ b, ∀ p ∈ w.U ×ˢ w.W, f (s.phase.seat b p) = g (s.phase.seat b p)) : f = g :=
  Phase.OK.seat_ext hs.world e

theorem jacScale_adjugate {F} (hF : F.det = 1) (G) :
    s.jacScale G * (s.jacScale F).adjugate = G * F⁻¹ := by
  rw [jacScale_eq, jacScale_eq, Matrix.adjugate_mul_distrib, mul_assoc,
    ← mul_assoc s.gain, Matrix.mul_adjugate, hs.gain_det, Matrix.inv_def, hF]
  simp

theorem vol_iff {u} {y : (I → 𝓡) → ST → AsymptoticVector3}
    (hy : ∀ b, s.RepV b u (y b)) :
    (DifferentialLayer.jacobian s.stack.dx u).det = 1 ↔
      ∀ b, ∀ p ∈ w.U ×ˢ w.W, (frame (y b) p).det = 1 := by
  constructor
  · intro h b p hp
    rw [← hs.jacScale_det, ← (hy b).jac hs hp, ← A.det_apply, h, A.one_apply]
  · intro h
    exact hs.seat_ext fun b _ hp => by
      rw [A.det_apply, (hy b).jac hs hp, hs.jacScale_det, h b _ hp, A.one_apply]

variable {z Y P} (h : s.Root z Y P)
include h

theorem write_gradient :
    w.Nice (aside (jacY Y P)) ∧
    w.writeM (aside (jacY Y P)) =
      DifferentialLayer.jacobian s.stack.dx (s.tag P) *
        (DifferentialLayer.jacobian s.stack.dx (s.tag Y)).adjugate := by
  apply hs.world.nice_writeM
  refine s.phase.all_samples ?_
  intro b p hp
  change A.mat (s.phase.seat b p) _ = _
  rw [A.mat_mul, A.mat_adjugate, (hs.tag_rep h.niceP b).jac hs hp,
    (hs.tag_rep h.nice b).jac hs hp, hs.jacScale_adjugate (h.vol _ hp)]
  rfl

theorem aligned :
    Glue.Aligned s.stack z 0 (s.tag Y) (s.tag P) (w.writeM (aside (jacY Y P))) := by
  have vol := (hs.vol_iff (hs.tag_rep h.nice)).mpr fun _ => h.vol
  refine {
    pref := hs.pref_tag _ _
    prefP := hs.pref_tag _ _
    prefB := hs.world.pref_aside_mat _ _ _
    vol := vol
    deform := ?_
    symm := ?_
    jacP := ?_ }
  · rw [h.F, Glue.rel, hs.jac_tag h.nice,
        hs.tagFrame_eq (fun b =>
          ((hs.tag_rep h.nice b).dot hs).sub (hs.tag_rep h.niceP b))]
  · apply hs.world.mat_ext
    intro p hp
    rw [A.mat_transpose, hs.world.writeM_apply (hs.write_gradient h).1 hp]
    exact curlY_eq_zero.mp (h.curl _ ⟨hp.1, hp.2.1⟩)
  · rw [(hs.write_gradient h).2, mul_assoc, Matrix.adjugate_mul, vol, one_smul, mul_one]

omit h in
theorem aligned_abs (h : s.Root z Y 0) :
    Glue.Aligned s.stack z 0 (s.tag Y) 0 0 := by
  simpa only [(hs.write_gradient h).2, hs.tag_zero,
    DifferentialLayer.jacobian_zero, zero_mul] using hs.aligned h

end OK
end Score
end

/-!
## Reading vector and matrix symbols

`Line` and `Plate` are pointwise reading identities on the workspace.
For the strip depictions (unit baseline), raw symbol values are also
natural coordinates.
-/

section

lemma Score.RepV.frame {y f b} (h : s.RepV b y f)
    (hs : s.OK) (d : s.d0 = 1) {p} (hp : p ∈ w.U ×ˢ w.W) :
    A.mat (s.phase.seat b p) (DifferentialLayer.jacobian s.stack.dx y) = MovingDomain.frame f p :=
  (h.jac hs hp).trans (congrFun (Score.jacScale_one d) _)

namespace Screen

abbrev D (w : World I) := w.U ×ˢ w.W

omit [Fintype I] [DecidableEq I] in
lemma at_pt {a : ST} (ha : a ∈ D w) (θ : I → 𝓡) : (a.1, a.2, θ) ∈ w.S :=
  ⟨ha.1, ha.2, trivial⟩

/-- Reading identity. -/
def Line (y : DifferentialLayer.Vec w.Sym) (Y : Pt I → AsymptoticVector3) : Prop :=
  ∀ p ∈ w.S, A.vec (w.here p) y = Y p

def Plate (r : DifferentialLayer.Mat3 w.Sym) (R : Pt I → AsymptoticMatrix3) : Prop :=
  ∀ p ∈ w.S, A.mat (w.here p) r = R p

variable {y : DifferentialLayer.Vec w.Sym} {Y : Pt I → AsymptoticVector3}
  {r : DifferentialLayer.Mat3 w.Sym} {R : Pt I → AsymptoticMatrix3}

lemma Line.sectionAt (h : Line y Y) (d : s.d0 = 1) (ξ) :
    s.RepV ξ y (sample s.phase.theta ξ Y) := by
  intro p hp
  rw [d, one_smul]
  exact h _ (at_pt hp _)

lemma Line.covector (h : Line y Y) (d : s.d0 = 1) (ξ) :
    s.RepC ξ y (sample s.phase.theta ξ Y) := by
  intro p hp
  rw [Score.covScale_one d]
  exact h _ (at_pt hp _)

lemma Plate.sectionAt (h : Plate r R) (d : s.d0 = 1) (ξ) :
    s.RepS ξ r (sample s.phase.theta ξ R) := by
  intro p hp
  rw [d, one_pow, one_smul]
  exact h _ (at_pt hp _)

lemma Line.start (h : Line y Y) (hw : w.OK) :
    Line (A.start ∘ y) (fun p => Y (w.start, p.2)) := by
  intro p hp
  dsimp
  rw [← h (w.start, p.2) ⟨hw.start, hp.2⟩]
  exact hw.initial_vec y hp

lemma Line.write (hw : w.OK) (nice : w.Nice Y) : Line (w.writeV Y) Y :=
  fun _ => hw.writeV_apply nice

lemma Line.vel (h : Line y Y) (s : Score w J) (hw : w.OK) :
    Line (s.stack.velocity y) (dirDerivWithin univ et Y) := by
  intro p hp
  rw [Stack.velocity, show s.stack.dt = A.dt from rfl, hw.dt_vec y hp]
  exact dirDerivWithin_congr (Set.EqOn.eventuallyEq_of_mem h (hw.open_S.mem_nhds hp)) _

lemma Line.nice (h : Line y Y) (hw : w.OK) : w.Nice Y :=
  (hw.nice_writeV h).1

lemma Plate.nice (h : Plate r R) (hw : w.OK) : w.Nice R :=
  (hw.nice_writeM h).1

variable {Z : ST → AsymptoticVector3}

lemma Line.velocity (h : Line y (aside Z)) (hs : s.OK) (d : s.d0 = 1) :
    Line (s.stack.velocity y) (aside (MovingDomain.dot Z)) := by
  refine s.phase.all_samples ?_
  intro ξ p hp
  refine ((h.sectionAt d ξ).dot hs _ hp).trans ?_
  rw [d, one_smul]; rfl

lemma Line.frame (h : Line y (aside Z)) (hs : s.OK) (d : s.d0 = 1) :
    Plate (DifferentialLayer.jacobian s.stack.dx y) (aside (MovingDomain.frame Z)) := by
  refine s.phase.all_samples ?_
  exact fun ξ _ hp => (h.sectionAt d ξ).frame hs d hp

lemma early_line (hw : w.OK) (d : s.d0 = 1) (h : DifferentialLayer.VPred (s.stack.pref 0) y) :
    Line y (aside (sample s.phase.theta 0 (s.physical y))) := by
  intro p hp
  rw [aside, sample, Score.physical_one d, ← w.padV_apply _ hp.2.1,
    hw.padV_mute h p, hw.padV_mute h]

lemma early_plate (hw : w.OK) (h : DifferentialLayer.MPred (s.stack.pref 0) r) :
    Plate r (aside (mute (w.padM r))) :=
  fun _ hp => (w.padM_apply _ hp.2.1).symm.trans (hw.padM_mute h _)

end Screen

end

/-!
## Velocity readout
-/

section

open Filter
open scoped Topology

omit [DecidableEq I] in
theorem dot_aside {E} [NormedAddCommGroup E] [NormedSpace 𝓡 E] (f : ST → E) :
    MovingDomain.dot (aside (I := I) f) = aside (MovingDomain.dot f) := by
  let P : Pt I →L[𝓡] ST := (ContinuousLinearMap.fst ..).prod
    ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..))
  funext p
  change dirDerivWithin _ _ (f ∘ P) p = dirDerivWithin _ _ f (P p)
  rw [dirDerivWithin_univ, dirDerivWithin_univ]
  by_cases h : DifferentiableAt 𝓡 f (P p)
  · rw [fderiv_comp _ h P.differentiableAt, P.fderiv]; rfl
  · let Q (x : ST) := (x.1, x.2, p.2.2)
    have h' : ¬ DifferentiableAt 𝓡 (f ∘ P) p :=
      fun e => h ((show DifferentiableAt 𝓡 (f ∘ P) (Q (P p)) from e).comp _
        (by unfold Q; fun_prop))
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
    rfl

namespace Score

theorem physical_add (s : Score w J) (u v) : s.physical (u + v) = s.physical u + s.physical v := by
  funext p; simp only [physical, w.padV_add, Pi.add_apply, smul_add]

namespace OK

variable (hs : s.OK)
include hs

theorem core_closed (hi : Inset w.W s.core) : IsClosed s.core :=
  hi.isClosed hs.core

theorem dot_eqOn_physical {f u} (he : EqOn f (s.physical u) w.S) :
    EqOn (MovingDomain.dot f) (s.physical (s.stack.velocity u)) w.S := by
  intro p hp
  have hr := (hs.world.reg_vec u).regAt (hs.open_S.mem_nhds hp)
  have h : f =ᶠ[𝓝 p] fun q => s.d0⁻¹ • A.vec (w.here q) u :=
    (hs.open_S.eventually_mem hp).mono fun _ hq => by
      rw [he hq, physical, w.padV_apply _ hq.2.1]
  rw [MovingDomain.dot, dirDerivWithin_congr h,
    hr.cdr.dirDerivWithin_const_smul, physical, w.padV_apply _ hp.2.1]
  exact congrArg _ (hs.world.dt_vec u hp).symm

end OK
end Score

namespace Glue

omit [Scale] in
theorem velocity_traj {A : Type} [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
    (w : DifferentialLayer.Stack A J) (z Y j) :
    w.velocity (w.traj z Y j) = w.velocity Y + w.velocity (offset w z j).1 := by
  rw [traj_eq]
  exact funext fun _ => map_add _ _ _

namespace Weave

variable {stock : LayerSplice.Stock w.Sym} {t : Terms J}
  {z : DifferentialLayer.Run w.Sym J} {j k : Node J}
variable (h : Weave s.stack stock t z k) (hs : s.OK) (hi : Inset w.W s.core)
variable {Y P : ST → AsymptoticVector3}
include h hs

theorem dvel_abs (hy : s.Root z Y 0) (hj : j ≤ k) :
    s.stack.velocity (offset s.stack z j).1 = (offset s.stack z j).2 :=
  add_left_cancel ((velocity_traj _ _ _ _).symm.trans
    (h.velocity_abs (hs.aligned_abs hy) hj))

section
include hi

theorem dot (hy : w.Nice (aside Y)) (hj : j ≤ k)
    {p : Pt I} (ht : p.1 ∈ w.U) :
    MovingDomain.dot (s.lay z Y j) p = aside (MovingDomain.dot Y) p +
      s.physical (s.stack.velocity (offset s.stack z j).1) p := by
  rw [← dot_aside]
  by_cases hx : p.2.1 ∈ w.W
  · have hp : p ∈ w.S := ⟨ht, hx, trivial⟩
    rw [hs.dot_eqOn_physical (hs.lay z hy j) hp,
        hs.dot_eqOn_physical (hs.physical_tag hy).symm hp,
        velocity_traj, Score.physical_add, Pi.add_apply]
  · have he : s.lay z Y j =ᶠ[𝓝 p] aside Y := by
      have hp : p ∈ w.U ×ˢ (s.coreᶜ ×ˢ univ) := ⟨ht, fun h => hx (hi.sub h), trivial⟩
      filter_upwards [(hs.open_U.prod
        ((hs.core_closed hi).isOpen_compl.prod isOpen_univ)).eventually_mem hp] with _ hq
      exact h.lay_off hj Y hq.1 hq.2.1
    rw [Score.physical, w.padV_of_notMem _ hx, smul_zero, add_zero]
    exact dirDerivWithin_congr he _

theorem dot_sample (hy : w.Nice (aside Y)) (hj : j ≤ k)
    (b) {p : ST} (ht : p.1 ∈ w.U) :
    MovingDomain.dot (sample s.phase.theta b (s.lay z Y j)) p = MovingDomain.dot Y p +
      sample s.phase.theta b (s.physical (s.stack.velocity (offset s.stack z j).1)) p := by
  by_cases hx : p.2 ∈ w.W
  · have r := (hs.rep_lay z hy j b).dot hs
    rw [velocity_traj] at r
    exact r.unique hs (((hs.tag_rep hy b).dot hs).add (hs.repV _ _)) ⟨ht, hx⟩
  · have he : sample s.phase.theta b (s.lay z Y j) =ᶠ[𝓝 p] Y := by
      have hp : p ∈ w.U ×ˢ s.coreᶜ := ⟨ht, fun h => hx (hi.sub h)⟩
      filter_upwards [(hs.open_U.prod
        (hs.core_closed hi).isOpen_compl).eventually_mem hp] with _ hq
      exact h.lay_off hj Y hq.1 hq.2
    rw [MovingDomain.dot, dirDerivWithin_congr he _, sample, Score.physical,
        w.padV_of_notMem _ hx, smul_zero, add_zero]

theorem dot_abs (hy : s.Root z Y 0) (hj : j ≤ k) {p : Pt I} (ht : p.1 ∈ w.U) :
    MovingDomain.dot (s.lay z Y j) p =
      aside (MovingDomain.dot Y) p + s.physical (offset s.stack z j).2 p := by
  rw [h.dot hs hi hy.nice hj ht, h.dvel_abs hs hy hj]

theorem dot_sample_abs (hy : s.Root z Y 0) (hj : j ≤ k)
    (b) {p : ST} (ht : p.1 ∈ w.U) :
    MovingDomain.dot (sample s.phase.theta b (s.lay z Y j)) p =
      MovingDomain.dot Y p + sample s.phase.theta b (s.physical (offset s.stack z j).2) p := by
  rw [h.dot_sample hs hi hy.nice hj b ht, h.dvel_abs hs hy hj]

end

variable {p : ST}

theorem frame_lay (hy : s.Root z Y P) (hj : j ≤ k)
    (b) (hp : p ∈ w.U ×ˢ w.W) :
    s.jacScale (frame (sample s.phase.theta b (s.lay z Y j)) p) =
      A.mat (s.phase.seat b p) (z.F j).1 := by
  rw [← (hs.rep_lay z hy.nice j b).jac hs hp,
      (h.node (hs.aligned hy) _ hj).jacY]

theorem frame_dot_abs (hy : s.Root z Y 0) (hj : j ≤ k)
    (b) (hp : p ∈ w.U ×ˢ w.W) :
    s.jacScale (frame (MovingDomain.dot (sample s.phase.theta b (s.lay z Y j))) p) =
      A.mat (s.phase.seat b p) (z.F j).2 := by
  rw [← ((hs.rep_lay z hy.nice j b).dot hs).jac hs hp,
      ← h.deform_abs (hs.aligned_abs hy) hj]
  rfl

/-- Unit baseline shortcut for both deformation matrices,
read through a section with prescribed angle. -/
theorem frames_one (hd : s.d0 = 1) (hy : s.Root z Y 0) (hj : j ≤ k)
    {p : Pt I} (hp : p ∈ w.S) :
    let y := sample s.phase.theta (p.2.2 - s.phase.theta p.2.1) (s.lay z Y j)
    (frame y (p.1, p.2.1), frame (MovingDomain.dot y) (p.1, p.2.1)) =
      (w.padM (z.F j).1 p, w.padM (z.F j).2 p) := by
  let b := p.2.2 - s.phase.theta p.2.1
  have e : s.phase.seat b (p.1, p.2.1) = w.here p := by simp [b, Phase.seat]
  have hp' : (p.1, p.2.1) ∈ w.U ×ˢ w.W := ⟨hp.1, hp.2.1⟩
  rw [w.padM_apply _ hp.2.1, w.padM_apply _ hp.2.1, ← e,
    ← h.frame_lay hs hy hj b hp', ← h.frame_dot_abs hs hy hj b hp',
    Score.jacScale_one hd]
  rfl

end Weave
end Glue
end

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
