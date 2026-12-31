module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.ArmsSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Pavement
import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Flight
import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Access
import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Paving.Nominal
import OAI.MathematicalPhysics.NewtonianGravity.Prediction

/-!
# Terminal arms compiler (§CK)

We finish the comparison of the physical arms with their targets
and conclude the compiler theorem.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC Asymptotics Two Final CE
open scoped Topology FastNormed FastCore

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Delivery -/

lemma Paving.Affine.yaw {r : Paving E} {t : Kit E} {i out}
    (h : r.Affine t out i) (g x) :
    (r.delivery t out i).yaw g x = 0 := by
  let a := r.delivery t out i
  have d : fderiv ℝ a.f x (ej, 0) = 0 := by
    by_cases hd : DifferentiableAt ℝ a.f x
    · have hsec := (hasFDerivAt_id (𝕜 := ℝ) x.1).prodMk (hasFDerivAt_const x.2 _)
      have e := hd.hasFDerivAt.comp x.1 hsec
      have c : a.f ∘ (fun p => (id p, x.2)) = (fun _ => a.f x) := by
        funext p
        exact (h.map _).trans (h.map _).symm
      rw [c] at e
      exact DFunLike.congr_fun (e.unique (hasFDerivAt_const ..)) ej
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  rw [Arr.yaw, d, show a.K = fun _ => 0 from funext h.K]
  simp

namespace Book

variable (b : Book E ι V)

abbrev target (i) (v) :=
  b.w.arms.target b.lab (b.n i) (b.row i).2 b.out (b.y i v)

lemma Good.deliver [CompleteSpace V] {b : Book E ι V} (h : b.Good) (e : b.c = .deliver) :
    AEst b.l 0 1 (fun i v => b.go i v - b.target i v) (b.L (-2)) := by
  refine (h.stable.mono (by powers h)).congr ?_
  have ha := h.context.eventually (h.ready.paving.tiled b.out)
  filter_upwards [tendsto_fst_near.eventually ha] with p hp
  have a := hp.affine
  have he : b.result p.1 = b.w.r.delivery b.w.t b.out (b.row p.1) := by
    change b.w.r.result _ _ b.c _ _ = _
    rw [e]
    rfl
  rw [nominal, he, source, (b.s p.1).source_deliver e, Scene.lift, fullLift,
    Arr.clock, a.yaw, a.K, mul_zero, add_zero, Dim.Inputs.advance_zero, a.map]
  rfl

/-! ## Steering

Slack is the ingress yaw plus the aiming error, allowing also for
use of the final offset rather than initial in `desired`. -/

abbrev H (i) := b.w.r.H b.w.t b.w.rom b.out (b.row i)
abbrev tight (i) := Paving.tight b.w.t (b.row i)
abbrev desired (i) := b.w.r.desired b.w.t b.w.rom b.out (b.row i)
abbrev slack (i) (v) := b.w.r.slack b.w.t b.w.rom b.out (b.row i) (b.y i v)
abbrev yaw (i) (v) := b.w.arms.yaw b.k (b.n i) (b.row i).2 b.out (b.y i v)
abbrev laps (i) := (b.w.r.run b.w.rom b.out (b.row i)).laps
abbrev axis (i : ι) : Sum (Fin D.d) (Fin D.d) := .inl ((b.row i).2.head.axis b.out)

/-- Contributions of the ingress lift and steering lift respectively. -/
abbrev y₁ (i) (v) :=
  (b.s i).ingress.yaw (b.g i) (((b.s i).fine v).loc b.I)
abbrev y₂ (i) (v) :=
  (b.H i).yaw (b.g i) (b.place i v)

section
omit [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma slack_eq (e : b.c = .steer) (i) (v) :
    b.slack i v = b.y₁ i v + b.y₂ i v -
      ((b.row i).2.turn b.k (b.n i) b.out +
        b.X 0.019 i * (b.go i v).2 (b.axis i) + totalYaw (b.laps i)) := by
  rw [y₁, (b.s i).fine_loc, go, e]
  rfl

lemma yaw_eq (e : b.c = .steer) (i) (v) :
    b.yaw i v + totalYaw (b.laps i) = b.y₂ i v + b.y₁ i v := by
  have y : b.yaw i v = (b.row i).2.turn b.k (b.n i) b.out +
      b.X 0.019 i * (b.go i v).2 (b.axis i) + b.slack i v := by
    rw [go, e]; rfl
  rw [y, b.slack_eq e]
  abel

lemma result_eq (e : b.c = .steer) (i) : b.result i = b.H i := by
  change b.w.r.result _ _ b.c _ _ = _
  rw [e]
  rfl

end

namespace Good

variable {b} (h : b.Good)
include h

private lemma aim : ∀ᶠ i in b.l, b.w.r.Aimed b.w.t b.w.rom b.out (b.row i) :=
  (h.context.eventually (h.ready.nominal b.out)).mono fun _ => And.right

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma at_tight {w} (f : ι → Loc D.d → Z)
    (hf : ∀ᶠ i in b.l, ABound 1 (fun x => f i (b.tight i x)) 0 (w i)) :
    AEst b.l 0 1 (fun i v => f i (b.place i v)) w := by
  obtain ⟨z, hz, he⟩ := h.fits_tight
  refine ((AEst.from_unit_bound hf).comp_vanish hz (by powers h)).congr ?_
  exact .of_forall fun _ => congrArg (f _) (he _ _).symm

private lemma angle :
    AEst b.l 0 1 (fun i v => b.y₂ i v - b.desired i (b.place i v)) (b.price (-99300)) :=
  h.at_tight (fun i x => (b.H i).yaw (b.g i) x - b.desired i x)
    (h.aim.mono fun _ => Paving.Aimed.angle)

variable (e : b.c = .steer)
include e

private lemma disp :
    AEst b.l 0 1 (fun i v => (b.nominal i v).2 - (b.y i v).2.2) (b.price (-101850)) := by
  have d := h.at_tight (fun i x => (b.H i).f x - x.2)
    (h.aim.mono fun _ => Paving.Aimed.displacement)
  refine d.pairsPC_symm.congr ?_
  filter_upwards [h.source_loc] with p hp
  change (pairsPC _).symm ((b.result _).f ((b.source _ _).loc b.I)) - _ = _
  rw [b.result_eq e, hp, map_sub]
  exact congrArg (_ - ·) ((pairsPC D.d).symm_apply_apply _).symm

lemma displacement [CompleteSpace V] :
    AEst b.l 0 1 (fun i v => (b.go i v).2 - (b.y i v).2.2) (b.X (-1.018)) := by
  exact AErr.trans (h.stable.snd.mono (by powers h)) ((h.disp e).mono (by powers h))

lemma slack [CompleteSpace V] : AEst b.l 0 1 b.slack (b.X (-0.989)) := by
  have d : AEst b.l 0 1 (fun i v => (b.go i v).2 (b.axis i) - (b.y i v).2.2 (b.axis i))
      (b.X (-1.018)) := by
    obtain ⟨r, hr, C, hc, hb⟩ := (h.displacement e).bound
    exact ⟨pos1, r, hr, C, hc, hb.mono fun i hi => hi.apply (b.axis i)⟩
  have y : AEst b.l 0 1 b.y₁ (b.X (-0.989)) :=
    h.ingress_read.snd.snd.mono (by powers h)
  refine ((y.add (h.angle.mono (by powers h))).sub
    (((weight (b.X 0.019)).mul d).mono (by powers h))).congr ?_
  refine .of_forall ?_
  rintro ⟨i, v⟩
  have z : b.desired i (b.place i v) =
      (b.row i).2.turn b.k (b.n i) b.out + b.X 0.019 i * (b.y i v).2.2 (b.axis i) +
        totalYaw (b.laps i) := rfl
  rw [b.slack_eq e, z, mul_sub]
  abel

end Good
end Book

lemma Fly.travel {n : ι → ℕ} {l : Filter ι} {I : D.Idx} {u : ℝ} {a s g}
    {x : ι → V → D.Args} (h : Fly l n I u a s g x) :
    AEst l 0 1 (fun i v => (fullLift I (a i) (g i) (x i v)).1.1 - (x i v).2.1.1)
      (rate n (-1 + u)) :=
  (h.air.displacement h.clock (by rates h.high [h.loss])
    (fun i v => (a i).yaw (g i) ((x i v).loc I))).fst

namespace Book.Good

variable {b : Book E ι V} (h : b.Good) (e : b.c = .steer)
include h e

private lemma travel :
    AEst b.l 0 1 (fun i v => (b.nominal i v).1.1 - (b.y i v).2.1.1) (b.L (-1 + b.u)) := by
  have s : AEst b.l 0 1 (fun i v => (b.source i v).2.1.1 - (b.y i v).2.1.1)
      (b.L (-1 + b.u)) := by
    refine h.ingress.travel.congr (.of_forall fun p => ?_)
    rw [source, (b.s p.1).source_steer e]
    rfl
  exact AErr.trans h.nominal_lift.travel s

private lemma rotation :
    AEst b.l 0 1 (fun i v => (b.nominal i v).1 - D.yaw (b.yaw i v) (b.y i v).2.1)
      (b.L (-1 + b.u)) := by
  refine .pairs (h.travel e) ((AEst.zero pos1).congr ?_)
  filter_upwards [h.source_loc] with ⟨i, v⟩ hp
  apply sub_eq_zero.mpr
  have per : Function.Periodic D.yaw (totalYaw (b.laps i)) := by
    rw [totalYaw, mul_comm]; exact D.yaw_periodic.int_mul _
  change Spinor.yaw ((b.result i).yaw (b.g i) ((b.source i v).loc b.I))
    (b.source i v).2.1.2 = _
  rw [← per (b.yaw i v), b.yaw_eq e, D.yaw_add, b.result_eq e, hp,
    source, (b.s i).source_steer e]
  rfl

lemma base [CompleteSpace V] :
    AEst b.l 0 1 (fun i v => (b.go i v).1 - D.yaw (b.yaw i v) (b.y i v).2.1)
      (b.L (-1 + b.k.A)) := by
  exact AErr.trans (h.stable.fst.mono (by powers h)) ((h.rotation e).mono (by powers h))

end Book.Good

/-! ## Assembly -/

lemma Stage.Ready.estimates {w : Stage E} (hw : w.Ready) {K} (hk : Dim.Bounded w.I K)
    (out : Side) : w.arms.Estimates w.t.S w.t.l w.k K out := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ h
    have g := Book.good_test out hw hk h
    have hp := h.move.pos
    exact ⟨.of_rescale hp (g.displacement rfl),
      .of_rescale hp (g.base rfl), .of_rescale hp (g.slack rfl)⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ h
    exact .of_rescale h.move.pos ((Book.good_test out hw hk h).deliver rfl)

public theorem Arms.contract :
    CD.StaticSpec → CC.ShearTheorem → CE.CalibrationTheorem → Arms.Contract := by
  intro static shear cal D A E ha he
  filter_upwards [Knobs.eventually_strong, Paving.contract static shear cal E ha he,
    prediction access preflight E] with k strong pave predict
  intro S l p M hp P packet u runs
  let t : Kit E := ⟨k, S, l, p, P, u⟩
  have ht : t.Good := ⟨⟨M, hp⟩, packet, runs⟩
  have : t.k.Strong := strong
  obtain ⟨ops, index, makes⟩ := pave t rfl ht
  refine ⟨ops, index, fun rom loads => ?_⟩
  obtain ⟨r, hr⟩ := makes rom loads
  let w : Stage E := ⟨t, rom, r⟩
  have hw : w.Ready := ⟨strong, he, ht, hr, hr.nominal ht he⟩
  exact ⟨w.arms, {
    placement := hr.placement
    mag := hr.mag
    scale := hr.scale
    correct := hw.correct
    estimates := hw.estimates
    predict := predict w rfl hw
  }⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
