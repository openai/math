module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Preflight
public import OAI.MathematicalPhysics.NewtonianGravity.Estimate
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Inverse
import OAI.MathematicalPhysics.NewtonianGravity.Three.Drift

/-!
# CK: full lifts on probes

To pass from a reduced calculation to its physical lift we need to
stay in a bounded environment, and have a movement bound O(1) on the
yaw angle, even when yaw itself can grow moderately.

We use normalized probes throughout CK: `AEst l 0 1` for tests
indexed on a filter `l`, with probe inputs centered and varying at
unit scale.

* Some conveniences for working at this scale.
* `Air` keeps track of the environment.
* `Fly` is a set of hypotheses to do the passage to the lift.
* Probes of the terminal arms and their passage to the route charts.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Three Filter Asymptotics Two Final CE
open scoped FastNormed FastCore Topology

variable {ι κ X Y Z : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {D : Dim} {I : D.Idx} {l : Filter ι} {w : ι → ℝ}

namespace Three.CK

lemma pos1 : ∀ᶠ i in l, 0 < (1 : ι → ℝ) i := .of_forall fun _ => zero_lt_one

/-- Scale weights. -/
abbrev rate (n : ι → ℕ) (p : ℝ) : ι → ℝ := fun i => scaleL (n i) ^ p

end Three.CK

open Three.CK

namespace AEst

variable {f : ι → X → Y}

lemma near_norm_le {n : ι → ℕ} {b : ℝ}
    (h : AEst l 0 1 f w) (hw : w =o[l] rate n b) :
    ∀ᶠ a in OAI.MathematicalPhysics.NewtonianGravity.near l 0 1, ‖f a.1 a.2‖ ≤ rate n b a.1 := by
  have hp (i) : 0 < rate n b i := Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _
  have h' := h.near.isBigO.trans_isLittleO (hw.comp_tendsto tendsto_fst_near)
  filter_upwards [h'.bound zero_lt_one] with a ha
  rwa [Function.comp_apply, one_mul, Real.norm_of_nonneg (hp _).le] at ha

lemma comp_vanish {z : ι → Z → X} {v}
    (h : AEst l 0 1 f w) (hz : AEst l 0 1 z v) (hv : v =o[l] (1 : ι → ℝ)) :
    AEst l 0 1 (fun i x => f i (z i x)) w := by
  refine (h.move ?_).comp (hz.mono hv.isBigO)
  simpa using hz.isBigO.trans_isLittleO hv

lemma comp_motion {z : ι → Z → X} {v}
    (h : AEst l 0 1 f w) (hz : AEst l 0 1 z v) (hv : v =o[l] (1 : ι → ℝ)) :
    AMov l 0 1 (fun i x => f i (z i x)) (fun i => w i * v i / 1) := by
  have hb := h.mov.comp_sub (b := fun (_ : ι) (_ : Z) => 0) (a := z)
    (.zero pos1) (hz.congr (.of_forall fun _ => sub_zero _)) hv
  exact (AMov.const pos1 (fun i => f i 0)).sub_in hb

lemma pairs {z : ι → X → Y × Z} (hy : AEst l 0 1 (fun i x => (z i x).1) w)
    (hz : AEst l 0 1 (fun i x => (z i x).2) w) :
    AEst l 0 1 z w :=
  hy.prodMk hz

lemma from_unit_bound (h : ∀ᶠ i in l, ABound 1 (f i) 0 (w i)) :
    AEst l 0 1 f w :=
  .of_bound pos1 zero_lt_one (isBigO_refl w l) (by simpa using h)

/-- The pairing equivalence as a continuous linear map on offsets. -/
lemma pairsPC_apply {d : ℕ} {z : ι → X → Pairs d ℝ} (h : AEst l 0 1 z w) :
    AEst l 0 1 (fun i x => pairsPC _ (z i x)) w :=
  h.clm ((pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap)

lemma pairsPC_symm {d : ℕ} {z : ι → X → PC d} (h : AEst l 0 1 z w) :
    AEst l 0 1 (fun i x => (pairsPC _).symm (z i x)) w :=
  h.clm ((pairsPC _).symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma mul_left_unit {u v : ι → X → ℝ}
    (hu : AEst l 0 1 u 1) (hv : AEst l 0 1 v w) :
    AEst l 0 1 (fun i z => u i z * v i z) w := by
  simpa using! hu.mul hv

end AEst

namespace Three.CK

lemma probe : AEst l 0 1 (fun _ (x : X) => x) 1 :=
  .id pos1 (isBigO_zero ..)

lemma weight (w : ι → ℝ) : AEst l 0 1 (fun i (_ : X) => w i) w :=
  .const pos1 (isBigO_refl ..)

lemma fixed (y : Y) : AEst l 0 1 (fun _ (_ : X) => y) 1 :=
  .const pos1 (isBigO_const_const y one_ne_zero l)

/-! ## The bounded environment -/

abbrev environment (a : D.Args) : D.Inputs × D.Base := (a.1, a.2.1)

abbrev Ambient (l : Filter ι) (I : D.Idx) (x : ι → X → D.Inputs × D.Base) :=
  Dim.Ambient I l 0 1 x

/-- Stay in a bounded environment (regardless of offsets). -/
abbrev Air (l : Filter ι) (I : D.Idx) (x : ι → X → D.Args) : Prop :=
  Ambient l I (fun i z => environment (x i z))

namespace Ambient

variable {x y : ι → X → D.Inputs × D.Base}

lemma shift (h : Ambient l I x)
    (hd : AEst l 0 1 (fun i z => y i z - x i z) w) (hw : w =o[l] (1 : ι → ℝ)) :
    Ambient l I y := by
  exact ⟨h.est.sub_in (hd.mono hw.isBigO), h.lands.offset (hd.center_vanish hw)⟩

lemma pull {l' : Filter κ} {p : κ → ι} (h : Ambient l I x)
    (hp : Tendsto p l' l) : Ambient l' I (fun j => x (p j)) := by
  exact ⟨h.est.reindex hp, h.lands.comp hp⟩

lemma first (h : Ambient l I x) : Ambient l I (fun i (z : X × Y) => x i z.1) := by
  exact ⟨probe.fst.post h.est, h.lands⟩

lemma alpha (h : Ambient l I x) :
    AEst l 0 1 (fun i z => (x i z).1.α I (x i z).2) 1 :=
  h.cf.fst

end Ambient

namespace Air

variable {x y : ι → X → D.Args}

lemma loc_sub (h : Air l I x)
    (hd : AEst l 0 1 (fun i z => y i z - x i z) w) (hw : w =o[l] (1 : ι → ℝ)) :
    AEst l 0 1 (fun i z => (y i z).loc I - (x i z).loc I) w := by
  refine .pairs (h.cf_sub (f := fun i z => environment (y i z))
    (hd.fst.prodMk hd.snd.fst) hw).fst (hd.snd.snd.pairsPC_apply.congr ?_)
  exact .of_forall fun _ => (map_sub (pairsPC D.d) _ _).symm

end Air

/-! ## Lifting a readout -/

structure Fly (l : Filter ι) (n : ι → ℕ) (I : D.Idx) (u : ℝ)
    (a : ι → Arr D.d) (s g : ι → Prim D.d) (x : ι → X → D.Args) : Prop where
  high : Tendsto (fun i => scaleL (n i)) l atTop
  pos : 0 < u
  loss : u ≤ 0.1
  lam (i z) : (x i z).1.lam = (scaleL (n i))⁻¹
  air : Air l I x
  reg : ∀ᶠ p in near l 0 1,
    (a p.1).Reg (s p.1) (g p.1) ((x p.1 p.2).loc I)
  read : AEst l 0 1 (fun i z => readout (g i) (a i) ((x i z).loc I)) (rate n u)
  yaw : AMov l 0 1 (fun i z => (a i).yaw (g i) ((x i z).loc I)) 1

namespace Fly

variable {n : ι → ℕ} {u : ℝ} {a b : ι → Arr D.d} {s g : ι → Prim D.d}
variable {x : ι → X → D.Args} (h : Fly l n I u a s g x)
include h

lemma clock :
    AEst l 0 1 (fun i z => (x i z).1.lam * (a i).clock (g i) ((x i z).loc I)) (rate n (-1 + u)) := by
  simp only [h.lam]
  refine ((weight _).mul (h.read.snd.fst.add
    (h.air.alpha.fst.mul_left_unit h.read.snd.snd))).mono ?_
  rates h.high

private lemma small : rate n (-1 + u) =o[l] (1 : ι → ℝ) := by rates h.high [h.loss]

lemma ok : ∀ᶠ p in near l 0 1, LiftOK I (a p.1) (s p.1) (g p.1) (x p.1 p.2) := by
  exact (h.reg.and (h.air.ok h.clock h.small)).mono fun _ p => ⟨p.1, p.2⟩

lemma after : Air l I (fun i z => ((x i z).1, fullLift I (a i) (g i) (x i z))) := by
  exact h.air.advance h.clock h.small h.yaw

lemma lift :
    AEst l 0 1 (fun i z => fullLift I (a i) (g i) (x i z)) (rate n u) :=
  .pairs (h.after.est.snd.mono (by rates h.high [h.pos]))
    h.read.fst.pairsPC_symm

lemma clock_bound : ∀ᶠ p in near l 0 1,
    ‖(x p.1 p.2).1.lam * (a p.1).clock (g p.1) ((x p.1 p.2).loc I)‖ ≤
      rate n (-0.5) p.1 :=
  h.clock.near_norm_le (by rates h.high [h.loss])

open Dim.Inputs

omit h in
private lemma diff_eq {θ : D.Inputs} {b : D.Base} {t t' : ℝ}
    (h : θ.AdvanceOK I b t) (h' : θ.AdvanceOK I b t') (y y' : ℝ) :
    θ.advance I b t' y' = θ.advance I (θ.advance I b t y) (t' - t) (y' - y) := by
  have h₂ := (h.add_iff (T' := t' - t) y).mp (by rwa [add_sub_cancel])
  rw [← h.advance_add h₂, add_sub_cancel, add_sub_cancel]

/-- Accuracy of the readout carries over to the full lift. -/
lemma difference
    (hb : ∀ᶠ p in near l 0 1, LiftOK I (b p.1) (s p.1) (g p.1) (x p.1 p.2))
    (hd : AEst l 0 1 (fun i z => readout (g i) (b i) ((x i z).loc I) -
      readout (g i) (a i) ((x i z).loc I)) w)
    (hw : w =o[l] (1 : ι → ℝ)) :
    AEst l 0 1 (fun i z => fullLift I (b i) (g i) (x i z) - fullLift I (a i) (g i) (x i z)) w := by
  let dt := fun i z => (b i).clock (g i) ((x i z).loc I) - (a i).clock (g i) ((x i z).loc I)
  have ht : AEst l 0 1 dt w := by
    refine (hd.snd.fst.add (h.air.alpha.fst.mul_left_unit hd.snd.snd)).congr
      (.of_forall fun p => ?_)
    simp only [dt, Arr.clock, add_sub_add_comm, Prod.snd_sub, Prod.fst_sub, mul_sub]
    rfl
  apply AEst.pairs
  · have htime := h.after.est.fst.fst.fst.mul_left_unit ht
    refine (h.after.advance_sub (s := dt) htime hw hd.snd.snd).congr ?_
    filter_upwards [h.ok, hb] with p ha hb
    exact congrArg (· - _) (diff_eq ha.adv hb.adv _ _)
  · exact hd.fst.pairsPC_symm.congr (.of_forall fun _ =>
      (map_sub (pairsPC D.d).symm _ _).symm)

lemma first :
    Fly l n I u a s g (fun i (z : X × Y) => x i z.1) := by
  have e := probe (l := l) (X := X × Y) |>.fst
  exact ⟨h.high, h.pos, h.loss, fun i z => h.lam i z.1, h.air.first,
    (e.tendsto pos1).eventually h.reg, e.post h.read, h.yaw.comp (f := fun _ => Prod.fst) e.mov⟩

end Fly

/-! ## Turning back

The symplectic identity in reduced coordinates already supplies an
inverse estimate (`CE.inverse_step_chart`). To use this for a full lift,
feed in a small displacement at the end of the lift; this also moves
the reduced parameters by a controlled amount. Then we can lift the
inverse readout as before.
-/

-- With u = .001 A, these are X^-2 and X^-20 respectively.
-- The bigger margin is used at input to the lift (reduced).
-- It lets us take a displacement on the smaller scale at output.
abbrev margin (n : ι → ℕ) (u : ℝ) := rate n (-2000 * u)
abbrev micro (n : ι → ℕ) (u : ℝ) := rate n (-20000 * u)

/-- Apply the lift calculation to the inverse, even with a small
displacement at the endpoint. Hypothesis: a margin at the start. -/
lemma Fly.rollback [CompleteSpace X] {n : ι → ℕ} {u : ℝ} {a : ι → Arr D.d}
    {g : ι → Prim D.d} {x y : ι → X → D.Args}
    (h : Fly l n I u a g g x)
    (hx : AEst l 0 1 (fun i z => ((x i z).loc I).2) 1)
    (hp : ∀ᶠ p in near l (0 : ι → X × Loc D.d) 1, (a p.1).Reg (g p.1) (g p.1)
      ((x p.1 p.2.1).loc I + margin n u p.1 • p.2.2))
    (he : AMov l (0 : ι → X × Loc D.d) 1 (fun i z => readout (g i) (a i)
      ((x i z.1).loc I + margin n u i • z.2)) (rate n u))
    (hy : AEst l 0 1 (fun i z => y i z -
      ((x i z).1, fullLift I (a i) (g i) (x i z))) (micro n u))
    (hl : ∀ i z, (y i z).1.lam = (scaleL (n i))⁻¹) :
    Fly l n I u (fun i => (a i)⁻¹) g g y := by
  let t := fun i z => (y i z).loc I
  have hw : micro n u =o[l] (1 : ι → ℝ) := by rates h.high [h.pos]
  have hd : AEst l 0 1 (fun i z => t i z - (a i).eval ((x i z).loc I)) (micro n u) := by
    refine (h.after.loc_sub hy hw).congr ?_
    filter_upwards [h.ok] with p hp
    rw [hp.loc_fullLift]

  obtain ⟨heval, hk, hyaw, hreg⟩ := inverse_step_chart (t := t) (a := a) (g := g)
    (x := fun i z => (x i z).loc I) (r := margin n u) (b := rate n u)
    (by rates h.high [h.pos]) (by rates h.high) (by rates h.high [h.pos])
    (by simpa only [Pi.one_apply, div_one] using! hp)
    (by simpa only [Pi.one_apply, div_one] using! he) hd
  have relax : (1 : ι → ℝ) =O[l] rate n u := by rates h.high [h.pos]
  have diff := (hk.prodMk hyaw).mono (v := 1) (by rates h.high [h.pos])
  refine ⟨h.high, h.pos, h.loss, hl, h.after.shift (hy.fst.prodMk hy.snd.fst) hw,
    ?_, ?_, ?_⟩
  · filter_upwards [hreg] with p hp
    simpa only [Arr.eval_eval_inv] using hp.inv
  · refine .pairs ((hx.mono relax).sub_in (heval.snd.mono (by rates h.high [h.pos]))) ?_
    exact ((diff.mono relax).sub h.read.snd).congr
      (.of_forall fun _ => Prod.ext (add_sub_cancel_right ..).symm (add_sub_cancel_right ..).symm)
  · exact (diff.snd.mov.sub h.yaw).congr (.of_forall fun _ => (add_sub_cancel_right ..).symm)

/-! ## Reading off the inverse derivative

Let d be an inverse of q (locally). The analytic control we can
give on d is on probes where we test a small displacement from a
point q(x); i.e., control on the function

    (x, y) ↦ d(q(x) + r y).

In particular, differentiate in y to get control also on Dd(q(x)).
We package this estimate with the derivative identity from q ∘ d.
-/

open ContinuousLinearMap

private lemma extract {q : X → Y} {d : Y → X} {r : ℝ} (hr : r ≠ 0)
    {x : X} (hq : DifferentiableAt ℝ q x)
    (hd : DifferentiableAt ℝ (fun p : X × Y => d (q p.1 + r • p.2)) (x, 0))
    (hl : d (q x) = x)
    (hin : ∀ᶠ p in 𝓝 ((x, 0) : X × Y),
      q (d (q p.1 + r • p.2)) = q p.1 + r • p.2) :
    fderiv ℝ d (q x) = r⁻¹ • (fderiv ℝ
      (fun p : X × Y => d (q p.1 + r • p.2)) (x, 0)).comp (inr ..) ∧
    ∀ v, fderiv ℝ q x (fderiv ℝ d (q x) v) = v := by
  let test := fun p : X × Y => q p.1 + r • p.2
  let B := fderiv ℝ (d ∘ test) (x, 0)
  let M := r⁻¹ • inr ℝ X Y
  let sectionMap := fun y => (x, (0 : Y)) + M (y - q x)
  have hm : HasFDerivAt sectionMap M (q x) := by
    exact ((M.hasFDerivAt.comp (q x) ((hasFDerivAt_id (𝕜 := ℝ) _).sub_const (q x))).const_add _)
  have hm0 : sectionMap (q x) = (x, 0) := by simp [sectionMap]
  have he (y) : test (sectionMap y) = y := by simp [test, sectionMap, M, smul_smul, hr]
  have hb : HasFDerivAt (d ∘ test) B (sectionMap (q x)) := hm0.symm ▸ hd.hasFDerivAt
  have hD : HasFDerivAt d (B.comp M) (q x) :=
    (hb.comp _ hm).congr_of_eventuallyEq (.of_forall fun y => congrArg d (he y).symm)
  have hin' : q ∘ d =ᶠ[𝓝 (q x)] _root_.id := by
    rw [← hm0] at hin
    filter_upwards [hm.continuousAt.eventually hin] with y hy
    change q (d (test _)) = test _ at hy
    rwa [he] at hy
  refine ⟨hD.fderiv.trans ?_, fun v => ?_⟩
  · rw [show B.comp M = r⁻¹ • B.comp (inr ..) by simp [M]]
    rfl
  · have hq' : HasFDerivAt q (fderiv ℝ q x) (d (q x)) := by rw [hl]; exact hq.hasFDerivAt
    have de := (hq'.comp _ hD.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq hin')
    exact DFunLike.congr_fun de v

lemma extract_inverse {r u : ι → ℝ} {q : ι → X → Y} {d : ι → Y → X}
    (hr : ∀ᶠ i in l, 0 < r i)
    (hq : AEst l 0 1 q u)
    (hd : AEst l 0 1 (fun i (p : X × Y) => d i (q i p.1 + r i • p.2)) w)
    (hl : ∀ᶠ p in near l 0 1, d p.1 (q p.1 p.2) = p.2)
    (hin : ∀ᶠ p in near l (0 : ι → X × Y) 1,
      let y := q p.1 p.2.1 + r p.1 • p.2.2
      q p.1 (d p.1 y) = y) :
    AEst l 0 1 (fun i x => fderiv ℝ (d i) (q i x)) (fun i => (r i)⁻¹ * w i) ∧
    ∀ᶠ p in near l 0 1, ∀ v, fderiv ℝ (q p.1) p.2 (fderiv ℝ (d p.1) (q p.1 p.2) v) = v := by
  let D := fun i => fderiv ℝ (fun p : X × Y => d i (q i p.1 + r i • p.2))
  let M := (compL ℝ Y (X × Y) X).flip (inr ..)
  have e := probe.prodMk (.zero (F := Y) pos1) (E := X) (l := l)
  have h : ∀ᶠ p in near l 0 1,
      fderiv ℝ (d p.1) (q p.1 p.2) = (r p.1)⁻¹ • M (D p.1 (p.2, 0)) ∧
      ∀ v, fderiv ℝ (q p.1) p.2 (fderiv ℝ (d p.1) (q p.1 p.2) v) = v := by
    filter_upwards [tendsto_fst_near.eventually hr, hq.analyticAt, hl,
      (e.tendsto pos1).eventually (hd.analyticAt.and (eventually_near_nhds hin))]
      with p hr hq hl hb
    exact extract hr.ne' hq.differentiableAt hb.1.differentiableAt hl hb.2
  have he : AEst l 0 1 D w := by simpa using! hd.fderiv
  exact ⟨((weight _).smul ((e.post he).clm M)).congr (h.mono fun _ => And.left),
    h.mono fun _ => And.right⟩

end Three.CK
end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Books and ingress

This file introduces the family structure `Book` where we do all
the analysis: one family of scenes `s i`, stage and arm fixed,
analytic probes normalized, parameter and offset estimates at
the input as required. We rely on the nominal route only through
`Route` and `Aimed`.

* Making books from physical inputs.
* Through the ingress change of gauge (and its contribution to
  yaw). We calculate this lift for all probes; only include it
  on the steering arm.
* From the input through the source and extra perturbation to
  the locators in the operating charts.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

open Filter NC Asymptotics Two Final CE
open scoped Topology FastNormed FastCore

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {ι κ V : Type}

lemma Stage.u_pos (w : Stage E) : 0 < w.u := mul_pos (by norm_num) (w.k.lo_pos _)

/-- Test family. Also choose pivots for the operating chart. -/
structure Book (E : CB.Engine A) (ι V : Type) where
  w : Stage E
  c : Arm
  out : Side
  l : Filter ι
  row : ι → Row D
  y : ι → V → D.WArgs
  pivot : ι → Rn D.d

namespace Book

variable (b : Book E ι V)

abbrev s (i : ι) : Scene E V := ⟨b.w, b.c, b.out, b.row i, b.y i⟩
abbrev k := b.w.k
abbrev I := b.w.I
abbrev u := b.w.u
abbrev lab := b.w.t.l
abbrev n (i) := (b.s i).n
abbrev m (i) := (b.s i).m
abbrev g (i) := (b.s i).g

abbrev L := rate b.n
abbrev X (p : ℝ) := b.L (p * b.k.A)

abbrev raw (i) := (b.s i).raw
abbrev place (i) (v) := (b.raw i v).loc b.I
abbrev source (i) := (b.s i).source
abbrev shift (i) := (b.s i).shift
abbrev ref (i) := b.w.t.ref (b.row i)
abbrev go (i) (v) := b.w.go b.c b.out (b.row i) (b.y i v)
abbrev spot (i) (z) := (b.shift i z).loc b.I

def pull (l' : Filter κ) (p : κ → ι) : Book E κ V :=
  ⟨b.w, b.c, b.out, l', b.row ∘ p, b.y ∘ p, b.pivot ∘ p⟩

structure Running : Prop where
  ready : b.w.Ready
  large : Tendsto b.n b.l atTop

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Physical probe conditions. For anchor bootstrapping we can also
work relative to nearby points, with pivots fixed using those points. -/
structure Good : Prop extends b.Running where
  valid : ∀ᶠ i in b.l, b.w.valid (b.row i)
  pivot : ∀ᶠ i in b.l, b.w.r.Pivot b.w.t b.c (b.row i) (b.pivot i)
  air : Air b.l b.I b.raw
  prm : AEst b.l 0 1 (fun i v => (b.place i v).1 - b.lab.ref) (b.X (-1.039))
  offset : AEst b.l 0 1 (fun i v => (b.place i v).2) (b.X (-0.999))
  thin : b.c = .deliver →
    AEst b.l 0 1 (fun i v => (b.place i v).2.2 - b.pivot i) (b.X (-1.05))

end Book

namespace Book

namespace Running

variable {b : Book E ι V} (h : b.Running)
include h

lemma physical : ∃ M, b.w.t.p.Good b.w.t.S b.k M := h.ready.kit.physical

lemma lab : b.lab.Good b.k := (h.physical.choose_spec).lab

lemma mass : b.lab.ref.2 = b.w.t.S.w.1 := (h.physical.choose_spec).mass

lemma high : Tendsto (fun i => scaleL (b.n i)) b.l atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp h.large

lemma loss : b.u ≤ 0.1 := by let := h.ready.strong; cost

lemma pull {l' : Filter κ} {p} (hp : Tendsto p l' b.l) : (b.pull l' p).Running :=
  ⟨h.ready, h.large.comp hp⟩

end Running

/-- Rates, using the strong-knobs and tendency data from a book. -/
scoped macro &"powers" h:term:max : tactic =>
  `(tactic| (let := ($h).ready.strong; rates ($h).high))

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Good

variable {b : Book E ι V} (h : b.Good)
include h

lemma context : Tendsto b.row b.l b.w.t.ctx.l :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr h.large, tendsto_principal.mpr h.valid⟩

lemma route : ∀ᶠ i in b.l, b.w.r.Route b.w.t b.w.rom b.c b.out (b.row i) :=
  (h.context.eventually (h.ready.nominal b.out)).mono fun _ e => e.1 b.c

lemma pull {l' : Filter κ} {p} (hp : Tendsto p l' b.l) : (b.pull l' p).Good :=
  ⟨h.toRunning.pull hp, hp.eventually h.valid, hp.eventually h.pivot, h.air.pull hp,
    h.prm.reindex hp, h.offset.reindex hp, fun e => (h.thin e).reindex hp⟩

lemma input : AEst b.l 0 1 b.y 1 := by
  refine .pairs h.air.est.fst.snd (.pairs h.air.est.snd ?_)
  refine ((h.offset.mono (v := 1) (by powers h)).pairsPC_symm).congr ?_
  exact .of_forall fun _ => ((pairsPC _).symm_apply_apply _).symm

end Good

/-! ### From the physical range -/

def pivotOf (c : Arm) (x : D.WArgs) : Rn D.d :=
  match c with
  | .deliver => (pairsPC _ x.2.2).2
  | .steer => 0

private lemma pivot_ok (w : Stage E)
    {K c i x} (hp : w.Point K c i x) :
    w.r.Pivot w.t c i (pivotOf c x) := by
  cases c with
  | steer => rfl
  | deliver =>
    have hb : 0 < w.k.b := w.k.lo_pos _
    exact (hp.thin rfl).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by est [hb]))

private lemma spin_mass (w : Stage E) (hm : w.t.l.ref.2 = w.t.S.w.1)
    {K c i x} (hp : w.Point K c i x) :
    ‖((Arms.args i.1 x).loc w.I).1 - w.t.l.ref‖ ≤ scaleL i.1 ^ (-1.039 * w.k.A) := by
  rw [← dist_eq_norm, Prod.dist_eq, hm]
  exact max_le hp.near.spin hp.near.mass

/-- Anchor at points of the physical range; also select the pivots there. -/
structure Anchor (b : Book E ι V) (x : ι → D.WArgs) : Prop extends b.Running where
  pivot : ∀ i, b.pivot i = pivotOf b.c (x i)
  point : ∃ K, Dim.Bounded b.I K ∧ ∀ᶠ i in b.l, b.w.Point K b.c (b.row i) (x i)

private def refLoc (b : Book E ι V) (x : ι → D.WArgs) (i) :=
  (Arms.args (b.n i) (x i)).loc b.I

namespace Anchor

variable {b : Book E ι V} {x} (h : b.Anchor x)
include h

private lemma air : Air b.l b.I (fun i (_ : V) => Arms.args (b.n i) (x i)) := by
  obtain ⟨_, hk, hp⟩ := h.point
  exact Dim.Ambient.const pos1 (hk.lands (hp.mono fun _ e => e.near.mem))

private lemma make
    (ha : Air b.l b.I b.raw)
    (hp : AEst b.l 0 1 (fun i v => (b.place i v).1 - (b.refLoc x i).1) (b.X (-1.039)))
    (hq : AEst b.l 0 1 (fun i v => (b.place i v).2 - (b.refLoc x i).2) (b.X (-0.999)))
    (ht : b.c = .deliver →
      AEst b.l 0 1 (fun i v => (b.place i v).2.2 - (b.refLoc x i).2.2) (b.X (-1.05))) :
    b.Good := by
  obtain ⟨_, _, he⟩ := h.point
  refine ⟨h.toRunning, he.mono fun _ e => e.setting,
    he.mono fun i e => (h.pivot i).symm ▸ pivot_ok _ e, ha, ?_, ?_, fun d => ?_⟩
  · have hoff : (fun i => (b.refLoc x i).1 - b.lab.ref) =O[b.l] b.X (-1.039) :=
      .of_bound' (he.mono fun i e => (spin_mass _ h.mass e).trans (le_abs_self _))
    exact AErr.trans hp (AEst.const pos1 hoff)
  · refine (AEst.const (c := fun i => (b.refLoc x i).2) pos1 (.of_bound' ?_)).sub_in hq
    filter_upwards [he] with i e
    change ‖pairsPC _ (x i).2.2‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact e.offset.trans (le_abs_self _)
  · exact (ht d).congr (.of_forall fun _ => by rw [h.pivot, d]; rfl)

omit h in
private lemma raw_diff {r} (hd : AEst b.l 0 1 (fun i v => b.y i v - x i) r) :
    AEst b.l 0 1 (fun i v => b.raw i v - Arms.args (b.n i) (x i)) r := by
  refine .pairs (.pairs ?_ hd.fst) hd.snd
  exact (AEst.zero pos1).congr (.of_forall fun _ => sub_self _)

/-- Arbitrary smaller perturbations around points of the physical range. -/
lemma small (hd : AEst b.l 0 1 (fun i v => b.y i v - x i) (b.X (-2))) :
    b.Good := by
  have hw : b.X (-2) =o[b.l] (1 : ι → ℝ) := by powers h
  have hd := raw_diff hd
  have hp := h.air.loc_sub hd hw
  exact h.make (h.air.shift (hd.fst.prodMk hd.snd.fst) hw) (hp.fst.mono (by powers h))
    (hp.snd.mono (by powers h)) (fun _ => hp.snd.snd.mono (by powers h))

end Anchor

variable (w : Stage E) (c : Arm) (out : Side) (l : Filter ι) (n : ι → ℕ)
variable (s : ι → Setting D) (z : ι → V) (r : ι → ℝ) (x : ι → V → D.WArgs)

/-- Normalize an external probe to the unit scale. -/
def normalize : Book E ι V :=
  ⟨w, c, out, l, fun i => (n i, s i),
    fun i v => x i (z i + r i • v), fun i => pivotOf c (x i (z i))⟩

variable {w c l n s z r x}

lemma good_test (hw : w.Ready) {K} (hk : Dim.Bounded w.I K)
    (h : w.arms.Test w.t.S w.t.l w.k K c l n s z r x) :
    (normalize w c out l n s z r x).Good := by
  let b := normalize w c out l n s z r x
  have a : b.Anchor (fun i => x i (z i)) := ⟨⟨hw, h.tendsto⟩, fun _ => rfl, K, hk, h.point⟩
  have hd : AEst b.l 0 1 (fun i v => b.y i v - x i (z i)) (b.X (-0.8)) := h.move.est.rescale
  have hd := Anchor.raw_diff hd
  refine a.make (a.air.shift (hd.fst.prodMk hd.snd.fst) (by powers a)) h.prm.est.rescale
    ?_ (fun e => (h.thin e).est.rescale)
  exact h.offset.est.rescale.pairsPC_apply.congr
    (.of_forall fun _ => (map_sub (pairsPC _) _ _).symm)

end Book

/-! ### The ingress lift -/

namespace Scene

variable (s : Scene E V)

lemma source_fst (v) : (s.source v).1 = (s.raw v).1 := by
  unfold source Paving.source; dsimp; split <;> rfl

lemma source_lam (v) : (s.source v).1.lam = (scaleL s.n)⁻¹ := by rw [s.source_fst]; rfl

lemma shift_lam (z) : (s.shift z).1.lam = (scaleL s.n)⁻¹ := s.source_lam z.1

lemma source_steer (e : s.c = .steer) (v) :
    s.source v = ((s.fine v).1, s.lift s.ingress (s.fine v)) := by unfold source; rw [e]; rfl

lemma source_deliver (e : s.c = .deliver) (v) :
    s.source v = s.raw v := by unfold source; rw [e]; rfl

lemma h_ne : s.k.h s.n ≠ 0 := (grain_pos ..).ne'

lemma fine_loc (v) :
    (s.fine v).loc s.I =
      (((s.raw v).loc s.I).1, (s.k.h s.n)⁻¹ • ((s.raw v).loc s.I).2) :=
  Prod.ext rfl (map_smul (pairsPC _) _ _)

lemma ingress_smul (v) :
    s.k.h s.n • ((s.fine v).loc s.I).2 = ((s.raw v).loc s.I).2 := by
  rw [s.fine_loc]
  exact smul_inv_smul₀ s.h_ne _

lemma source_loc {v} (h : LiftOK s.I s.ingress s.ingressGauge s.g (s.fine v)) :
    (s.source v).loc s.I = (s.raw v).loc s.I := by
  cases e : s.c with
  | steer =>
      rw [s.source_steer e]
      exact h.loc_fullLift.trans ((unit_eval _ s.h_ne _).trans (Prod.ext rfl (s.ingress_smul v)))
  | deliver => rw [s.source_deliver e]

end Scene

namespace Book.Good

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {b : Book E ι V} (h : b.Good)
include h

private lemma calm : ∀ᶠ i in b.l, Calm b.lab b.k (b.n i) :=
  h.large.eventually h.lab.calm

lemma near_dist : ∀ᶠ p in near b.l 0 1,
    dist (b.place p.1 p.2).1 b.lab.ref ≤ b.lab.rad / 2 := by
  filter_upwards [(h.prm.near_vanish (by powers h)).norm.eventually
    (ge_mem_nhds (by rw [norm_zero]; exact half_pos h.lab.rad))] with p hp
  exact (dist_eq_norm ..).trans_le hp

private lemma in_scale (f : ι → Param → ℝ)
    (hf : ∀ᶠ i in b.l, ABound (3 * b.lab.rad / 4) (f i) b.lab.ref 1) :
    AEst b.l 0 1 (fun i v => f i (b.place i v).1) 1 := by
  have hr := h.lab.rad
  have hh : AEst b.l (fun _ => b.lab.ref) 1 f 1 :=
    .of_bound pos1 (show 0 < 3 * b.lab.rad / 4 by positivity)
      (isBigO_refl (1 : ι → ℝ) _) (by simpa using hf)
  exact h.air.alpha.post (hh.move (h.prm.isBigO.trans_isLittleO (by powers h)))

lemma ingress_read :
    AEst b.l 0 1 (fun i v =>
      readout (b.g i) (b.s i).ingress (((b.s i).fine v).loc b.I)) (b.X (-0.999)) := by
  have hs := h.in_scale (fun i => b.lab.s (b.n i)) (h.calm.mono fun _ => Calm.scale)
  have hj := h.in_scale (fun i => sj b.lab (b.n i)) (h.calm.mono fun _ => Calm.sj_bound)
  have hp : AEst b.l 0 1 (fun i v => pau (b.place i v).2) (b.X (-0.999)) :=
    (fixed (1 / 2 : ℝ)).mul_left_unit
      ((h.offset.bilin (Prim.bil 0) h.offset).mono (by powers h))
  refine (h.offset.prodMk ((hs.mul_left_unit hp).prodMk (hj.neg.mul_left_unit hp))).congr ?_
  filter_upwards [tendsto_fst_near.eventually h.calm, h.near_dist] with z hc hd
  let s := b.s z.1
  unfold readout Scene.ingress
  rw [unit_f _ s.h_ne, unit_K, unit_yaw s.h_ne, s.ingress_smul]
  · rfl
  · exact hc.scale_diff hd

lemma ingress : Fly b.l b.n b.I b.u (fun i => (b.s i).ingress)
    (fun i => (b.s i).ingressGauge) b.g (fun i v => (b.s i).fine v) := by
  refine ⟨h.high, b.w.u_pos, h.loss, fun _ _ => rfl, h.air, ?_,
    h.ingress_read.mono (by powers h), (h.ingress_read.snd.snd.mono (by powers h)).mov⟩
  filter_upwards [tendsto_fst_near.eventually h.calm, h.near_dist] with p hc hd
  exact unit_reg (b.s p.1).h_ne (hc.good hd)

lemma source_loc : ∀ᶠ p in near b.l 0 1, (b.source p.1 p.2).loc b.I = b.place p.1 p.2 :=
  h.ingress.ok.mono fun _ e => Scene.source_loc _ e

lemma source_air : Air b.l b.I b.source := by
  cases e : b.c with
  | steer =>
    have hid := fun i => (b.s i).source_steer e
    rw [show b.source = _ from funext fun i => funext (hid i)]
    exact h.ingress.after
  | deliver =>
    have hid := fun i => (b.s i).source_deliver e
    rw [show b.source = b.raw from funext fun i => funext (hid i)]
    exact h.air

lemma source_est : AEst b.l 0 1 b.source 1 := by
  refine .pairs h.source_air.est.fst (.pairs h.source_air.est.snd ?_)
  refine (h.offset.mono (v := 1) (by powers h)).pairsPC_symm.congr ?_
  filter_upwards [h.source_loc] with p e
  rw [← e]
  exact ((pairsPC _).symm_apply_apply _).symm

private lemma shift_diff :
    AEst b.l 0 1 (fun i z => b.shift i z - b.source i z.1) (b.X (-10)) := by
  refine (AEst.prodMk (.zero pos1)
    (((weight (b.X (-10))).smul probe.snd).mono (by powers h))).congr ?_
  exact .of_forall fun _ => Prod.ext (sub_self _) (add_sub_cancel_left ..)

lemma shift_air : Air b.l b.I b.shift :=
  h.source_air.first.shift (h.shift_diff.fst.prodMk h.shift_diff.snd.fst) (by powers h)

private lemma spot_diff :
    AEst b.l 0 1 (fun i z => b.spot i z - b.place i z.1) (b.X (-10)) := by
  refine (Air.loc_sub (x := fun i (z : Ω D V) => b.source i z.1)
    h.source_air.first h.shift_diff (by powers h)).congr ?_
  exact ((probe.fst.tendsto pos1).eventually h.source_loc).mono fun p e =>
    congrArg (b.spot p.1 p.2 - ·) e.symm

/-! ### Fitting the charts -/

lemma prm_ref :
    AEst b.l 0 1 (fun i v => (b.place i v).1 - b.ref i) (b.X (-1.039)) := by
  have hd : (fun i => b.ref i - b.lab.ref) =O[b.l] b.X (-1.0399) := by
    apply IsBigO.of_bound'
    filter_upwards [h.valid] with i hi
    refine le_trans ?_ (le_abs_self _)
    rw [← dist_eq_norm, Prod.dist_eq, h.mass]
    simpa only [show (b.ref i).1 = b.lab.ref.1 from rfl, dist_self,
      max_eq_right dist_nonneg] using! hi.mass
  exact (h.prm.sub (.const pos1 (hd.trans (by powers h)))).congr
    (.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm)

lemma spot_prm :
    AEst b.l 0 1 (fun i z => (b.spot i z).1 - b.ref i) (b.X (-1.039)) :=
  (probe.fst.post h.prm_ref).sub_in ((h.spot_diff.fst.mono (by powers h)).congr
    (.of_forall fun _ => sub_sub_sub_cancel_right ..))

lemma spot_offset : AEst b.l 0 1 (fun i z => (b.spot i z).2) (b.X (-0.999)) :=
  (probe.fst.post h.offset).sub_in (h.spot_diff.snd.mono (by powers h))

private lemma spot_thin (e : b.c = .deliver) :
    AEst b.l 0 1 (fun i z => (b.spot i z).2.2 - b.pivot i) (b.X (-1.05)) :=
  (probe.fst.post (h.thin e)).sub_in ((h.spot_diff.snd.snd.mono (by powers h)).congr
    (.of_forall fun _ => sub_sub_sub_cancel_right ..))

end Book.Good

namespace Book

open Paving

variable (b : Book E ι V)

abbrev price (p : ℤ) (i) := Paving.price b.k (b.n i) p

lemma price_ne (p : ℤ) (i) : b.price p i ≠ 0 :=
  (Real.rpow_pos_of_pos (pow_pos zero_lt_two _) _).ne'

abbrev chart (i) := Paving.chart b.w.t b.c (b.row i) (b.pivot i)

def coord (i : ι) (x : Loc D.d) : Loc D.d :=
  let r := (b.price (-96000) i)⁻¹
  (r • (x.1 - b.ref i), r • x.2.1, (b.price (momentum b.c) i)⁻¹ • (x.2.2 - b.pivot i))

lemma chart_coord (i) (x) : b.chart i (b.coord i x) = x :=
  Prod.ext (by
    change b.ref i + b.price _ i • (_ • _) = x.1
    rw [smul_inv_smul₀ (b.price_ne _ _), add_sub_cancel]) <|
  Prod.ext (smul_inv_smul₀ (b.price_ne _ _) _) (by
    change b.pivot i + b.price _ i • (_ • _) = x.2.2
    rw [smul_inv_smul₀ (b.price_ne _ _), add_sub_cancel])

/-- With a little `margin` in reduced inputs, to let us run lifts in reverse
(`Fly.rollback`). The two Ω arguments will be for testing perturbations
at the output of q, as in `extract_inverse`. -/
abbrev wide (i) (z : (Ω D V × Ω D V) × Loc D.d) :=
  b.spot i z.1.1 + margin b.n b.u i • z.2

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev Fits (x : ι → Y → Loc D.d) : Prop :=
  AEst b.l 0 1 (fun i y => b.coord i (x i y)) (b.X (-0.02))

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Good

variable {b} (h : b.Good)
include h

private lemma fits_of {x : ι → Y → Loc D.d}
    (hp : AEst b.l 0 1 (fun i z => (x i z).1 - b.ref i) (b.X (-1.039)))
    (ho : AEst b.l 0 1 (fun i z => (x i z).2) (b.X (-0.999)))
    (ht : b.c = .deliver →
      AEst b.l 0 1 (fun i z => (x i z).2.2 - b.pivot i) (b.X (-1.05))) :
    b.Fits x := by
  have hr := weight (X := Y) (l := b.l) (fun i => (b.price (-96000) i)⁻¹)
  unfold Fits coord
  refine .prodMk ((hr.smul hp).mono (by powers h)) (.prodMk
    ((hr.smul ho.fst).mono (by powers h)) ?_)
  cases e : b.c with
  | steer =>
    have w : AEst b.l 0 1 (fun i z => (x i z).2.2 - b.pivot i) (b.X (-0.999)) := by
      refine ho.snd.congr ?_
      filter_upwards [tendsto_fst_near.eventually h.pivot] with p hp
      rw [e] at hp
      rw [show b.pivot p.1 = 0 from hp, sub_zero]
    exact (hr.smul w).mono (by powers h)
  | deliver =>
    exact ((weight (fun i => (b.price (-101000) i)⁻¹)).smul (ht e)).mono (by powers h)

lemma fits : b.Fits b.spot :=
  h.fits_of h.spot_prm h.spot_offset h.spot_thin

lemma fits_wide : b.Fits b.wide := by
  have pr := probe (l := b.l) (X := (Ω D V × Ω D V) × Loc D.d)
  have m := (weight (margin b.n b.u)).smul pr.snd
  refine h.fits_of ?_ ((pr.fst.fst.post h.spot_offset).add (m.snd.mono (by powers h)))
    (fun e => ?_)
  · exact ((pr.fst.fst.post h.spot_prm).add (m.fst.mono (by powers h))).congr
      (.of_forall fun _ => add_sub_right_comm ..)
  · exact ((pr.fst.fst.post (h.spot_thin e)).add (m.snd.snd.mono (by powers h))).congr
      (.of_forall fun _ => add_sub_right_comm ..)

/-- Even the tighter aiming chart accommodates the unshifted inputs. -/
lemma fits_tight : ∃ z : ι → V → Loc D.d, AEst b.l 0 1 z (b.X (-0.0001)) ∧
    ∀ i v, tight b.w.t (b.row i) (z i v) = b.place i v := by
  refine ⟨_, (((weight (fun i => (b.price (-103880) i)⁻¹)).smul h.prm_ref).mono
      (by powers h)).prodMk
      (((weight (fun i => (b.price (-99800) i)⁻¹)).smul h.offset).mono (by powers h)),
    fun i v => Prod.ext ?_ (smul_inv_smul₀ (b.price_ne _ _) _)⟩
  change b.ref i + b.price _ i • _ = _
  rw [smul_inv_smul₀ (b.price_ne _ _), add_sub_cancel]

end Good
end Book
end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
