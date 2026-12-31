module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Loupe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Slot estimates

Inputting the short-time geometry in the local jet calculation.

* Cost comparisons and Silk helpers; `Side`: estimating the slot
  Jacobian from the generator.
* `Roll.Rig`: slot geometry. We use points in tiny neighborhoods
  (`Frame`, `Rig.frame`); they still test the short optics on good
  arguments (`ReadyArgs`).
* `Roll.Stocked` adds hypotheses on actual or predicted slot data
  there. This gives the lens estimates (`Loupe` file).
* `Roll.Sync`: comparing two sets of optics. Aligned frames,
  registration and thus Hessian and Fresnel comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar
open Ultra Param Ch Micro
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

local notation "yc" => Budget.level YY

variable [Scale]

/-- A positive comparison rate, from the sharp level. -/
structure Saving (d : Hy ℝ) : Prop where
  std : Std lace d
  pos : Ev (0 < d)

/-- Related data. -/
structure Match (d : Hy ℝ) {X : Type} [NormedAddCommGroup X] (x y : Hy X) : Prop where
  one : Cost 0 x
  two : Cost 0 y
  cost : Cost d (x-y)

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {d : Hy ℝ} {x y : Hy X}

namespace Match

lemma same (h : Cost 0 x) : Match d x x := ⟨h,h,.diff_of_eq (.of_forall rfl)⟩

lemma symm (h : Match d x y) : Match d y x := ⟨h.two,h.one,h.cost.symm⟩

lemma tri {z : Hy X} (h : Match d x y) (g : Match d y z) : Match d x z :=
  ⟨h.one,g.two,h.cost.tri g.cost⟩

lemma congr {u v : Hy X} (h : Match d x y) (e : Ev (u=x)) (f : Ev (v=y)) : Match d u v :=
  ⟨h.one.of_eq e,h.two.of_eq f,h.cost.of_eq (filter_all _ => congrArg₂ _ ¡e ¡f)⟩

lemma add {u v : Hy X} (h : Match d x y) (g : Match d u v) : Match d (x+u) (y+v) :=
  ⟨h.one.add g.one,h.two.add g.two,(h.cost.add g.cost).of_eq (.of_forall (add_sub_add_comm ..))⟩

lemma sub {u v : Hy X} (h : Match d x y) (g : Match d u v) : Match d (x-u) (y-v) :=
  ⟨h.one.sub g.one,h.two.sub g.two,(h.cost.sub g.cost).of_eq (.of_forall (sub_sub_sub_comm ..))⟩

lemma smul {K : Type} [NormedField K] [NormedSpace K X] {r s : Hy K}
    (h : Match d r s) (g : Match d x y) : Match d (r • x) (s • y) :=
  ⟨h.one.smul_left g.one,h.two.smul_left g.two,
    Roll.smul_cost_diff h.one g.two h.cost g.cost⟩

lemma mul {x y r s : Hy ℝ} (h : Match d r s) (g : Match d x y) : Match d (r*x) (s*y) := h.smul g

end Match

namespace Saving

variable [Fact Scale.Ok]

lemma speck (g : Saving d) (h : Cost d (x-y)) : Speck x y :=
  (Speck.of_cost h (g.std.mono (by decide)) g.pos).symm

lemma tiny (g : Saving d) : hh ^ d ≺[sub] 1 :=
  scaleOk.strict_rpow (g.std.mono (by decide)) g.pos

lemma match_of (g : Saving d) (h : Cost 0 y) (c : Cost d (x-y)) : Match d x y :=
  ⟨(g.speck c).symm.perturb h,h,c⟩

end Saving

/-- Pair of component costs. -/
lemma cost_prod {u : Hy Y} (h : Cost d x) (g : Cost d u) : Cost d (x,u) := h.bound.max g.bound

lemma cost_pair {u v : Hy Y} (h : Cost d (x-y)) (g : Cost d (u-v)) :
    Cost d ((x,u) - (y,v)) := cost_prod h g

lemma Match.prod {u v : Hy Y} (h : Match d x y) (g : Match d u v) :
    Match d (x,u) (y,v) :=
  ⟨cost_prod h.one g.one,cost_prod h.two g.two,cost_pair h.cost g.cost⟩

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

lemma cost_map (h : Cost d x) (L : X →L[ℝ] Y) : Cost d (L x) :=
  ((Cost.const _).mul_left h.norm).of_le (.of_forall (L.le_opNorm _))

lemma cost_diff_map (h : Cost d (x-y)) (L : X →L[ℝ] Y) : Cost d (L x - L y) :=
  (cost_map h L).congr (.of_forall (map_sub ..))

lemma Match.map (h : Match d x y) (L : X →L[ℝ] Y) : Match d (L x) (L y) :=
  ⟨cost_map h.one _,cost_map h.two _,cost_diff_map h.cost _⟩

lemma match_segment {f : Hy (X → Y)}
    (c : Cost d (x-y))
    (h : ∀ z : Hy X, Ev (z ∈ segment ℝ x y) → Thread fine 0 0 f z) :
    Match d (f x) (f y) := by
  refine ⟨(h x (.of_forall (left_mem_segment ..))).val,
    (h y (.of_forall (right_mem_segment ..))).val,?_⟩
  obtain ⟨C,hb,_,hd⟩ := sub.uniform (· ∈ segment ℝ x y)
    (fun z => ‖fderiv ℝ f z‖) (fun _ => 1) (fun z m => (h z m).fderiv.val.bound_one)
  have hf : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun m => (h z m).diff
  refine ((Cost.of_real_one (by simpa [Budget.bound_one] using hb)).mul_left c.norm).of_le ?_
  simp only [abs_one,mul_one,abs_norm] at hd
  exact filter_all _ => (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le
    ¡hf ¡hd (right_mem_segment ..) (left_mem_segment ..)

end

lemma match_smooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x y : Hy X} {d : Hy ℝ} [Fact Scale.Ok]
    {f : X → Y} {P : X → Prop}
    (rate : Saving d) (c : Cost d (x-y))
    (w : Warm P x) (s : ∀ z, P z → ContDiffAt ℝ ∞ f z) :
    Match d (f x) (f y) := by
  refine match_segment c (fun z m =>
    (Silk.smooth (d := False) (w.perturb ((rate.speck c).mic.ball ?_).tiny)
      (.const _) (.of_forall s)).sharp)
  exact m.mono (fun m => (convex_closedBall ..).segment_subset
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall,dist_eq_norm]) m)

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma Match.bilin {x y : Hy X} {u v : Hy Y} {d : Hy ℝ} [Fact Scale.Ok]
    (h : Match d x y) (L : X →L[ℝ] Y →L[ℝ] Z) (g : Match d u v) :
    Match d (L x u) (L y v) := by
  have a := h.map L
  exact ⟨(a.one.norm.mul_left g.one.norm).of_le (.of_forall ((L _).le_opNorm _)),
    (a.two.norm.mul_left g.two.norm).of_le (.of_forall ((L _).le_opNorm _)),
    ((Roll.fade_eval a.cost g.one).tri
      ((a.two.norm.mul_left g.cost.norm).of_le (.of_forall (by
        intro; rw [← map_sub]; exact (L _).le_opNorm _))))⟩

lemma Silk.after {deep : Prop} [Fact Scale.Ok] {f : Hy (X → Y)} {x : Hy X}
    {g : Hy (Y → Z)} {y : Hy Y} (hg : Silk deep g y)
    (hf : Silk deep f x) (eq : Ev (y = f x)) :
    Silk deep (fun x => g (f x)) x :=
  Silk.comp (fun _ _ r k s => (hg _ _ r k s).congr_point eq) hf

/-- Common constructor from slot jet hypotheses. -/
lemma Silk.of_raw {deep : Prop} [Fact Scale.Ok] {f : Hy (X → Y)} {x : Hy X}
    (low : Jet (giant 1419) 0 0 f x)
    (high : deep → Typed (2*penFee) 0 f x) : Silk deep f x := by
  intro _ _ r k s
  cases r with
  | sharp => exact low.of_le ((s.lt_giant (by decide)).mono le_of_lt)
  | high h l => exact (high h k s).mono_p (.of_forall
      (le_trans (by norm_num [penFee,b0]) l.le))

end

section

variable [Gait]

/-- Slot coordinates meeting short-step tests. -/
structure ReadyArgs (o : Hy ℝ) (x : Hy Args) : Prop where
  near : NearTime o x.1
  asking : Asking x.1 x.2.1 x.2.2.1 x.2.2.2

namespace ReadyArgs

variable {o : Hy ℝ} {x y : Hy Args} (a : ReadyArgs o x)
include a

lemma nz : Ev (x.2.2.2 ≠ 0) := by
  have u := a.asking.sub.2.nz (.of_forall one_ne_zero)
  simpa using u

variable [Fact Scale.Ok]

lemma speck (s : Speck x y) (b : Ev (|y.2.1 - y.1| ≤ step)) :
    ReadyArgs o y := by
  refine ⟨a.near.trans (.of_mic scaleOk s.fst.mic),
    b, ((Warm.of_lim a.asking.lim).perturb s.snd.snd.fst.mic.tiny).lim, ?_⟩
  have e : Ev (|‖y.2.2.2‖ - ‖x.2.2.2‖| ≤ ‖y.2.2.2 - x.2.2.2‖) :=
    .of_forall (abs_norm_sub_norm_le ..)
  ugrow [s.snd.snd.snd.tiny,e,a.asking.sub]

lemma segment (b : ReadyArgs o y) (s : Speck x y)
    {z : Hy Args} (h : Ev (z ∈ segment ℝ x y)) :
    ReadyArgs o z := by
  refine a.speck (s.smaller (.of_le (.of_forall (norm_nonneg _)) ?_)) ?_
  · filter_upwards [h] with _ h
    simpa [Metric.mem_closedBall,dist_eq_norm] using (convex_closedBall ..).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg (y-x))) (by simp [Metric.mem_closedBall,dist_eq_norm]) h
  · let L : Args →L[ℝ] ℝ := (ContinuousLinearMap.fst ..).comp (.snd ..) - .fst ..
    filter_upwards [a.asking.span,b.asking.span,h] with _ ha hb hz
    exact abs_le.mpr ((convex_Icc (-step) step).linear_preimage L.toLinearMap |>.segment_subset
      (abs_le.mp ha) (abs_le.mp hb) hz)

lemma pair {d : Hy ℝ} (g : Saving d) (b : ReadyArgs o y) (c : Cost d (x-y))
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : Hy (Args → X)}
    (h : ∀ z : Hy Args, ReadyArgs o z → Thread fine 0 0 f z) :
    Match d (f x) (f y) :=
  match_segment c (fun z m => h z (a.segment b (g.speck c) m))

end ReadyArgs
end

/-! ## Slot Jacobian -/

namespace Side
open ContinuousLinearMap

def jac (S : Band) (x : Args) : V 3 →L[ℝ] V 3 :=
  fderiv ℝ (fun z => S.y x.1 x.2.1 z x.2.2.2) x.2.2.1

def injectK : V 3 →L[ℝ] Args :=
  (0 : V 3 →L[ℝ] ℝ).prod ((0 : V 3 →L[ℝ] ℝ).prod (inr ..))

def injectX : V 3 →L[ℝ] Args :=
  (0 : V 3 →L[ℝ] ℝ).prod ((0 : V 3 →L[ℝ] ℝ).prod (inl ..))

def left : (Args →L[ℝ] ℝ) →L[ℝ] V 3 :=
  pi fun i => apply ℝ ℝ (injectK (Pi.single i 1))

omit [Scale] in
lemma left_eq {S : Band} {x : Args} (h : DifferentiableAt ℝ S.all x) :
    S.y x.1 x.2.1 x.2.2.1 x.2.2.2 = left (fderiv ℝ S.all x) := by
  have d : HasFDerivAt (fun z => S x.1 x.2.1 x.2.2.1 z)
      ((fderiv ℝ S.all x).comp injectK) x.2.2.2 :=
    h.hasFDerivAt.comp (f := fun z => (x.1,x.2.1,x.2.2.1,z)) _
      ((hasFDerivAt_const ..).prodMk ((hasFDerivAt_const ..).prodMk
        ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))))
  funext i
  simp only [Band.y,pd,d.fderiv]
  rfl

def right : (Args →L[ℝ] ℝ) →L[ℝ] V 3 :=
  pi fun i => apply ℝ ℝ (injectX (Pi.single i 1))

omit [Scale] in
lemma right_eq {S : Band} {x : Args} (h : DifferentiableAt ℝ S.all x) :
    S.p x.1 x.2.1 x.2.2.1 x.2.2.2 = right (fderiv ℝ S.all x) := by
  have d : HasFDerivAt (fun z => S x.1 x.2.1 z x.2.2.2)
      ((fderiv ℝ S.all x).comp injectX) x.2.2.1 :=
    h.hasFDerivAt.comp (f := fun z => (x.1,x.2.1,z,x.2.2.2)) _
      ((hasFDerivAt_const ..).prodMk ((hasFDerivAt_const ..).prodMk
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..))))
  funext i
  simp only [Band.p,pd,d.fderiv]
  rfl

def y (S : Band) (x : Args) := S.y x.1 x.2.1 x.2.2.1 x.2.2.2
def p (S : Band) (x : Args) := S.p x.1 x.2.1 x.2.2.1 x.2.2.2

def both :
    (Args →L[ℝ] Args →L[ℝ] ℝ) →L[ℝ] (V 3 →L[ℝ] V 3) :=
  (compL ℝ _ _ _ left).comp ((compL ℝ (V 3) Args (Args →L[ℝ] ℝ)).flip injectX)

omit [Scale] in
lemma jac_eq {S : Band} {x : Args} (h : ContDiffAt ℝ 2 S.all x) :
    jac S x = both (fderiv ℝ (fderiv ℝ S.all) x) := by
  let f : V 3 → Args := fun z => (x.1,x.2.1,z,x.2.2.2)
  have d : HasFDerivAt f injectX x.2.2.1 :=
    (hasFDerivAt_const ..).prodMk ((hasFDerivAt_const ..).prodMk
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..)))
  refine (((left.hasFDerivAt.comp _ (((h.fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by decide)).hasFDerivAt.comp _ d))).congr_of_eventuallyEq ?_).fderiv
  exact (d.continuousAt.eventually (h.eventually (by norm_num))).mono fun z e =>
    left_eq (e.differentiableAt (by norm_num))

def edge (S : Band) (x : Args) : Mat 3 3 := (matCL 3 3).symm (jac S x)

omit [Scale] in
lemma read (S : Band) (x : Args) :
    sideJ S x = √|(edge S x).det| := by
  have e : (edge S x).det = (jac S x).det :=
    LinearMap.det_toMatrix' (jac S x).toLinearMap
  rw [e]; rfl

variable [Fact Scale.Ok] {deep : Prop} {S : Hy Band} {x : Hy Args}

lemma y_silk (h : Silk deep S.all x) : Silk deep (y S) x :=
  (h.fderiv.map left).congr ((h.sharp.cd 1).mono fun e =>
    (e.eventually (by simp)).mono fun _ hc => left_eq (hc.differentiableAt (by norm_num)))

lemma p_silk (h : Silk deep S.all x) : Silk deep (p S) x :=
  (h.fderiv.map right).congr ((h.sharp.cd 1).mono fun e =>
    (e.eventually (by simp)).mono fun _ hc => right_eq (hc.differentiableAt (by norm_num)))

lemma edge_silk (h : Silk deep S.all x) :
    Silk deep (edge S) x :=
  ((h.fderiv.fderiv.map both).congr ((h.sharp.cd 2).mono fun e =>
      (e.eventually (by simp)).mono fun _ hc => jac_eq hc)).map
        (matCL 3 3).symm.toContinuousLinearMap

lemma det_silk (h : Silk deep S.all x) :
    Silk deep (fun x => (edge S x).det) x := by
  intro t p r k s
  apply Jet.of_zoom
  have d := ((edge_silk h).thread r k s).zoom
  simp only [Real.rpow_zero] at d ⊢
  exact d.det (sub_powers (s.mono t.hi))

omit [Scale] [Fact Scale.Ok] in
lemma warm {x : Hy ℝ} (h : x ≐[yc] 1) : Warm (· ≠ 0) x := by
  obtain ⟨z,s,_,e⟩ := Warm.of_lim (x := x) h.1.abs
  have b : 1 ≲[yc] z := by
    simp only [Real.dist_eq] at e
    ugrow [h,e]
  exact ⟨z,s,b.nz (.of_forall one_ne_zero),e⟩

omit [Scale] [Fact Scale.Ok] in
lemma det_warm (a : sideJ S x ≐[yc] 1) : Warm (· ≠ 0) (edge S x).det := by
  have e : Ev (|(edge S x).det| = sideJ S x * sideJ S x) :=
    .of_forall (by intro; rw [read,Real.mul_self_sqrt (abs_nonneg _)])
  exact warm (by ugrow [e,a])

omit [Scale] [Fact Scale.Ok] in
private lemma root (x : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun t => √|t|) x :=
  (contDiffAt_id.norm ℝ hx).sqrt (abs_ne_zero.mpr hx)

lemma silk (h : Silk deep S.all x) (a : sideJ S x ≐[yc] 1) :
    Silk deep (sideJ S) x :=
  ((det_silk h).act (det_warm a) root).congr
      (.of_forall (.of_forall (read S)))

lemma twin {d : Hy ℝ} {T : Hy Band} (g : Saving d)
    (s : Silk False S.all x) (t : Silk False T.all x)
    (a : sideJ S x ≐[yc] 1)
    (c : Thread fine 0 d (S.all - T.all) x) :
    Match d (sideJ S x) (sideJ T x) := by
  have h := Roll.thread_d s.sharp t.sharp c
  have k := (Roll.thread_d s.sharp.fderiv t.sharp.fderiv h).val
  have j : Cost d (jac S x - jac T x) :=
    (cost_diff_map k both).of_eq
      (filter_all _ => congrArg₂ _ (jac_eq ¡(s.sharp.cd 2)) (jac_eq ¡(t.sharp.cd 2)))
  have v := FaceJac.det_sub (cost_diff_map j (matCL 3 3).symm.toContinuousLinearMap).bound
    (edge_silk s).val.bound_one (edge_silk t).val.bound_one
  simp only [read]
  exact match_smooth (f := fun x : ℝ => √|x|) g (.of_real v) (det_warm a) root

end Side

/-! ## Two good faces -/

namespace FaceGear

def view (f : Face) (x : V 4) := f.pos (x 0) (sp x)
def jac (f : Face) (x : V 4) := f.xjac (x 0) (sp x)

/-- Good arguments for the face chart. -/
structure Ticket (deep : Prop) (f : Hy Face) (x : Hy (V 4)) : Prop where
  view : Silk deep (view f) x
  jac : Silk deep (jac f) x
  unit : FaceGear.jac f x ≐[yc] 1

structure Gap (d : Hy ℝ) (f g : Hy Face) (x : Hy (V 4)) : Prop where
  view : Cost d (view f x - view g x)
  jac : Cost d (jac f x - jac g x)

variable {deep : Prop} {f g : Hy Face} {d : Hy ℝ}

private theorem sharp (h : SharpFace f) :
    OnPatch YY 0 (fun x =>
      Jet (giant 1419) 0 0 (view f) x ∧ Jet (giant 1419) 0 0 (jac f) x) := by
  refine (h.pos.and h.xjac).mono (fun x m => ⟨?_,?_⟩)
  · rw [Jet.zero_iff]; simp only [Real.rpow_zero]
    exact (m.1.of_le (by upar)).mono_budget level_le_sub
  · rw [Jet.zero_iff]; simp only [Real.rpow_zero]
    exact (m.2.of_le (by upar)).mono_budget level_le_sub

lemma gap (a : SharpFace f) (b : SharpFace g) (c : NearFace f g d) : OnPatch YY 0 (Gap d f g) :=
  (c.pos.and (c.xjac a b)).mono fun _ h => ⟨h.1.val,.of_real h.2⟩

variable [Fact Scale.Ok]

lemma ticket (a : SharpFace f) (h : deep → SoftFace f) : OnPatch YY 0 (Ticket deep f) := by
  have t := (sharp a).and a.xjac_size
  by_cases b : deep
  · refine (t.and ((h b).pos.and (h b).xjac)).mono fun x ⟨⟨⟨v,j⟩,u⟩,s,r⟩ =>
      ⟨.of_raw v (fun _ => s.2.mono_p (by upar)),
        .of_raw j (fun _ => r.2.mono_p (by upar)), u⟩
  exact t.mono fun _ ⟨⟨v,j⟩,u⟩ =>
    ⟨.of_raw v (fun e => (b e).elim),.of_raw j (fun e => (b e).elim),u⟩

end FaceGear

section

open ContinuousLinearMap

def pick : Aim →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp ((spCLM 3).comp (snd ..))

def srcArg : Aim × ℝ →L[ℝ] V 4 :=
  let p := (fst ..).comp (fst ℝ Aim ℝ)
  (txCLE 3).toContinuousLinearMap.comp
    (((ContinuousLinearMap.proj 0).comp p).prod ((txCLE 2).toContinuousLinearMap.comp
      ((snd ..).prod ((spCLM 2).comp p))))

def basisSrc : Aim →L[ℝ] V 4 := srcArg.comp ((.id .. : Aim →L[ℝ] Aim).prod pick)

end

/-- Data valid whenever the endpoint chart arguments are reached. -/
structure PairFaces (P Q : Hy (V 4) → Prop) (w : Hy Aim) : Prop where
  src (u : Hy ℝ) : Mic 0 (pick w) u → P (srcArg (w,u))
  dst : Q w.2

lemma pair_faces {P Q : Hy (V 4) → Prop}
    (p : OnPatch YY 0 P) (q : OnPatch YY 0 Q) :
    OnPatch YY 0 (PairFaces P Q) := by
  have aux (L : Aim →L[ℝ] V 4) (w : Hy Aim) (s : ‖w-0‖ ≺[yc] 1) : ‖L w-0‖ ≺[yc] 1 := by
    simpa using ((Mic.of_zero s).map L).tiny
  exact ((p.patch.pull (aux basisSrc)).and (q.pull (aux (.snd ..)))).mono fun w h =>
    ⟨fun u m => h.1.halo ((((Mic.refl w).prodMk m).map srcArg).tiny),h.2⟩

namespace Patch
def getU : Patch →L[ℝ] ℝ := .proj (.inl ())
def getK : Patch →L[ℝ] V 3 := .pi fun i => .proj (.inr (.inl i))
def getX : Patch →L[ℝ] V 3 := .pi fun i => .proj (.inr (.inr (.inl i)))
def getW : Patch →L[ℝ] V 3 := .pi fun i => .proj (.inr (.inr (.inr i)))
end Patch

def dotL : V 3 →L[ℝ] V 3 →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (dotProductBilin ℝ ℝ)).toContinuousLinearMap

namespace Roll

section

variable {n : ℕ} (D : Roll n)

def track (i : ℕ) (x : W × Patch) := D.N.mix x.1 i x.2
def back (i : ℕ) (x : W × Patch) := D.N.fst x.1 i x.2
def ahead (i : ℕ) (x : W × Patch) := D.N.snd x.1 i x.2
def pull (i : ℕ) (x : W × Patch) := D.N.pull x.1 i x.2

end

variable [Gait] {n : Hy ℕ} {D : Family (Roll n)} {z : Hy W} {o : Hy ℝ}
    {deep : Prop} {i : Hy ℕ} {x : Hy Patch}

structure Frame (o : Hy ℝ) (D : Family (Roll n)) (z : Hy W) (i : Hy ℕ) (x : Hy Patch) :
    Prop where
  le : Ev (i ≤ n)
  speck : Speck (D.p z i) x
  ready : ReadyArgs o (D.track i (z,x))
  back : Ev (rad (D.back i (z,x)) ≤ 0.12892)
  ahead : Ev (rad (D.ahead i (z,x)) ≤ 0.12892)

/-- Slot geometry input to the local estimates. -/
structure Rig (deep : Prop) (o : Hy ℝ) (D : Family (Roll n)) (z : Hy W) : Prop where
  pace : Ev (step ≤ 1)
  ask : D.ask ≲[sub] 1
  freq : ∃ e : Hy ℝ, Std YY e ∧ ExactCost (-e) D.K ∧ Ev (b/10 ≤ e) ∧ Ev (e ≤ 1)
  delta : D.δ ≺[yc] 1
  here : Cost 0 z
  cuts : Negative.Cuts D.N o z
  faces : PairFaces (FaceGear.Ticket deep D.N.src) (FaceGear.Ticket deep D.N.dst) (pose z)
  contact : Negative.Contact D.N D.δ z (D.center z)
  sharp : XJet (giant 1419) 0 0 D.center z
  raised : deep → ∀ k : Hy ℕ, Std YY k →
    XJet k (2*penFee) (2*penFee) (fun w => D.center w - D.center z) z
  S {x : Hy Args} : ReadyArgs o x → Silk deep (Band.all D.N.S) x
  side {x : Hy Args} : ReadyArgs o x → sideJ D.N.S x ≐[yc] 1

variable [Fact Scale.Ok]

namespace Rig

variable (h : Rig deep o D z)
include h

lemma length : ↑(n+1 : ℕ) ≲[yc] L := by
  have t := h.cuts.sparse 0 (n+1) (.of_forall ⟨le_rfl,Nat.zero_le _,le_rfl⟩)
  simp only [Nat.sub_zero,Negative.grid] at t
  have a := h.cuts.near (.of_forall (Nat.zero_le _))
  exact t.trans (Budget.Bound.add (a.symm.trans (h.cuts.near (.of_forall le_rfl)))
    scaleOk.one_strict_L.bound)

lemma p (i : Hy ℕ) : Silk deep (fun z => D.p z i) z := by
  have m : ‖focusP (n := n) i‖ ≲[sub] 1 :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
        simpa only [one_mul] using focusP_le i)))
  refine .of_raw (h.sharp.clm m).jet (fun d k s => XJet.jet (XJet.clm ?_ m))
  exact (((h.raised d k s).mono_cost (by upar)).add (.const h.sharp.val)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma u : Silk deep D.u z := (h.p 0).map Patch.getU

lemma label : Mic 0 (z .v) (D.u z) := by
  have m : Mic 0 (z .v) (z .v + D.δ) :=
    Mic.of_zero (by simp only [add_sub_cancel_left]; ugrow [h.delta])
  exact m.trans (Mic.of_pos (by upar) (by upar)
    (Cost.of_real h.contact.label).bound |>.zero)

lemma source (e : Ev (i = 0)) (s : Speck (D.p z i) x) :
    Mic 0 (pick (pose z)) x.u :=
  h.label.trans ((Mic.of_eq
    (e.mono fun e => by rw [e]; rfl)).trans (s.mic.map Patch.getU))

lemma src (e : Ev (i = 0)) (s : Speck (D.p z i) x) :
    FaceGear.Ticket deep D.N.src (srcArg (pose z,x.u)) :=
  h.faces.src _ (h.source e s)

lemma id (s : Speck (D.p z i) x) : Silk deep (fun z => z) (z,x) :=
  Silk.id (cost_prod h.here (s.perturb (h.p i).val))

lemma back_pull (s : Speck (D.p z i) x) :
    Silk deep (D.back i) (z,x) ∧ Silk deep (D.pull i) (z,x) ∧
    D.pull i (z,x) ≐[yc] 1 := by
  have j := h.id s
  by_cases e : Ev (i = 0)
  · have arg : Silk deep (fun y => srcArg (pose y.1,y.2.u)) (z,x) :=
      ((j.fst.map poseL).prod (j.snd.map Patch.getU)).map srcArg
    have a := h.src e s
    refine ⟨(a.view.after arg (.of_forall rfl)).congr ?_,
      (a.jac.after arg (.of_forall rfl)).congr ?_,?_⟩
    · exact e.mono fun e => .of_forall (fun _ => ite_eq_left e)
    · exact e.mono fun e => .of_forall (fun _ => ite_eq_left e)
    · have eq : Ev (D.pull i (z,x) = FaceGear.jac D.N.src (srcArg (pose z,x.u))) :=
        e.mono fun e => ite_eq_left e
      ugrow [eq,a.unit]
  · have n := ev_not.mpr e
    have w : Ev (D.pull i (z,x) = 1) := n.mono fun e => ite_eq_right e
    exact ⟨(j.snd.map Patch.getX).congr (n.mono fun e => .of_forall fun _ => ite_eq_right e),
      (Silk.const (.const 1)).congr (n.mono fun e => .of_forall fun _ => ite_eq_right e), by ugrow [w]⟩
lemma back (s : Speck (D.p z i) x) : Silk deep (D.back i) (z,x) :=
  (h.back_pull s).1

lemma pull (s : Speck (D.p z i) x) : Silk deep (D.pull i) (z,x) :=
  (h.back_pull s).2.1

lemma pull_unit (s : Speck (D.p z i) x) : D.pull i (z,x) ≐[yc] 1 :=
  (h.back_pull s).2.2

lemma ahead (s : Speck (D.p z i) x) : Silk deep (D.ahead i) (z,x) := by
  have j := h.id s
  by_cases e : Ev (i = n)
  · exact (h.faces.dst.view.after ((j.fst.map poseL).snd) (.of_forall rfl)).congr
      (e.mono fun e => .of_forall fun _ => ite_eq_left e)
  · exact (j.snd.map Patch.getW).congr
      ((ev_not.mpr e).mono fun e => .of_forall fun _ => ite_eq_right e)

end Rig

omit [Gait] [Fact Scale.Ok] in
lemma rad_growth {x y : Hy (V 3)} {a b : ℝ}
    (h : Mic 0 x y) (e : Ev (rad x ≤ a)) (l : a < b) : Ev (rad y ≤ b) := by
  have t : Ev (√(3:ℕ) * ‖y-x‖ < b-a) := by ugrow [h.tiny, sub_pos.mpr l]
  filter_upwards [t,e] with _ t e
  linarith only [t,e,(rad_sub_rad_le y x).trans (rad_le _)]

omit [Gait] [Scale] [Fact Scale.Ok] in
lemma rad_lim {x : Hy (V 3)} {a : ℝ} (e : Ev (rad x ≤ a)) : Lim ‖x‖ :=
  ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (e.mono fun e => (norm_le_rad _).trans e))).trans (.const _)
namespace Rig
variable (h : Rig deep o D z)
include h

omit [Fact Scale.Ok] in
lemma span (e : Ev (i ≤ n)) : Ev (|D.N.timer z i| ≤ step) := by
  filter_upwards [h.cuts.short,e] with _ m e
  simpa only [Negative.timer,abs_of_pos (m i e).1] using (m i e).2

lemma frame (e : Ev (i ≤ n)) (s : Speck (D.p z i) x) :
    Frame o D z i x := by
  have a : Ev (rad (D.ahead i (z,x)) ≤ 0.12892) := by
    refine rad_growth (s.smaller (s.lip (fun _ t => (h.ahead t).restrict.sharp))).mic
      (a := 0.12891) ?_ (by norm_num)
    filter_upwards [h.contact.inner,e] with _ m e
    rw [Roll.ahead, Roll.p, Negative.snd_focus _ _ e]
    exact m _ (Nat.succ_le_succ e)
  have e' := e.mono fun e => Nat.le_succ_of_le e
  refine ⟨e,s,⟨h.cuts.near e', h.span e,rad_lim a,?_⟩,?_,a⟩
  · have t : Speck ((D.p z i).k) x.k :=
      s.smaller (s.lip (fun _ t => ((h.id t).snd.map Patch.getK).restrict.sharp))
    have b : ‖(D.p z i).k‖ ≐[sub] 1 := h.contact.freq e
    change ‖x.k‖ ≐[sub] 1
    have n : Ev (|‖x.k‖ - ‖(D.p z i).k‖| ≤ ‖x.k - (D.p z i).k‖) :=
      .of_forall (abs_norm_sub_norm_le ..)
    ugrow [t.tiny,n,b]
  · refine rad_growth (s.smaller (s.lip (fun _ t => (h.back t).restrict.sharp))).mic
      (a := 0.12891) ?_ (by norm_num)
    filter_upwards [h.contact.inner,e] with _ m e
    rw [Roll.back, Roll.p, Negative.fst_focus _ _ e]
    exact m _ (Nat.le_succ_of_le e)

lemma atP (e : Ev (i ≤ n)) : Frame o D z i (D.p z i) :=
  h.frame e (.refl _)

lemma ready (e : Ev (i ≤ n)) : ReadyArgs o (D.atMix z i) := (h.atP e).ready

lemma time (i : Hy ℕ) :
    Silk deep (fun w => D.N.time w i - D.N.time z i) z := by
  have a := Silk.id (d := deep) h.here
  by_cases f : Ev (i = 0)
  · refine (a.map (.proj (.src 0))).center.congr ?_
    filter_upwards [f] with _ f
    exact .of_forall fun _ => by simp [f]
  by_cases e : Ev (i = n+1)
  · refine (a.map (.proj (.dst 0))).center.congr ?_
    filter_upwards [e] with _ e
    exact .of_forall fun _ => by simp [e]
  refine Silk.zero.congr ?_
  filter_upwards [ev_not.mpr f, ev_not.mpr e] with _ f e
  exact .of_forall fun _ => by simp [Negative.time,f,e]

lemma track (s : Speck (D.p z i) x) :
    Silk deep (fun y => D.track i y - D.track i (z,x)) (z,x) :=
  ((h.time i).after (h.id s).fst (.of_forall rfl)).prod
    (((h.time (i+1)).after (h.id s).fst (.of_forall rfl)).prod
      ((h.ahead s).center.prod ((h.id s).snd.map Patch.getK).center))

omit [Fact Scale.Ok] in
lemma timer_lim (e : Ev (i ≤ n)) : Lim (D.N.timer z i) :=
  Budget.Bound.of_abs_le (filter_all _ => by simpa using (¡(h.span e)).trans ¡h.pace)

lemma timer (e : Ev (i ≤ n)) : Silk deep (fun z => D.N.timer z i) z := by
  refine (((h.time (i+1)).sub (h.time i)).add (Silk.const
    (.of_real_one ((h.timer_lim e).mono level_le_sub)))).congr ?_
  exact .of_forall (.of_forall fun _ => by simp only [Negative.timer]; abel)

lemma apply (s : Speck (D.p z i) x) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Hy (Args → X)} (hf : Silk deep f (D.track i (z,x))) :
    Silk deep (fun y => f (D.track i y)) (z,x) :=
  hf.comp_centered (h.track s)

lemma j (e : Ev (i ≤ n)) : D.j z i ≐[yc] 1 := h.side (h.ready e)

lemma limited (e : Ev (i ≤ n)) : Lim ‖D.light z i‖ := by
  have l := (Side.warm (h.j e)).limited (.const Real.log)
    (.of_forall (fun _ nz => Real.continuousAt_log nz))
  unfold light Lim
  have t := h.timer_lim e
  unfold Lim at l t
  ugrow [l,t]

lemma jac {y : Hy Args} (a : ReadyArgs o y) : Silk deep (sideJ D.N.S) y :=
  Side.silk (h.S a) (h.side a)

lemma run (i : Hy ℕ) {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Hy (Args → X)} (hf : Silk deep f (D.atMix z i)) :
    Silk deep (fun z => f (D.atMix z i)) z :=
  (h.apply (.refl _) hf).after ((Silk.id h.here).prod (h.p i)) (.of_forall rfl)

lemma j_silk (e : Ev (i ≤ n)) : Silk deep (fun z => D.j z i) z :=
  h.run i (h.jac (h.ready e))

lemma light (e : Ev (i ≤ n)) : Silk deep (fun z => D.light z i) z :=
  ((h.j_silk e).act (Side.warm (h.j e)) (fun _ => Real.contDiffAt_log.mpr)).add (h.timer e)

lemma flare (e : Ev (i ≤ n)) (s : Speck (D.p z i) x) :
    Silk deep (D.flare i) (z,x) := by
  have a := h.id s
  have m : Silk deep (fun y => if i = 0 then y.1 .q * y.2.u else 0) (z,x) := by
    by_cases b : Ev (i = 0)
    · exact ((a.fst.map (.proj .q)).mul (a.snd.map Patch.getU)).congr
        (b.mono fun b => .of_forall fun _ => ite_eq_left b)
    · exact Silk.zero.congr ((ev_not.mpr b).mono fun b => .of_forall fun _ => ite_eq_right b)
  exact m.add ((h.apply s (h.S (h.frame e s).ready)).sub
    ((h.back s).bilin dotL (a.snd.map Patch.getK)))

end Rig
/-- Optical setup with slot data. -/
structure Stocked (deep : Prop) (o : Hy ℝ) (D : Family (Roll n)) (z : Hy W) : Prop
    extends Rig deep o D z where
  cut {x : Hy (V 3)} : Ev (rad x ≤ 0.12892) →
    Silk deep D.cut x ∧ Ev (|D.cut x| ≤ 1)
  mask {i : Hy ℕ} {x : Hy Patch} : Frame o D z i x →
    Silk deep (D.mask i) (D.track i (z,x)) ∧ Ev (|D.mask i (D.track i (z,x))| ≤ 1)
  cast {i : Hy ℕ} {x : Hy Patch} : Frame o D z i x →
    Silk deep (D.cast (D.pulse i)) (D.track i (z,x))
  flash {i : Hy ℕ} {x : Hy Patch} : Frame o D z i x →
    Silk deep (D.flash (D.pulse i)) (D.track i (z,x))

namespace Stocked
variable (h : Stocked deep o D z)
include h

omit [Fact Scale.Ok] in
lemma frost_le (a : Frame o D z i x) : Ev (|D.frost z i x| ≤ 1) := by
  have aux {x y : ℝ} (a : |x| ≤ 1) (b : |y| ≤ 1) : |x*y| ≤ 1 :=
    abs_mul x y ▸ (mul_le_of_le_one_left (abs_nonneg _) a).trans b
  exact filter_all _ => aux (aux ¡((h.cut a.ahead).2) ¡((h.cut a.back).2)) ¡((h.mask a).2)

lemma frost (a : Frame o D z i x) : Silk deep (fun y => D.frost y.1 i y.2) (z,x) :=
  (((h.cut a.ahead).1.comp (h.ahead a.speck)).mul
    ((h.cut a.back).1.comp (h.back a.speck))).mul (h.apply a.speck (h.mask a).1)
lemma load {A : Hy Cast} (a : Frame o D z i x)
    (s : Silk deep (A (D.pulse i)) (D.track i (z,x))) :
    Silk deep (D.load A i) (z,x) :=
  (h.frost a).smul ((h.pull a.speck).smul (h.apply a.speck s))

lemma lens : Lens deep D z where
  here := h.here
  contact := h.contact
  length := h.length
  ask := h.ask
  freq := h.freq
  p _ := h.p _
  u := h.u
  limited := h.limited
  light := h.light
  flare e := h.flare e
  load e _ s := h.load (h.frame e s) (h.cast (h.frame e s))
  flash e _ s := h.load (h.frame e s) (h.flash (h.frame e s))

end Stocked

/-! ## Comparison -/

/-- Compare two stocked rolls. -/
structure Sync (p q : Prop) (o d : Hy ℝ) (D E : Family (Roll n)) (z : Hy W) : Prop where
  l : Stocked p o D z
  r : Stocked q o E z
  rate : Saving d
  close : Negative.Close D.N E.N d z (D.center z) (E.center z)
  K : Ev (D.K = E.K)
  ask : Ev (D.ask = E.ask)
  delta : Ev (D.δ = E.δ)
  imp : Ev (D.imp = E.imp)
  gap : PairFaces (FaceGear.Gap d D.N.src E.N.src)
    (FaceGear.Gap d D.N.dst E.N.dst) (pose z)
  S {x : Hy Args} : ReadyArgs o x →
    Thread fine 0 d (Band.all D.N.S - Band.all E.N.S) x

variable {p q : Prop} {d : Hy ℝ} {E : Family (Roll n)} {y : Hy Patch}
structure Aligned (o d : Hy ℝ) (D E : Family (Roll n)) (z : Hy W)
    (i : Hy ℕ) (x y : Hy Patch) : Prop where
  l : Frame o D z i x
  r : Frame o E z i y
  patch : Match d x y
  pull : Match d (D.pull i (z,x)) (E.pull i (z,y))
  back : Match d (D.back i (z,x)) (E.back i (z,y))
  ahead : Match d (D.ahead i (z,x)) (E.ahead i (z,y))
  track : Cost d (D.track i (z,x) - E.track i (z,y))

namespace Sync

variable (h : Sync p q o d D E z)
include h

omit [Fact Scale.Ok] in
lemma pulse (i : Hy ℕ) : Ev (D.pulse i = E.pulse i) :=
  h.imp.mono fun e => by rw [Roll.pulse, Roll.pulse,e]

lemma center (i : Hy ℕ) : Match d (D.p z i) (E.p z i) := by
  refine ⟨(h.l.p i).val,(h.r.p i).val,Budget.Bound.trans ?_ h.close.center⟩
  exact .of_le (.of_forall (norm_nonneg _))
    (.of_forall (by intro; simp only [Roll.p]; rw [← map_sub]; exact focusP_le _ _))

lemma u : Match d (D.u z) (E.u z) := (h.center 0).map Patch.getU

private lemma back_pull (s : Speck (D.p z i) x) :
    Cost d (D.back i (z,x) - E.back i (z,x)) ∧ Cost d (D.pull i (z,x) - E.pull i (z,x)) := by
  by_cases e : Ev (i = 0)
  · have a := h.gap.src _ (h.l.source e s)
    exact ⟨a.view.of_eq (e.mono fun e => congrArg₂ _ (ite_eq_left e) (ite_eq_left e)),
      a.jac.of_eq (e.mono fun e => congrArg₂ _ (ite_eq_left e) (ite_eq_left e))⟩
  · have n := ev_not.mpr e
    exact ⟨.diff_of_eq (n.mono fun e => by simp [back,Negative.fst,e]),
      .diff_of_eq (n.mono fun e => by simp [pull,Negative.pull,e])⟩

omit [Fact Scale.Ok] in
private lemma ahead :
    Cost d (D.ahead i (z,x) - E.ahead i (z,x)) := by
  by_cases e : Ev (i = n)
  · exact h.gap.dst.view.of_eq (e.mono fun e => congrArg₂ _ (ite_eq_left e) (ite_eq_left e))
  · exact .diff_of_eq ((ev_not.mpr e).mono fun e => by simp [Roll.ahead,Negative.snd,e])

private lemma align {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Speck (E.p z i) y) (c : Cost d (x-y)) {w : Hy X} {f : Hy (W × Patch → X)}
    (m : Cost d (w - f (z,x))) (hf : ∀ {y : Hy Patch}, Speck (E.p z i) y → Silk q f (z,y)) :
    Match d w (f (z,y)) :=
  h.rate.match_of (hf s).val
    (m.tri ((h.rate.speck c).symm.change c (fun _ t => (hf (s.trans t)).restrict.sharp)))
omit [Fact Scale.Ok] in
lemma time (e : Ev (i ≤ n+1)) : Cost d (D.N.time z i - E.N.time z i) :=
  .of_real (h.close.time e)

lemma aligned (e : Ev (i ≤ n)) (s : Speck (D.p z i) x) (c : Cost d (x-y)) :
    Aligned o d D E z i x y := by
  have t := (h.rate.speck (h.center i).symm.cost).trans (s.trans (h.rate.speck c))
  have a := h.align t c h.ahead h.r.ahead
  exact ⟨h.l.frame e s,h.r.frame e t,
    h.rate.match_of (t.perturb (h.r.p i).val) c,
    h.align t c (h.back_pull s).2 h.r.pull,
    h.align t c (h.back_pull s).1 h.r.back,a,
    cost_pair (h.time (e.mono Nat.le_succ_of_le)) (cost_pair (h.time (e.mono Nat.succ_le_succ))
      (cost_pair a.cost (cost_diff_map c Patch.getK)))⟩

lemma atP (e : Ev (i ≤ n)) : Aligned o d D E z i (D.p z i) (E.p z i) :=
  h.aligned e (.refl _) (h.center i).cost

lemma mix (e : Ev (i ≤ n)) : Cost d (D.atMix z i - E.atMix z i) := (h.atP e).track

lemma j (e : Ev (i ≤ n)) : Match d (D.j z i) (E.j z i) :=
  let a := h.l.ready e
  (Side.twin h.rate (h.l.S a).low (h.r.S a).low (h.l.side a) (h.S a)).tri
    (a.pair h.rate (h.r.ready e) (h.mix e) (fun _ b => (h.r.jac b).sharp))
lemma timer (e : Ev (i ≤ n)) : Match d (D.N.timer z i) (E.N.timer z i) :=
  ⟨(h.l.timer e).val,(h.r.timer e).val,
    ((h.time (e.mono Nat.succ_le_succ)).sub (h.time (e.mono Nat.le_succ_of_le))).of_eq
      (.of_forall (sub_sub_sub_comm ..))⟩

lemma light (e : Ev (i ≤ n)) : Match d (D.light z i) (E.light z i) :=
  (match_smooth h.rate (h.j e).cost (Side.warm (h.l.j e))
    (fun _ => Real.contDiffAt_log.mpr)).add (h.timer e)

lemma band {a b : Hy Args} (l : ReadyArgs o a) (r : ReadyArgs o b) (c : Cost d (a-b)) :
    Match d (Band.all D.N.S a) (Band.all E.N.S b) :=
  (Match.mk (h.l.S l).val (h.r.S l).val (h.S l).val).tri
    (l.pair h.rate r c (fun _ a => (h.r.S a).sharp))

lemma flare (a : Aligned o d D E z i x y) :
    Match d (D.flare i (z,x)) (E.flare i (z,y)) := by
  have u := (Match.same (h.l.lens.letter .q)).mul (a.patch.map Patch.getU)
  have v : Match d (if i = 0 then z .q * x.u else 0) (if i = 0 then z .q * y.u else 0) := by
    by_cases b : Ev (i = 0)
    · exact u.congr (b.mono (ite_eq_left ·)) (b.mono (ite_eq_left ·))
    · exact (Match.same .zero).congr ((ev_not.mpr b).mono (ite_eq_right ·))
        ((ev_not.mpr b).mono (ite_eq_right ·))
  exact v.add ((h.band a.l.ready a.r.ready a.track).sub
    (a.back.bilin dotL (a.patch.map Patch.getK)))
lemma pad (e : Ev (i ≤ n)) {v : Hy Patch} (s : Speck 0 v) :
    Match d (D.pad z i v) (E.pad z i v) :=
  h.flare (h.aligned e (by simpa [Speck] using s)
    ((h.center i).add (Match.same (s.perturb .zero))).cost)

lemma register : Register d D E z :=
  ⟨h.l.lens.low,h.r.lens.low,h.rate.std,h.rate.pos,h.K,h.ask,h.delta,h.u.cost,
    fun e => (h.light e).cost, fun e _ s => (h.pad e s).cost⟩

lemma patch (e : Ev (i ≤ n)) (c : Cost 0 x) :
    Aligned o d D E z i (D.reel.atP z i x) (E.reel.atP z i x) :=
  h.aligned e (h.l.lens.speck c)
    ((h.center i).cost.of_eq (h.register.R.mono (fun r => by
      simp only [Reel.atP,r,add_sub_add_right_eq_sub]; rfl)))

end Sync
end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
