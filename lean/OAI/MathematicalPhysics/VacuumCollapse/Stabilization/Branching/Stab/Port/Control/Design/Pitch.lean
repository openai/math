module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Floor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design

/-!
# Scheduling controller nodes

First steps in macro controller design. See Hi2, Xn2, Hk1.

`Rig` packages the port geometry, unstable responses, direct kernel
and controller specifications at a base rig, **before** any repetition.
We study the coefficients obtained by applying mixed sky derivatives to
the responses and kernel.

`pilot_exists`: choose nodes for send and receive bases in this mixed
derivative test. By contact geometry (`Dance`) we can arrange that
we can launch contact chains to realize even delayed feedbacks.

Then comes the relay geometry. For each wire of the controller we will
use three actual nodes. We can pre-position templates even for delayed wires:
`Pilot.short` and `Pilot.slate`. `Slate.split`: we can achieve exact contact
from A to B and from B to C, with no other possible contacts in the entire
configuration including through repetitions. `Choreo.tune`: now we can tune
these designated transfers, making them arbitrarily large with prescribed
signs, independently.

No *plant equations* here: suitable wiring of the controller on a
pilot, and correctness under this transfer trick, are separate steps.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Cal Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Mixed-test calculus -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma mixed_zero : mixed (fun _ => 0 : V 2 → E) = 0 := by
  simp [mixed]

variable {f g : V 2 → E}

lemma mixed_congr (h : f =ᶠ[𝓝 0] g) : mixed f = mixed g := by
  rw [mixed, mixed, (h.iteratedFDeriv ℝ 2).eq_of_nhds]

lemma mixed_map (hf : ContDiffAt ℝ ∞ f 0) (L : E →L[ℝ] F) :
    mixed (fun w => L (f w)) = L (mixed f) := by
  change mixed (L ∘ f) = _
  rw [mixed, L.iteratedFDeriv_comp_left hf (by decide)]
  rfl

lemma mixed_sub (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    mixed (fun w => f w - g w) = mixed f - mixed g := by
  change mixed (f-g) = _
  rw [mixed, iteratedFDeriv_sub_apply (hf.of_le (by decide)) (hg.of_le (by decide))]
  rfl

lemma cdComp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {y : F}
    (hg : ContDiffAt ℝ ∞ g y) (hf : ContDiffAt ℝ ∞ f x) (eq : f x = y := by rfl) :
    ContDiffAt ℝ ∞ (g ∘ f) x := by
  subst y
  exact hg.comp x hf

lemma cd_mixed {y : E → V 2 → F} {x : E}
    (hy : ContDiffAt ℝ ∞ (Function.uncurry y) (x, 0)) :
    ContDiffAt ℝ ∞ (fun t => mixed (y t)) x := by
  simp_rw [mixed, iteratedFDeriv_two_apply]
  have h₁ : ContDiffAt ℝ ∞ (Function.uncurry fun p : E × V 2 => y p.1) ((x, 0), 0) :=
    cdComp hy (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h₂ : ContDiffAt ℝ ∞ (Function.uncurry fun t => fderiv ℝ (y t)) (x, 0) :=
    h₁.fderiv (g := Prod.snd) contDiffAt_snd (by decide)
  exact ((h₂.fderiv (g := fun _ => 0) contDiffAt_const (by decide)).clm_apply
    contDiffAt_const).clm_apply contDiffAt_const

end

/-! ## The rig and port responses -/

class Rig where
  farm : Farm
  shell : Shell
  O : Set Sky
  d : ℕ
  R : Responses d
  K : Kernel
  γ : ℝ
  η : ℝ

open Rig

variable [Rig]

/-- Scalar-test send column. -/
def send (a : Node) := fixedTest shell a R.S

/-- Scalar-test receive row. -/
def recv (a : Node) := fixedTest shell a R.C

/-- Node's port as parameterized for the test. -/
def port (a : Node) (w : V 2) : Sky := a.spot shell.i (0, w)

/-- Response regularity. -/
structure Regular (y : Sky → V d) : Prop where
  smooth {z} : z ∈ O → ContDiffAt ℝ ∞ y z
  dilate {z} : z ∈ O → ∀ {r}, 0 < r → y (z.dilate r) = r • y z

/-- Hypotheses at a rig. -/
class OK : Prop where
  dance : Dance farm shell O
  sound : Sound shell O η R K
  pbh : R.PBH shell.i O
  regC : Regular R.C
  regS : Regular R.S
  shiftC {z} : z ∈ O → ∀ (k : ℤ) v,
    R.C (z.shift (k * shell.P)) ⬝ᵥ v = R.C z ⬝ᵥ (R.A ^ k) v
  shiftS {z} : z ∈ O → ∀ k : ℤ, R.S (z.shift (k * shell.P)) = (R.A ^ (-k)) (R.S z)
  gamma : 0 < γ
  rate : 4 * γ < η

section Methods

variable {a b : Node}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma port_time (a : Node) (w : V 2) : (port a w).t = a.time := by
  simp only [port, Node.spot, Sky.t, Node.center_zero, Node.time]

variable [OK]

lemma admitted_port (ha : Admitted shell O a) : port a 0 ∈ O :=
  (OK.dance.spot_mem ha).self_of_nhds

variable [Node.Theory]

lemma port_shift (a : Node) (k : ℤ) (w : V 2) :
    port (a.shift (k * shell.P)) w = (port a w).shift (k * shell.P) :=
  (Node.Theory.echo (OK.dance.periodic k) a).spot_eq (0, w)

omit [OK] in
lemma cd_port_joint (ha : Admitted shell O a) :
    ContDiffAt ℝ ∞ (Function.uncurry port) (a, 0) :=
  cdComp (ha.good.origin.cd_spot (w := 0) (by simp))
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

omit [OK]

lemma cd_port (ha : Admitted shell O a) : ContDiffAt ℝ ∞ (port a) 0 :=
  cdComp (g := Function.uncurry port) (cd_port_joint ha) (contDiffAt_const.prodMk contDiffAt_id)

lemma fixed_congr (ha : Admitted shell O a) {f g : Sky → E}
    (h : f =ᶠ[𝓝 (port a 0)] g) : fixedTest shell a f = fixedTest shell a g :=
  mixed_congr (h.comp_tendsto (cd_port ha).continuousAt)

lemma fixed_map (ha : Admitted shell O a) {f : Sky → E}
    (hf : ContDiffAt ℝ ∞ f (port a 0)) (L : E →L[ℝ] F) :
    fixedTest shell a (fun z => L (f z)) = L (fixedTest shell a f) :=
  mixed_map (cdComp hf (cd_port ha)) L

lemma cd_fixed {x : E} {a : E → Node} {f : E → Sky → F}
    (ha : Admitted shell O (a x)) (da : ContDiffAt ℝ ∞ a x)
    (df : ContDiffAt ℝ ∞ (Function.uncurry f) (x, port (a x) 0)) :
    ContDiffAt ℝ ∞ (fun t => fixedTest shell (a t) (f t)) x := by
  have ca : ContDiffAt ℝ ∞ (fun p : E × V 2 => a p.1) (x, 0) :=
    cdComp da contDiffAt_fst
  apply cd_mixed
  exact cdComp df (contDiffAt_fst.prodMk
    (cdComp (cd_port_joint ha) (ca.prodMk contDiffAt_snd)))

/-- Two tests on a kernel, using the product Sky × Sky. -/
def pairTest (a b : Node) (f : Sky × Sky → E) : E :=
  fixedTest shell b (fun z' => fixedTest shell a (fun z => f (z, z')))

lemma pair_congr (ha : Admitted shell O a) (hb : Admitted shell O b) {f g : Sky × Sky → E}
    (h : f =ᶠ[𝓝 (port a 0, port b 0)] g) : pairTest a b f = pairTest a b g := by
  obtain ⟨u, hu, v, hv, e⟩ := mem_nhds_prod_iff.mp h
  apply fixed_congr hb
  exact mem_of_superset hv fun z' hz' =>
    fixed_congr ha (mem_of_superset hu fun z hz => e (a := (z,z')) ⟨hz, hz'⟩)

omit [Node.Theory] in
lemma pair_zero (a b : Node) : pairTest a b (fun _ => 0 : Sky × Sky → E) = 0 := by
  simp only [pairTest, fixedTest, mixed_zero]

lemma cd_pair {x : E} {a b : E → Node} {f : E → Sky × Sky → F}
    (ha : Admitted shell O (a x)) (hb : Admitted shell O (b x))
    (da : ContDiffAt ℝ ∞ a x) (db : ContDiffAt ℝ ∞ b x)
    (df : ContDiffAt ℝ ∞ (Function.uncurry f) (x, port (a x) 0, port (b x) 0)) :
    ContDiffAt ℝ ∞ (fun t => pairTest (a t) (b t) (f t)) x := by
  apply cd_fixed hb db
  exact cd_fixed (a := fun p : E × Sky => a p.1) (f := fun p z => f p.1 (z, p.2))
    ha (cdComp da contDiffAt_fst)
    (cdComp df (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd)))

lemma pair_map (ha : Admitted shell O a) (hb : Admitted shell O b)
    {f : Sky × Sky → E} (df : ContDiffAt ℝ ∞ f (port a 0, port b 0)) (L : E →L[ℝ] F) :
    pairTest a b (fun p => L (f p)) = L (pairTest a b f) := by
  have d : ContDiffAt ℝ ∞
      (fun z' => fixedTest shell a (fun z => f (z,z'))) (port b 0) :=
    cd_fixed (a := fun _ => a) ha contDiffAt_const
      (cdComp df (contDiffAt_snd.prodMk contDiffAt_fst))
  refine Eq.trans (fixed_congr hb ?_) (fixed_map hb d L)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((df.of_le (show 2 ≤ _ by decide)).eventually (by decide))] with z' dz
  let g := fun w => f (port a w, z')
  have dg : ContDiffAt ℝ 2 g 0 :=
    ContDiffAt.comp (f := fun w => (port a w, z')) 0 dz
      (((cd_port ha).of_le (by decide)).prodMk contDiffAt_const)
  change mixed (L ∘ g) = L (mixed g)
  rw [mixed, L.iteratedFDeriv_comp_left dg (by decide)]
  rfl

lemma pair_sub (ha : Admitted shell O a) (hb : Admitted shell O b)
    {f g : Sky × Sky → E} (df : ContDiffAt ℝ ∞ f (port a 0, port b 0))
    (dg : ContDiffAt ℝ ∞ g (port a 0, port b 0)) :
    pairTest a b (fun p => f p - g p) = pairTest a b f - pairTest a b g := by
  let A := ContinuousLinearMap.fst ℝ E E
  let B := ContinuousLinearMap.snd ℝ E E
  exact (pair_map ha hb (df.prodMk dg) (A-B)).trans (congrArg₂ (· - ·)
    (pair_map ha hb (df.prodMk dg) A).symm (pair_map ha hb (df.prodMk dg) B).symm)

end Methods

/-! ## Response identities -/

def rightDot (v : V d) : V d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => w ⬝ᵥ v
    map_add' := fun _ _ => add_dotProduct ..
    map_smul' := fun _ _ => smul_dotProduct ..
  }

def leftDot (v : V d) : V d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => v ⬝ᵥ w
    map_add' := fun _ _ => dotProduct_add ..
    map_smul' := fun _ _ => dotProduct_smul ..
  }

variable {a b : Node}

section Responses

variable [OK] [Node.Theory]

lemma Regular.dot (ha : Admitted shell O a) {y : Sky → V d} (h : Regular y) (v : V d) :
    fixedTest shell a (fun z => y z ⬝ᵥ v) = fixedTest shell a y ⬝ᵥ v :=
  fixed_map ha (h.smooth (admitted_port ha)) (rightDot v)

lemma Regular.fixed (ha : Admitted shell O a) {y : Sky → V d} (h : Regular y) :
    ContDiffAt ℝ ∞ (fun b => fixedTest shell b y) a :=
  cd_fixed (a := id) ha contDiffAt_id (cdComp (h.smooth (admitted_port ha)) contDiffAt_snd)

lemma cd_send (ha : Admitted shell O a) : ContDiffAt ℝ ∞ send a := OK.regS.fixed ha

lemma cd_recv (ha : Admitted shell O a) : ContDiffAt ℝ ∞ recv a := OK.regC.fixed ha

lemma fixed_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Sky → E)
    (a : Node) (k : ℤ) :
    fixedTest shell (a.shift (k * shell.P)) f =
      fixedTest shell a (fun z => f (z.shift (k * shell.P))) := by
  change mixed (fun w => f (port ..)) = _
  simp_rw [port_shift]
  rfl

lemma send_shift (ha : Admitted shell O a) (k : ℤ) :
    send (a.shift (k * shell.P)) = (R.A ^ (-k)) (send a) := by
  rw [send, fixed_shift]
  let L := (R.A ^ (-k)).toLinearMap.toContinuousLinearMap
  exact Eq.trans (fixed_congr ha ((OK.dance.isOpen.eventually_mem (admitted_port ha)).mono
    fun _ hz => OK.shiftS hz k)) (fixed_map ha (OK.regS.smooth (admitted_port ha)) L)

lemma recv_shift (ha : Admitted shell O a) (k : ℤ) (v : V d) :
    recv (a.shift (k * shell.P)) ⬝ᵥ v = recv a ⬝ᵥ (R.A ^ k) v := by
  rw [recv, ← OK.regC.dot (OK.dance.admitted_shift ha k), fixed_shift, recv, ← OK.regC.dot ha]
  exact fixed_congr ha ((OK.dance.isOpen.eventually_mem (admitted_port ha)).mono
    fun _ hz => OK.shiftC hz k v)

def direct (a b : Node) : ℝ := gain shell K a b

def rest (a b : Node) : ℝ := direct a b - recv b ⬝ᵥ send a

omit [Node.Theory] in
lemma direct_zero (hle : b.time ≤ a.time) : direct a b = 0 := by
  have eq (v w : V 2) : K (port a v) (port b w) = 0 :=
    OK.sound.zero _ _ (by rwa [port_time, port_time])
  change mixed (fun w => mixed (fun v => K (port a v) (port b w))) = _
  simp only [eq, mixed_zero]

omit [Node.Theory] in
lemma cd_kernel {z w : Sky} (h : Quiet shell O z w) :
    ContDiffAt ℝ ∞ (Function.uncurry K) (z, w) := by
  rcases h with h|h
  · exact OK.sound.smooth h
  refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
  filter_upwards [((continuous_swap.tendsto (z, w)).eventually
    (OK.dance.free_nhds h))] with p hp
  exact OK.sound.zero _ _ hp.earlier.lt.le

lemma cd_direct (ha : Admitted shell O a) (hb : Admitted shell O b)
    (hq : Quiet shell O a.ray b.ray) :
    ContDiffAt ℝ ∞ (Function.uncurry direct) (a,b) :=
  cd_pair (a := Prod.fst) (b := Prod.snd) (f := fun _ => Function.uncurry K)
    ha hb contDiffAt_fst contDiffAt_snd
    (cdComp (cd_kernel (OK.dance.quiet_origin ha hb hq)) contDiffAt_snd)

lemma direct_shift (ha : Admitted shell O a) (hb : Admitted shell O b)
    (hf : Free shell O a.ray b.ray) (k : ℤ) :
    direct (a.shift (k * shell.P)) (b.shift (k * shell.P)) = direct a b := by
  simp only [direct, gain, fixed_shift]
  exact pair_congr ha hb
    (f := fun p => K (p.1.shift (k * shell.P)) (p.2.shift (k * shell.P)))
    (g := Function.uncurry K)
    ((OK.dance.free_nhds (OK.dance.free_at ha hb hf)).mono (fun _ hp => OK.sound.shift hp k))

lemma rest_shift (ha : Admitted shell O a) (hb : Admitted shell O b)
    (hf : Free shell O a.ray b.ray) (k : ℤ) :
    rest (a.shift (k * shell.P)) (b.shift (k * shell.P)) = rest a b := by
  rw [rest, direct_shift ha hb hf, recv_shift hb, send_shift ha, zpow_neg]
  have e := (R.A ^ k).apply_symm_apply (send a)
  rw [show (R.A ^ k) ((R.A ^ k)⁻¹ (send a)) = _ from e]
  rfl

omit [Node.Theory] in
lemma cd_returns {z w : Sky} (hz : z ∈ O) (hw : w ∈ O) :
    ContDiffAt ℝ ∞ (fun p : Sky × Sky => R.C p.2 ⬝ᵥ R.S p.1) (z,w) := by
  have h := cdComp (x := (z,w)) (OK.regC.smooth hw) contDiffAt_snd
  have g := cdComp (x := (z,w)) (OK.regS.smooth hz) contDiffAt_fst
  exact ContDiffAt.sum fun i _ =>
    ((contDiffAt_pi.mp h) i).mul ((contDiffAt_pi.mp g) i)

omit [Node.Theory] in
lemma cd_remainder {z w : Sky} (h : Free shell O z w) :
    ContDiffAt ℝ ∞ (Function.uncurry (remainder K R)) (z,w) :=
  (OK.sound.smooth h).sub (cd_returns h.src h.dst)

lemma pair_rest (ha : Admitted shell O a) (hb : Admitted shell O b)
    (hf : Free shell O a.ray b.ray) :
    pairTest a b (Function.uncurry (remainder K R)) = rest a b := by
  have hp := OK.dance.free_at ha hb hf
  refine (pair_sub ha hb (OK.sound.smooth hp) (cd_returns hp.src hp.dst)).trans
    (congrArg (direct a b - ·) ?_)
  rw [recv, ← OK.regC.dot hb]
  exact congrArg (fixedTest shell b) (funext fun w =>
    fixed_map ha (OK.regS.smooth hp.src) (leftDot (R.C w)))

end Responses

/-! ## Totality by PBH -/

omit [Rig] in
lemma vh_eq {y : Sky → ℝ} {z : Sky} (h : ContDiffAt ℝ ∞ y z) (i j : Fin 3) :
    vh i j y z = fderiv ℝ (fderiv ℝ y) z (0, Pi.single i 1) (0, Pi.single j 1) := by
  let L := ContinuousLinearMap.apply ℝ ℝ ((0, Pi.single j 1) : Sky)
  have d := (h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  change fderiv ℝ (L ∘ fderiv ℝ y) z _ = _
  rw [(L.hasFDerivAt.comp z d.hasFDerivAt).fderiv]
  rfl

lemma Regular.dark [OK] [Node.Theory] {y : Sky → V d} (h : Regular y)
    {v : V d} (hv : ∀ a, Admitted shell O a → fixedTest shell a y ⬝ᵥ v = 0) :
    ∀ z ∈ O, DarkAt shell.i (fun z => y z ⬝ᵥ v) z := by
  intro z hz i j k l
  obtain ⟨a, ha, rfl⟩ := OK.dance.exists_admitted hz
  obtain ⟨sm, sli⟩ := ha.good.smooth.self_of_nhds
  have q : ContDiffAt ℝ ∞ (fun z : Sky => z.cov shell.i 0) a.ray := by
    have met := cdComp (x := a.ray) sm contDiffAt_fst
    exact contDiffAt_pi.mp (cdComp (Bichar.cd_wav sli ha.good.p_ne)
      (met.prodMk contDiffAt_snd)) 0
  have t : ContDiffAt ℝ ∞ (fun z => y z ⬝ᵥ v) a.ray :=
    cdComp (g := rightDot v) (f := y) (rightDot v).contDiff.contDiffAt (h.smooth hz)
  simp only [testSky, vh_eq q, vh_eq t, smul_eq_mul, sub_eq_zero]
  refine Node.mixed_detect ha.good t ?_ ?_ ..
  · filter_upwards [OK.dance.isOpen.eventually_mem hz] with z hz r hr
    change y (Sky.dilate r z) ⬝ᵥ v = _
    rw [h.dilate hz hr, smul_dotProduct, smul_eq_mul]
  · intro b e hb
    have adm : Admitted shell O b := ⟨hb, e.symm ▸ hz⟩
    exact (h.dot adm v).trans (hv b adm)

/-- Totality of a set of candidate node responses. -/
def Total (s : Set Node) (f : Node → V d) :=
  Submodule.span ℝ (f '' s) = ⊤

variable {s : Set Node} {f : Node → V d}

lemma Total.ext (h : Total s f) {L : Module.Dual ℝ (V d)}
    (hL : ∀ a ∈ s, L (f a) = 0) (x : V d) : L x = 0 := by
  have hh : Submodule.span ℝ (f '' s) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by rintro _ ⟨a, ha, rfl⟩; exact hL a ha)
  exact hh (show x ∈ _ by rw [h]; trivial)

lemma Total.dot (h : Total s f) (v : V d) (h₀ : ∀ a ∈ s, f a ⬝ᵥ v = 0) : v = 0 :=
  rad_eq_zero.mp ((sq_eq_zero_iff).mp (by
    rw [rad_sq]
    exact h.ext (L := (rightDot v).toLinearMap) h₀ v))

lemma total_of_dot (h : ∀ v, (∀ a ∈ s, f a ⬝ᵥ v = 0) → v = 0) : Total s f := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply bot_unique
  intro L hL
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ (Fin d)).surjective L
  have ev : v = 0 := h v fun a ha =>
    (dotProduct_comm _ _).trans ((Submodule.mem_dualAnnihilator _).mp hL _
      (Submodule.subset_span (mem_image_of_mem _ ha)))
  rw [ev, map_zero]
  exact Submodule.zero_mem _

lemma select {n : ℕ} (le : n ≤ d) (f : Fin n → Node → V d) (h : ∀ i, Total s (f i)) :
    ∃ a : Fin n → Node, (∀ i, a i ∈ s) ∧ LinearIndependent ℝ (fun i => f i (a i)) := by
  induction n with
  | zero => exact ⟨0, by simp, linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨a, ha, hl⟩ := ih (Nat.le_of_succ_le le) (fun i => f i.succ) (fun i => h i.succ)
    let v := fun i : Fin n => f i.succ (a i)
    let W := Submodule.span ℝ (range v)
    obtain ⟨b, hb, nb⟩ : ∃ b ∈ s, f 0 b ∉ W := by
      by_contra! hall
      have he : W = ⊤ := top_unique ((h 0).symm.le.trans
        (Submodule.span_le.mpr (by rintro _ ⟨b, hb, rfl⟩; exact hall b hb)))
      have hf : Module.finrank ℝ W = _ := finrank_span_eq_card hl
      rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hf
      exact (Nat.lt_of_succ_le le).ne hf.symm
    let c : Fin (n+1) → Node := Fin.cons b a
    refine ⟨c, ?_, ?_⟩
    · refine Fin.cases ?_ ?_ <;> simp [c, hb, ha]
    · have eq : (fun i => f i (c i)) = Fin.cons (f 0 b) v := by
        funext i
        cases i using Fin.cases <;> simp [c, v]
      rw [eq]
      exact linearIndependent_finCons.mpr ⟨hl, nb⟩

lemma span_li {v : Fin d → V d} (h : LinearIndependent ℝ v) :
    Submodule.span ℝ (range v) = ⊤ := Submodule.eq_top_of_finrank_eq (by
  rw [finrank_span_eq_card h, Module.finrank_pi])

lemma Total.finite (h : Total s f) : ∃ t ⊆ s, t.Finite ∧ Total t f := by
  obtain ⟨a, ha, hl⟩ := select le_rfl (fun _ => f) (fun _ => h)
  exact ⟨range a, range_subset_iff.mpr ha, finite_range a, by
    rw [Total, ← range_comp]; exact span_li hl⟩

section

variable [OK] [Node.Theory]

lemma recv_total_shift (ha : ∀ a ∈ s, Admitted shell O a)
    (ht : Total s recv) (k : ℤ) :
    Total s (fun a => recv (a.shift (k * shell.P))) := by
  refine total_of_dot fun v hv => (R.A ^ k).injective ?_
  rw [map_zero]
  exact ht.dot _ (fun a has => (recv_shift (ha a has) k v).symm.trans (hv a has))

lemma send_total_shift (ha : ∀ a ∈ s, Admitted shell O a)
    (ht : Total s send) (k : ℤ) :
    Total s (fun a => send (a.shift (k * shell.P))) := by
  refine total_of_dot fun v hv => rad_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  let A := R.A ^ (-k)
  obtain ⟨x, ex⟩ := A.surjective v
  let L := (rightDot v).toLinearMap.comp A.toLinearMap
  have h : A x ⬝ᵥ v = 0 := ht.ext (L := L) (fun a has => by
    change (R.A ^ (-k)) (send a) ⬝ᵥ v = _
    rw [← send_shift (ha a has)]
    exact hv a has) x
  rwa [ex, ← rad_sq] at h

lemma total_send : Total {a | Admitted shell O a} send :=
  total_of_dot fun v hv => OK.pbh.send v (OK.regS.dark hv)

lemma total_recv (h : ∀ a, Admitted shell O a → ∃ᶠ b in 𝓝 a, b ∈ s) : Total s recv := by
  refine total_of_dot fun v hv => OK.pbh.receive v (OK.regC.dark ?_)
  intro a ha
  change rightDot v (recv a) = 0
  by_contra ne
  have c := (rightDot v).continuous.continuousAt.comp (cd_recv ha).continuousAt
  exact (h a ha) ((c.eventually_ne ne).mono fun b hne hb => hne (hv b hb))

lemma candidates :
    ∃ r s : Set Node, (r ∪ s).Finite ∧ (∀ a ∈ r ∪ s, Admitted shell O a) ∧
      Total r recv ∧ Total s send ∧ ∀ a ∈ r, ∀ b ∈ s,
        ∀ᶠ k : ℕ in atTop, Targets shell O a (b.shift (k * shell.P)).event := by
  obtain ⟨s, ms, fs, ts⟩ := total_send.finite
  let R := {a | Admitted shell O a ∧ ∀ x ∈ Node.event '' s,
    ∀ᶠ k : ℕ in atTop, Targets shell O a (x + tx (k * shell.P) 0)}
  have ht : Total R recv := total_recv fun a ha =>
    OK.dance.audience ha ((fs.image _).countable) (by
      rintro _ ⟨b,hb,rfl⟩
      have h : Admitted shell O b := ms hb
      exact ⟨b.ray, h.mem, rfl⟩)
  obtain ⟨r, mr, fr, tr⟩ := ht.finite
  exact ⟨r,s,fr.union fs, fun _ h => h.elim (fun e => (mr e).1) (fun e => ms e),
    tr,ts, fun _ ha _ hb => (mr ha).2 _ (mem_image_of_mem _ hb)⟩

end

/-! ## Pilot and echo notation -/

def period (n : ℕ) : ℝ := n * shell.P

lemma period_add (m n : ℕ) : period (m+n) = period m + period n := by
  rw [period, Nat.cast_add, add_mul]; rfl

lemma period_mul (m n : ℕ) : period (m*n) = m * period n := by
  rw [period, Nat.cast_mul, mul_assoc]; rfl

lemma period_int (n : ℕ) : period n = (↑(n:ℤ) : ℝ) * shell.P := by
  rw [period, Int.cast_natCast]

def echo (n : ℕ) (a : Node) := a.shift (period n)

lemma echo_add (m n : ℕ) (a : Node) : echo (m+n) a = echo n (echo m a) := by
  rw [echo, period_add, shift_add]; rfl

lemma echo_time (m : ℕ) (a : Node) : (echo m a).time = a.time + period m :=
  time_shift ..

lemma echo_zero (a : Node) : echo 0 a = a := by
  simp [echo, period, Node.shift, Node.event]

section

variable [OK]

lemma period_pos {n : ℕ} (hn : 0 < n) : 0 < period n :=
  mul_pos (Nat.cast_pos.mpr hn) OK.dance.period

lemma period_top : Tendsto period atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const OK.dance.period

lemma admit_echo [Node.Theory] (ha : Admitted shell O a) (m : ℕ) :
    Admitted shell O (echo m a) := by
  rw [echo, period_int]
  exact OK.dance.admitted_shift ha _

lemma free_echo (h : Free shell O a.ray b.ray) (m : ℕ) :
    Free shell O (echo m a).ray (echo m b).ray := by
  rw [echo, echo, period_int]
  exact (OK.dance.free_shift _ _ _).mpr h

lemma targets_echo [Node.Theory] (h : Targets shell O a b.event) (m : ℕ) :
    Targets shell O (echo m a) (echo m b).event := by
  rw [echo, echo, period_int]
  exact OK.dance.targets_shift h _

end

/-- Each block has d receive slots, then d send slots. -/
abbrev Slot := Fin d ⊕ Fin d

def order : Slot → ℕ
  | .inl i => i.val
  | .inr i => d + i.val

def Before (i : ℕ) (x : Slot) (j : ℕ) (y : Slot) : Prop :=
  i < j ∨ (i = j ∧ order x < order y)

lemma order_lt (x : Slot) : order x < 2*d := by
  cases x <;> simp only [order] <;> omega

lemma order_injective : Function.Injective order := by
  rintro (i|i) (j|j) e <;> simp only [order] at e
  · exact congrArg _ (Fin.ext e)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (Nat.add_left_cancel e))

variable {i j : ℕ} {x y : Slot}

lemma before_total (h : (i,x) ≠ (j,y)) : Before i x j y ∨ Before j y i x := by
  have e : ¬(i = j ∧ order x = order y) := fun e => h (Prod.ext e.1 (order_injective e.2))
  unfold Before
  omega

lemma before_send (h : i ≤ j) (x y : Fin d) : Before i (.inl x) j (.inr y) :=
  h.lt_or_eq.imp id (fun e => ⟨e, x.isLt.trans_le (Nat.le_add_right d y.val)⟩)

structure Pilot where
  /-- Multiplicity of base period. -/
  len : ℕ
  pos : 0 < len
  node : ℕ → Slot → Node
  shift (i k : ℕ) (x : Slot) : node (i+k) x = echo (k*len) (node i x)
  ready {i n : ℕ} : i < n → ∀ x, Ready shell O (n * len) (node i x)
  apart {i : ℕ} {x : Slot} {j : ℕ} {y : Slot} : Before i x j y →
    (node i x).time + 2 < (node j y).time ∧ Free shell O (node i x).ray (node j y).ray
  targets {i j : ℕ} : i ≤ j → ∀ x y,
    Targets shell O (node i (.inl x)) (node j (.inr y)).event
  input : LinearIndependent ℝ (fun x => send (node 0 (.inr x)))
  output : LinearIndependent ℝ (fun x => recv (node 0 (.inl x)))

lemma Pilot.echoes (p : Pilot) (i : ℕ) (x : Slot) : p.node i x = echo (i*p.len) (p.node 0 x) := by
  simpa only [zero_add] using p.shift 0 i x

lemma Pilot.admitted (p : Pilot) (i : ℕ) (x : Slot) : Admitted shell O (p.node i x) :=
  (p.ready (Nat.lt_succ_self i) x).toAdmitted

lemma Pilot.quiet (p : Pilot) (h : (i,x) ≠ (j,y)) :
    Quiet shell O (p.node i x).ray (p.node j y).ray :=
  (before_total h).imp (fun e => (p.apart e).2) (fun e => (p.apart e).2)

lemma Pilot.later (p : Pilot) {n : ℕ} (hi : i < n) (x : Slot) (j : ℕ) (y : Slot) :
    Later shell O (n*p.len) (p.node i x).ray (p.node j y).ray := by
  intro k hk
  have le : n ≤ j + k*n := (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_left _ _)
  have e : Before i x (j + k*n) y := Or.inl (hi.trans_le le)
  have f := (p.apart e).2
  rw [p.shift, mul_assoc, echo, period_mul] at f
  exact f

namespace Schedule

/-!
Choose finite total candidate sets first. They work equally well after
**independent** shifts of the slots (just pick the node in each slot to
retain totality). This lets us use slots spaced far enough apart that
all pairs meet our geometric needs.
-/

def stamp (i : ℕ) (x : Slot) := i * (2*d+1) + order x + 1

lemma stamp_lt (x : Slot) (h : i < j) : stamp i x < j * (2*d+1) := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ h)
  rw [Nat.succ_mul]
  have := order_lt x
  unfold stamp
  omega

lemma stamp_before (h : Before i x j y) : stamp i x < stamp j y := by
  rcases h with h | ⟨rfl,h⟩
  · exact (stamp_lt x h).trans_le (by unfold stamp; omega)
  · unfold stamp; omega

def hit (L : ℕ) (i : ℕ) (x : Slot) := echo (stamp i x * L)

lemma shift (L i k : ℕ) (x : Slot) (a : Node) :
    hit L (i+k) x a = echo (k*((2*d+1)*L)) (hit L i x a) := by
  rw [hit, hit, ← echo_add]
  congr 1
  unfold stamp
  ring

/-- Resources at gaps ≥ L. -/
structure Wide (r s : Set Node) (L : ℕ) : Prop where
  len : 0 < L
  adm : ∀ a ∈ r ∪ s, Admitted shell O a
  time : ∀ k ≥ L, ∀ a ∈ r ∪ s, |a.time| + 1 < period k / 2
  free : ∀ k ≥ L, ∀ a ∈ r ∪ s, ∀ b ∈ r ∪ s, Free shell O a.ray (echo k b).ray
  targets : ∀ k ≥ L, ∀ a ∈ r, ∀ b ∈ s, Targets shell O a (echo k b).event

variable [OK] [Node.Theory]

lemma wide : ∃ r s L, Total r recv ∧ Total s send ∧ Wide r s L := by
  obtain ⟨r,s,fin,ha,tr,ts,ht⟩ := candidates
  have h₁ : ∀ᶠ k : ℕ in atTop, ∀ a ∈ r ∪ s, |a.time| + 1 < period k / 2 := by
    apply fin.eventually_all.mpr
    intro a _
    exact (period_top.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually (eventually_gt_atTop _)
  have h₂ : ∀ᶠ k : ℕ in atTop, ∀ a ∈ r ∪ s, ∀ b ∈ r ∪ s, Free shell O a.ray (echo k b).ray := by
    simp only [eventually_all_finite fin]
    intro a ea b eb
    obtain ⟨U,hU,V,hV,h⟩ := OK.dance.long (ha a ea).mem (ha b eb).mem
    exact h.mono (fun _ hf => hf _ (mem_of_mem_nhds hU) _ (mem_of_mem_nhds hV))
  have h₃ : ∀ᶠ k : ℕ in atTop, ∀ a ∈ r, ∀ b ∈ s, Targets shell O a (echo k b).event :=
    (fin.subset subset_union_left).eventually_all.mpr fun a ea =>
      (fin.subset subset_union_right).eventually_all.mpr (ht a ea)
  obtain ⟨L,h⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (h₁.and (h₂.and h₃)))
  exact ⟨r,s,L,tr,ts,(h _ le_rfl).1,ha,fun k le => (h k le).2.1,
    fun k le => (h k le).2.2.1,fun k le => (h k le).2.2.2⟩

variable {r : Set Node} {L : ℕ}

omit [OK] [Node.Theory] [Rig] in
lemma gap {i j : ℕ} (L : ℕ) (h : i < j) : ∃ k ≥ L, j*L = k + i*L :=
  ⟨(j-i)*L, Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h),
    by rw [← add_mul, Nat.sub_add_cancel h.le]⟩

lemma Wide.ready (h : Wide r s L) (ha : a ∈ r ∪ s) (x : Slot) (hi : i < j) :
    Ready shell O (j*((2*d+1)*L)) (hit L i x a) := by
  refine ⟨admit_echo (h.adm a ha) _, ?_⟩
  obtain ⟨k,hk,e⟩ := gap L (stamp_lt x hi)
  change 1 < _ ∧ _ < period _ - 1
  rw [← mul_assoc, e, period_add, hit, echo_time]
  have h₁ := h.time k hk a ha
  have h₂ := h.time (stamp i x * L) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) a ha
  constructor
  · linarith only [h₂, neg_abs_le a.time, abs_nonneg a.time]
  · linarith only [h₁, le_abs_self a.time, abs_nonneg a.time]

omit [Node.Theory] in
lemma Wide.apart (h : Wide r s L) (ha : a ∈ r ∪ s) (hb : b ∈ r ∪ s)
    (hij : Before i x j y) :
    (hit L i x a).time + 2 < (hit L j y b).time ∧
      Free shell O (hit L i x a).ray (hit L j y b).ray := by
  obtain ⟨k,hk,e⟩ := gap L (stamp_before hij)
  rw [hit, hit, e, echo_add]
  refine ⟨?_, free_echo (h.free k hk a ha b hb) _⟩
  rw [echo_time,echo_time,echo_time]
  linarith only [h.time k hk a ha, h.time k hk b hb, le_abs_self a.time, neg_abs_le b.time]

lemma Wide.contact (h : Wide r s L) (ha : a ∈ r) (hb : b ∈ s)
    (hij : Before i x j y) : Targets shell O (hit L i x a) (hit L j y b).event := by
  obtain ⟨k,hk,e⟩ := gap L (stamp_before hij)
  rw [hit, hit, e, echo_add]
  exact targets_echo (h.targets k hk a ha b hb) _

end Schedule

open Schedule in
theorem pilot_exists [OK] [Node.Theory] : Nonempty Pilot := by
  obtain ⟨r,s,L,tr,ts,h⟩ := wide
  have hr (x : Fin d) : Total r (fun a => recv (hit L 0 (.inl x) a)) := by
    simp only [hit, echo, period_int]
    exact recv_total_shift (fun a ha => h.adm a (Or.inl ha)) tr _
  have hs (x : Fin d) : Total s (fun a => send (hit L 0 (.inr x) a)) := by
    simp only [hit, echo, period_int]
    exact send_total_shift (fun a ha => h.adm a (Or.inr ha)) ts _
  obtain ⟨c,mc,hc⟩ := select le_rfl _ hr
  obtain ⟨b,mb,hb⟩ := select le_rfl _ hs
  let a := Sum.elim c b
  have ha (x) : a x ∈ r ∪ s := by
    cases x
    · exact Or.inl (mc _)
    · exact Or.inr (mb _)
  exact ⟨{
    len := (2*d+1)*L
    pos := mul_pos (Nat.succ_pos _) h.len
    node i x := hit L i x (a x)
    shift i k x := Schedule.shift ..
    ready hi x := h.ready (ha x) x hi
    apart hij := h.apart (ha _) (ha _) hij
    targets le x y := h.contact (mc x) (mb y) (before_send le x y)
    input := hb
    output := hc
  }⟩

end

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Cal Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Triples -/

set_option backward.isDefEq.respectTransparency.types false in
/-- The three positions on one wire. -/
inductive Peg | A | B | C
  deriving DecidableEq, Fintype

open Peg

abbrev Trip := Peg → Node

def trip (a b c : Node) : Trip
  | A => a
  | B => b
  | C => c

open Rig

section

variable {X E : Type} [TopologicalSpace X]

lemma path {p q : X → Prop} {x : X} (h : ∃ᶠ y in 𝓝 x, p y)
    (k : ∀ y, p y → ∃ᶠ z in 𝓝 y, q z) : ∃ᶠ z in 𝓝 x, q z :=
  frequently_frequently_nhds.mp (h.mono k)

lemma gridBox {x : E → X} {p : (E → X) → Prop}
    (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ u : E → Set X, (∀ i, u i ∈ 𝓝 (x i)) ∧ ∀ y, (∀ i, y i ∈ u i) → p y := by
  rw [nhds_pi] at hp
  obtain ⟨_, u, hu, sub⟩ := Filter.mem_pi'.mp hp
  exact ⟨u, hu, fun _ h => sub (fun i _ => h i)⟩

lemma gridPath {x : E → X} {p : E → X → Prop}
    (hp : ∀ i, ∃ᶠ y in 𝓝 (x i), p i y) :
    ∃ᶠ y in 𝓝 x, ∀ i, p i (y i) := by
  intro h
  obtain ⟨u, hu, e⟩ := gridBox h
  choose y hy py using fun i => frequently_iff.mp (hp i) (hu i)
  exact e y hy py

lemma tripBox {v : Trip} {p : Trip → Prop} (h : ∀ᶠ w in 𝓝 v, p w) :
    ∃ D ∈ 𝓝 (v A), ∃ E ∈ 𝓝 (v B), ∃ F ∈ 𝓝 (v C),
      ∀ ⦃a⦄, a ∈ D → ∀ ⦃b⦄, b ∈ E → ∀ ⦃c⦄, c ∈ F → p (trip a b c) := by
  obtain ⟨u, hu, e⟩ := gridBox h
  refine ⟨_, hu _, _, hu _, _, hu _, fun a ha b hb c hc => e _ ?_⟩
  rintro (_|_|_)
  · exact ha
  · exact hb
  · exact hc

lemma cRay {v : Trip} (i : Peg) : Tendsto (fun w : Trip => (w i).ray) (𝓝 v) (𝓝 (v i).ray) :=
  (ray_cts.comp (continuous_apply i)).tendsto v

end

variable [Rig]

structure Posture (N : ℕ) (v : Trip) : Prop where
  ready (i : Peg) : Ready shell O N (v i)
  later (i j : Peg) : Later shell O N (v i).ray (v j).ray
  ac : Free shell O (v A).ray (v C).ray

structure Template (N : ℕ) (v : Trip) : Prop extends Posture N v where
  ab : Hits shell O (v A) (v B)
  bc : (v B).event = (v C).event

structure Cross (N : ℕ) (v : Trip) : Prop extends Posture N v where
  ab : Hits shell O (v A) (v B)
  bc : Hits shell O (v B) (v C)

/-- Events comparable. -/
def Date (a b : Node) :=
  Ordered shell O a.ray b.ray ∨ Ordered shell O b.ray a.ray

def Preview (a b : Node) := Date a b ∨ a.event = b.event

variable {N : ℕ} {v : Trip} {a b : Node}

lemma preview_of_quiet (h : Quiet shell O a.ray b.ray) : Preview a b :=
  Or.inl (h.imp (·.toOrdered) (·.toOrdered))

variable [OK]

lemma Date.near (h : Date a b) : ∀ᶠ x in 𝓝 a, Date x b := by
  rcases h with h|h
  · exact (((ray_cts.tendsto a).prodMk_nhds tendsto_const_nhds).eventually
      (OK.dance.ordered_nhds h)).mono fun _ => Or.inl
  · exact ((tendsto_const_nhds.prodMk_nhds (ray_cts.tendsto a)).eventually
      (OK.dance.ordered_nhds h)).mono fun _ => Or.inr

lemma Preview.near (h : Preview a b) (hb : Ready shell O N b) :
    ∀ᶠ x in 𝓝 a, Ready shell O N x → ∀ t : ℝ, 0 < t →
      x.event = (a.shift t).event → Date x b := by
  rcases h with h|h
  · exact h.near.mono fun x hx _ _ _ _ => hx
  · refine Eventually.of_forall fun x hx t ht eq => Or.inr ⟨hb.mem, hx.mem,
      OK.dance.vertical (OK.dance.tube hb.mem).le ?_ ?_⟩
    · change sp x.event = sp b.event
      change x.event = a.event + tx t 0 at eq
      rw [eq, sp_add, sp_tx, add_zero, h]
    · change b.event 0 < x.event 0
      rw [eq, ← h]
      exact lt_of_lt_of_eq (lt_add_of_pos_right a.time ht) (time_shift a t).symm

omit [Rig] [OK] in
lemma nudge (a : Node) : Tendsto (fun t => a.shift t) (𝓝[>] 0) (𝓝 a) := by
  have c : Continuous (fun t => a.shift t) :=
    (continuous_const.add ((txCLE 3).continuous.comp
      (continuous_id.prodMk continuous_const))).prodMk continuous_const
  have h := c.tendsto 0
  rw [show a.shift 0 = a by simp [Node.shift, Node.event]] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

lemma Posture.near [Node.Theory] (h : Posture N v) : ∀ᶠ w in 𝓝 v, Posture N w := by
  have h₁ (i : Peg) : ∀ᶠ w in 𝓝 v, Ready shell O N (w i) :=
    ((continuous_apply i).tendsto v).eventually (OK.dance.ready_nhds (h.ready i))
  have h₂ (i : Peg) : ∀ᶠ w in 𝓝 v, ∀ j, Later shell O N (w i).ray (w j).ray :=
    eventually_all.mpr fun j => ((cRay i).prodMk_nhds (cRay j)).eventually
      (OK.dance.later_nhds (h.later i j))
  filter_upwards [eventually_all.mpr h₁, eventually_all.mpr h₂,
    ((cRay A).prodMk_nhds (cRay C)).eventually (OK.dance.free_nhds h.ac)]
    with _ r l e
  exact ⟨r,l,e⟩

lemma Template.nudge [Node.Theory] (h : Template N v) :
    ∃ᶠ w in 𝓝 v, Template N w ∧ ∃ t : ℝ, 0 < t ∧
      ∀ i, (w i).event = ((v i).shift t).event := by
  intro hf
  obtain ⟨D, hD, E, hE, F, hF, bad⟩ := tripBox (h.toPosture.near.and hf)
  have ta := Design.nudge (v A)
  have tc := Design.nudge (v C)
  have tb := (event_cts.tendsto _).comp (Design.nudge (v B))
  have find := (ta.prodMk_nhds tb).eventually (OK.dance.forward h.ab hE)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ha, hc, b, hb, ab, e⟩ :=
    (pos.and ((ta.eventually hD).and ((tc.eventually hF).and find))).exists
  have bc : b.event = ((v C).shift t).event := e.trans
    (congrArg (· + tx t 0) h.bc)
  obtain ⟨hp, f⟩ := bad ha hb hc
  exact f ⟨⟨hp, ab, bc⟩, t, ht, by rintro (_|_|_); rfl; exact e; rfl⟩

lemma Template.elbow [Node.Theory] (h : Template N v) :
    ∃ᶠ w in 𝓝 v, Cross N w := by
  have ne : dir (v B).p ≠ dir (v C).p := by
    intro e
    have ac : Free shell O (v A).ray ((v B).event, (v C).p) := by rw [h.bc]; exact h.ac
    exact (OK.dance.only_dir rfl e.symm ac).not_contact h.ab.contact
  intro hf
  obtain ⟨_, hD, _, hE, _, hF, bad⟩ := tripBox (h.toPosture.near.and hf)
  obtain ⟨c, hc, bc⟩ := frequently_iff.mp
    (OK.dance.elbow h.ab.dst (h.ready C).toAdmitted h.bc ne) hF
  obtain ⟨hp, f⟩ := bad (mem_of_mem_nhds hD) (mem_of_mem_nhds hE) hc
  exact f ⟨hp, h.ab, bc⟩

variable {X : Type} [Finite X]

lemma Template.date [Node.Theory] (h : Template N v)
    {z : X → Node} (hz : ∀ x, Ready shell O N (z x))
    (hp : ∀ i x, Preview (v i) (z x)) :
    ∃ᶠ w in 𝓝 v, Cross N w ∧ ∀ i x, Date (w i) (z x) := by
  have near := eventually_all.mpr fun i => eventually_all.mpr fun x =>
    ((continuous_apply i).tendsto v).eventually ((hp i x).near (hz x))
  refine path (h.nudge.and_eventually near) ?_
  rintro w ⟨⟨hw, t, ht, e⟩, cmp⟩
  refine hw.elbow.and_eventually (eventually_all.mpr fun i => eventually_all.mpr fun x => ?_)
  exact ((continuous_apply i).tendsto w).eventually
    (cmp i x (hw.ready i) t ht (e i)).near

/-! ## Avoiding unintended contacts -/

omit [Rig] [OK] in
lemma momentum (d : V 3) : ∀ᶠ p in residual (V 3), dir p ≠ d := by
  let W := Submodule.span ℝ {d}
  have dense : Dense (W : Set (V 3))ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
    intro h
    have le : Module.finrank ℝ W ≤ _ := finrank_span_le_card (R := ℝ) ({d} : Set (V 3))
    rw [W.eq_top_of_nonempty_interior' h, finrank_top, Module.finrank_pi] at le
    simp at le
  filter_upwards [residual_of_dense_open W.closed_of_finiteDimensional.isOpen_compl dense] with p hp e
  exact hp ((rad_smul_dir p) ▸ W.smul_mem (rad p) (Submodule.subset_span e))

/-- Vary directions along the chain while maintaining both contacts. -/
structure Pose (N : ℕ) (v w : Trip) (p : V 3) : Prop extends Cross N w where
  event (i : Peg) : (w i).event = (v i).event
  momentum : (w B).p = p

lemma Cross.pose [Node.Theory] (h : Cross N v)
    {P : Trip → Prop} (hp : ∀ᶠ w in 𝓝 v, P w) :
    ∀ᶠ p in 𝓝 (v B).p, ∃ w, Pose N v w p ∧ P w := by
  obtain ⟨_, hD, _, hE, _, hF, go⟩ := tripBox (h.toPosture.near.and hp)
  let f : V 3 → Node := fun p => ((v B).event, p, (v B).2.2)
  have t : Tendsto f (𝓝 (v B).p) (𝓝 (v B)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [t hE,
    (t.prodMk_nhds tendsto_const_nhds).eventually (OK.dance.backward h.ab hD),
    (t.prodMk_nhds tendsto_const_nhds).eventually (OK.dance.forward h.bc hF)] with
    p hb ⟨a, ha, ab, ea⟩ ⟨c, hc, bc, ec⟩
  obtain ⟨g, k⟩ := go ha hb hc
  exact ⟨_, ⟨⟨g, ab, bc⟩, by rintro (_|_|_); exact ea; rfl; exact ec, rfl⟩, k⟩

lemma dodge (N : ℕ) (v : Trip) (i : Peg)
    (Bad : Node → Prop)
    (h : ∀ a b : Node, Bad a → Bad b → a.event = b.event → dir a.p = dir b.p) :
    ∀ᶠ p in residual (V 3), ∀ w, Pose N v w p → ¬Bad (w i) := by
  by_cases hh : ∃ p w, Pose N v w p ∧ Bad (w i)
  · obtain ⟨p,w,pose,bad⟩ := hh
    filter_upwards [momentum (dir p)] with p' ne w' pose' bad'
    apply ne
    rw [← pose.momentum, ← pose'.momentum]
    have ev (j : Peg) := (pose'.event j).trans (pose.event j).symm
    have same := h _ _ bad' bad (ev i)
    cases i
    · exact (OK.dance.uniq pose'.ab pose.ab (ev _) (ev _)).mp same
    · exact same
    · exact (OK.dance.uniq pose'.bc pose.bc (ev _) (ev _)).mpr same
  · exact Eventually.of_forall fun _ _ a b => hh ⟨_, _, a, b⟩

def copy (N k : ℕ) (a : Node) := a.shift (k * period N)

omit [OK] in
lemma copy_zero (N : ℕ) (a : Node) : copy N 0 a = a := by
  simp [copy, Node.shift, Node.event]

lemma copy_admit [Node.Theory] (ha : Ready shell O N a) (k : ℕ) :
    Admitted shell O (copy N k a) := by
  rw [copy, ← period_mul]
  exact admit_echo ha.toAdmitted _

omit [OK] in
lemma miss (ha : Admitted shell O a) (hb : Admitted shell O b)
    (hd : Ordered shell O a.ray b.ray) (hn : ¬Hits shell O a b) :
    Free shell O a.ray b.ray :=
  ⟨hd, fun h => hn ⟨ha,hb,hd.earlier,h⟩⟩

lemma avoid [Node.Theory] (hb : Ready shell O N b) (v : Trip) (i : Peg) :
    ∀ᶠ p in residual (V 3), ∀ w, Pose N v w p → Date (w i) b →
      Apart shell O N (w i).ray b.ray := by
  have l (k : ℕ) := dodge N v i (fun a => Hits shell O a (copy N k b))
    (fun _ _ h h' e => (OK.dance.uniq h h' e rfl).mpr rfl)
  have r (k : ℕ) := dodge N v i (fun a => Hits shell O b (copy N k a))
    (fun _ _ h h' e => (OK.dance.uniq h h' rfl (congrArg (· + _) e)).mp rfl)
  filter_upwards [eventually_countable_forall.mpr l, eventually_countable_forall.mpr r]
    with p L R w pose date
  have ha := pose.ready i
  constructor
  · exact date.imp
      (fun h => miss ha.toAdmitted hb.toAdmitted h (by simpa [copy_zero] using L 0 w pose))
      (fun h => miss hb.toAdmitted ha.toAdmitted h (by simpa [copy_zero] using R 0 w pose))
  · exact fun k hk => miss ha.toAdmitted (copy_admit hb k)
      (OK.dance.echoOrder ha hb k hk) (L k w pose)
  · exact fun k hk => miss hb.toAdmitted (copy_admit ha k)
      (OK.dance.echoOrder hb ha k hk) (R k w pose)

lemma Template.split [Node.Theory] (h : Template N v)
    {z : X → Node} (hz : ∀ x, Ready shell O N (z x))
    (hp : ∀ i x, Preview (v i) (z x)) :
    ∃ᶠ w in 𝓝 v, Cross N w ∧ ∀ i x, Apart shell O N (w i).ray (z x).ray := by
  refine path (h.date hz hp) ?_
  rintro w ⟨hw, d⟩ hn
  have good := hw.pose (hn.and (eventually_all.mpr fun i => eventually_all.mpr fun x =>
    ((continuous_apply i).tendsto w).eventually (d i x).near))
  have res := eventually_all.mpr fun i => eventually_all.mpr fun x => avoid (hz x) w i
  have den := mem_closure_iff_frequently.mp (dense_of_mem_residual res (w B).p)
  obtain ⟨p, a, w', pose, no, dates⟩ := (den.and_eventually good).exists
  exact no ⟨pose.toCross, fun i x => a i x w' pose (dates i x)⟩

/-! ## All wires -/

section

variable {E : Type}

/-- Clear of all other wires. -/
def Isolated (N : ℕ) (v : E → Trip) (e : E) :=
  ∀ f, e ≠ f → ∀ i j, Apart shell O N (v e i).ray (v f j).ray

structure Slate (N : ℕ) (v : E → Trip) : Prop where
  each (e : E) : Template N (v e)
  preview {e f : E} : e ≠ f → ∀ i j, Preview (v e i) (v f j)

structure Stage (N : ℕ) (v : E → Trip) (s : Finset E) : Prop where
  preview {e f : E} : e ≠ f → ∀ i j, Preview (v e i) (v f j)
  todo (e : E) : e ∉ s → Template N (v e)
  done (e : E) : e ∈ s → Cross N (v e) ∧ Isolated N v e

structure Choreo (N : ℕ) (v : E → Trip) : Prop where
  each (e : E) : Cross N (v e)
  isolated (e : E) : Isolated N v e

variable {w : E → Trip} {s : Finset E} {e : E}

omit [OK] in
lemma Stage.ready (h : Stage N w s) (e : E) (i : Peg) : Ready shell O N (w e i) := by
  by_cases he : e ∈ s
  · exact (h.done e he).1.ready i
  · exact (h.todo e he).ready i

variable [Finite E] [Node.Theory]

lemma Stage.step [DecidableEq E] (h : Stage N w s) (he : e ∉ s) :
    ∃ᶠ w' in 𝓝 w, Stage N w' (insert e s) := by
  have t : Tendsto (Function.update w e) (𝓝 (w e)) (𝓝 w) := by
    simpa [Function.comp_def] using
      ((continuous_update (A := fun _ => Trip) e).tendsto (w, w e)).comp
        (tendsto_const_nhds.prodMk_nhds tendsto_id)
  let z : {f // e ≠ f} × Peg → Node := fun p => w p.1 p.2
  refine t.frequently (((h.todo e he).split (z := z) (fun _ => h.ready ..)
    (fun _ p => h.preview p.1.2 ..)).mono ?_)
  rintro v ⟨hv, sep⟩
  have cross : Cross N (Function.update w e v e) := by simpa
  have iso : Isolated N (Function.update w e v) e := by
    intro f ne i j
    rw [Function.update_self, Function.update_of_ne ne.symm]
    exact sep i (⟨f,ne⟩,j)
  constructor
  · intro f g ne i j
    rcases eq_or_ne f e with rfl|nf
    · exact preview_of_quiet (iso _ ne _ _).here
    rcases eq_or_ne g e with rfl|ng
    · exact preview_of_quiet (iso _ ne.symm _ _).symm.here
    rw [Function.update_of_ne nf, Function.update_of_ne ng]
    exact h.preview ne i j
  · intro f nf
    obtain ⟨ne, ns⟩ := not_or.mp (mt Finset.mem_insert.mpr nf)
    rw [Function.update_of_ne ne]
    exact h.todo f ns
  · intro f mf
    rcases Finset.mem_insert.mp mf with rfl|ms
    · exact ⟨cross, iso⟩
    have nf : f ≠ e := by rintro rfl; exact he ms
    obtain ⟨cf,if'⟩ := h.done f ms
    rw [Function.update_of_ne nf]
    refine ⟨cf, fun g ne i j => ?_⟩
    rcases eq_or_ne g e with rfl|ng
    · exact (iso _ ne.symm _ _).symm
    rw [Function.update_of_ne nf, Function.update_of_ne ng]
    exact if' _ ne i j

lemma Slate.work (h : Slate N w) (s : Finset E) : ∃ᶠ w' in 𝓝 w, Stage N w' s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact fun hn => hn.self_of_nhds ⟨@h.preview, fun e _ => h.each e, by simp⟩
  | @insert e s he ih => exact path ih fun _ h' => h'.step he

theorem Slate.split (h : Slate N w) : ∃ᶠ w' in 𝓝 w, Choreo N w' := by
  let := Fintype.ofFinite E
  exact (h.work Finset.univ).mono fun _ hw =>
    ⟨fun e => (hw.done e (Finset.mem_univ _)).1, fun e => (hw.done e (Finset.mem_univ _)).2⟩

end

/-! ## Tuning -/

lemma Cross.tune (h : Cross N v) (M : ℝ) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ᶠ w in 𝓝 v,
      Free shell O (w A).ray (w B).ray ∧ Free shell O (w B).ray (w C).ray ∧
        M < r * direct (w A) (w B) ∧ M < s * direct (w B) (w C) := by
  intro hn
  obtain ⟨D, hD, E, hE, F, hF, bad⟩ := tripBox hn
  have back := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (OK.dance.backward h.ab (eventually_eventually_nhds.mpr hD))
  obtain ⟨b, ⟨bc,mb⟩, eb, a, da, ab, _⟩ :=
    ((OK.sound.tune h.bc.src h.bc.dst h.bc.earlier h.bc.contact M hs).and_eventually
      (Eventually.and hE back)).exists
  obtain ⟨a', da', ab', ma⟩ :=
    frequently_iff.mp (OK.sound.tune ab.src ab.dst ab.earlier ab.contact M hr) da
  exact bad da' eb (mem_of_mem_nhds hF) ⟨ab', bc, ma, mb⟩

section

variable {E : Type} {w : E → Trip}

abbrev allNodes (w : E → Trip) : E × Peg → Node := Function.uncurry w

def Designated (i j : E × Peg) :=
  i.1 = j.1 ∧ ((i.2 = A ∧ j.2 = B) ∨ (i.2 = B ∧ j.2 = C))

structure Lineup (N : ℕ) (w : E → Trip) : Prop where
  posture (e : E) : Posture N (w e)
  isolated (e : E) : Isolated N w e

section

omit [OK]

lemma Choreo.lineup (h : Choreo N w) : Lineup N w :=
  ⟨fun e => (h.each e).toPosture, h.isolated⟩

lemma Lineup.ready (h : Lineup N w) (i : E × Peg) :
    Ready shell O N (allNodes w i) :=
  (h.posture i.1).ready i.2

lemma Lineup.later (h : Lineup N w) (i j : E × Peg) :
    Later shell O N (allNodes w i).ray (allNodes w j).ray := by
  obtain ⟨e,i⟩ := i
  obtain ⟨f,j⟩ := j
  rcases eq_or_ne e f with rfl|ne
  · exact (h.posture e).later i j
  · exact (h.isolated _ _ ne i j).next

variable {i j : E × Peg}

lemma Lineup.pairs (h : Lineup N w) (ne : i ≠ j) :
    Quiet shell O (allNodes w i).ray (allNodes w j).ray ∨
      Designated i j ∨ Designated j i := by
  obtain ⟨e,i⟩ := i
  obtain ⟨f,j⟩ := j
  rcases eq_or_ne e f with rfl|dif
  · cases i <;> cases j <;> try exact (ne rfl).elim
    · exact Or.inr (.inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
    · exact Or.inl (.inl (h.posture e).ac)
    · exact Or.inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
    · exact Or.inr (.inl ⟨rfl,.inr ⟨rfl,rfl⟩⟩)
    · exact Or.inl (.inr (h.posture e).ac)
    · exact Or.inr (.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩)
  · exact Or.inl (h.isolated _ _ dif i j).here

lemma Choreo.hits (h : Choreo N w) (d : Designated i j) :
    Hits shell O (allNodes w i) (allNodes w j) := by
  change Hits _ _ (w _ _) (w _ _)
  rw [d.1]
  rcases d.2 with ⟨a,b⟩|⟨b,c⟩
  · rw [a,b]; exact (h.each _).ab
  · rw [b,c]; exact (h.each _).bc

lemma Lineup.group (h : Lineup N w)
    (ab : ∀ e, Free shell O (w e A).ray (w e B).ray)
    (bc : ∀ e, Free shell O (w e B).ray (w e C).ray) :
    GroupReady shell O N (allNodes w) := by
  have hf {i j} (d : Designated i j) :
      Free shell O (allNodes w i).ray (allNodes w j).ray := by
    change Free _ _ (w _ _).ray (w _ _).ray
    rw [d.1]
    rcases d.2 with ⟨a,b⟩|⟨b,c⟩
    · rw [a,b]; exact ab _
    · rw [b,c]; exact bc _
  exact ⟨h.ready, h.later, fun ne => (h.pairs ne).elim id (Or.imp hf hf)⟩

end

lemma Lineup.near [Finite E] [Node.Theory] (h : Lineup N w) :
    ∀ᶠ w' in 𝓝 w, Lineup N w' := by
  have post (e : E) : ∀ᶠ w' in 𝓝 w, Posture N (w' e) :=
    ((continuous_apply e).tendsto w).eventually (h.posture e).near
  have iso (e : E) : ∀ᶠ w' in 𝓝 w, Isolated N w' e := by
    simp only [Isolated, eventually_all]
    intro f ne i j
    exact (((cRay i).comp ((continuous_apply e).tendsto w)).prodMk_nhds
      ((cRay j).comp ((continuous_apply f).tendsto w))).eventually
        (OK.dance.apart_nhds (h.isolated _ _ ne i j))
  filter_upwards [eventually_all.mpr post, eventually_all.mpr iso] with w' p g
  exact ⟨p,g⟩

theorem Choreo.tune [Finite E] [Node.Theory] (h : Choreo N w) (M : ℝ)
    {σ : E → ℝ} (hs : ∀ e, σ e ≠ 0) :
    ∃ᶠ v in 𝓝 w, GroupReady shell O N (allNodes v) ∧
      (∀ e, M < direct (v e A) (v e B)) ∧
      (∀ e, M < σ e * direct (v e B) (v e C)) := by
  have tune := gridPath (fun e => (h.each e).tune M one_ne_zero (hs e))
  simp only [one_mul] at tune
  refine (tune.and_eventually h.lineup.near).mono ?_
  rintro v ⟨t,l⟩
  exact ⟨l.group (fun e => (t e).1) (fun e => (t e).2.1),
    fun e => (t e).2.2.1, fun e => (t e).2.2.2⟩

end

/-! ## Pre-positioning -/

namespace Pilot

variable (p : Pilot)

/-- Events belong to the pilot sequence. -/
def At (p : Pilot) (a : Node) := ∃ i z, a.event = (p.node i z).event

omit [OK] in
lemma preview (ha : p.At a) (hb : p.At b) (ma : Ready shell O N a) (mb : Ready shell O N b) :
    Preview a b := by
  obtain ⟨i,x,ex⟩ := ha
  obtain ⟨j,y,ey⟩ := hb
  rcases eq_or_ne (i,x) (j,y) with h|h
  · cases h; exact Or.inr (ex.trans ey.symm)
  left
  rcases p.quiet h with h|h
  · exact Or.inl ⟨ma.mem, mb.mem, show Earlier _ a.event b.event by rw [ex,ey]; exact h.earlier⟩
  · exact Or.inr ⟨mb.mem, ma.mem, show Earlier _ b.event a.event by rw [ex,ey]; exact h.earlier⟩

variable [Node.Theory]

def Can (N : ℕ) (a c : Node) := ∃ w, Template N w ∧ w A = a ∧ w C = c

omit [Node.Theory] [OK] in
lemma can_of (a b c : Node) (ha : Ready shell O N a) (hc : Ready shell O N c)
    (ab : Hits shell O a b) (ac : Free shell O a.ray c.ray) (e : b.event = c.event)
    (l : ∀ i j, Later shell O N (trip a b c i).ray (trip a b c j).ray) : Can N a c := by
  have hb : Ready shell O N b := ⟨ab.dst, by rw [Node.time, e]; exact hc.window⟩
  refine ⟨trip a b c, ⟨⟨?_, l, ac⟩, ab, e⟩, rfl, rfl⟩
  rintro (_|_|_)
  · exact ha
  · exact hb
  · exact hc

lemma prewire (x y : Fin d) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i, k+i < N →
      Can (N*p.len) (p.node i (.inl x)) (p.node (k+i) (.inr y)) := by
  obtain ⟨b,ab,bc⟩ := p.targets (Nat.zero_le k) x y
  let v := trip (p.node 0 (.inl x)) b (p.node k (.inr y))
  have mem (i) : (v i).ray ∈ O := by
    cases i
    · exact ab.src.mem
    · exact ab.dst.mem
    · exact (p.admitted k _).mem
  have top : Tendsto (fun n => n*p.len) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n p.pos) tendsto_id
  have wait := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    top.eventually (OK.dance.eventually_later (mem i) (mem j))
  filter_upwards [wait] with N later i hi
  refine can_of _ (echo (i*p.len) b) _
    (p.ready ((Nat.le_add_left _ _).trans_lt hi) _) (p.ready hi _) ?_
    (p.apart (before_send (Nat.le_add_left _ _) _ _)).2 ?_ ?_
  · rw [p.echoes i, echo, echo, period_int]
    exact OK.dance.hits_shift ab _
  · rw [p.shift k]
    exact congrArg (· + _) bc
  · rw [p.echoes i, p.shift k]
    change ∀ j l, Later _ _ _
      (trip (echo _ (v A)) (echo _ (v B)) (echo _ (v C)) j).ray
      (trip (echo _ (v A)) (echo _ (v B)) (echo _ (v C)) l).ray
    have e (f : Node → Node) (j) :
        trip (f (v A)) (f (v B)) (f (v C)) j = f (v j) := by cases j <;> rfl
    intro j l
    rw [e, e, echo, echo, period_int]
    exact OK.dance.later_shift (later j l) _

abbrev Pin (N : ℕ) := Fin N × Fin d

def reader {N : ℕ} (x : Pin N) := p.node x.1 (.inl x.2)
def sender {N : ℕ} (x : Pin N) := p.node x.1 (.inr x.2)

def Short (n N : ℕ) :=
  ∀ x y : Pin N, x.1.val ≤ y.1.val → y.1.val < x.1.val+n →
    Can (N*p.len) (p.reader x) (p.sender y)

lemma short (n : ℕ) : ∀ᶠ N in atTop, p.Short n N := by
  have wait := eventually_all.mpr fun x => eventually_all.mpr fun y =>
    eventually_all.mpr fun k : Fin n => p.prewire x y k.val
  filter_upwards [wait] with N ok x y le lt
  let k : Fin n := ⟨y.1.val - x.1.val, by omega⟩
  have e : k.val + x.1.val = y.1.val := Nat.sub_add_cancel le
  simpa only [reader, sender, e] using ok x.2 y.2 k x.1.val (by rw [e]; exact y.1.isLt)

omit [OK] [Node.Theory] in
theorem slate {n : ℕ} (h : p.Short n N) {E : Type}
    (src dst : E → Pin N)
    (le : ∀ e, (src e).1.val ≤ (dst e).1.val)
    (lt : ∀ e, (dst e).1.val < (src e).1.val + n) :
    ∃ w, Slate (N*p.len) w ∧
      (∀ e, w e A = p.reader (src e)) ∧ (∀ e, w e C = p.sender (dst e)) := by
  choose w hw ha hc using (fun e => h _ _ (le e) (lt e))
  have at' (e i) : p.At (w e i) := by
    cases i
    · rw [ha]
      exact ⟨_,_,rfl⟩
    · exact ⟨_,_,(hw e).bc.trans (congrArg Node.event (hc e))⟩
    · rw [hc]
      exact ⟨_,_,rfl⟩
  exact ⟨w, ⟨hw, fun _ i j => p.preview (at' _ i) (at' _ j)
    ((hw _).ready _) ((hw _).ready _)⟩, ha, hc⟩

end Pilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design
