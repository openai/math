module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.GaugeJet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.ObstructionCanonical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Second-order reduced equation

Ward identities and compatibility to quadratic order.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.East

variable {d : ℕ} {P β : ℝ}
local notation "U" => Ground G

/-!
## Joint regularity through the feedback

For sufficiently regular parameter families we can work with the actual
(unclipped, good-locus) equations. We have joint regularity at a parameter
provided the field is jointly regular and good there, including through
the sensor integrals and actuator switching seams. We'll only use orders up
to five.
-/

section

open scoped ENat

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def Joint (n : ℕ∞) (r : A) (f : A → Ground E) : Prop :=
  ∀ z, ContDiffAt ℝ n (fun a : A × X => (f a.1).uncurry a.2) (r,z)

namespace Joint

variable {r : A} {n m : ℕ∞} {f g : A → Ground E}

theorem of_le (hf : Joint n r f) (hm : m ≤ n) : Joint m r f :=
  fun z => (hf z).of_le (WithTop.coe_le_coe.mpr hm)

theorem const {h : Ground E} (hh : Profile n h) : Joint n r (fun _ => h) :=
  fun _ => hh.cd.contDiffAt.comp _ contDiffAt_snd

theorem add (hf : Joint n r f) (hg : Joint n r g) :
    Joint n r (fun a => f a + g a) :=
  fun z => (hf z).add (hg z)

theorem j2 (hf : Joint (n+2) r f) : Joint n r (fun a => (f a).j2) := by
  intro z
  simp only [uncurry_j2]
  exact cd_j2 (F := fun a => (f a).uncurry) (hf z)

theorem j1 (hf : Joint (n+1) r f) : Joint n r (fun a => (f a).j1) := by
  intro z
  simp only [uncurry_j1]
  exact (hf.of_le le_self_add z).prodMk
    (contDiffAt_pi.mpr fun i => cd_pd (F := fun a => (f a).uncurry) (hf z) i)

private theorem sample {f : A → Ground ℝ} (hf : Joint n r f) {s i} :
    ContDiffAt ℝ n (fun a => Ha.sample s i (f a)) r := by
  apply contDiffAt_setIntegral_compact isCompact_Icc _ (WithTop.coe_ne_top)
  intro t _
  apply contDiffAt_setIntegral_compact isCompact_cube _ (WithTop.coe_ne_top)
  intro x _
  have h := (hf (tx t x)).comp ((r,t),x) (contDiffAt_fst.fst.prodMk
    (contDiffAt_fst.snd.tx contDiffAt_snd))
  simpa only [Function.comp_def, uncurry_tx] using h

private theorem read {I : Type} [Fintype I] {u : A → Ground (I → ℝ)}
    (hu : Joint n r u) {v} (hv : Profile n v) {s i} :
    ContDiffAt ℝ n (fun a => Ha.sample s i (fun t x => v t x ⬝ᵥ u a t x)) r :=
  sample fun z => ContDiffAt.sum fun j _ =>
    (contDiffAt_pi.mp (const hv z) j).mul (contDiffAt_pi.mp (hu z) j)

variable {s p : ℝ}

private theorem poke (hs : 0 < s) (hp : 0 < p)
    {v : Ground E} (hv : Profile n v) (hl : Late s p v)
    {g : A → ℤ → ℝ} (hg : ∀ j, ContDiffAt ℝ n (fun a => g a j) r) :
    Joint n r (fun a => Ha.poke s v (g a)) := by
  intro z
  refine (((hg (slabNo s (z 0))).comp (r,z) contDiffAt_fst).smul (const hv z)).congr_of_eventuallyEq ?_
  have h : Tendsto (fun a : A × X => a.2 0) (𝓝 (r,z)) (𝓝 (z 0)) :=
    ((continuous_apply _).comp continuous_snd).continuousAt
  change (fun a : A × X => g a.1 (slabNo s (a.2 0)) • v (a.2 0) (sp a.2)) =ᶠ[_]
    (fun a => g a.1 (slabNo s (z 0)) • v (a.2 0) (sp a.2))
  by_cases hz : slabNo s (z 0) * s < z 0
  · filter_upwards [h.eventually (eventually_slabNo hs hz)] with a ha
    rw [ha]
  · filter_upwards [h.eventually (hl.eventually_zero hs hp (by linarith))] with a ha
    rw [ha, Pi.zero_apply, smul_zero, smul_zero]

private theorem push (hs : 0 < s) (hp : 0 < p)
    {v : ℕ → Ground E} (hv : ∀ i, Profile n (v i)) (hl : ∀ i, Late s p (v i))
    {g : A → Slots ℝ} (hg : ∀ j i, ContDiffAt ℝ n (fun a => g a j i) r) {k} :
    Joint n r (fun a => Ha.push s k v (g a)) :=
  fun z => ContDiffAt.sum fun i (_ : i ∈ Finset.range k) =>
    poke hs hp (hv i) (hl i) (g := fun a j => g a j i) (fun j => hg j i) z

variable {c : Scene} {u : A → Ground G}
    (hs : Shape (n+1) c)
    (hg : ∀ z, Reduced.Good ((u r).uncurry z))
include hs hg

theorem env (hu : Joint (n+1) r u) : Joint n r (fun a => c.env (u a)) := by
  have h := (hs.of_le le_self_add).smooth
  obtain ⟨pad, hp, ht⟩ := hs.timed
  have hl : Joint n r (fun a => c.localC (u a)) := fun z =>
    Reduced.C_cd ((const hs.smooth.envBase z).prodMk (hu.j1 z)) (hg z)
  have h0 := hu.of_le le_self_add
  refine add (const hs.smooth.envBase) (add (add (add ?_ ?_) ?_) ?_)
  · exact push hs.span_pos hp hs.smooth.XWire (ht.XWire hs.span_pos hp)
      (fun _ i => h0.read (h.setup.recvX i))
  · exact push hs.span_pos hp h.CWire ht.CWire
      (fun _ i => hl.read (h.setup.recvC i))
  · exact push hs.span_pos hp h.AWire ht.AWire
      (fun _ i => (h0.read (h.setup.recvA i)).add contDiffAt_const)
  · exact poke hs.span_pos hp hs.smooth.scaleWire (ht.scaleWire hs.span_pos hp)
      (fun _ => (h0.read h.paint.recv).sub contDiffAt_const)

theorem wave (hu : Joint (n+2) r u) : Joint n r (fun a => c.F (u a)) := by
  have h := hu.of_le (add_le_add le_rfl (by decide : (1 : ℕ∞) ≤ 2))
  exact fun z => Reduced.form_resid_cd ((h.env hs hg z).prodMk (hu.j2 z)) (hg z)

theorem gauge (hu : Joint (n+1) r u) : Joint n r (fun a => c.C (u a)) :=
  fun z => Reduced.C_cd ((hu.env hs hg z).prodMk (hu.j1 z)) (hg z)

theorem B (hu : Joint (n+1) r u) {v} (hv : Joint (n+1) r v) :
    Joint n r (fun a => c.B (u a) (v a)) := by
  have h := (hs.of_le le_self_add).smooth.setup
  obtain ⟨pad, hp, ht⟩ := hs.timed
  simp only [Scene.B_eq]
  exact add
    (fun z => (Reduced.B_cd ((hu.env hs hg z).prodMk (hu.of_le le_self_add z))
      (hg z)).clm_apply (hv.j1 z))
    (fun z => (Reduced.sendRaise_cd (hu.of_le le_self_add z) (hg z)).clm_apply
      ((push hs.span_pos hp h.sendC ht.setup.sendC
        (fun _ i => (hv.of_le le_self_add).read (h.recvC i))) z))

end Joint

end

/-!
## Joint expansions of both residuals on formal metric paths

Restrict to the parameter plane spanned by the two variations. On a
line, the rules for second derivatives are already available; the
vertical difference quotient accounts for the curvature of the path.
Dividing out parameters in the joint fields ensures the second
coefficients themselves fit into sufficiently regular families for the
Ward and Bianchi identities.
-/

namespace Station

variable (p : Station d P β)

open scoped ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem q2_coeff {f : ℝ → E} {y : E} (hf : ContDiffAt ℝ 3 f 0)
    (hy : HasDerivAt (deriv f) y 0) :
    q2 f 0 = (2 : ℝ)⁻¹ • y := by
  have h : ContDiffAt ℝ 2 (diffQ f) 0 :=
    (cd_diffQ (F := fun t (_ : ℝ) => f t) (m := 2)
      (hf.comp (0,0) contDiffAt_fst) (by decide)).comp (f := fun t => (t,0)) 0
        (contDiffAt_id.prodMk contDiffAt_const)
  have e : f = fun t => f 0 + t • diffQ f t := funext fun t => by rw [smul_diffQ, add_sub_cancel]
  have e' : (fun t => t • deriv (diffQ f) t + diffQ f t) =ᶠ[𝓝 0] deriv f := by
    filter_upwards [h.eventually (by decide)] with t ht
    have a := (hasDerivAt_id' t).smul (ht.differentiableAt (by decide)).hasDerivAt
    rw [one_smul] at a
    replace a := a.const_add (f 0)
    exact (a.congr_of_eventuallyEq (Eventually.of_forall (congrFun e))).deriv.symm
  have h' : ContDiffAt ℝ 1 (deriv (diffQ f)) 0 := h.derivWithin (by decide)
  have a := ((hasDerivAt_id' (0 : ℝ)).smul (h'.differentiableAt (by decide)).hasDerivAt).add
    (h.differentiableAt (by decide)).hasDerivAt
  rw [hy.unique (a.congr_of_eventuallyEq e'.symm), zero_smul, one_smul, zero_add,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num), q2, diffQ_zero]

variable {h k : U}

def Expands (n : ℕ∞) (f : ℝ → Ground E) (q : Ground E) : Prop :=
  ∃ g : ℝ → Ground E, Joint n 0 g ∧ g 0 = q ∧ ∀ t, f t = t^2 • g t

structure Input (h k : U) : Prop where
  total : Cycle P outside 5 h
  second : Supported outside 5 k
  wave : p.dF h = 0
  constraint : p.dC h = 0

variable {p : Station d P β}

namespace Input

variable (i : p.Input h k)
include i

theorem reg : h.Class 2 univ := i.total.regular.of_le (by decide)
theorem reg2 : k.Class 2 univ := i.second.regular.of_le (by decide)

abbrev plane (_ : p.Input h k) (r : ℝ × ℝ) := p.u + r.1 • h + r.2 • k

theorem plane_zero : i.plane (0,0) = p.u := by simp [plane]
theorem plane_fst (t) : i.plane (t,0) = p.u + t • h := by simp [plane]
theorem plane_snd (t) : i.plane (0,t) = p.u + t • k := by simp [plane]

theorem joint : Joint 5 (0,0) i.plane := fun z =>
  ((((p.frame.regular (k := 5) p.lo).at trivial).comp _ contDiffAt_snd).add
    (contDiffAt_fst.fst.smul ((i.total.regular.at trivial).comp _ contDiffAt_snd))).add
    (contDiffAt_fst.snd.smul ((i.second.regular.at trivial).comp _ contDiffAt_snd))

variable [ClipAPI]

theorem good_zero (z) : Reduced.Good ((i.plane (0,0)).uncurry z) := by
  rw [i.plane_zero]; exact p.good z

theorem good : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, Reduced.Good ((i.plane (t,0)).uncurry z) := by
  let K := (fun x : ℝ × V 3 => tx x.1 x.2) '' (Icc 0 (0 + P) ×ˢ cube)
  have hc : IsCompact K :=
    (isCompact_Icc.prod isCompact_cube).image (continuous_fst.tx continuous_snd)
  have he : ∀ᶠ r in 𝓝 ((0:ℝ),(0:ℝ)), ∀ z ∈ K, Reduced.Good ((i.plane r).uncurry z) :=
    hc.eventually_forall_of_forall_eventually fun z _ =>
      (i.joint z).continuousAt (Reduced.isOpen_good.mem_nhds (i.good_zero z))
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he] with t hr z
  let r := (t,(0:ℝ))
  have ht : Function.Periodic (i.plane r) P := by
    rw [i.plane_fst t]
    exact p.frame.periodic.add (i.total.periodic.smul _)
  have hx : (i.plane r).Per univ := fun t ht =>
    ((p.frame.per t ht).add ((i.total.per t ht).const_smul r.1)).add
      ((i.second.per t ht).const_smul r.2)
  obtain ⟨n, hn⟩ := Micro.exists_norm_add_grid_le (sp z)
  obtain ⟨m, hm, _⟩ := existsUnique_add_zsmul_mem_Ico
    p.pos (z 0) 0
  rw [uncurry_apply, ← ht.zsmul m, ← hx _ trivial (sp z) n, ← uncurry_tx (i.plane r)]
  exact hr _ ⟨(_, _), ⟨Ico_subset_Icc_self hm, mem_closedBall_zero_iff.mpr hn⟩, rfl⟩

abbrev path (i : p.Input h k) (t) := i.plane (t,t^2)

variable [PanelAPI]

omit i in
private theorem based {v : U} (hv : v.Class 2 univ)
    (hg : ∀ z, Reduced.Good (v.uncurry z)) :
    Taylor.Based {g | Reduced.Good g} univ p.scene v :=
  ⟨p.based.shape, p.based.time, hv, fun t _ x => by rw [← uncurry_tx v]; exact hg _⟩

private theorem residual {F L H}
    (b : Taylor.Rules (E := E) {g | Reduced.Good g} F L H)
    (e : L p.scene p.u h = 0)
    (n : ℕ) (hn : 1 ≤ n)
    (hc : Joint (n+2) (0,0) (fun r => F p.scene (i.plane r))) :
    Expands n (fun t => F p.scene (i.path t) - F p.scene p.u)
      (L p.scene p.u k - (-1/2 : ℝ) • H p.scene p.u h h) := by
  let f t v := (F p.scene (i.plane (t,v))).uncurry
  have c z : ContDiffAt ℝ (n+2) (fun s : ℝ × X => f s.1 0 s.2) (0,z) :=
    (hc z).comp (f := fun s : ℝ × X => ((s.1,0),s.2)) (0,z)
       ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  have ub := b.atBase (based (p := p) (p.frame.regular (k := 2) p.lo) p.good)
  have hf z : deriv (fun t => f t 0 z) 0 = 0 := by
    simp only [f, i.plane_fst]
    exact (ub.line i.reg trivial _).deriv.trans (by rw [e]; rfl)
  have hk z : deriv (fun t => f 0 t z) 0 = (L p.scene p.u k).uncurry z := by
    simp only [f, i.plane_snd]
    exact (ub.line i.reg2 trivial _).deriv
  have hh z : HasDerivAt (deriv (fun t => f t 0 z)) ((H p.scene p.u h h).uncurry z) 0 := by
    refine (ub.line2 i.reg i.reg trivial _).congr_of_eventuallyEq ?_
    filter_upwards [i.good] with t ht
    rw [i.plane_fst] at ht
    have vb := b.atBase (based (p := p) ((p.frame.regular p.lo).add (i.reg.smul t)) ht)
    have e : HasDerivAt (fun a => f (t+a) 0 z) ((L p.scene (p.u + t • h) h).uncurry z) 0 := by
      simp only [f, i.plane_fst, add_smul, ← add_assoc]
      exact vb.line i.reg trivial _
    have := deriv_comp_const_add (fun t => f t 0 z) t 0
    rw [add_zero] at this
    exact this.symm.trans e.deriv
  let l t z := q2 (fun a => f a 0 z) t + diffQ (fun v => f t v z) (t^2)
  refine ⟨fun t => Ground.curry (l t), ?_, ?_, ?_⟩
  · intro z
    simp only [uncurry_curry]
    refine (cd_q2 (F := fun a z => f a 0 z) n (c z)).add ?_
    have h' : ContDiffAt ℝ n (fun p : ℝ × (ℝ × X) =>
        diffQ (fun v => f p.2.1 v p.2.2) p.1) (0,0,z) := by
      refine cd_diffQ (F := fun v (s : ℝ × X) => f s.1 v s.2) ?_ (by simp)
      exact ((hc z).comp (f := fun p : ℝ × (ℝ × X) => ((p.2.1,p.1),p.2.2)) (0,0,z)
        ((contDiffAt_snd.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.snd)).of_le
          (add_le_add (le_refl (n : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ 2))
    rw [show (0,0,z) = ((0:ℝ)^2,(0:ℝ),z) by simp] at h'
    exact h'.comp (f := fun s : ℝ × X => (s.1^2,s)) (0,z) ((contDiffAt_fst.pow 2).prodMk contDiffAt_id)
  · apply ext_field
    funext z
    rw [uncurry_curry]
    have h3 : ContDiffAt ℝ 3 (fun t => f t 0 z) 0 :=
      ((c z).comp (f := fun t => (t,z)) 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (by exact_mod_cast (show 3 ≤ n + 2 by omega))
    unfold l
    rw [q2_coeff h3 (hh z), show (0:ℝ)^2 = 0 by simp, diffQ_zero, hk,
      neg_div, one_div, neg_smul, sub_neg_eq_add, add_comm]
    rfl
  · intro t
    apply ext_field
    funext z
    have hf0 : f 0 0 z = (F p.scene p.u).uncurry z := by simp only [f, i.plane_zero]
    change f t (t^2) z - (F p.scene p.u).uncurry z = t^2 • (Ground.curry (l t)).uncurry z
    rw [← hf0, uncurry_curry]
    unfold l
    rw [smul_add, smul_diffQ]
    have a := expand (fun t => f t 0 z) t
    rw [hf, smul_zero, add_zero] at a
    rw [a]
    abel

variable [Taylor.API]

theorem expands_wave : Expands 1 (fun t => p.scene.F (i.path t) - p.scene.F p.u)
    (p.quadF h k) := by
  rw [quadF, p.dF_eq, p.sourceF_eq]
  exact i.residual Taylor.API.wave_actual (by rw [← p.dF_eq, i.wave]) 1 le_rfl
    (i.joint.wave (p.shape (k := 4) p.lo) i.good_zero)

theorem expands_gauge : Expands 2 (fun t => p.scene.C (i.path t)) (p.quadC h k) := by
  have a := i.residual Taylor.API.gauge_actual (by rw [← p.dC_eq, i.constraint]) 2 (by decide)
    (i.joint.gauge (p.shape (k := 5) p.lo) i.good_zero)
  simp only [p.constraint, sub_zero] at a
  have hc : p.sys.d2Cfull p.scene p.u h h = p.scene.d2C p.u h h :=
    funext fun _ => funext fun _ => (Taylor.API.clip_eq (s := p.scene) (u := p.u)
      (fun _ _ => p.frame.ready _ _ trivial) _ _ (p.frame.ready _ _ trivial)).2
  rw [quadC, p.dC_eq, sourceC, hc]
  exact a

end Input

end Station

/-!
## Second-order Ward identities

Any pair of supported coefficients, the first periodic and satisfying both first-order
reduced equations: the second-order residuals satisfy exactly the
same Ward and Bianchi identities. Use joint regularity to pass to
second coefficients in Bianchi, and interpret the solvability condition
in vacuum form.
-/

namespace Station

variable (p : Station d P β)

def quadStress (h k) := NE p.u (p.quadF h k) - p.scene.B p.u (p.quadC h k)

private theorem tends_rip {u f : ℝ → U} (hu : Joint 1 0 u) (hf : Joint 1 0 f)
    {z} (hg : Reduced.Good ((u 0).uncurry z)) :
    Tendsto (fun t => rip .e (u t) (f t) z) (𝓝 0) (𝓝 (rip .e (u 0) (f 0) z)) := by
  have h : ContDiffAt ℝ (0+1) (fun a : ℝ × X => gland .e (u a.1) a.2) (0,z) :=
    Reduced.phys_cd ((seam_cd .e).comp (0,z) contDiffAt_snd) (hu z)
  apply tends_line (F := fun t => rip .e (u t) (f t)) (n := 0)
  have hj := hf.j1 (n := 0) z
  simp only [uncurry_j1] at hj
  have h1 : ContDiffAt ℝ 0 (fun a : ℝ × X => WJ.j1 (gland .e (u a.1)) a.2) (0,z) :=
    (h.of_le le_self_add).prodMk (contDiffAt_pi.mpr fun i =>
      cd_pd (F := fun t => gland .e (u t)) h i)
  unfold Function.uncurry rip
  exact dvg_cd h1 hj (gland_det _ hg)

theorem NE_smul (u f) (t : ℝ) : NE u (t • f) = t • NE u f :=
  funext fun r => funext fun x => Matrix.mulVec_smul (Reduced.normE (u r x)) t (f r x)

variable [ClipAPI]

private theorem joint_stress {u f : ℝ → U} {c}
    (hu : Joint 2 0 u) (hu0 : u 0 = p.u)
    (hf : Joint 1 0 f) (hc : Joint 2 0 c) :
    Joint 1 0 (fun t => NE (u t) (f t) - p.scene.B (u t) (c t)) := by
  intro z
  have hg : ∀ z, Reduced.Good ((u 0).uncurry z) := by rw [hu0]; exact p.good
  refine ContDiffAt.sub ?_ (hu.B (n := 1) (p.shape (k := 2) p.lo) hg hc z)
  exact (Reduced.normE_cd (hu.of_le (by decide : 1 ≤ (2 : ENat)) z) (hg z)).matrix_mulVec (hf z)

variable [GeometryAPI]

private theorem closed {v g : U} (hv : v.Class 3 univ)
    (he : EqOn v.uncurry p.u.uncurry (sp ⁻¹' outside))
    (h : ∀ z, Reduced.Good (v.uncurry z) → weft .e v z - weft .e p.u z = g.uncurry z)
    {z} (hg : Reduced.Good (v.uncurry z)) :
    rip .e v g z = 0 := by
  have hu := p.frame.regular (k := 3) p.lo
  have ev : ∀ᶠ y in 𝓝 z, Reduced.Good (v.uncurry y) :=
    (hv.at trivial).continuousAt (Reduced.isOpen_good.mem_nhds hg)
  have hf : ContDiffAt ℝ 1 g.uncurry z := by
    exact ((weft_cd .e (hv.at trivial) hg).sub (weft_cd .e (hu.at trivial) (p.good z))).congr_of_eventuallyEq
      (ev.mono fun y hy => (h y hy).symm)
  by_cases hz : sp z ∈ outside
  · have hc := cd hv 1 (by decide) (z := z)
    refine (rip_congr _ (p.background.close (subset_closure hz)) hc hc
      (fun _ _ => rfl) hf (g := 0) contDiffAt_const (fun y hy => ?_)).trans (rip_zero ..)
    have good : Reduced.Good (v.uncurry y) := by rw [he hy]; exact p.good y
    rw [← h y good, weft_congr _ (p.background.close (subset_closure hy))
      (cd hv 2 (by decide)) (cd hu 2 (by decide)) he, sub_self]
    rfl
  · exact weft_bianchi (s := {y | Reduced.Good (v.uncurry y) ∧ weft .e p.u y = 0})
      (subset_closure (mem_interior_iff_mem_nhds.mpr (ev.and (p.vacuum_rim hz))))
      (hv.at trivial) hg hf (fun y hy => by rw [← h y hy.1, hy.2, sub_zero])

variable [PanelAPI] [Taylor.API] [WardAPI]

theorem second {h k} (i : p.Input h k) :
    p.Ward (p.quadF h k) (p.quadC h k) (p.quadStress h k) ∧
    (JetOK p.u h k ↔ p.quadStress h k = 0) := by
  obtain ⟨f, hf, hf0, hf'⟩ := i.expands_wave
  obtain ⟨c, hc, hc0, hc'⟩ := i.expands_gauge
  let u := i.path
  have hu0 : u 0 = p.u := poly_zero ..
  have hur t : (u t).Class 3 univ :=
    (((p.frame.regular p.lo).add (i.total.regular.smul t)).add
      (i.second.regular.smul (t^2))).of_le (by decide)
  have hu : Joint 5 0 u := fun _ => cd_poly (p.frame.regular p.lo) i.total.regular i.second.regular
  have he t : EqOn (u t).uncurry p.u.uncurry (sp ⁻¹' outside) := by
    intro z hz
    change p.u.uncurry z + t • h.uncurry z + t^2 • k.uncurry z = _
    rw [i.total.eqZero hz, i.second.eqZero hz, Pi.zero_apply, smul_zero, smul_zero,
      add_zero, add_zero]
  have good z : ∀ᶠ t in 𝓝[≠] 0, Reduced.Good ((u t).uncurry z) :=
    ((tends_line (F := fun t => (u t).uncurry) (hu z)).mono_left nhdsWithin_le_nhds
      (Reduced.isOpen_good.mem_nhds (by rw [hu0]; exact p.good z)))
  let g t := NE (u t) (f t) - p.scene.B (u t) (c t)
  have gj : Joint 1 0 g := p.joint_stress (hu.of_le (by decide)) hu0 hf hc
  have g0 : g 0 = p.quadStress h k := by unfold g; rw [hf0, hc0, hu0]; rfl
  have hg t z (hz : Reduced.Good ((u t).uncurry z)) :
      weft .e (u t) z - weft .e p.u z = (t^2 • g t).uncurry z := by
    have e := p.ward_diff (v := i.path t)
      ⟨p.shape (k := 4) p.lo, rfl, (hur t).at trivial, hz⟩ (fun hz => he t hz)
    dsimp only at hf' hc'
    rw [hf', hc', NE_smul, Scene.B_smul] at e
    unfold g
    rw [smul_sub]
    exact eq_sub_of_add_eq e.symm
  constructor
  · refine ⟨(sub_add_cancel _ _).symm, fun z => ?_⟩
    have hg0 : Reduced.Good ((u 0).uncurry z) := by rw [hu0]; exact p.good z
    have hl := tends_rip (hu.of_le (by decide)) gj hg0
    rw [hu0, g0] at hl
    refine tendsto_nhds_unique (hl.mono_left nhdsWithin_le_nhds)
      ((tendsto_const_nhds (f := 𝓝[≠] (0:ℝ))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, good z] with t ht hv
    have e := p.closed (hur t) (he t) (hg t) hv
    rw [rip_smul] at e
    exact ((smul_eq_zero.mp e).resolve_left (pow_ne_zero _ ht)).symm
  · have hl z : Tendsto (fun t => (t^2)⁻¹ • (weft .e (u t) z - weft .e p.u z))
        (𝓝[≠] 0) (𝓝 ((g 0).uncurry z)) := by
      refine ((tends_line (F := fun t => (g t).uncurry) (gj z)).mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, good z] with t ht hv
      rw [hg t z hv]
      exact (inv_smul_smul₀ (pow_ne_zero 2 ht) _).symm
    rw [jetOK_iff, ← g0]
    exact ⟨fun hj => ext_field (funext fun z => tendsto_nhds_unique (hl z) (hj z)),
      fun hz z => by have := hl z; rw [hz] at this; exact this⟩

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction
