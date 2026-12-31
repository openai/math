module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design.Echo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.ControlLoop
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design

/-!
# Relay gains

See Hk.

A wire has three nodes A, B, C; the intended effect (for physical
active wires) is to feed the reading at A into the send at C with a
chosen signed gain. In reality we can only have diagonal, one-sign
gain at each node; moreover we need self-interactions at nodes to
be small. We use small gains and two huge transfers along the chain
A → B → C.

This module prepares the small-gain and large-transfer knobs for
that construction. We can tune at arbitrarily small perturbations
of any choreographed configuration; incidental couplings are
continuous. The chain elimination itself, together with the
passive port calibration, is in the Park modules.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Cal Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Rig Peg Metric

/-! ## The knobs -/

section

abbrev JackID (I : Type) := I × Peg
abbrev Bus (I : Type) := JackID I → ℂ

/-- Common gain t for A and C; multipliers m,n per wire. A→B and B→C
transfers are the reciprocals of tm and tn. -/
abbrev Knobs (I : Type) := ℝ × (I → ℝ) × (I → ℝ)

variable {I : Type}

def bare (f : I → ℝ) (k : Knobs I) (i : JackID I) : ℝ :=
  match i.2 with
  | A => k.1
  | B => f i.1 * k.2.1 i.1 * k.2.2 i.1
  | C => k.1

lemma bare_origin (f : I → ℝ) (i : JackID I) : bare f 0 i = 0 := by
  rcases i with ⟨e, _|_|_⟩ <;> simp [bare]

lemma continuous_bare (f : I → ℝ) : Continuous (bare f) := by
  refine continuous_pi ?_
  rintro ⟨e, _|_|_⟩
  · exact continuous_fst
  · exact ((continuous_const (y := f e)).mul
      ((continuous_apply e).comp continuous_snd.fst)).mul
      ((continuous_apply e).comp continuous_snd.snd)
  · exact continuous_fst

lemma sum_pegs [Fintype I] {G : Type} [AddCommMonoid G] (f : JackID I → G)
    (ha : ∀ e, f (e,A) = 0) (hb : ∀ e, f (e,B) = 0) :
    ∑ i, f i = ∑ e, f (e,C) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Fintype.sum_eq_single C ?_
  rintro (_|_|_) ne
  · exact ha e
  · exact hb e
  · exact (ne rfl).elim

lemma ct_nodes (i : JackID I) : Continuous (fun v => allNodes v i) :=
  (continuous_apply i.2).comp (continuous_apply i.1)

variable [Rig]

open Classical in
def cut (v : I → Trip) (i j : JackID I) : ℝ :=
  if Designated i j then direct (allNodes v i) (allNodes v j) else 0

def incidental (P : ℕ) (q : ℂ) (v : I → Trip) (i j : JackID I) : ℂ :=
  pass P q (allNodes v i) (allNodes v j) - cut v i j

structure Matched (v : I → Trip) (k : Knobs I) : Prop where
  ab (e : I) : k.2.1 e * direct (v e A) (v e B) * k.1 = 1
  bc (e : I) : k.2.2 e * direct (v e B) (v e C) * k.1 = 1

variable {P : ℕ} {v : I → Trip}
variable [OK] [Node.Theory]

lemma Choreo.ct_direct (h : Choreo P v) {i j : JackID I} (hn : ¬ Designated i j) :
    ContinuousAt (fun w => direct (allNodes w i) (allNodes w j)) v := by
  rcases eq_or_ne i j with rfl|ne
  · simp_rw [direct_zero le_rfl]
    exact continuousAt_const
  rcases h.lineup.pairs ne with q|d|d
  · have adm (i) := (h.lineup.ready i).toAdmitted
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (cd_direct (adm i) (adm j) q).continuousAt.comp_of_eq
        (x := v) ((ct_nodes i).prodMk (ct_nodes j)).continuousAt rfl
  · exact (hn d).elim
  · have ev := (isOpen_lt (time_cts.comp (ct_nodes j)) (time_cts.comp (ct_nodes i))).eventually_mem
      (x := v) (h.hits d).earlier.lt
    exact (continuousAt_const (y := (0:ℝ))).congr
      (ev.mono fun _ lt => (direct_zero (le_of_lt lt)).symm)

lemma Choreo.ct_incidental {X : Type} [TopologicalSpace X] {x : X} {a : X → I → Trip}
    {q : X → ℂ} (h : Choreo P (a x)) (hP : 0 < P) (hq : Disk P (q x))
    (ca : ContinuousAt a x) (cq : ContinuousAt q x)
    (i j : JackID I) : ContinuousAt (fun z => incidental P (q z) (a z) i j) x := by
  have adm (l) := (h.lineup.ready l).toAdmitted
  have ca' (l) : ContinuousAt (fun z => allNodes (a z) l) x :=
    (ct_nodes l).continuousAt.comp ca
  have c : ContinuousAt (fun z => ringBack P (q z) (allNodes (a z) i) (allNodes (a z) j)) x := by
    simpa only [Function.comp_def] using
      (cd_ringBack hP (adm i) (adm j) (h.lineup.later i j) (hq.wide hP)).continuousAt.comp_of_eq
        (cq.prodMk ((ca' i).prodMk (ca' j))) rfl
  by_cases d : Designated i j
  · simpa only [incidental, pass, cut, ite_eq_left d, add_sub_cancel_left] using c
  · simpa only [incidental, pass, cut, ite_eq_right d, Complex.ofReal_zero, sub_zero,
      Function.comp_def, ContinuousAt] using
      ((h.ct_direct d).comp ca).ofReal.add c.tendsto

end

/-! ## Tuning -/

section

variable [Rig] [OK] [Node.Theory]
variable {I : Type} [Fintype I] {P : ℕ} {v : I → Trip}

/-- Exact tuning. -/
lemma matched_frequently (h : Choreo P v) (f : I → ℝ) :
    ∃ᶠ p in 𝓝 (v,0), Matched p.1 p.2 ∧
      (∀ i, bare f p.2 i ≤ 0) ∧ GroupReady shell O P (allNodes p.1) := by
  intro hn
  obtain ⟨_,hu,_,hk,sub⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r,hr,ball⟩ := nhds_basis_closedBall.mem_iff.mp hk
  let σ : I → ℝ := fun e => if 0 ≤ f e then -1 else 1
  have sn (e) : σ e ≠ 0 := by unfold σ; split <;> simp
  have sa (e) : |σ e| = 1 := by unfold σ; split <;> simp
  have sf (e) : f e * σ e ≤ 0 := by
    unfold σ
    split
    · simpa
    · rename_i ne; simpa using (not_le.mp ne).le
  obtain ⟨w, hw, group, a, b⟩ := frequently_iff.mp (h.tune (r⁻¹/r) sn) hu
  have mk (d : ℝ) (hd : r⁻¹/r < d) : ∃ m, m ≤ 0 ∧ ‖m‖ ≤ r ∧ m*d*(-r) = 1 := by
    have dpos := lt_trans (by positivity) hd
    have pos := mul_pos dpos hr
    refine ⟨-(d*r)⁻¹, by simpa using (inv_pos.mpr pos).le, ?_, ?_⟩
    · rw [norm_neg, Real.norm_of_nonneg (inv_pos.mpr pos).le]
      exact inv_le_of_inv_le₀ hr ((div_lt_iff₀ hr).mp hd).le
    · rw [neg_mul, neg_mul_neg, mul_assoc, inv_mul_cancel₀ pos.ne']
  choose m am bm em using fun e => mk _ (a e)
  choose n an bn en using fun e => mk _ (b e)
  let k : Knobs I := (-r, m, fun e => σ e * n e)
  have small : k ∈ closedBall 0 r := by
    simp only [k, mem_closedBall, dist_zero_right, Prod.norm_def, norm_neg,
      max_le_iff, pi_norm_le_iff_of_nonneg hr.le, norm_mul]
    exact ⟨(Real.norm_of_nonneg hr.le).le, bm, fun e => by rw [Real.norm_eq_abs, sa, one_mul]; exact bn e⟩
  have match' : Matched w k :=
    ⟨em, fun e => by simp only [k, mul_comm (σ e) (n e), mul_assoc (n e) (σ e)]; exact en e⟩
  have rn : -r ≤ 0 := neg_nonpos.mpr hr.le
  have sign (i) : bare f k i ≤ 0 := by
    rcases i with ⟨e, _|_|_⟩
    · exact rn
    · change f e * _ * _ ≤ _
      rw [mul_mul_mul_comm]
      exact mul_nonpos_of_nonpos_of_nonneg (sf e)
        (mul_nonneg_of_nonpos_of_nonpos (am e) (an e))
    · exact rn
  exact sub (a := (w,k)) ⟨hw, ball small⟩ ⟨match',sign,group⟩

end

/-! ## Keeping self interactions weak -/

lemma eye_congr {f g : Loop.Strip} (h : f =ᶠ[𝓝 0] g) :
    Loop.eye f = Loop.eye g :=
  mixed_congr (h.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

lemma both_congr {f g : Loop.Cross} (h : f =ᶠ[𝓝 0] g) :
    Loop.testBoth f = Loop.testBoth g := by
  obtain ⟨_,hu,_,hv,sub⟩ := mem_nhds_prod_iff.mp h
  exact eye_congr (mem_of_superset hu fun l hl =>
    eye_congr (mem_of_superset hv fun p hp => sub (a := (l,p)) ⟨hl,hp⟩))

lemma smooth_testBoth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Loop.Cross} {x : X}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) (x, 0, 0)) :
    ContDiffAt ℝ ∞ (fun y => Loop.testBoth (F y)) x := by
  apply cd_mixed
  have d : ContDiffAt ℝ ∞ (Function.uncurry fun p : X × V 2 =>
      fun w => F p.1 ((0,p.2), (0,w))) ((x, 0),0) :=
    cdComp h (contDiffAt_fst.fst.prodMk
      ((contDiffAt_const.prodMk contDiffAt_fst.snd).prodMk
        (contDiffAt_const.prodMk contDiffAt_snd)))
  exact cd_mixed d

variable [Rig]

/-- Extension of the self kernel to both sides of zero delay. -/
def SelfKernel (a : Node) (S : Loop.Cross) :=
  ∀ᶠ p in 𝓝 (0,0), ContDiffAt ℝ ∞ S p ∧
    (p.2.1 < p.1.1 → S p = K (a.spot shell.i p.2) (a.spot shell.i p.1))

/-- Smallness for self-interaction. Factor covers strength variations. -/
def Mild (ε : ℝ) (a : Node) (g : ℝ) :=
  ∃ S : Loop.Cross, SelfKernel a S ∧
    ‖Loop.testBoth S * g‖ ≤ ε / 16384

lemma mild_near [OK] {a : Node} (ha : Admitted shell O a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (a,0), Mild ε p.1 p.2 := by
  obtain ⟨F,hF⟩ := OK.sound.extends_self ha
  let S : Node → Loop.Cross := fun b p => F (b,p.2,p.1)
  have j : ContDiffAt ℝ ∞ (Function.uncurry S) (a,0,0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffAt (a,0,0) (cdComp hF.self_of_nhds.1
      (contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst)))
  have sk : ∀ᶠ b in 𝓝 a, SelfKernel b (S b) := by
    obtain ⟨_, hu, _, hv, sub⟩ := mem_nhds_prod_iff.mp hF
    filter_upwards [hu] with b hb
    filter_upwards [(continuous_swap.tendsto (0,0)) hv] with p hp
    obtain ⟨d,e⟩ := sub (a := (b,p.2,p.1)) ⟨hb,hp⟩
    refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffAt p
      (f := fun p => F (b,p.2,p.1)) ?_, fun lt => congrArg Complex.ofReal (e lt)⟩
    exact cdComp d (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))
  have c : ContinuousAt (fun p : Node × ℝ => ‖Loop.testBoth (S p.1) * p.2‖) (a,0) :=
    (((smooth_testBoth j).continuousAt.comp_of_eq continuousAt_fst rfl).mul
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt).norm
  have lt : ‖Loop.testBoth (S a) * ((0 : ℝ) : ℂ)‖ < ε / 16384 := by
    rw [Complex.ofReal_zero, mul_zero, norm_zero]
    exact div_pos he (by norm_num)
  filter_upwards [continuousAt_fst.eventually sk, c.eventually (gt_mem_nhds lt)] with p hp b
  exact ⟨_,hp,le_of_lt b⟩

/-! ## Testing the scalar plant -/

lemma compact_disk (P : ℕ) : IsCompact {q | Disk P q} := by
  simpa only [closedBall, dist_zero_right, Disk] using
    (isCompact_closedBall (0:ℂ) (growth (2*γ) P))

omit [Rig] in
lemma error_factor {ε : ℝ} {y x : ℂ} (hp : 0 ≤ ε) (h : ‖y - x‖ ≤ ε * ‖x‖) :
    ∃ w : ℂ, ‖w - 1‖ ≤ ε ∧ y = w*x := by
  by_cases hx : x = 0
  · refine ⟨1, by simpa, ?_⟩
    simpa [hx] using h
  · refine ⟨y/x, ?_, (div_mul_cancel₀ y hx).symm⟩
    rw [div_sub_one hx, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr h

def seen (x : State) : V d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => look y x
    map_add' := fun y z => by simp [look_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c y => by simp [look_apply, mul_assoc, Finset.mul_sum]
  }

def carry (P : ℕ) (q : ℂ) : State →L[ℂ] State := q • act P

lemma carry_apply (P : ℕ) (q : ℂ) (s : State) : carry P q s = q • act P s := rfl

variable {I : Type} [Fintype I]

def level (P : ℕ) (q : ℂ) (a : I → Node)
    (s : State) (u : I → ℂ) (i : I) : ℂ :=
  readout P q a (carry P q s) u (a i)

def debt (P : ℕ) (q : ℂ) (a : I → Node) (s : State) (u : I → ℂ) :=
  s - carry P q s - ∑ i, u i • post (a i)

/-- At zero reciprocal parameter any diagonal loop works by causality. -/
lemma safe_zero [OK] {P : ℕ} {a : I → Node} (d : I → ℂ) (u : I → ℂ)
    (eu : ∀ i, u i = d i * readout P 0 a 0 u (a i)) : u = 0 := by
  refine funext fun i => ?_
  by_contra ne
  obtain ⟨j, nz, least⟩ := (Set.toFinite {j | u j ≠ 0}).exists_minimalFor
    (fun j => (a j).time) _ ⟨i,ne⟩
  apply nz
  rw [eu, readout, map_zero, zero_add, Finset.sum_eq_zero, mul_zero]
  intro k _
  by_cases z : u k = 0
  · rw [z, mul_zero]
  · have le : (a j).time ≤ (a k).time :=
      le_of_not_gt (fun lt => lt.not_ge (least z lt.le))
    rw [pass_zero, direct_zero le, Complex.ofReal_zero, zero_mul]

variable [OK] [Node.Theory] {b : Node}

lemma cd_spot (h : Admitted shell O b) :
    ∀ᶠ l in 𝓝 0, ContDiffAt ℝ ∞ (b.spot shell.i) l ∧ b.spot shell.i l ∈ O := by
  have rad0 : rad (0 : V 2) < 1 := by simp
  filter_upwards [((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (OK.dance.spot_mem h)),
    (continuous_fst.tendsto (0:Desk)).eventually h.good.axis,
    ((continuous_rad.comp continuous_snd).tendsto (0:Desk)).eventually (gt_mem_nhds rad0)]
    with l m hx hl
  exact ⟨cdComp (hx.cd_spot hl) (contDiffAt_const.prodMk contDiffAt_id), m⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Design
