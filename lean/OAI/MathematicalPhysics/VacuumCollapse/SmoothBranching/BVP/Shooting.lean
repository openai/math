module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Drift
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Shooting

Over a scalar corridor we get actual full orbits with prescribed mixed data.
We do shooting: the mixed projection along forward orbits is an injection
and immersion on the set of feasible initial points. The image is therefore
locally open provided feasibility doesn't run into the box walls.
Fixing the initial scalar in the corridor, we can thus continue from
zero transverse data out to the desired data. Indeed feasible orbits
are then automatically interior to the box.

Moreover, using Green estimates, we get the crucial high-order estimates
including transverse decay and endpoint agreement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick

section Shooting

variable {E : Type} [NormedAddCommGroup E]

private lemma orbit_compact [ProperSpace E] {g : E → E} {d : ℝ}
    (hg : ContinuousOn g (Metric.closedBall 0 d)) (n : ℕ) :
    IsCompact {x | ∀ i ≤ n, ‖g^[i] x‖ ≤ d} := by
  induction n with
  | zero =>
    simpa [Metric.closedBall] using isCompact_closedBall (0 : E) d
  | succ n ih =>
    have e : {x | ∀ i ≤ n+1, ‖g^[i] x‖ ≤ d} =
        Metric.closedBall 0 d ∩ g ⁻¹' {x | ∀ i ≤ n, ‖g^[i] x‖ ≤ d} := by
      ext x
      simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_preimage, mem_ofPred_eq]
      exact ⟨fun h => ⟨h 0 (Nat.zero_le _), fun i hi => h (i+1) (Nat.succ_le_succ hi)⟩,
        fun ⟨z,s⟩ i hi => by cases i; exact z; exact s _ (Nat.le_of_succ_le_succ hi)⟩
    rw [e]
    exact (isCompact_closedBall ..).of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed Metric.isClosed_closedBall ih.isClosed) inter_subset_left

variable [NormedSpace ℝ E] [CompleteSpace E]
variable {K V : Set E} {g : E → E} {z : E}

/-- Smooth solution at a datum. -/
def Solved (K : Set E) (g : E → E) (z : E) : Prop :=
  let h := Function.invFunOn g K
  ContDiffAt ℝ 8 h z ∧ ∀ᶠ w in 𝓝 z, h w ∈ K ∧ g (h w) = w

private lemma shooting (compact : IsCompact K)
    (reg : ∀ x ∈ K, ContDiffAt ℝ 8 g x ∧ (fderiv ℝ g x).IsInvertible)
    (inj : InjOn g K)
    (conn : IsPreconnected V) (seed : (V ∩ g '' K).Nonempty)
    (wall : ∀ x ∈ K, g x ∈ V → K ∈ 𝓝 x)
    (hz : z ∈ V) : Solved K g z := by
  have local_sol {y} (hy : y ∈ V) (h : y ∈ g '' K) :
      y ∈ interior (g '' K) ∧ Solved K g y := by
    obtain ⟨x,hx,rfl⟩ := h
    have nb := wall x hx hy
    obtain ⟨cd,L,e⟩ := reg x hx
    have d : HasFDerivAt g (L : E →L[ℝ] E) x := by
      rw [e]; exact (cd.differentiableAt (by decide)).hasFDerivAt
    have s := cd.hasStrictFDerivAt' d (by decide)
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_, ?_, ?_⟩
    · rw [← s.map_nhds_eq_of_equiv]; exact image_mem_map nb
    · exact (cd.to_localInverse d (by decide)).congr_of_eventuallyEq
        (s.localInverse_unique (mem_of_superset nb fun _ hx => inj.leftInvOn_invFunOn hx))
    · rw [← s.map_nhds_eq_of_equiv,eventually_map]
      filter_upwards [nb] with x hx
      rw [inj.leftInvOn_invFunOn hx]
      exact ⟨hx,rfl⟩
  have closed := (compact.image_of_continuousOn
    (show ContinuousOn g K from fun x hx => (reg x hx).1.continuousAt.continuousWithinAt)).isClosed
  obtain ⟨y,a,b⟩ := seed
  have sub := conn.subset_of_closure_inter_subset isOpen_interior ⟨y,a,(local_sol a b).1⟩
    (fun _ h => (local_sol h.2 (closure_minimal interior_subset closed h.1)).1)
  exact (local_sol hz (interior_subset (sub hz))).2

end Shooting

/-! ## Feasible initial points -/

section Flight
variable [Scale] [Rig] [Room] [Span]

def hop : Hy (ℕ → BP → BP) := fun i => F^[i]

omit [Room] [Span] in
lemma hop_next : Ev (∀ i u, hop (i+1) u = F (hop i u)) :=
  .of_forall fun _ _ => Function.iterate_succ_apply' ..

def feasible : Hy (Set BP) := {u | ∀ i ≤ n, ‖hop i u‖ ≤ R}

lemma feasible_compact : Ev (IsCompact feasible) := by
  have h : Ev (∀ x ∈ Metric.closedBall 0 R, ContinuousAt F x) := by
    rw [ev_forall]; intro x; rw [ev_imp]; intro hx
    exact ((plot_F (.one (hx.mono mem_closedBall_zero_iff.mp))).dif .refl).mono
      fun d => d.continuousAt
  let := FiniteDimensional.proper_real BP
  exact h.mono fun h => orbit_compact (fun x hx => (h x hx).continuousWithinAt) _

def send : Hy (BP → BP) := fun u => (u.1,(hop n u).2)

def Feasible (u : Hy BP) := Ev (u ∈ feasible)

variable {u v : Hy BP} {i : Hy ℕ}

namespace Feasible

lemma mem (h : Feasible u) : Ev (u ∈ feasible) := h

lemma bounds (h : Feasible u) (hi : Ix i) : In 1 (hop i u) :=
  .one (filter_all _ => (¡h.mem) i ¡hi.ev)

lemma stay (h : Feasible u) : Stay (fun i => hop i u) where
  bounds := h.bounds
  kick _ := .eq (hop_next.mono fun g => g ..)

lemma cd (h : Feasible u) (hi : Ix i) : Ev (ContDiffAt ℝ 8 (hop i) u) := by
  refine hi.induct (fun i => ContDiffAt ℝ 8 (hop i) u) (.of_forall contDiffAt_id) ?_
  intro j hj ih
  filter_upwards [ih,hop_next,((plot_F (h.bounds hj.here)).jet .refl).cd] with _ g e d
  rw [funext (e j)]
  exact d.comp _ g

lemma diff (h : Feasible u) (hi : Ix i) : Ev (DifferentiableAt ℝ (hop i) u) :=
  (h.cd hi).mono fun d => d.differentiableAt (by decide)

lemma inj (hu : Feasible u) (hv : Feasible v) (g : Ev (send u = send v)) : Ev (u = v) :=
  (hu.stay.compare hv.stay (a := 0)
    (Gap.eq g).fst (Gap.eq g).snd
    (fun _ _ => .eq (hop_next.mono fun t => t ..))
    (fun _ _ => .eq (hop_next.mono fun t => t ..)) .zero).exact_of_zero

lemma send_cd (h : Feasible u) : Ev (ContDiffAt ℝ 8 send u) :=
  (h.cd .last).mono fun d => contDiffAt_id.fst.prodMk d.snd

lemma send_inv (h : Feasible u) : Ev ((fderiv ℝ send u).IsInvertible) := by
  have g : Ev (∀ v, fderiv ℝ send u v = 0 → v = 0) := by
    rw [ev_forall]; intro v; rw [ev_imp]; intro eq
    let w : Hy (ℕ → BP) := fun i => fderiv ℝ (hop i) u v
    have w0 : Ev (w 0 = v) := .of_forall (by intro; simp [w, hop])
    have e : Ev (((w 0).1,(w n).2) = 0) := by
      filter_upwards [eq,h.diff .last,w0] with _ g d e
      rw [e]
      have d' : HasFDerivAt send _ u := (hasFDerivAt_id u).fst.prodMk d.hasFDerivAt.snd
      rw [d'.fderiv] at g
      exact g
    have b : ‖((w 0).1,(w n).2)‖ ≲[poly] 0 := by vgrow [e]
    have bound := h.stay.linear (a := 0) w (by vgrow [b]) (by vgrow [b]) (fun i hi => by
      have t : Ev (w (i+1) = fderiv ℝ F (hop i u) (w i)) := by
        filter_upwards [hop_next,h.diff hi.here,(plot_F (h.bounds hi.here)).dif .refl] with _ e d k
        have g : hop (i+1) = F ∘ hop i := funext (e i)
        unfold w
        rw [g,fderiv_comp u k d]; rfl
      exact (Gap.eq (c := loss 0) t).bound) .zero
    have h0 : Ev (‖v‖ = 0) := by vgrow [w0,bound]
    exact h0.mono norm_eq_zero.mp
  exact g.mono fun h => inv_inj rfl ((injective_iff_map_eq_zero _).mpr h)

omit [Room] [Span] in
private lemma exact_step (i : Hy ℕ) (u : Hy BP) :
    Ev (‖hop (i+1) u - F (hop i u)‖ ≤ (1 - σ) * 0) :=
  hop_next.mono fun e => by rw [e,sub_self,norm_zero,mul_zero]

lemma p (h : Feasible u) (hi : Ix i) :
    Ev (‖(hop i u).1.2‖ ≤ σ^i * ‖(send u).1.2‖) :=
  (h.stay.forward (fun i _ => exact_step i u) (.of_forall le_rfl) hi).mono
    fun g => by rw [add_zero] at g; exact g

lemma q (h : Feasible u) (hi : Ix i) :
    Ev (‖(hop i u).2‖ ≤ σ^(n-i) * ‖(send u).2‖) :=
  (h.stay.backward (fun i _ => exact_step i u) (.of_forall le_rfl) hi).mono
    fun g => by rw [add_zero] at g; exact g

end Feasible

lemma send_inj : Ev (InjOn send feasible) := by
  change Ev (∀ u ∈ feasible, ∀ v ∈ feasible, send u = send v → u = v)
  rw [ev_forall]; intro u; rw [ev_imp]; intro hu
  rw [ev_forall]; intro v; rw [ev_imp]; intro hv
  exact ev_imp.mpr (Feasible.inj hu hv)

lemma send_reg : Ev (∀ u ∈ feasible, ContDiffAt ℝ 8 send u ∧ (fderiv ℝ send u).IsInvertible) := by
  rw [ev_forall]; intro u; rw [ev_imp]; intro hu
  exact ev_and.mpr ⟨Feasible.send_cd hu,Feasible.send_inv hu⟩

/-! ## Shooting on scalar corridors -/

/-- Mixed data: initial scalar and p; final q. -/
structure Launch (z : Hy BP) : Prop where
  inBox : In (1/2) z
  path {i : Hy ℕ} : Ix i → In (1/2) (A i z.1.1)

variable {a b : Hy ℝ} {z : Hy BP}

lemma Board.launch (h : Board a b) (hz : In (1/2) z) (e : z.1.1 ≈₀ a) :
    Launch z :=
  ⟨hz, h.bounds e⟩

lemma Launch.anchored (h : Launch z) : Anchored z.1.1 :=
  fun _ hi => (h.path hi).widen 2

lemma Feasible.margin (hu : Feasible u) (h : Launch z) (e : Ev (send u = z)) (hi : Ix i) :
    In (3/4) (hop i u) := by
  have d : (hop i u).1.1 ≈₀ A i z.1.1 :=
    (hu.stay.close hi).light.symm.via (e.mono (fun g => by rw [← g]; rfl))
  have ax := (h.path hi).halo (3/4) d
  unfold In
  filter_upwards [ax.ev,h.inBox.fst.snd.ev,h.inBox.snd.ev,R_pos,e,
    hu.p hi, hu.q hi, σ_pow i, σ_pow (n-i)] with _ ax b c r e p q s t
  rw [e] at p q
  refine max_le (max_le ax ?_) ?_
  · rarith [r,b,p,s.2 * norm_nonneg z.1.2]
  · rarith [r,c,q,t.2 * norm_nonneg z.2]

lemma Feasible.inside (hu : Feasible u) (h : Launch (send u)) (hi : Ix i) :
    Ev (‖hop i u‖ < R) :=
  filter_all _ => by rarith [¡((hu.margin h (.of_forall rfl) hi).ev), ¡R_pos]

lemma Feasible.nhds (hu : Feasible u) (h : Launch (send u)) :
    Ev (feasible ∈ 𝓝 u) := by
  have g : Ev (∀ i ≤ n, ∀ᶠ v in 𝓝 u, ‖hop i v‖ ≤ R) := Ix.all fun i hi =>
    filter_all _ => (¡(hu.diff hi)).continuousAt.norm.eventually
      (ge_mem_nhds ¡(hu.inside h hi))
  exact g.mono fun g => (eventually_all_finite (finite_Iic n)).mpr g

lemma Anchored.hop_axis (h : Anchored a) (hi : Ix i) :
    Ev (hop i (axis a) = axis (A i a)) := by
  refine hi.induct (fun i => hop i (axis a) = axis (A i a)) (.of_forall rfl) ?_
  intro j hj ih
  exact filter_all _ => by
    rw [¡hop_next,¡A_next,¡ih]
    exact ¡(axis_step (h hj.here))

namespace Launch

lemma seed (h : Launch z) : Ev (axis z.1.1 ∈ send '' feasible) := by
  have g : Feasible (axis z.1.1) := Ix.all fun i hi =>
    filter_all _ => by
      rw [¡(h.anchored.hop_axis hi)]
      exact ¡((h.path hi).axis.widen 1).bound
  filter_upwards [g.mem,h.anchored.hop_axis .last] with _ g e
  exact ⟨_, g, by unfold send; rw [e]; rfl⟩

lemma solved (h : Launch z) : Ev (Solved feasible send z) := by
  let V : Hy (Set BP) := Metric.closedBall 0 (1/2 * R) ∩ (ax ⁻¹' {z.1.1})
  have wall : Ev (∀ u ∈ feasible, send u ∈ V → feasible ∈ 𝓝 u) := by
    rw [ev_forall]; intro u; rw [ev_imp]; intro hu
    rw [ev_imp]; intro g
    refine Feasible.nhds hu ⟨g.mono fun e => mem_closedBall_zero_iff.mp e.1, ?_⟩
    intro i hi
    unfold In
    filter_upwards [g,(h.path hi).ev] with _ e t
    rwa [show (send u).1.1 = z.1.1 from e.2]
  filter_upwards [wall,feasible_compact,send_reg,send_inj,h.seed,h.inBox.fst.fst.axis.ev,h.inBox.ev]
    with _ w c d i s t b
  have v : Convex ℝ V :=
    (convex_closedBall ..).inter ((convex_singleton _).linear_preimage ax.toLinearMap)
  exact shooting c d i v.isPreconnected ⟨_,⟨mem_closedBall_zero_iff.mpr t,rfl⟩,s⟩ w
    ⟨mem_closedBall_zero_iff.mpr b,rfl⟩

end Launch

/-! ## The mixed solution -/

def start : Hy (BP → BP) := Function.invFunOn send feasible

def X : Hy (ℕ → BP → BP) := fun i z => hop i (start z)

lemma X_next : Ev (∀ i z, X (i+1) z = F (X i z)) :=
  hop_next.mono fun g i z => g i (start z)

lemma X_step (i : Hy ℕ) (z : Hy BP) : Ev (X (i+1) z = F (X i z)) :=
  X_next.mono fun g => g i z

namespace Launch

lemma good (h : Launch z) : Feasible (start z) :=
  h.solved.mono fun g => g.2.self_of_nhds.1

lemma germ (h : Launch z) :
    Ev (∀ᶠ w in 𝓝 z, ((X 0 w).1,(X n w).2) = w) :=
  h.solved.mono fun g => g.2.mono fun _ h => h.2

lemma left_germ (h : Launch z) :
    Ev (∀ᶠ w in 𝓝 z, (X 0 w).1 = w.1) :=
  h.germ.mono fun g => g.mono fun _ h => by have e := congrArg Prod.fst h; exact e

lemma right_germ (h : Launch z) :
    Ev (∀ᶠ w in 𝓝 z, (X n w).2 = w.2) :=
  h.germ.mono fun g => g.mono fun _ h => by have e := congrArg Prod.snd h; exact e

lemma send_start (h : Launch z) : Ev (send (start z) = z) :=
  h.germ.mono fun g => g.self_of_nhds

lemma left (h : Launch z) : Ev ((X 0 z).1 = z.1) :=
  h.left_germ.mono fun g => g.self_of_nhds

lemma right (h : Launch z) : Ev ((X n z).2 = z.2) :=
  h.right_germ.mono fun g => g.self_of_nhds

lemma stay (h : Launch z) : Stay (fun i => X i z) :=
  h.good.stay

lemma margin (h : Launch z) (hi : Ix i) : In (3/4) (X i z) :=
  h.good.margin h h.send_start hi

lemma bounds (h : Launch z) (hi : Ix i) : In 1 (X i z) :=
  h.stay.bounds hi

lemma cd (h : Launch z) (hi : Ix i) : Ev (ContDiffAt ℝ 8 (X i) z) :=
  filter_all _ => (¡(h.good.cd hi)).comp z (¡h.solved).1

lemma diff (h : Launch z) (hi : Ix i) : Ev (DifferentiableAt ℝ (X i) z) :=
  (h.cd hi).mono fun d => d.differentiableAt (by decide)

lemma p (h : Launch z) (hi : Ix i) : ‖(X i z).1.2‖ ≲[Y] σ^i := by
  have e : Ev (‖(X i z).1.2‖ ≤ σ^i * ‖z.1.2‖) := by
    filter_upwards [h.good.p hi,h.send_start] with _ p e; rw [e] at p; exact p
  ugrow [e,h.inBox.fst.snd.lim.bound]

lemma q (h : Launch z) (hi : Ix i) : ‖(X i z).2‖ ≲[Y] σ^(n-i) := by
  have e : Ev (‖(X i z).2‖ ≤ σ^(n-i) * ‖z.2‖) := by
    filter_upwards [h.good.q hi,h.send_start] with _ p e; rw [e] at p; exact p
  ugrow [e,h.inBox.snd.lim.bound]

lemma q_floor (h : Launch z) (hi : Ix i) :
    Ev (τ^(n-i) * ‖z.2‖ ≤ ‖(X i z).2‖) := by
  refine hi.reverse (fun i => τ^(n-i) * ‖z.2‖ ≤ ‖(X i z).2‖)
    (h.right.mono fun g => by rw [Nat.sub_self,pow_zero,one_mul,g]) ?_
  intro j hj ih
  filter_upwards [q_expands (h.bounds hj.here),X_step j z,hj.sub,τ_clear.pos,ih] with _ g e s p k
  rw [s,pow_succ']
  rw [e] at k
  rarith [p*k,g.2]

lemma compare (h : Launch z) {x : Hy (ℕ → BP)} (hx : Stay x)
    (data : Gap (loss a) ((x 0).1,(x n).2) z)
    (kick : ∀ i : Hy ℕ, Pre i → Gap (loss a) (x (i+1)) (F (x i))) (hi : Ix i) :
    Gap (loss a) (x i) (X i z) := by
  apply Stay.compare hx h.stay (hi := hi)
  · exact data.fst.via (h.left.mono Eq.symm)
  · exact data.snd.via (h.right.mono Eq.symm)
  · exact kick
  · exact fun i _ => .eq (X_step i z)

end Launch

end Flight

/-! ## Higher derivatives

We isolate a principle of bootstrapping a Green estimate for sequences
to one for sequences of jets. Start in the linear setting with coefficients
depending on parameters. Induct on order: the differentiated recurrence
has the same coefficients and an inhomogeneous term controlled in one fewer
order (using the induction hypothesis for the original recurrence). The
nonlinear setting follows as the differentiated recurrence is linear.
-/

open ContinuousLinearMap

variable {E G H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
variable {k : ℕ} {x : Hy E}

section Direction

private def along (v : E) (g : E → G) : E → G := fun x => fderiv ℝ g x v

variable {g : Hy (E → G)} {b : Budget} {a : Hy ℝ}

def Reg (k : ℕ) (g : Hy (E → G)) (x : Hy E) := Ev (ContDiffAt ℝ k g x)

namespace Reg

lemma cd (h : Reg k g x) : Ev (ContDiffAt ℝ k g x) := h

lemma lower (h : Reg (k+1) g x) : Reg k g x :=
  h.cd.mono fun d => d.of_le (by exact_mod_cast k.le_succ)

lemma dif (h : Reg (k+1) g x) :
    Ev (∀ᶠ y in 𝓝 x, HasFDerivAt g (fderiv ℝ g y) y) :=
  h.cd.mono fun d => (d.eventually (by simp)).mono fun _ d =>
    (d.differentiableAt (by exact_mod_cast k.succ_ne_zero)).hasFDerivAt

private lemma along (h : Reg (k+1) g x) (v : E) : Reg k (along v g) x :=
  h.cd.mono fun d => (apply ℝ G v).contDiff.contDiffAt.comp x (d.fderiv_right (by simp))

end Reg

private lemma jet_along (v : E) (h : JetAt b (k+1) a g x) :
    JetAt b k a (along v g) x :=
  h.fderiv.map (apply ℝ G v)

private lemma jet_edge (v : E) (d : Reg (k+1) g x) {L : G →L[ℝ] H}
    (h : JetAt b (k+1) a (fun y => L (g y)) x) :
    JetAt b k a (fun y => L (along v g y)) x :=
  (jet_along v h).congr (d.dif.mono fun hd => hd.mono fun y hy =>
    DFunLike.congr_fun (L.hasFDerivAt.comp y hy).fderiv.symm v)

private lemma jet_succ [FiniteDimensional ℝ E] (d : Reg (k+1) g x)
    (val : ‖g x‖ ≲[b] a)
    (h : ∀ v : E, JetAt b k a (along v g) x) :
    JetAt b (k+1) a g x := by
  refine JetAt.of_hasFDerivAt ?_ val d.dif
  let B := Module.finBasis ℝ E
  let L := fun i => smulRightL ℝ E G (B.coord i).toContinuousLinearMap
  have e : JetAt b k a (fun y => ∑ i, L i (along (B i) g y)) x :=
    JetAt.sum fun i _ => (h (B i)).map (L i)
  apply e.congr
  exact filter_all _ => .of_forall fun y => by
    ext v
    rw [sum_apply]
    have t := congrArg (fderiv ℝ g y) (B.sum_repr v)
    simp only [map_sum,map_smul] at t
    exact t.symm

end Direction

variable [Span] {i : Hy ℕ} {l : G →L[ℝ] H} {r : G →L[ℝ] K}
variable {w : Hy (ℕ → ℝ)}

/-- A Green estimate at weights w on every state; for errors we take
the weight at the beginning of the step. -/
def Green (w : Hy (ℕ → ℝ)) (l : G →L[ℝ] H) (r : G →L[ℝ] K) (M : Hy (ℕ → G →L[ℝ] G)) :=
  ∀ v : Hy (ℕ → G), ‖l (v 0)‖ ≲[poly] w 0 → ‖r (v n)‖ ≲[poly] w n →
  (∀ i : Hy ℕ, Pre i → ‖v (i+1) - M i (v i)‖ ≲[poly] w i) →
  ∀ i : Hy ℕ, Ix i → ‖v i‖ ≲[poly] w i

omit [Span] in
lemma lower {b : Budget} {g : Hy (E → G)} {a : Hy ℝ} (h : JetAt b (k+1) a g x) :
    JetAt b k a g x :=
  h.of_le (.of_forall k.le_succ)

lemma linear_jet [FiniteDimensional ℝ E]
    {M : Hy (ℕ → E → G →L[ℝ] G)} (green : Green w l r (fun i => M i x))
    (step : ∀ i : Hy ℕ, Pre i → JetAt poly k 1 (M i) x)
    (u : Hy (ℕ → E → G)) (reg : ∀ i : Hy ℕ, Ix i → Reg k (u i) x)
    (left : JetAt poly k (w 0) (fun y => l (u 0 y)) x)
    (right : JetAt poly k (w n) (fun y => r (u n y)) x)
    (err : ∀ i : Hy ℕ, Pre i →
      JetAt poly k (w i) (fun y => u (i+1) y - M i y (u i y)) x)
    (hi : Ix i) : JetAt poly k (w i) (u i) x := by
  induction k generalizing i u with
  | zero =>
    exact JetAt.of_order_zero (reg i hi).cd
      (green (fun i => u i x) left.val right.val (fun i h => (err i h).val) i hi)
  | succ k ih =>
    have step' := fun i h => lower (step i h)
    have low (i : Hy ℕ) (hi : Ix i) : JetAt poly k (w i) (u i) x :=
      ih step' u (fun i h => (reg i h).lower) (lower left) (lower right) (fun i h => lower (err i h)) hi
    refine jet_succ (reg i hi) (low i hi).val fun v => ?_
    refine ih step' (fun i => along v (u i)) (fun i h => (reg i h).along v)
      (jet_edge v (reg _ .zero) left) (jet_edge v (reg _ .last) right) ?_ hi
    intro j hj
    have prod := (jet_along v (step j hj)).clm_apply (low j hj.here) (.const k)
    simp only [one_mul] at prod
    refine ((jet_along v (err j hj)).add prod).congr ?_
    have regM : Reg (k+1) (M j) x := (step j hj).cd
    filter_upwards [(reg j hj.here).dif,(reg _ hj.next).dif,regM.dif] with _ a b c
    filter_upwards [a,b,c] with y a b c
    unfold along
    rw [(b.fun_sub (c.clm_apply a)).fderiv, sub_apply, add_apply, ← sub_sub, flip_apply, sub_add_cancel]
    rfl

lemma nonlinear_jet [FiniteDimensional ℝ E]
    (g : Hy (G → G)) (u : Hy (ℕ → E → G))
    (reg : ∀ i : Hy ℕ, Ix i → Reg k (u i) x)
    (val : ∀ i : Hy ℕ, Ix i → ‖u i x‖ ≲[poly] 1)
    (step : ∀ i : Hy ℕ, Pre i → JetAt poly k 1 g (u i x))
    (eq : ∀ i : Hy ℕ, Pre i → Ev (u (i+1) = g ∘ u i))
    (green : Green (fun _ => 1) l r (fun i => fderiv ℝ g (u i x)))
    (left : JetAt poly k 1 (fun y => l (u 0 y)) x)
    (right : JetAt poly k 1 (fun y => r (u n y)) x)
    (hi : Ix i) : JetAt poly k 1 (u i) x := by
  induction k generalizing i with
  | zero => exact JetAt.of_order_zero (reg i hi).cd (val i hi)
  | succ k ih =>
    have low (i : Hy ℕ) (hi : Ix i) : JetAt poly k 1 (u i) x :=
      ih (fun i h => (reg i h).lower) (fun i h => lower (step i h)) (lower left) (lower right) hi
    refine jet_succ (reg i hi) (val i hi) fun v => ?_
    refine linear_jet (M := fun i y => fderiv ℝ g (u i y)) green
      (fun i h => (low i h.here).comp_left (step i h).fderiv (.const _))
      (fun i => along v (u i)) (fun i h => (reg i h).along v)
      (jet_edge v (reg _ .zero) left) (jet_edge v (reg _ .last) right) ?_ hi
    intro j hj
    apply JetAt.zero.congr
    have d : Reg (k+1) g (u j x) := (step j hj).cd
    filter_upwards [eq j hj,d.dif,(reg j hj.here).dif] with _ e a b
    filter_upwards [b.self_of_nhds.continuousAt.eventually a,b] with y a b
    rw [e]
    exact sub_eq_zero.mpr (DFunLike.congr_fun (a.comp y b).fderiv v)

lemma gronwall_green {M : Hy (ℕ → G →L[ℝ] G)} {c : Hy (ℕ → ℝ)}
    (hc : Mass logn c) (hM : ∀ i : Hy ℕ, Pre i → Ev (‖M i‖ ≤ 1 + c i)) (a : Hy ℝ) :
    Green (fun _ => a) (.id ℝ G) (0 : G →L[ℝ] ℝ) M := by
  intro v left _ err i hi
  change ‖v 0‖ ≲[poly] a at left
  obtain ⟨j,hj,e⟩ := gronwall hc (fun i => ‖v i‖) (fun i => ‖v (i+1) - M i (v i)‖)
    (fun _ _ => .of_forall (norm_nonneg _)) (fun i h => (hM i h).mono fun t => by
      rarith [norm_sub_norm_le (v (i+1)) (M i (v i)),(M i).le_opNorm (v i),t * norm_nonneg (v i)]) hi
  ugrow [left,e,err j hj]

lemma Ix.cast_bound (hi : Ix i) : Nat.cast i ≲[poly] 1 := by
  have e : Ev (0 ≤ (i:ℝ) ∧ (i:ℝ) ≤ n) := hi.ev.mono fun e => ⟨by positivity, by exact_mod_cast e⟩
  ugrow [e,n_poly]

variable [Scale] [Rig]

lemma p_green {M : Hy (ℕ → G →L[ℝ] G)} (hM : ∀ i : Hy ℕ, Pre i → Ev (‖M i‖ ≤ σ)) :
    Green (fun i => σ^i) (.id ℝ G) (0 : G →L[ℝ] ℝ) M := by
  intro v left _ err i hi
  change ‖v 0‖ ≲[poly] σ^0 at left
  simp only [pow_zero] at left
  have next (j : Hy ℕ) (hj : Pre j) : ‖v (j+1)-M j (v j)‖ ≲[poly] σ^(j+1) := by
    simp only [pow_succ]; ugrow [err j hj, pay, σ_clear.unit]
  obtain ⟨c,hc,-,e⟩ := poly.uniform (fun i => i < n) (fun i => ‖v (i+1)-M i (v i)‖)
    (fun i => σ^(i+1)) next
  have hv : Ev (‖v i‖ ≤ (‖v 0‖ + i*c) * σ^i) := by
    refine hi.induct (fun i => ‖v i‖ ≤ (‖v 0‖ + i*c) * σ^i)
      (filter_all _ => by simp) ?_
    intro j hj ih
    filter_upwards [e,hj.ev,hM j hj,σ_pos,ih] with _ e h m p ih
    have t := e _ h
    rw [abs_norm,abs_of_pos (pow_pos p _),pow_succ] at t
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    rarith [norm_sub_norm_le (v (j+1)) (M j (v j)),(M j).le_opNorm (v j),
      m * norm_nonneg (v j),t,p * ih]
  ugrow [hv,hc,left,hi.cast_bound]

lemma q_green {M : Hy (ℕ → G →L[ℝ] G)}
    (hM : ∀ i : Hy ℕ, Pre i → Ev (∀ z, ‖z‖ ≤ σ * ‖M i z‖)) :
    Green (fun i => σ^(n-i)) (0 : G →L[ℝ] ℝ) (.id ℝ G) M := by
  intro v _ right err i hi
  change ‖v n‖ ≲[poly] σ^(n-n) at right
  simp only [Nat.sub_self,pow_zero] at right
  obtain ⟨c,hc,-,e⟩ := poly.uniform (fun i => i < n) (fun i => ‖v (i+1)-M i (v i)‖)
    (fun i => σ^(n-i)) err
  have hv : Ev (‖v i‖ ≤ (‖v n‖ + (n-i:ℝ)*c) * σ^(n-i)) := by
    refine hi.reverse (fun i => ‖v i‖ ≤ (‖v n‖ + (n-i:ℝ)*c) * σ^(n-i))
      (filter_all _ => by simp) ?_
    intro j hj ih
    filter_upwards [e,hj.ev,hM j hj,σ_pos,ih,hj.sub,σ_lt] with _ e h m s ih sub less
    have t := e _ h
    rw [abs_norm,abs_of_pos (pow_pos s _),sub,pow_succ] at t
    rw [Nat.cast_add,Nat.cast_one] at ih
    rw [sub,pow_succ]
    rarith [(norm_gain (v (j+1)) (M j (v j))).2 * s,m (v j),t,s * ih,
      less * norm_nonneg (v (j+1)-M j (v j))]
  ugrow [hv,hc,right,hi.cast_bound,n_poly]

/-! ## Application of the jet principle -/

variable [Room] {a : Hy ℝ} {z : Hy BP}

omit [Span] in
lemma df_norm (ha : In 2 a) :
    Ev (‖fderiv ℝ f a‖ ≤ 1 + deviation (axis a,axis a)) := by
  filter_upwards [(plot_F ha.axis).dif .refl,link_norm ha ha] with _ d h
  have g : HasFDerivAt f _ a :=
    ax.hasFDerivAt.comp a (d.hasFDerivAt.comp (f := axisL) a axisL.hasFDerivAt)
  rw [g.fderiv]
  simpa only [link,T,chord_diag] using h

lemma Anchored.jet (h : Anchored a) (hi : Ix i) : JetAt poly 8 1 (A i) a := by
  have hc := h.drift.mass.dev_axis h.drift.mass
    (fun i hi => ((h hi.here).pair (h hi.here)).widen 8)
  have green : Green (fun _ => 1) (.id ℝ ℝ) (0 : ℝ →L[ℝ] ℝ) (fun i => fderiv ℝ f (A i a)) :=
    gronwall_green (M := fun i => fderiv ℝ f (A i a)) hc (fun _ hi => df_norm (h hi.here)) 1
  have initial : JetAt poly 8 1 (fun y => ContinuousLinearMap.id ℝ ℝ (A 0 y)) a :=
    JetAt.id (h.init.lim.bound.mono pay)
  exact nonlinear_jet (l := .id ℝ ℝ) (r := (0 : ℝ →L[ℝ] ℝ)) (x := a) (k := 8) f A
    (fun _ hi => h.cd hi)
    (fun _ hi => (h hi).lim.bound.mono pay)
    (fun _ hi => ((plot_f (h hi.here)).jet .refl).mono_budget pay)
    (fun i _ => A_next.mono fun e => funext (e i))
    green initial .zero hi

namespace Launch

lemma jet (h : Launch z) (hi : Ix i) : JetAt poly 8 1 (X i) z := by
  have green : Green (fun _ => 1) (.fst ..) (.snd ..) (fun i => fderiv ℝ F (X i z)) :=
    fun v l r err _ => h.stay.linear v l r err
  have g := JetAt.id (k := 8) (h.inBox.lim.bound.mono pay)
  exact nonlinear_jet F X (fun _ hi => h.cd hi)
    (fun _ hi => (h.bounds hi).lim.bound.mono pay)
    (fun _ hi => (jet_F (h.bounds hi.here)).mono_budget pay)
    (fun i _ => X_next.mono fun e => funext (e i)) green
    (g.fst.congr h.left_germ) (g.snd.congr h.right_germ) hi

lemma jet_p (h : Launch z) (hi : Ix i) :
    JetAt poly 7 (σ^i) (fun w => (X i w).1.2) z := by
  refine linear_jet (M := fun i w => P (X i w))
    (p_green (fun i hi => P_norm (h.bounds hi.here)))
    (fun i hi => (lower (h.jet hi.here)).comp_left
      ((jet_P (h.bounds hi.here)).mono_budget pay) (.const _))
    (fun i w => (X i w).1.2) (fun _ hi => (lower (h.jet hi)).fst.snd.cd)
    ((lower (h.jet .zero)).fst.snd.mono (by simp only [pow_zero]; exact .refl _)) .zero ?_ hi
  intro j hj
  apply JetAt.zero.congr
  have g : Ev (∀ᶠ u in 𝓝 (X j z), (F u).1.2 = P u u.1.2) :=
    Gap.nhds fun u e => step_p ((h.bounds hj.here).halo 2 e)
  filter_upwards [g,h.diff hj.here,X_next] with _ g d e
  exact (d.continuousAt.eventually g).mono fun w t => by dsimp only; rw [e,t,sub_self]

lemma jet_q (h : Launch z) (hi : Ix i) :
    JetAt poly 7 (σ^(n-i)) (fun w => (X i w).2) z := by
  refine linear_jet (M := fun i w => Q (X i w))
    (q_green (fun i hi => (Q_norm (h.bounds hi.here)).mono fun g v => (g v).1))
    (fun i hi => (lower (h.jet hi.here)).comp_left
      ((jet_Q (h.bounds hi.here)).mono_budget pay) (.const _))
    (fun i w => (X i w).2) (fun _ hi => (lower (h.jet hi)).snd.cd)
    .zero ((lower (h.jet .last)).snd.mono (by simp only [Nat.sub_self,pow_zero]; exact .refl _))
    ?_ hi
  intro j hj
  apply JetAt.zero.congr
  have g : Ev (∀ᶠ u in 𝓝 (X j z), (F u).2 = Q u u.2) :=
    Gap.nhds fun u e => step_q ((h.bounds hj.here).halo 2 e)
  filter_upwards [g,h.diff hj.here,X_next] with _ g d e
  exact (d.continuousAt.eventually g).mono fun w t => by dsimp only; rw [e,t,sub_self]

lemma jet_ax (h : Launch z) (hi : Ix i) :
    JetAt poly 8 1 (fun w => A i w.1.1) z :=
  (JetAt.id (k := 8) (h.inBox.lim.bound.mono pay)).fst.fst.comp_left (h.anchored.jet hi) (.const _)

lemma jet_mist_action (h : Launch z) (hi : Ix i) :
    JetAt poly 6 S (fun w => mist (X i w) (X i w).2 (X i w).1.2) z := by
  have m := (lower (lower (h.jet hi))).comp_left ((jet_mist (h.bounds hi)).mono_budget pay) (.const _)
  exact ((m.clm_apply (lower (h.jet_q hi)) (.const _)).clm_apply
    (lower (h.jet_p hi)) (.const _)).mono (by ugrow [S_split hi])

lemma jet_slip (h : Launch z) (hi : Ix i) :
    JetAt poly 6 S (fun w => (X i w).1.1 - A i w.1.1) z := by
  let M : Hy (ℕ → BP → ℝ →L[ℝ] ℝ) := fun i w => link ((X i w).1.1,A i w.1.1)
  have box (i : Hy ℕ) (hi : Ix i) : In 2 ((X i z).1.1,A i z.1.1) :=
    ((h.bounds hi).fst.fst.widen 2).pair (h.anchored hi)
  have cost := h.stay.drift.mass.dev_axis h.anchored.drift.mass
    (fun i hi => (box i hi.here).widen 8)
  have green := gronwall_green (M := fun i => M i z) cost (fun i hi =>
    link_norm (box i hi.here).fst (box i hi.here).snd) S
  refine linear_jet (M := M) (w := fun _ => S) (l := .id ℝ ℝ) (r := (0 : ℝ →L[ℝ] ℝ)) green
    (fun i hi => lower ((lower ((h.jet hi.here).fst.fst.prodMk (h.jet_ax hi.here))).comp_left
      ((jet_link (box i hi.here)).mono_budget pay) (.const _)))
    (fun i w => (X i w).1.1 - A i w.1.1)
    (fun _ hi => (lower (lower ((h.jet hi).fst.fst.sub (h.jet_ax hi)))).cd)
    ?_ .zero ?_ hi
  · apply JetAt.zero.congr
    exact h.left_germ.mono fun g => g.mono fun w e =>
      sub_eq_zero.mpr (show (X 0 w).1.1 = w.1.1 by rw [e])
  intro j hj
  apply (h.jet_mist_action hj.here).congr
  have g : Ev (∀ᶠ p : BP × ℝ in 𝓝 (X j z,A j z.1.1),
      (F p.1).1.1 - f p.2 - link (p.1.1.1,p.2) (p.1.1.1-p.2) =
        mist p.1 p.1.2 p.1.1.2) := by
    apply Gap.nhds
    intro p e
    have l := (h.bounds hj.here).halo 4 e.fst
    have r := (h.anchored hj.here).halo 4 e.snd
    exact filter_all _ => by rw [¡(step_a l), ← ¡(link_gap l.fst.fst r)]; rarith
  filter_upwards [g,((h.jet hj.here).prodMk (h.jet_ax hj.here)).cd, X_next,A_next] with _ g d e t
  exact (d.continuousAt.eventually g).mono fun w hw => by
    dsimp only
    rw [e,t]
    exact hw

end Launch

/-! ## Endpoints

The jets agree to exponential precision with ideal endpoints on
the wings. Only polynomial bounds for the ideal exiting endpoint
jets in general, but when we reach an outgoing peeling region
the map is bounded smoothly even at budget Y, by using both clocks. -/

def incoming : BP → BP := dropQ

def outgoing : Hy (BP → BP) := fun z => bp (A n z.1.1) 0 z.2

namespace Launch

lemma jet_entry (h : Launch z) :
    JetAt poly 6 S (fun w => X 0 w - incoming w) z := by
  have q : JetAt poly 6 S (fun w => (X 0 w).2) z := by
    simpa only [Nat.sub_zero,S] using lower (h.jet_q .zero)
  exact (q.map qiL).congr (h.left_germ.mono fun g => g.mono fun w e => by
    have k : incoming w = dropQ (X 0 w) := Prod.ext e.symm rfl
    dsimp only
    rw [k,dropQ_sub])

lemma jet_exit (h : Launch z) :
    JetAt poly 6 S (fun w => X n w - outgoing w) z :=
  (((h.jet_slip .last).prodMk (lower (h.jet_p .last))).prodMk
    (JetAt.zero (F := Side))).congr (h.right_germ.mono fun g => g.mono fun w e => by
      change (((X n w).1.1-A n w.1.1,(X n w).1.2-0),(X n w).2-w.2) = _
      rw [sub_zero,e,sub_self])

lemma entry (h : Launch z) : X 0 z ≈₀ incoming z :=
  Gap.halo (g := pay) h.jet_entry.val S_tiny

lemma exit (h : Launch z) : X n z ≈₀ outgoing z :=
  Gap.halo (g := pay) h.jet_exit.val S_tiny

end Launch

/-! ### Far to far -/

omit [Span] in
lemma θ_chart {s : End} (ha : In 2 a) (far : Far s a) :
    Chart 8 a (θ s) (θ s a) where
  toPlot := plot_θ ha far
  enough := by decide
  limSource := ha.lim
  dim := rfl
  reflect hx hy e := θ_reflect s (ha.halo 4 hx) (ha.halo 4 hy) e

variable {b : Hy ℝ}

namespace Board

lemma arrive_clock (h : Board a b) {x : Hy ℝ} (hx : x ≈₀ a) :
    Ev (θ .unstable (A n x) =
      θ .stable x - θ .stable a + θ .unstable (A n a)) := by
  filter_upwards [(h.anchored hx).clock .last .stable, (h.anchored .refl).clock .last .stable,
    θ_slip (h.bounds hx .last), θ_slip (h.bounds .refl .last)] with _ e f l r
  rarith [e,f,l,r]

lemma plot (h : Board a b) (g : Far .unstable b) : Plot 8 a (A n) b := by
  have l := plot_θ h.left h.far
  have t := θ_chart (h.right.widen _) g
  have im := t.halo (h.arrive .refl)
  have p := (l.sub (Plot.const l.lim)).add (Plot.const (im.lim t.lim))
  simp only [sub_self,zero_add] at p
  apply ((p.target im).andThen t.inverse.toPlot).congr
  intro x hx
  filter_upwards [h.arrive_clock hx,t.left (h.arrive hx)] with _ e f
  rw [← e, f]

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
