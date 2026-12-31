module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.CliffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Panel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.CanyonIn

/-!
# Low-energy propagation for PRS

Relate chamber operators to the torus laser energy estimates and robust
propagation. For MorCell use the weighted-forcing variant of the
no-amplification argument on a short slab, iterating for a long one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter MeasureTheory Ultra Gauge WJ Ground Micro Stab Stab.Laser
open Stab.Laser.Core
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I : Type} [Fintype I] {T : ℝ} {s : Scale} {R : Hy (V 4 → ℝ)}
  {L₀ : Ground (LC I ℝ)} {L : Hy (Ground (LC I ℝ))}

namespace Cliff
open scoped FilterAll Ultra.Grow

open Stab.Laser.Core.Mild

/-! ## Axes and node zones -/

local notation "X4" => V 4

/-- Core Calm with a compatibility between zones and `R`. -/
structure Ridge (s : Scale) (R : Hy (X4 → ℝ)) (T : ℝ)
    (L₀ : Ground (LC I ℝ)) (L : Hy (Ground (LC I ℝ))) : Prop
    extends Still T L₀.uncurry L.uncurry where
  zones : ∀ p ∈ slab T, ∃ K ∈ 𝓝 p,
    PlainZone T L₀.uncurry L.uncurry K ∧ (∀ x : Hy X4, Ev (x ∈ K) → 1 ≲ R x) ∨
    ∃ (f : Hy Mor.Frame) (δ ε : Hy ℝ), NodeZone T L₀.uncurry L.uncurry K s f δ ε ∧
      ∀ x : Hy X4, Ev (x ∈ K) → radius s f.z x ≲ R x

local notation "P" => L.uncurry
local notation "P₀" => L₀.uncurry

theorem Ridge.calm (h : Ridge s R T L₀ L) : Calm T P₀ P := by
  refine ⟨h.toStill, fun p hp => ?_⟩
  obtain ⟨K,k,e⟩ := h.zones p hp
  refine ⟨K,k,?_⟩
  rcases e with ⟨n,-⟩|⟨_,_,_,n,-⟩
  · exact .inl n
  · exact .inr ⟨_,_,_,_,n⟩

private theorem patches (h : Still T P₀ P)
    {B : ℝ} {δ ε : Hy ℝ} {A : Hy (X4 → Mat 4 4)} (g : Harbor T A)
    (reach : Ev (Reach s.K R A B δ))
    (tiny : ε ≺ 1) (pos : Ev (0 < δ)) (small : δ ≺[s.sub] 1)
    (val : ∀ x : Hy X4, ‖principal P x - A x‖ ≲ δ)
    (err : ∀ x : Hy X4, defect P₀ P x ≲ |ε| + δ / R x) :
    Ridge s R T L₀ L := by
  refine ⟨h, fun p _ => ?_⟩
  have b := zero_lt_one.trans_le reach.exists.choose_spec.one
  let K := Metric.closedBall p (B⁻¹ / 2)
  have c : IsCompact K := isCompact_closedBall ..
  have w {x : X4} (hx : x ∈ K) : ‖x-p‖ < B⁻¹ :=
    (dist_eq_norm x p ▸ (Metric.mem_closedBall.mp hx).trans_lt (half_lt_self (by positivity)))
  refine ⟨K,Metric.closedBall_mem_nhds _ (by positivity),?_⟩
  rcases ev_or.mp (reach.mono fun r => r.patches p) with n|n
  · have r (x : Hy X4) (d : Ev (x ∈ K)) : 1 ≲ R x := by
      have e : Ev (B⁻¹ ≤ R x) := filter_all _ => (¡n) _ (w ¡d)
      ugrow [e,b]
    refine .inl ⟨⟨c,fun x hx d => ?_⟩,r⟩
    ugrow [r x d,err x,tiny,small,h.rough hx (compact_bound c d)]
  · obtain ⟨z,n⟩ := ev_exists.mp n
    have w' {x : X4} (d : x ∈ K) := lt_of_le_of_lt (norm_le_pi_norm (x-p) 0) (w d)
    have r (x : Hy X4) (d : Ev (x ∈ K)) : radius s z x ≲ R x := by
      have e : Ev (radius s z x ≤ B * R x) := filter_all _ => (¡n).2 _ (w ¡d)
      ugrow [e,radius_pos s z x]
    refine .inr ⟨_,δ,ε,g.node h c
      (n.mono fun n _ d => (n.1 _ (w' d)).1) tiny pos small ?_,r⟩
    intro x _ d
    refine ⟨?_, .of_le (.of_forall (norm_nonneg _))
      (filter_all _ => ((¡n).1 _ (w' ¡d)).2), val x, fun _ => ?_⟩
    · have e : Ev (‖tx (x 0) (z (x 0)) - x‖ = ‖sp x - z (x 0)‖) :=
        .of_forall (by
          intro
          rw [norm_sub_rev]
          conv_lhs => arg 1; lhs; rw [← tx_sp x]
          rw [← tx_sub,norm_tx]; simp)
      have bnd : Ev (0 < R x ∧ R x ≤ B) := reach.mono fun r => ⟨r.pos _,r.bound _⟩
      unfold radius ShockData.r at r
      vgrow! [e,bnd,r x d,s.K_pos,compact_bound c d]
    · ugrow [err x,r x d,pos,radius_pos s z x]

theorem build (p : 0 < T) (l : Core.Regular 1 T P₀) (a : Ev (Core.Regular 100000 T P))
    (h : Across 0 s.K R L₀ L) : Ridge s R T L₀ L := by
  have still : Still T P₀ P :=
    ⟨p,l,a,fun {x} _ _ => by ugrow [h.a.close x]⟩
  obtain ⟨b,ε,d,bs,tiny,small,c⟩ := across_iff.mp h
  obtain ⟨B,be⟩ := std_zero_iff.mp bs
  let δ : Hy ℝ := |d| + s.a
  have pos : Ev (0 < δ) := by unfold δ; ugrow [s.a_pos]
  have sm : δ ≺[s.sub] 1 := by unfold δ; ugrow [s.a_sub, small]
  have ca : Ev (Canyon s.K R L₀ L B ε δ) := by
    filter_upwards [c,be,s.a_pos] with _ c be u
    exact c.mono be.le le_rfl ((le_abs_self _).trans (le_add_of_nonneg_right u.le))
  obtain ⟨A,e⟩ := ev_exists.mp (ca.mono fun c => c.a.frames)
  have reach := (ev_and.mp e).1
  have close (x : Hy X4) : ‖A x - principal P₀ x‖ ≲ ε ∧
      ‖grad A x - grad (principal P₀) x‖ ≲ ε ∧ ‖principal P x - A x‖ ≲ δ := by
    have w : Ev (‖(A x - principal P₀ x, grad A x - grad (principal P₀) x)‖ ≤ ε ∧
        ‖principal P x - A x‖ ≤ δ) := e.mono fun c => c.2.2.2 x
    vgrow [w]
  apply patches (ε := ε) still _ reach (by ugrow [tiny]) pos sm (fun x => (close x).2.2)
  · intro x
    have r : Ev (0 < R x ∧ R x ≤ B) := reach.mono fun g => ⟨g.pos _,g.bound _⟩
    have part : Ev (
        ‖grad (principal P) x - grad (principal P₀) x‖ ≤ δ / R x + ε ∧
        ‖(P x).b - (P₀ x).b‖ ≤ δ / R x + ε ∧
        ‖(P x).c - (P₀ x).c‖ ≤ δ / R x + ε) := by
      filter_upwards [ca,r] with _ c r
      exact ⟨c.a.grad.bound r.1, c.b.bound r.1, c.c.bound r.1⟩
    have pr : ‖principal P x - principal P₀ x‖ ≲ |ε| + δ / R x := by
      have v : Ev (‖principal P x - principal P₀ x‖ ≤
          ‖principal P x - A x‖ + ‖A x - principal P₀ x‖) :=
        .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
      ugrow [v,close x,r,pos]
    ugrow [pr,part,defect_sum P₀ P x,r,pos,
      prod_sum ((P x).b - (P₀ x).b) ((P x).c - (P₀ x).c)]
  · have ref := Harbor.reference l
    refine ⟨e.mono fun h _ _ => ⟨h.2.1.contDiffAt,h.2.2.1 _⟩,?_,?_⟩
    · intro x hx bx
      obtain ⟨m,g,n⟩ := ref.near x hx bx
      refine ⟨m,g,n.trans_dist (near_zero_iff.mpr ?_)⟩
      simp only [dist_comm (Core.principal P₀ _) _,dist_eq_norm]
      ugrow [close x,tiny]
    · intro x hx bx
      vgrow! [close x,tiny,ref.regular x hx bx]

/-! ## Concatenation -/

theorem chain (T : ℝ) (f : Hy (ℝ → ℝ))
    (step : ∀ a b : Hy ℝ, Ev (0 ≤ a ∧ a < b ∧ b ≤ T) → b-a ≺ 1 → f b ≲ f a)
    (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 T)) : f t ≲ f 0 := by
  rcases ev_or.mp (ht.mono fun h => h.1.eq_or_lt) with z|p
  · ugrow [show Ev (f 0 = f t) from z.mono fun e => congrArg _ e]
  obtain ⟨C,-,S,s,h⟩ := uniformizeBound_near
    (l := comap (fun x : ℝ × ℝ => x.2 - x.1) (𝓝 0))
    (fun x => 0 ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ T) (fun x => f x.2) (fun x => f x.1)
    fun x hx g => step _ _ g
      (near_zero_iff.mp (tendsto_comap_iff.mp hx.tendsto))
  obtain ⟨r,pos,sub⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.mp s
  obtain ⟨N,n⟩ := pow_unbounded_of_one_lt (T/r) (by norm_num : (1:ℝ) < 2)
  suffices ∀ n : ℕ, ∀ a b : Hy ℝ, Ev (0 ≤ a ∧ a < b ∧ b ≤ T ∧ b-a ≤ 2^n*r) →
      f b ≲ f a by
    apply this N
    exact filter_all _ =>
      ⟨le_rfl, ¡p,(¡ht).2, by rw [sub_zero]; exact (¡ht).2.trans ((div_lt_iff₀ pos).mp n).le⟩
  intro n
  induction n with
  | zero =>
    intro a b g
    have e : Ev (|f b| ≤ C * |f a|) := by
      filter_upwards [g,h] with _ g h
      obtain ⟨l,m,u,bnd⟩ := g
      refine h (a,b) (sub ?_) ⟨l,m,u⟩
      change dist (b-a) 0 ≤ r
      simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr m)] using bnd
    ugrow [e]
  | succ n ih =>
    intro a b g
    refine (ih ((a+b)/2) b ?_).trans (ih a _ ?_) <;>
      filter_upwards [g] with _ g <;>
      rcases g with ⟨l,m,u,bnd⟩ <;>
      rw [pow_succ] at bnd <;>
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [l,m,u,bnd]

open Stab.Laser.Core.Mor

variable {u : Hy (X4 → I → ℝ)} {F : Hy (X4 → ℝ)} {M : Hy ℝ}

/-- Source small against the log-loss Morawetz gain. `F` is the scalar
error size (cf. `Forced`). -/
structure Flow (s : Scale) (R : Hy (X4 → ℝ)) (T : ℝ) (L₀ : Ground (LC I ℝ))
    (L : Hy (Ground (LC I ℝ))) (u : Hy (X4 → I → ℝ)) (F : Hy (X4 → ℝ)) (M : Hy ℝ) : Prop where
  ridge : Ridge s R T L₀ L
  pos : Ev (∀ x, 0 < R x)
  forced : Forced 0 T L.uncurry u F
  src : ∀ K, IsCompact K →
    (fun x => (√(d s))⁻¹ * √(R x) * F x) ≺₀g[L2 ((bulkμ 0 T).restrict K)] M
  init : Core.slice (j1 u) 0 ≲g[L2 tvol] M

namespace Flow

variable (h : Flow s R T L₀ L u F M)
include h

variable {a b : Hy ℝ} (i : Core.Interval T a b)

local notation "G" => (fun x => (√(d s))⁻¹ * √(R x) * F x)

include i in
theorem smaller {K : Set X4} (c : IsCompact K) :
    G ≺₀g[L2 ((bulkμ a b).restrict K)] M :=
  (h.src K c).lmeasure <| filter_all _ =>
    Measure.restrict_mono subset_rfl (Measure.restrict_mono
      (show slab4 (Icc a b) ⊆ slab4 (Icc 0 T) from fun _ hx => (¡i.sub) hx) le_rfl)

theorem allowance {K : Set X4} {f : Hy Mor.Frame} {δ ε : Hy ℝ}
    (i : Core.Interval T a b) (n : NodeZone T P₀ P K s f δ ε)
    (w : ∀ x : Hy X4, Ev (x ∈ K) → radius s f.z x ≲ R x) :
    Allowance a b K s f F M := by
  refine ⟨0,G,GBound.lzero,h.smaller i n.compact,fun x hx xk => ?_⟩
  have g := (n.point x (i.mem hx) xk).1.frame
  unfold wt
  simp only [Pi.zero_apply]
  ugrow [w x xk,Mild.compare g s,g.r_pos s,d_pos s,h.pos.mono (fun p => p x)]

include i in
theorem wallet : Wallet T P₀ P a b F M := by
  intro p hp
  obtain ⟨K,k,e⟩ := h.ridge.zones p hp
  refine ⟨K,k,?_⟩
  rcases e with ⟨q,w⟩|⟨f,δ,ε,n,w⟩
  · refine .inl ⟨q,(h.smaller i q.compact).bound.ldomOn _
      (Pulse.ae_local q.compact) fun x hx => ?_⟩
    simp only [Real.norm_eq_abs]
    ugrow [w x (ev_and.mp hx).2,d_pos s,near_zero_iff.mp (d_near s),h.pos.mono (fun p => p x)]
  · exact .inr ⟨_,_,_,_,n,h.allowance i n w⟩

include i in
theorem restrict : Forced a b P u F where
  field := filter_all _ => (¡h.forced.field).mono ¡i.sub
  per := filter_all _ => fun t ht => (¡h.forced.per) t ((¡i.sub) ht)
  point x hx := h.forced.point x (i.mem hx)

variable [Gate.StressAPI]

theorem slices : Slices 0 T u M := by
  let j : Hy (ℝ → ℝ) := fun t => (L2 tvol).norm (Core.slice (j1 u) t)
  have valid (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 T)) :
      Ev ((L2 tvol).mem (Core.slice (j1 u) t)) := by
    filter_upwards [h.forced.field,ht] with _ f ht
    obtain ⟨C,e⟩ := (f.jet h.ridge.positive (m := 1) (by decide)).bound
    exact ⟨C,e _ ht⟩
  have step (a b : Hy ℝ) (p : Ev (0 ≤ a ∧ a < b ∧ b ≤ T)) (short : b-a ≺ 1) :
      |j b| + |M| ≲ |j a| + |M| := by
    have i : Core.Interval T a b :=
      ⟨p.mono fun p => p.2.1, p.mono fun p => Icc_subset_Icc p.1 p.2.2⟩
    have g : Core.slice (j1 u) a ≲g[L2 tvol] |j a| + |M| :=
      L_ev.iff.mpr ⟨valid a (filter_all _ => (¡i.sub) ¡i.left),show j a ≲[_] _ by ugrow []⟩
    have q := (h.restrict i).slice_wallet h.ridge.calm i short
      ((h.wallet i).mono (by ugrow [])) g b (i.le.mono fun e => right_mem_Icc.mpr e)
    have z : j b ≲[Budget.base] |j a| + |M| := L_ev.norm q
    ugrow [z]
  intro t ht
  have ini : j 0 ≲[Budget.base] M := L_ev.norm h.init
  refine L_ev.iff.mpr ⟨valid t ht,show j t ≲[_] _ from ?_⟩
  ugrow [ini,chain T (fun t => |j t| + |M|) step t ht]

theorem pulse : Pulse T P₀ P 0 T u F M :=
  ⟨h.ridge.calm, .full h.ridge.positive, h.forced, h.slices⟩

omit h [Gate.StressAPI] in
theorem pair_est (R : Hy (X4 → ℝ)) (u : Hy (X4 → I → ℝ)) (x : Hy X4) :
    ‖Mor.jet R u x‖ ≐ ‖grad u x‖ + |(R x)⁻¹| * ‖u x‖ := by
  simpa only [Mor.jet,norm_smul,Real.norm_eq_abs] using
    prod_sum (grad u x) ((R x)⁻¹ • u x)

theorem weighted {D : Set X4} (c : IsCompact D) (sub : D ⊆ slab T) :
    (fun x => wt (d s) R x • Mor.jet R u x) ≲g[L2 (volume.restrict D)] M := by
  apply GBound.lcompact c id (.of_forall (ae_restrict_mem c.measurableSet))
  intro p hp
  have m (S : Set X4) : Ev ((volume.restrict D).restrict S ≤ (bulkμ 0 T).restrict S) :=
    .of_forall (Measure.restrict_mono subset_rfl (Measure.restrict_mono sub le_rfl))
  obtain ⟨K,k,⟨q,w⟩|⟨f,δ,ε,n,w⟩⟩ := h.ridge.zones p (sub hp)
  · refine ⟨K,k,.of_forall q.compact.measurableSet,GBound.lmeasure ?_ (m K)⟩
    apply (h.pulse.bulk.lcyl (h.pulse.jet.mono fun j => j.per)
      q.compact).ldomOn _ (Pulse.ae_local q.compact)
    intro x hx
    simp only [wt,norm_smul,Real.norm_eq_abs]
    ugrow [pair_est R u x,w x (ev_and.mp hx).2,j1_sum u x,near_zero_iff.mp (d_near s)]
  · obtain ⟨r,pos,v⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr k)
    have kc := isCompact_closedBall p r
    refine ⟨_,Metric.closedBall_mem_nhds _ pos,.of_forall kc.measurableSet,
      GBound.lmeasure ?_ (m _)⟩
    apply (h.pulse.uncut n (h.allowance (.full h.ridge.positive) n w) kc v).ldomOn _
      (Pulse.ae_local kc)
    intro x hx
    obtain ⟨hx,r⟩ := ev_and.mp hx
    have xk : Ev (x ∈ K) := r.mono fun y => interior_subset (v y)
    have g := (n.point x hx xk).1.frame
    simp only [wt,norm_smul,Real.norm_eq_abs]
    ugrow [pair_est R u x,pair_est (Frame.rad f s) u x,g.r_pos s,Mild.compare g s,
      w x xk,d_pos s,h.pos.mono fun p => p x]

end Flow

/-! ## Chamber norms -/

local notation "μ" => volume.restrict (Storm.cell T)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : X4 → ℝ} {f : X4 → E}

theorem of_dn (w : Continuous W) (p : ∀ x, 0 < W x)
    (c : ContinuousOn f (Storm.cell T)) :
    L2 μ (fun x => √(W x) • f x) (dn (Storm.cell T) W f) := by
  refine ⟨Real.sqrt_nonneg _,fun x => W x * ‖f x‖^2,
    (w.continuousOn.mul (c.norm.pow 2)).integrableOn_compact (compact_cell _),
    .of_forall (fun x => ?_),?_⟩
  · simp [norm_smul,mul_pow,Real.sq_sqrt (p x).le]
  · rw [OneTwo.pow_two,dn,Real.sq_sqrt (integral_nonneg
      (fun x => mul_nonneg (p x).le (sq_nonneg _)))]

theorem to_dn (p : ∀ x, 0 < W x) {C : ℝ} (g : L2 μ (fun x => √(W x) • f x) C) :
    dn (Storm.cell T) W f ≤ C := by
  obtain ⟨nn,_,i,e,t⟩ := g
  refine (Real.sqrt_le_iff.mpr ⟨nn,le_trans ?_ t⟩)
  exact integral_mono_of_nonneg
    (.of_forall fun x => mul_nonneg (p x).le (sq_nonneg _)) i
    (e.mono fun x h => by simpa [norm_smul,mul_pow,Real.sq_sqrt (p x).le] using h)

end

def corner : V 3 := fun _ => -(1/2)

theorem cube_eq : Ha.cube = Icc corner (corner+1) := by
  ext x
  rw [Ha.cube, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num), mem_Icc]
  simp only [Real.norm_eq_abs,abs_le,Pi.le_def,corner,
    Pi.add_apply,Pi.one_apply,show -(1/2:ℝ) + 1 = 1/2 by norm_num,forall_and]

theorem cell_eq :
    μ = (bulkμ 0 T).restrict (sp ⁻¹' Icc corner (corner+1)) := by
  unfold bulkμ Storm.cell strip
  rw [Measure.restrict_restrict (measurableSet_Icc.preimage meas_sp), inter_comm,cube_eq]
  rfl

theorem wc_field (p : 0 < T) {Q : X4 → LC I ℝ} {u : X4 → I → ℝ}
    (q : Core.Regular 1 T Q) (f : TField 2 0 T u) : TField 0 0 T (wc Q u) where
  cd x hx := wc_cd ((q.field.cd x hx).of_le (by decide)) (f.cd x hx) (by decide)
  per t ht := (q.per _ ht).map₂ ((f.jet2 p (m := 0) (by decide)).per _ ht) LC.resid

theorem flowing (h : Ridge s R T L₀ L) (w : Ev (Weight T R))
    (f : Ev (TField 2 0 T u)) {N : Hy ℝ}
    (i : Core.slice (j1 u) 0 ≲g[L2 tvol] N)
    (g : dn (Storm.cell T) R (wc P u) ≲ N) :
    Flow s R T L₀ L u (fun x => ‖wc P u x‖) (N / d s) := by
  have q : Ev (TField 0 0 T (wc P u)) :=
    filter_all _ => wc_field h.positive ¡h.actual' ¡f
  have sm := near_zero_iff.mp (d_near s)
  refine ⟨h,w.mono Weight.pos, ⟨f,q.mono (fun t _ e => (t.per _ e).map _),?_⟩,?_,
    i.trans_base (by ugrow [d_pos s,sm])⟩
  · intro x _ _
    simpa using wave_wc P u x
  · intro K k
    have src : (fun x => √(R x) • wc P u x) ≲g[L2 μ] N := by
      refine ⟨dn (Storm.cell T) R (wc P u),?_,?_⟩
      · exact filter_all _ => of_dn (¡w).cont (¡w).pos (fun x hx =>
          ((¡q).cd x hx.1).continuousAt.continuousWithinAt)
      · ugrow [g]
    have per : Ev (Core.Per 0 T (fun x => √(R x) • wc P u x)) :=
      filter_all _ => fun t ht =>
        ((¡w).per t trivial).map₂ ((¡q).per _ ht) (fun r j => √r • j)
    simp only [cell_eq] at src
    have lo := (src.lcylinder per (k.image continuous_sp)).lsubset (v := K)
      (.of_forall fun e => ⟨_,e,rfl⟩)
    refine (lo.lscale (s := (√(d s))⁻¹) ?_).trans_rel (by ugrow [d_pos s,sm])
    intro x
    simp only [norm_smul,Real.norm_eq_abs]
    ugrow []

theorem to_zn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X4 → E} {W : X4 → ℝ} (p : ∀ x, 0 < W x) {C : ℝ}
    (g : L2 μ (fun x => √((W x)⁻¹) • Mor.jet W u x) C) :
    zn (Storm.cell T) W u ≤ C + C := by
  refine add_le_add (to_dn (fun x => inv_pos.mpr (p x)) ?_) (to_dn (fun x => inv_pos.mpr (p x)) ?_)
  · exact g.ldom fun _ => le_max_left ..
  · exact g.ldom fun _ => le_max_right ..

theorem Flow.z [Gate.StressAPI] (h : Flow s R T L₀ L u F M) :
    zn (Storm.cell T) R u ≲ (√(d s))⁻¹ * M := by
  have b : (fun x => √((R x)⁻¹) • Mor.jet R u x) ≲g[L2 μ] (√(d s))⁻¹ * M := by
    apply (h.weighted (compact_cell _) (fun _ hx => hx.1)).lscale
    intro x
    simp only [norm_smul, Real.norm_eq_abs, wt]
    ugrow [h.pos.mono (fun p => p x),d_pos s]
  obtain ⟨C,g,c⟩ := b
  have e : Ev (0 ≤ zn (Storm.cell T) R u ∧ zn (Storm.cell T) R u ≤ C+C) :=
    filter_all _ => ⟨zn_nonneg .., to_zn ¡h.pos ¡g⟩
  ugrow [e,c]

/-- MorCell estimate before underspill. -/
theorem end_est [Gate.StressAPI] [EnergyComparison]
    (h : Ridge s R T L₀ L) (w : Ev (Weight T R))
    {u : Hy (Ground (I → ℝ))} {N t : Hy ℝ}
    (sol : Ev (u.Class 2 (Icc 0 T) ∧ u.Per (Icc 0 T) ∧
      Phase.gauge 1 (u.pair 0) N ∧ dn (Storm.cell T) R (wc P u.uncurry) ≤ N ∧ t ∈ Icc 0 T)) :
    u.pair t ≲g[s.sub,Phase.gauge 1] N ∧ zn (Storm.cell T) R u.uncurry ≲[s.sub] N := by
  obtain ⟨c,per,g,z,ht⟩ := (by simpa only [ev_and] using sol :
    Ev (u.Class 2 (Icc 0 T)) ∧ Ev (u.Per (Icc 0 T)) ∧ Ev (Phase.gauge 1 (u.pair 0) N) ∧
    Ev (dn (Storm.cell T) R (wc P u.uncurry) ≤ N) ∧ Ev (t ∈ Icc 0 T))
  have a := h.positive
  have fl := flowing h w (filter_all _ => TField.uncurry ¡c ¡per)
    ((EnergyComparison.equiv (filter_all _ => ⟨(¡c).of_le (by decide), ¡per,a,
      left_mem_Icc.mpr a.le⟩)).mpr (.of_ball g)) (.of_le (.of_forall (dn_nonneg ..)) z)
  refine ⟨(EnergyComparison.equiv (filter_all _ =>
    ⟨(¡c).of_le (by decide),¡per,a,¡ht⟩)).mp ?_,by ugrow [fl.z,d_sub s,d_pos s]⟩
  exact ((fl.slices t ht).mono s.sub.base_le).trans (by ugrow [d_sub s])

theorem end_cell [Gate.StressAPI] [EnergyComparison]
    (h : Ridge s R T L₀ L) (w : Ev (Weight T R)) :
    ∃ C : Hy ℝ, C ≲[s.sub] 1 ∧ Ev (1 ≤ C ∧ MorCell T R L C) := by
  let p : Hy (Ground (I → ℝ) × ℝ × ℝ → Prop) := fun x =>
    x.1.Class 2 (Icc 0 T) ∧ x.1.Per (Icc 0 T) ∧ Phase.gauge 1 (x.1.pair 0) x.2.1 ∧
      dn (Storm.cell T) R (wc P x.1.uncurry) ≤ x.2.1 ∧ x.2.2 ∈ Icc 0 T
  obtain ⟨C,c,cp,cg⟩ := EvValid.uniform (R := s.sub.Bound) (.of_forall Phase.gauge_valid)
    p (fun x => x.1.pair x.2.2) (fun x => x.2.1) fun _ g => (end_est h w g).1
  obtain ⟨D,d,dp,dg⟩ := s.sub.uniform p (fun x => zn (Storm.cell T) R x.1.uncurry)
    (fun x => x.2.1) fun _ g => (end_est h w g).2
  refine ⟨C+D+1, by ugrow [c,s.sub.bound_one.mpr d],?_⟩
  filter_upwards [cp,dp,cg,dg] with _ cp dp cg dg
  refine ⟨by linarith only [cp,dp],?_⟩
  intro u hc hp N hi hz
  have nn := Phase.gauge_valid.nonneg hi
  have ph (t : ℝ) (ht : t ∈ Icc 0 T) := cg (u,N,t) ⟨hc,hp,hi,hz,ht⟩
  have z := (le_abs_self _).trans (dg (u,N,0)
    ⟨hc,hp,hi,hz,left_mem_Icc.mpr h.positive.le⟩)
  simp only [abs_of_nonneg nn] at ph z
  exact ⟨⟨by positivity,hc.of_le (by decide),fun t ht =>
    Phase.gauge_valid.mono (ph t ht)
      (mul_le_mul_of_nonneg_right (by linarith only [dp]) nn)⟩,
    z.trans (mul_le_mul_of_nonneg_right (by linarith only [cp]) nn)⟩

/-! ## Unweighted comparison -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t d : Hy ℝ} {v : Hy (Ground E)}

local notation "K" => Icc corner (corner+1)
local notation "onCell" => L2 (volume.restrict (Storm.cell t))

theorem trace_bulk {f : Hy (X4 → E)} (p : Ev (0 < t))
    (per : Ev (Core.Per 0 t f))
    (c : Ev (ContinuousOn f (Storm.cell t)))
    (g : ∀ r : Hy ℝ, Ev (r ∈ Icc 0 t) → Core.slice f r ≲g[L2 tvol] d) :
    f ≲g[onCell] √t*d := by
  have m : Ev (AEStronglyMeasurable f (volume.restrict (Storm.cell t))) :=
    c.mono fun c => c.aestronglyMeasurable (compact_cell _).measurableSet
  suffices f ≲g[onCell] √(t-0)*d by simpa
  simp only [cell_eq] at m ⊢
  apply local_bulk (p.mono fun h => h.le) (measurableSet_Icc.preimage meas_sp) m
  intro r hr
  exact ((g r hr).ltorus (filter_all _ => (¡per) _ ¡hr)
    (isCompact_Icc (a := corner) (b := corner+1))).lsubset (.of_forall (by
      intro _ y
      change sp (tx r y) ∈ K → _
      rw [sp_tx]
      exact id))

theorem trace_norm {f : X4 → E} {C : ℝ} (h : L2 μ f C) :
    dn (Storm.cell T) 1 f ≤ C ∧ xn (Storm.cell T) 1 f ≤ C := by
  unfold xn
  constructor <;> apply to_dn <;> simp [h]

variable [FiniteDimensional ℝ E]

theorem trace_D (p : Ev (0 < t))
    (c : Ev (ContinuousOn v.uncurry (Storm.cell t)))
    (g : Ev (WS 0 0 (Icc 0 t) v d)) :
    dn (Storm.cell t) 1 v.uncurry ≲ √t*d := by
  obtain ⟨C,h,b⟩ := trace_bulk (f := v.uncurry) p
    (g.mono fun g _ e => ((WS_zero_iff.mp g).2 _ e).per)
    c (fun _ e => (GBound.of_ball
      (filter_all _ => (WS_zero_iff.mp ¡g).2 _ ¡e)).torL)
  have e : Ev (0 ≤ dn (Storm.cell t) 1 v.uncurry ∧ dn (Storm.cell t) 1 v.uncurry ≤ C) :=
    h.mono fun h => ⟨dn_nonneg .., (trace_norm h).1⟩
  ugrow [e,b]

theorem trace_Z [EnergyComparison] (p : Ev (0 < t)) (g : Ev (Wave 1 (Icc 0 t) v d)) :
    zn (Storm.cell t) 1 v.uncurry + xn (Storm.cell t) 1 (j1 v.uncurry) ≲ √t*d := by
  have per : Ev (v.Per (Icc 0 t)) := g.mono fun w _ h => TorBall.per (WaveBall.pair w _ h).1
  have f : Ev (TField 0 0 t (j1 v.uncurry)) :=
    filter_all _ => (TField.uncurry (WaveBall.smooth ¡g) ¡per).jet ¡p (by decide)
  obtain ⟨C,h,b⟩ := trace_bulk p (f.mono fun f => f.per)
    (f.mono fun f x hx => (f.cd x hx.1).continuousAt.continuousWithinAt)
    (fun _ e => (EnergyComparison.equiv (filter_all _ =>
      ⟨WaveBall.smooth ¡g, ¡per, ¡p, ¡e⟩)).mpr (.of_ball (filter_all _ => WaveBall.pair ¡g _ ¡e)))
  have e : Ev (
      0 ≤ zn (Storm.cell t) 1 v.uncurry ∧
      0 ≤ xn (Storm.cell t) 1 (j1 v.uncurry) ∧
      zn (Storm.cell t) 1 v.uncurry ≤ C + C ∧
      xn (Storm.cell t) 1 (j1 v.uncurry) ≤ C) := by
    filter_upwards [h] with _ h
    refine ⟨zn_nonneg .., xn_nonneg .., add_le_add (trace_norm (h.ldom (fun _ => le_max_right ..))).2
      (trace_norm (h.ldom ?_)).2, (trace_norm h).2⟩
    intro x
    simpa using! norm_fst_le (j1 v.uncurry x)
  ugrow [e,b]

theorem trace_rule {E : Type} (cond : ℝ → Ground E → ℝ → Prop) (f : ℝ → Ground E → ℝ)
    (nn : ∀ t v d, cond t v d → 0 ≤ d)
    (h : ∀ (t : Hy ℝ) (v : Hy (Ground E)) (d : Hy ℝ), Ev (0 < t) →
      Ev (cond t v d) → f t v ≲ √t * d) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, C ≤ B → ∀ t : ℝ, 0 < t → ∀ v d,
      cond t v d → f t v ≤ B * √t * d := by
  obtain ⟨C,c,g⟩ := uniformizeBound (α := ℝ × Ground E × ℝ)
    (fun x => 0 < x.1 ∧ cond x.1 x.2.1 x.2.2)
    (fun x => f x.1 x.2.1) (fun x => √(x.1) * x.2.2)
    fun _ e => h _ _ _ (ev_and.mp e).1 (ev_and.mp e).2
  refine ⟨C,c,fun B b t p v d e => ?_⟩
  have n := mul_nonneg (Real.sqrt_nonneg t) (nn _ _ _ e)
  have w : |f t v| ≤ C * |√t*d| := g.exists.choose_spec (t,v,d) ⟨p,e⟩
  rw [abs_of_nonneg n] at w
  rw [mul_assoc]
  exact ((le_abs_self _).trans w).trans (mul_le_mul_of_nonneg_right b n)

end Cliff

public theorem cliff [TorAPI] [BasicTorAPI] [PhaseAPI] [WaveWPAPI] [WaveGenAPI]
    [Gate.StressAPI] [EnergyComparison]
    [ParaAPI] [QuantAPI] [SignStaticAPI] [SignChoice] [SignAPI] [He.CostAPI] :
    CliffAPI where
  low p k w l a g :=
    let h := Cliff.build (s := ⟨_,k⟩) (zero_lt_one.trans_le p) l a g
    let c := h.calm
    ⟨c.priced,c.low,fun he => Forecast.near ⟨p,c,c.priced,he⟩ reception,Cliff.end_cell h w⟩
  traces E := by
    intro _ _ _
    obtain ⟨C,c,g⟩ := Cliff.trace_rule (E := E)
      (fun p v d => ContinuousOn v.uncurry (Storm.cell p) ∧ WS 0 0 (Icc 0 p) v d)
      (fun p v => dn (Storm.cell p) 1 v.uncurry)
      (fun _ _ _ e => (WS_zero_iff.mp e.2).1)
      (fun _ _ _ h e => Cliff.trace_D h (ev_and.mp e).1 (ev_and.mp e).2)
    obtain ⟨B,b,k⟩ := Cliff.trace_rule (E := E)
      (fun p => (Wave 1 (Icc 0 p)).ball)
      (fun p v => zn (Storm.cell p) 1 v.uncurry + xn (Storm.cell p) 1 (j1 v.uncurry))
      (fun _ _ _ => WaveBall.nonneg)
      (fun _ _ _ => Cliff.trace_Z)
    refine ⟨max C B,lt_max_of_lt_left c,fun {p} h v d => ⟨fun e i =>
      g _ (le_max_left ..) p h v d ⟨e,i⟩,fun i => ?_⟩⟩
    have z := k _ (le_max_right C B) p h v d i
    exact ⟨(le_add_of_nonneg_right (xn_nonneg ..)).trans z,
      (le_add_of_nonneg_left (zn_nonneg ..)).trans z⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Storm.cliff

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
