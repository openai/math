module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track.Voyage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.StepProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.LinearModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.SceneAj
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Comparison
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Tracking: running the HJ solver

Here we use `Graph.HJ.Step` for a *future* initial-value problem. As in
the ancient-solution application we need only positive-order bunching.
For zeroth-order control we have barriers (both ways). And we need
estimates only through a fixed derivative order.

* `Forward`: iterating `Step`.
* Obtaining the block estimates along the track.
* Splicing, convergence and conclusion of the solver theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Graph.HJ

namespace Forward

/-! ### Splicing slabs -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {τ B T K : ℝ} {k : ℕ} {H : ℝ × X × Fiber X → ℝ}

private theorem splice [Comparison] (ht : 0 < T) (hr : HJ.Reg τ H)
    (u : ℕ → ℝ × X → Fiber X)
    (hu : ∀ n : ℕ, Strong τ H k K (u n) (Icc (n * T) (n * T + 2 * T)))
    (hi : ∀ (n : ℕ) x, ‖x‖ < 10 →
      u n ((n.succ : ℝ) * T, x) = u (n+1) ((n.succ : ℝ) * T, x)) :
    ∃ w, Strong τ H k K w (Ici 0) ∧ ∀ x, ‖x‖ < 10 → w (0,x) = u 0 (0,x) := by
  let D (n : ℕ) (t : ℝ) := (n = 0 ∨ n * T < t) ∧ t < n * T + 2 * T
  have cover (t : ℝ) : ∃ n, D n t := by
    rcases lt_or_ge t T with h | h
    · exact ⟨0, Or.inl rfl, by simp; linarith⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (t / T)
    rw [div_lt_iff₀ ht] at hn
    induction n with
    | zero => simp at hn; exact False.elim (hn.not_ge (ht.le.trans h))
    | succ n ih =>
      by_cases hn' : t < (n:ℝ)*T
      · exact ih hn'
      cases n with
      | zero => simp at hn; exact False.elim (hn.not_ge h)
      | succ n =>
        push_cast at hn hn'
        exact ⟨n, Or.inr (by linarith), by linarith⟩

  have compat {n m : ℕ} {t x} (hx : ‖x‖ < 10) (hn : D n t) (hm : D m t) :
      u n (t,x) = u m (t,x) := by
    wlog h : n ≤ m generalizing n m
    · exact (this hm hn (le_of_not_ge h)).symm
    obtain rfl | lt := h.eq_or_lt
    · rfl
    have lo := hm.1.resolve_left (by omega)
    have nm : (m : ℝ) < n + 2 :=
      (mul_lt_mul_iff_left₀ ht).mp (by rw [add_mul]; exact lo.trans hn.2)
    have : m < n + 2 := by exact_mod_cast nm
    obtain rfl : m = n + 1 := by omega
    have le := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr lt.le) ht.le
    exact Sol.uniq ((hu n).toSol.mono (Icc_subset_Icc le le_rfl))
      ((hu _).toSol.mono (Icc_subset_Icc le_rfl (add_le_add le le_rfl))) hr
      (fun y hy => congrArg Prod.fst (hi n y hy)) t ⟨lo.le, hn.2.le⟩ x hx
  choose N hN using cover
  let w (q : ℝ × X) := u (N q.1) q
  have germ (t : ℝ) (ht' : 0 ≤ t) (x : X) (hx : ‖x‖ < 10) :
      t ∈ Icc (N t * T) (N t * T + 2*T) ∧ w =ᶠ[𝓝 (t,x)] u (N t) := by

    refine ⟨⟨?_, (hN t).2.le⟩, ?_⟩
    · exact (hN t).1.elim (fun h => by simpa [h]) le_of_lt
    · have hd : ∀ᶠ s in 𝓝 t, D (N t) s := by
        refine Eventually.and ?_ (gt_mem_nhds (hN t).2)
        exact (hN t).1.elim (fun h => Eventually.of_forall (fun _ => Or.inl h))
          (fun h => (lt_mem_nhds h).mono (fun _ => Or.inr))
      filter_upwards [continuousAt_fst.eventually hd,
        continuousAt_snd.norm.eventually (gt_mem_nhds hx)] with q h hq
      exact compat hq (hN q.1) h
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩, fun x hx => compat hx (hN 0)
    ⟨Or.inl rfl, by simp; positivity⟩⟩ <;>
    intro t ht x hx <;>
    obtain ⟨h,e⟩ := germ t ht x hx
  · exact ((hu _).sol h hx).congr e
  · exact ((hu _).cd h hx).congr_of_eventuallyEq e
  · intro j hj
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hu _).jet h hx j hj
  · exact (hu _).height h hx

private theorem fixed {b : ℝ} (hb : 1 ≤ b) (k : ℕ) :
    ∃ (K : ℝ) (A : ℕ → ℝ), Envelope Lift.degree k b 0 K (fun j _ => A j) := by
  let F j a := (2 + b + b + b + a) ^ Lift.degree j
  let A : ℕ → ℝ := Nat.rec b fun j a => max b (2 * F (j+1) a)
  have lo (j) : b ≤ A j := by cases j with
    | zero => exact le_rfl
    | succ _ => exact le_max_left _ _
  refine ⟨F k (A k), A, fun j _ => lo j, ?_, fun _ => le_rfl⟩
  intro j n hj D hd hlo hhi
  have Db : D ≤ b := (le_or_gt j k).elim hlo (fun h => (hhi h).trans (zero_le_one.trans hb))
  obtain _|j := j
  · omega
  have hA : 0 ≤ A j := (zero_le_one.trans hb).trans (lo j)
  have : 0 ≤ b := zero_le_one.trans hb
  have e : (2+b+D+D+A j) ^ Lift.degree (j+1) ≤ F (j+1) (A j) := by unfold F; gcongr
  have L : 2 * F (j+1) (A j) ≤ A (j+1) := le_max_right _ _
  change A (j+1) / 2 + (2 + b + D + D + A j) ^ _ ≤ A (j+1)
  linarith only [e, L]

open Graph.HJ.Step

theorem run [Comparison]
    (hk : 1 ≤ k) (ht : 0 < T) (hB : 1 ≤ B) (hr : HJ.Reg τ H)
    {A : ℕ → ℝ} (he : Envelope Lift.degree k (2*B) 0 K (fun j _ => A j))
    (bl : ∀ n : ℕ, Block k B T ∅ (shift (n*T) (char τ H)))
    {a : ℝ} (ha : a ≤ 1)
    (bar : ∀ t : ℝ, 0 ≤ t → ∀ x, 0 ≤ H (t,x,-a,0) ∧ H (t,x,a,0) ≤ 0)
    {s : X → Fiber X} (hs : Admissible τ k B ∅ False A s)
    (start : ∀ x, ‖x‖ < 10 → |(s x).1| ≤ a) :
    ∃ u, Strong τ H k K u (Ici 0) ∧ ∀ x, ‖x‖ < 10 → u (0,x) = s x := by
  let S := {f : X → Fiber X // Admissible τ k B ∅ False A f ∧
    ∀ x, ‖x‖ < 10 → |(f x).1| ≤ a}
  have step (n : ℕ) (f : S) :
      ∃ u, ∃ g : S, Strong τ H k K u (Icc (n*T) (n*T+2*T)) ∧
        (∀ x, ‖x‖ < 10 → u (n*T,x) = f.val x) ∧
        ∀ x, u ((n.succ:ℝ)*T,x) = g.val x := by
    have re : Ready τ k B T ∅ False 0 K (fun j _ => A j) 0 _ f.val :=
      ⟨hk, hB, ht, he, bl n, False.elim, f.property.1⟩

    obtain ⟨u,sol,init,jt,adv⟩ := re.advance hr _ rfl
    have pos : 0 ≤ n*T := by positivity
    have h := Sol.boundA a sol hr (fun x hx => by rw [init x hx]; exact f.property.2 x hx)
      (fun t ht x _ _ => (bar t (pos.trans ht.1) x).1)
      (fun t ht x _ _ => (bar t (pos.trans ht.1) x).2)
    have t := h (n*T+T) ⟨by linarith, by linarith⟩
    refine ⟨u, ⟨_, adv (fun x hx => (t x hx).trans ha), t⟩, ?_, init, ?_⟩
    · exact ⟨fun i _ hx => sol.sol _ i _ hx, fun i _ hx => (jt _ i _ hx).1,
        fun i _ hx => jnorm_le_iff.mp (jt _ i _ hx).2, fun i _ hx => (h _ i _ hx).trans ha⟩
    · intro x
      rw [Nat.cast_succ, add_mul, one_mul]
  choose u g st i e using step
  let f : ℕ → S := Nat.rec ⟨s,hs,start⟩ g
  obtain ⟨w,strong,init⟩ := splice ht hr _ (fun n => st n (f n))
    (fun n x hx => (e n _ x).trans (i (n+1) (f (n+1)) x hx).symm)
  exact ⟨w,strong,fun x hx => (init x hx).trans (by simpa using! i 0 (f 0) x hx)⟩

end Forward

namespace Voyage

variable {d : Drive} {v : Voyage d}

def model (v : Voyage d) (K τ : ℝ) (u) :=
  Linear.field (d.B u) (Ambient.A K (v.g.rate u)) τ

variable [SpeedAPI]

lemma Frame.field_lim {ι : Type} {l : Ultrafilter ι} (f : v.Frame l) (K τ : ℝ) (q) :
    TendsCAt (d.k+1 : ℕ) l (fun i => char τ (shift (f.t i) (v.H K τ (f.j i))))
      (v.model K τ f.u₀) q := by
  simp_rw [f.H_shift]
  exact char_tendsCAt τ (f.blowup.tends K τ q) (by norm_cast; omega)

namespace OK

variable (ok : v.OK)
include ok

lemma reg (K : ℝ) {τ : ℝ} (hp : 0 < τ) (j) : HJ.Reg τ (v.H K τ j) :=
  Gauge.elastic_reg hp ((ok.H_cd ..).of_le (by norm_cast; omega))

lemma test :
    ∃ n : ℕ, 0 < n ∧ ∃ K > 0, ∃ τ > 0,
      ∀ u, Step.Test (d.k+1) (n*d.P) ∅ (v.model K τ u) := by
  have fam := ok.guide.family
  obtain ⟨n,hn,K,hK,wide⟩ := fam.exists_tests (show (0:ℝ)<1/32 by norm_num) (by norm_num)
  have itself : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ,hp,small⟩ := (itself.and
    ((fam.small_scale (n*d.P) K).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  refine ⟨n,hn,K,hK,τ,hp,fun u => ?_⟩

  have e := ((fam.test u).linear K).seam_of_small d.k (n*d.P) ∅
    (fun x hx j hj => wide u x hx j ⟨hj.1,hj.2.trans (by omega)⟩)
    (fun _ h => h.elim) (ne_of_gt hp) (small u) 0
  exact ⟨e.triangular,e.bunch,e.momentum,e.pin⟩

lemma blocks [Mixed.Contract] :
    ∃ T > 0, ∃ K > 0, ∃ τ > 0, ∃ B ≥ 1,
      ∀ᶠ j in atTop, ∀ m : ℕ, Step.Block (d.k+1) B T ∅
        (shift (m*T) (char τ (v.H K τ j))) := by
  obtain ⟨n,hn,K,hK,τ,hτ,test⟩ := ok.test
  let w (i : ℕ × ℤ) := char τ (shift (i.2*d.P) (v.H K τ i.1))
  let l : Filter (ℕ × ℤ) := comap Prod.fst atTop
  obtain ⟨B,hB,b⟩ := Step.blocks (T:=n*d.P) (l:=l) (w:=w)
    (show 1 ≤ d.k+1 by omega) isClosed_empty
    (.of_forall (fun i => ((ok.reg K hτ i.1).shift _).frozen))
    (by
      intro l hl
      obtain ⟨u,-,hu⟩ := compact_lim (u:=l) (x:=fun i => v.r.u i.1 i.2)
        isCompact_univ (.of_forall fun _ => mem_univ _)
      exact ⟨_,test u,Frame.field_lim (l:=l)
        ⟨ok,Prod.fst,Prod.snd,u,tendsto_comap.mono_left hl,hu⟩ K τ⟩)
  refine ⟨n*d.P,mul_pos (by exact_mod_cast hn) ok.drive.P_pos,K,hK,τ,hτ,B,hB,?_⟩
  filter_upwards [eventually_comap.mp b] with j hj m
  simpa [w,char_shift,mul_assoc] using hj (j,(m:ℤ)*n) rfl

end OK

def port (v : Voyage d) (τ : ℝ) (j : ℕ) (x : Ang) : Fiber Ang :=
  (v.start j x, τ • fderiv ℝ (v.start j) x)

omit [SpeedAPI] in
lemma OK.port (ok : v.OK) {B τ : ℝ} {A : ℕ → ℝ}
    (hb : 1 ≤ 2*B) (ha : ∀ j, 1 ≤ A j) (hp : 0 < τ) :
    ∀ᶠ j in atTop, Step.Admissible τ (d.k+1) B ∅ False A (v.port τ j) := by
  have tr : TendsCOn (d.k+1 : ℕ) atTop (v.port τ) 0 (Metric.closedBall 0 10) := by
    intro x _
    have h := ok.start_lim x
    have tc := ((tendsCAt_const (tendsto_const_nhds (x:=τ))).smul
      (h.fderiv_right (m:=↑(d.k+1)) (by norm_cast; omega)))
    simp at tc
    exact (h.of_le (by norm_cast; omega)).prodMk tc
  have k := isCompact_closedBall (0:Ang) 10
  have tj := (tr.tendsto_jnorm_sub k le_rfl).eventually_le_const zero_lt_one
  simp only [sub_zero] at tj
  filter_upwards [((tr.eventually_contDiffAt k le_rfl (by simp)).and tj).curry] with j hj
  have good {x} (hx : ‖x‖ < 10) :=
    hj.forall_mem principal_le_nhdsSet x (mem_closedBall_zero_iff.mpr hx.le)
  constructor
  · intro x hx
    change HasFDerivAt _ (τ⁻¹ • τ • _) _
    rw [inv_smul_smul₀ hp.ne']
    exact ((good hx).1.fst.differentiableAt (by norm_cast)).hasFDerivAt
  · intro x hx
    exact (norm_le_jnorm ..).trans (good hx).2

  · intro x hx
    exact (norm_le_jnorm ..).trans (jnorm_fderiv_le.trans ((good hx).2.trans hb))
  · rintro x hx i (hi|⟨⟨⟩,_⟩)
    exact ⟨(good hx).1.of_le (by exact_mod_cast hi),
      (jnorm_mono hi).trans ((good hx).2.trans (ha i))⟩

/-- Output, before splicing. -/
structure StrongAt (v : Voyage d) (K τ C : ℝ) (j) (u : Q → Fiber Ang) : Prop where
  τ_pos : 0 < τ
  sol : Strong τ (v.H K τ j) (d.k+1) C u (Ici 0)
  range (q : Q) : rad q.2 = 1 → ∀ z ∈ Icc (-2 : ℝ) 2,
    (v.gauge j).radius q.1 q.2 z ∈ bounds
  start (x) : rad x = 1 → (v.gauge j).radius 0 x (u (0,x)).1 = d.r 0 (0,x)

lemma OK.sail [Mixed.Contract] [Comparison] (ok : v.OK) :
    ∃ K τ C, ∀ᶠ j in atTop, ∃ u, v.StrongAt K τ C j u := by
  obtain ⟨T,ht,K,hK,τ,hp,B,hB,bl⟩ := ok.blocks
  have hb : 1 ≤ 2*B := by linarith
  obtain ⟨C,A,e⟩ := Forward.fixed hb (d.k+1)
  refine ⟨K,τ,C,?_⟩
  filter_upwards [bl, ok.port hb (fun j => hb.trans (e.lo j 0)) hp, ok.range, ok.start_radius,
    ok.start_bound, ok.A_lim.eventually_le_const zero_lt_one,
    ok.barrier hK τ (σ:=1) (by simp), ok.barrier hK τ (σ:=-1) (by simp)]
    with j h ad rg sr sb ha hi lo
  simp only [neg_mul, one_mul, neg_lt_zero] at hi lo
  obtain ⟨u,sol,i⟩ := Forward.run (by omega) ht hB (ok.reg K hp j) e h ha
    (fun t ht x => ⟨(lo t x ht).le,(hi t x ht).le⟩)
    ad (fun x _ => (sb x).le)

  refine ⟨u,hp,sol,rg,fun x hx => ?_⟩
  rw [i x ((norm_le_rad x).trans_lt (by rw [hx]; norm_num))]
  exact sr x hx

/-! ## Radius on the sphere -/

omit [SpeedAPI] in
private lemma speed_same (g : MetricFn) {H F : RadGraph} {q} (hx : rad q.2 = 1)
    (hr : 0 < F.r q)
    (dh : DifferentiableAt ℝ H.r q) (df : DifferentiableAt ℝ F.r q)
    (e : ∀ᶠ t in 𝓝 q.1, ∀ x, rad x = 1 → H.r (t,x) = F.r (t,x)) :
    speed g (H.jet q) = speed g (F.jet q) := by
  have gap : H.gap =ᶠ[𝓝 (place q (F.r q))] F.gap := by
    have : ContinuousAt (fun p : V 4 => p 0) (place q (F.r q)) :=
      (continuous_apply _).continuousAt
    filter_upwards [this.eventually e] with p hp
    exact congrArg (_ - ·) (hp _ (rad_angle (sp p)))
  have n : normal q.2 (F.r q) (fderiv ℝ H.r q) =
      normal q.2 (F.r q) (fderiv ℝ F.r q) := by
    funext i
    rw [← dotProduct_single_one (normal _ _ _) i, normal_gap hx hr dh, gap.fderiv_eq,
      ← normal_gap hx hr df, dotProduct_single_one]
  simp only [speed, speedAt, RadGraph.jet, show H.r q = F.r q from e.self_of_nhds _ hx,n]

def result (v : Voyage d) (j : ℕ) (u : Q → Fiber Ang) : RadGraph :=
  ⟨fun q => if q.1 ≤ 0 then d.r 0 (Aj.proj q)
            else ((v.gauge j).front u).r (Aj.proj q)⟩

omit [SpeedAPI] in
lemma result_late (v : Voyage d) (j u) (q : Q) (ht : 0 < q.1) :
    (v.result j u).r q = ((v.gauge j).front u).r (Aj.proj q) :=
  ite_eq_right (not_le.mpr ht)

namespace StrongAt

variable {K τ C : ℝ} {j} {u : Q → Fiber Ang}
  (s : v.StrongAt K τ C j u) (ok : v.OK)

omit [SpeedAPI] in
private lemma ball {x : Ang} (hx : rad x = 1) : ‖x‖ < 10 :=
  (norm_le_rad x).trans_lt (by rw [hx]; norm_num)

local notation "F" => (Gauge.front (gauge v j) u)

include s

omit [SpeedAPI] in
lemma front_range (q : Q) (ht : 0 ≤ q.1) (hx : rad q.2 = 1) : (F).r q ∈ bounds :=
  s.range q hx _ (Icc_subset_Icc (by norm_num) (by norm_num)
    (abs_le.mp (s.sol.height ht (ball hx))))

include ok

omit [SpeedAPI] in
lemma front_reg : (F).Reg d.k (Ici 0) where
  pos ht hx := World.rim_pos.trans (bounds_rim (s.front_range _ ht hx))
  cd ht hx :=
    ((ok.center_cd j).contDiffAt.of_le (by norm_cast; omega)).sub
      (((ok.scale_cd j).contDiffAt.of_le (by norm_cast; omega)).mul
        ((s.sol.cd ht (ball hx)).fst.of_le (by norm_cast; omega)))

lemma front_null (q : Q) (ht : 0 ≤ q.1) (hx : rad q.2 = 1) :
    speed (v.r.g j) ((F).jet q) = 0 :=
  Gauge.speed_zero (s.sol.sol ht (ball hx)) hx
    (bounds_rim (s.front_range q ht hx)).le
    ((ok.center_cd j).differentiable (by norm_cast) _)
    ((ok.scale_cd j).differentiable (by norm_cast) _)
    (ok.scale_pos j q hx).ne' (ok.run.sliced ..)

omit s [SpeedAPI] in
private lemma tangent_null (q : Q) (ht : q.1 ≤ 1) (hx : rad q.2 = 1) :
    speed (v.r.g j) ((d.Γ 0).jet q) = 0 := by
  rw [← ok.drive.null 0 q hx, speed, speed]
  rw [ok.run.core j _ ht]

lemma match_on (q : Q) (ht : q.1 ∈ Icc 0 1) (hx : rad q.2 = 1) :
    (F).r q = d.r 0 q :=
  Secant.unique ((ok.run.cd j).of_le (by norm_cast; omega)) (ok.run.sliced j)
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one)
    (((s.front_reg ok).mono Icc_subset_Ici_self).of_le (by exact_mod_cast ok.drive.order))
    ((ok.drive.reg 0).mono (subset_univ _))
    (fun y h hy => (s.front_null ok y h.1 hy).trans (tangent_null ok y h.2 hy).symm)
    s.start q ht hx

lemma early (q : Q) (ht : q.1 ≤ 1) :
    (v.result j u).r q = d.r 0 (Aj.proj q) := by
  rcases le_or_gt q.1 0 with h|h
  · exact ite_eq_left h
  · exact (v.result_late j u q h).trans (s.match_on ok _ ⟨h.le,ht⟩ (rad_angle _))

theorem result : v.r.At d j (v.result j u) := by
  let H := v.result j u
  have nz : (d.k : ℕ∞ω) ≠ 0 := by have := ok.drive.order; norm_cast; omega
  have patch (q : Q) (hx : rad q.2 = 1) :
      H.r q ∈ bounds ∧ ContDiffAt ℝ d.k H.r q ∧ speed (v.r.g j) (H.jet q) = 0 := by
    suffices ∃ G : RadGraph, G.r q ∈ bounds ∧ ContDiffAt ℝ d.k G.r q ∧
        speed (v.r.g j) (G.jet q) = 0 ∧
        ∀ᶠ t in 𝓝 q.1, ∀ x, H.r (t,x) = G.r (Aj.proj (t,x)) by
      obtain ⟨G,rg,cd,sp,e⟩ := this
      have near : H.r =ᶠ[𝓝 q] G.r ∘ Aj.proj :=
        (continuousAt_fst.eventually e).mono (fun y hy => hy y.2)
      have hd := ((show ContDiffAt ℝ d.k G.r (Aj.proj q) by rwa [Aj.proj_eq hx]).comp q
        (Aj.cd_proj hx)).congr_of_eventuallyEq near
      refine ⟨?_,hd,(speed_same _ hx (World.rim_pos.trans (bounds_rim rg))
        (hd.differentiableAt nz) (cd.differentiableAt nz) ?_).trans sp⟩
      · rwa [near.eq_of_nhds, Function.comp_apply, Aj.proj_eq hx]
      · filter_upwards [e] with t ht x hx
        rw [ht x, Aj.proj_eq (q:=(t,x)) hx]
    rcases lt_or_ge 0 q.1 with t|t
    · refine ⟨F, s.front_range q t.le hx, (s.front_reg ok).cd t.le hx,
        s.front_null ok q t.le hx, ?_⟩

      filter_upwards [lt_mem_nhds t] with y hy x
      exact v.result_late j u (y,x) hy
    · have t' := t.trans_lt zero_lt_one
      refine ⟨d.Γ 0,ok.drive.range _ hx, (ok.drive.r_cd 0).contDiffAt.of_le
        (by norm_cast; omega), tangent_null ok q t'.le hx,?_⟩
      filter_upwards [ge_mem_nhds t'] with y hy x
      exact s.early ok (y,x) hy
  exact ⟨fun q hx => (patch q hx).1,
    ⟨fun _ hx => World.rim_pos.trans (bounds_rim (patch _ hx).1), fun _ hx => (patch _ hx).2.1⟩,
    fun q hx => (patch q hx).2.2,
    fun q hx ht => by rw [s.early ok q (ht.trans zero_le_one), Aj.proj_eq hx]⟩

end StrongAt

/-! ## Convergence after arbitrary epoch shifts -/

namespace Frame
open SmoothBranching.Extensions

variable {ι : Type} {l : Ultrafilter ι} (f : v.Frame l)
  {K τ C : ℝ} {u : ℕ → Q → Fiber Ang}
  (s : ∀ᶠ j in atTop, v.StrongAt K τ C j (u j))
  {q : Q} (hx : rad q.2 = 1)

omit [SpeedAPI] in
lemma knob_zero (h : ∀ᶠ i in l, f.t i + q.1 ≤ 1/2) : f.u₀ = 0 := by
  obtain ⟨N,b⟩ := exists_int_gt ((1/2-q.1)/d.P)
  rw [div_lt_iff₀ f.ok.drive.P_pos] at b
  refine tendsto_nhds_unique f.knob ((f.δ_lim.mono_right nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [f.late.eventually (f.ok.run.early N), h] with i early hi
  refine (early _ ?_).symm
  exact_mod_cast (mul_le_mul_iff_left₀ f.ok.drive.P_pos).mp
    (show f.t i ≤ (N:ℝ)*d.P by linarith)

include s hx

omit [SpeedAPI] in
lemma future (h : ∀ᶠ z in (l:Filter _) ×ˢ 𝓝 q, 0 < f.t z.1 + z.2.1) :
    TendsCAt d.k l (fun i => shift (f.t i) ((v.gauge (f.j i)).front (u (f.j i))).r)
      (d.r f.u₀) q := by
  obtain ⟨w,c⟩ : ∃ w, TendsCAt d.k l (fun i => shift (f.t i) (u (f.j i))) w q := by
    refine ⟨_,.ascoli (B:=C) ?_⟩

    filter_upwards [h,tendsto_fst.eventually (f.late.eventually s),
      tendsto_snd.eventually (continuousAt_snd.norm.eventually
        (gt_mem_nhds (StrongAt.ball hx)))] with z ht sz hz
    refine ⟨shift_contDiffAt ((sz.sol.cd ht.le hz).of_le (by simp)),
      jnorm_le_iff.mpr fun j hj => ?_⟩
    rw [iteratedFDeriv_shift]
    exact sz.sol.jet ht.le hz j hj
  have le : (d.k:ℕ∞ω) ≤ ↑(d.k+4 : ℕ) := by norm_cast; omega
  have g := ((f.center_lim q).of_le le).sub (((f.scale_lim q).of_le le).mul c.fst)
  simp only [Pi.zero_apply, zero_mul, sub_zero] at g
  exact g

lemma convergence :
    TendsCAt d.k l (fun i y =>
      (v.result (f.j i) (u (f.j i))).r (y.1 + f.t i, angle y.2))
      (d.r f.u₀ ∘ Aj.proj) q := by
  rcases Ultrafilter.eventually_or (f:=l) |>.mp
    (.of_forall (fun i => le_or_gt (f.t i + q.1) (1/2))) with h|h
  · rw [f.knob_zero h]
    refine ((Aj.cd_proj hx).tendsCAt.andThen
      (((f.ok.drive.r_cd 0).contDiffAt.of_le (by norm_cast; omega)).tendsCAt)).congr
      ?_ .rfl
    filter_upwards [tendsto_fst.eventually h,
      tendsto_snd.eventually (continuousAt_fst.eventually
        (ge_mem_nhds (show q.1 < q.1 + 1/2 by linarith))),
      tendsto_fst.eventually (f.late.eventually s)] with z hz hy sz
    rw [sz.early f.ok _ (by dsimp; linarith)]
    simpa [Aj.proj,zsmul_eq_mul] using
      ((f.ok.drive.sheet 0).zsmul (f.n z.1) (Aj.proj z.2)).symm
  · have e : ∀ᶠ z in (l:Filter _) ×ˢ 𝓝 q, 0 < f.t z.1 + z.2.1 := by
      filter_upwards [tendsto_fst.eventually h,
        tendsto_snd.eventually (continuousAt_fst.eventually
          (le_mem_nhds (show q.1 - 1/2 < q.1 by linarith)))] with z hz hy
      linarith
    have c := f.future s hx e

    rw [← Aj.proj_eq hx] at c
    refine ((Aj.cd_proj hx).tendsCAt.andThen c).congr ?_ .rfl
    filter_upwards [e] with z hz
    rw [add_comm _ (f.t z.1), v.result_late _ _ _ hz]
    simp [Aj.proj, shift]

end Frame

theorem OK.solve [Mixed.Contract] [Comparison] (ok : v.OK) :
    ∃ H, v.r.Solution d H := by
  obtain ⟨_,_,_,s⟩ := ok.sail
  obtain ⟨N,h⟩ := eventually_atTop.mp s
  choose! u hu using h
  have late := (eventually_ge_atTop N).mono hu
  exact ⟨fun j => v.result j (u j),
    late.mono (fun _ t => t.result ok),
    fun l J n a hj ha _ hx => Frame.convergence (l:=l) ⟨ok,J,n,a,hj,ha⟩ late hx⟩

end Voyage

theorem solver [Scene.AjAPI] [SpeedAPI] [Mixed.Contract] [Comparison] :
    Solver where
  solve d ok := by
    obtain ⟨L,D,h⟩ := Scene.AjAPI.gauge ok.pin
    obtain ⟨g,hg⟩ := Guide.exists_guide (d:=d) (s:=⟨L,D⟩) ⟨ok,h⟩
    obtain ⟨pace,hp,k⟩ := Voyage.prepare hg
    refine ⟨pace,hp,fun r hr => ?_⟩
    obtain ⟨_,hv⟩ := k r hr
    exact hv.solve

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Track.solver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track
