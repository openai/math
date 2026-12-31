module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Extend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Symbol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra

/-!
# Calculus of the compact PEC variables

* Polynomials: `poly_fam` works for most operations; we set up fast
  grading rules with `poly_compile`.
* Regularity, convergence of jets and agreement of jets of the PDE.
* Locality (including one-sided); closedness.
* Formal jets: uniqueness in the time direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace ADS.Sweep
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open CEFE _root_.Set _root_.Filter Ultra
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

poly_compile [
  diagonal, curvature,
  State.tr, State.spin, State.I, State.A, State.ψ, State.v,
  State.cof, State.r, State.raw, encode,
  flip3, Sweep.dirac, principal, torsionOp, lowerSpin, lowerTr, lower, slow,
  Shadow.I, Shadow.A, Shadow.normal, Shadow.tr, shadowOf,
  mirror, mirrorLor, mirrorSpin, oddSpin
]

section

variable {k : ℕ∞ω} {d : Drum}

/-- Trace as a slot operation. -/
def traceOp (d : Drum) (x : V 4 × Shadow × State) :=
  traceGap d (sp x.1) x.2.1 x.2.2

/-- Residual as a slot operation. -/
def residOp (x : ℝ × (TAlg × Frm TAlg) × (State × Frm State) × State) :=
  let a := x.2.1.1
  let w := x.2.2.1.1
  principal (w.cof a) x.2.2.1.2 + lower x.1 a x.2.1.2 w - x.2.2.2

lemma cd_traceOp : ContDiff ℝ k (traceOp d) := by
  poly_fam [Drum.normal]
  exact d.contDiff_normal.contDiffAt.comp _ (by poly_fam)

lemma cd_residOp {x : ℝ × (TAlg × Frm TAlg) × (State × Frm State) × State}
    (hd : (x.2.2.1.1.cof x.2.1.1).det ≠ 0) :
    ContDiffAt ℝ k residOp x := by poly_fam; exact hd

lemma cd_coframe : ContDiff ℝ k (fun x : State × TAlg => x.1.cof x.2) := by poly_fam

lemma cd_stateRaw : ContDiff ℝ k (fun x : State × ℝ × TAlg => x.1.raw x.2.1 x.2.2) := by poly_fam

lemma cd_omega : ContDiff ℝ k (fun s : State => s.I.Ω) := by poly_fam

lemma cd_compactMetric : ContDiff ℝ k (fun m : Mat 4 4 => pull (eta 4) m) := by poly_fam

end

/-! ## Regularity -/

variable {k : ℕ∞ω} {n : ℕ} {P Q : Problem} {d : Drum}
  {w u : V 4 → State} {b : V 3 → State} {p : V 4} {x : V 3}
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unsplit residual from one-jets. -/
def unsplitRaw (u : Raw) (du : Frm Raw) (Y : Current) :=
  unsplit u (fun i => (du i).I) (d₁ (fun i => (du i).A)) (d₂ (fun i => (du i).r)) Y

poly_compile [unsplitRaw]

lemma unsplitAt_eq {u : V 4 → Raw} (hu : DifferentiableAt ℝ u p) (Y : Current) :
    unsplitAt u p Y = unsplitRaw (u p) (parts u p) Y := by
  let A := (ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ Tcr (Frm TAlg × Two LorAlg))
  let R := (ContinuousLinearMap.snd ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ Tcr (Frm TAlg × Two LorAlg))
  unfold unsplitAt unsplitRaw
  congr 1
  · exact funext fun _ => pd_fst hu
  · exact congrArg d₁ (funext fun _ => pd_clm_comp A hu)
  · exact congrArg d₂ (funext fun _ => pd_clm_comp R hu)

lemma cd_slowParts (α : ℝ) {f : V 4 → E} (hf : ContDiffAt ℝ (k+1) f p) :
    ContDiffAt ℝ k (slowParts α f) p :=
  contDiffAt_pi.mpr fun i => contDiffAt_const.smul (hf.pd i le_rfl)

namespace Problem

lemma cd_cof (hw : ContDiffAt ℝ k w p) (ha : ContDiffAt ℝ k P.a p) :
    ContDiffAt ℝ k (P.cof w) p := by
  poly_fam [Problem.a]
  · exact hw
  · exact ha

lemma cd_raw (hw : ContDiffAt ℝ k w p) (ha : ContDiffAt ℝ k P.a p) :
    ContDiffAt ℝ k (P.raw w) p :=
  cd_stateRaw.contDiffAt.comp _ (hw.prodMk (contDiffAt_const.prodMk ha))

lemma cd_metric (hw : ContDiffAt ℝ k w p) (ha : ContDiffAt ℝ k P.a p) :
    ContDiffAt ℝ k (P.metric w) p :=
  cd_compactMetric.contDiffAt.comp _ (cd_cof hw ha)

lemma cd_source (hw : ContDiffAt ℝ k w p) (hf : ContDiffAt ℝ k P.force (p, (w p).I.Ω)) :
    ContDiffAt ℝ k (P.source w) p :=
  hf.comp p (f := fun q => (q,(w q).I.Ω)) (contDiffAt_id.prodMk (cd_omega.contDiffAt.comp _ hw))

lemma resid_eq (P : Problem) (w : V 4 → State) :
    P.resid w = (fun p => residOp
      (P.c, (P.a p, slowParts P.α P.a p), (w p, slowParts P.α w p), P.source w p)) := by
  unfold resid residOp cof
  rfl

lemma cd_resid' (hw : ContDiffAt ℝ (k+1) w p) (ha : ContDiffAt ℝ (k+1) P.a p)
    (hf : ContDiffAt ℝ k (P.source w) p) (hd : (P.cof w p).det ≠ 0) :
    ContDiffAt ℝ k (P.resid w) p := by
  rw [resid_eq]
  have hle : k ≤ k+1 := by simp
  have a := (ha.of_le hle).prodMk (cd_slowParts P.α ha)
  have s := (hw.of_le hle).prodMk (cd_slowParts P.α hw)
  have h := (contDiffAt_const (c := P.c)).prodMk (a.prodMk (s.prodMk hf))
  refine (cd_residOp ?_).fun_comp p h
  exact hd

lemma cd_resid (hw : ContDiffAt ℝ (k+1) w p) (ha : ContDiffAt ℝ (k+1) P.a p)
    (hf : ContDiffAt ℝ k P.force (p, (w p).I.Ω)) (hd : (P.cof w p).det ≠ 0) :
    ContDiffAt ℝ k (P.resid w) p :=
  cd_resid' hw ha (cd_source (hw.of_le (by simp)) hf) hd

lemma cd_gap (hw : ContDiffAt ℝ k w p) (hz : ContDiffAt ℝ k P.shadow p) :
    ContDiffAt ℝ k (P.gap d w) p :=
  (cd_traceOp (d := d)).contDiffAt.comp _ (contDiffAt_id.prodMk (hz.prodMk hw))

end Problem

/-! ## Convergence of jets -/

namespace Problem

section

variable {ι : Type*} {l : Filter ι} {v : ι → V 4 → State}
  {x : ι → V 4} {R : ι → Problem}

lemma tendsJet_slowParts {f : ι → V 4 → E} {g : V 4 → E}
    {α : ι → ℝ} {β : ℝ} (ha : Tendsto α l (𝓝 β))
    (hf : TendsJet (n+1) l f x g p) :
    TendsJet n l (fun i => slowParts (α i) (f i)) x (slowParts β g) p := by
  apply TendsJet.pi
  intro j
  have hs : Continuous (fun a => slow a j) := by poly_fam
  exact (TendsJet.const (hs.continuousAt.tendsto.comp ha)).smul
    ((hf.fderiv_right le_rfl).clm_apply (.fixed (c := Pi.single j 1)))

lemma tendsJet_cof (hw : TendsJet n l v x w p)
    (ha : TendsJet n l (fun i => (R i).a) x P.a p) :
    TendsJet n l (fun i => (R i).cof (v i)) x (P.cof w) p :=
  (hw.prodMk ha).post cd_coframe.contDiffAt

lemma tendsJet_raw (hw : TendsJet n l v x w p)
    (ha : TendsJet n l (fun i => (R i).a) x P.a p)
    (hc : Tendsto (fun i => (R i).c) l (𝓝 P.c)) :
    TendsJet n l (fun i => (R i).raw (v i)) x (P.raw w) p :=
  (hw.prodMk ((TendsJet.const hc).prodMk ha)).post cd_stateRaw.contDiffAt

lemma tendsJet_metric (hw : TendsJet n l v x w p)
    (ha : TendsJet n l (fun i => (R i).a) x P.a p) :
    TendsJet n l (fun i => (R i).metric (v i)) x (P.metric w) p :=
  (tendsJet_cof hw ha).post cd_compactMetric.contDiffAt

lemma tendsJet_source (hx : Tendsto x l (𝓝 p)) (hw : TendsJet n l v x w p)
    (hf : TendsJet n l (fun i => (R i).force)
      (fun i => (x i, (v i (x i)).I.Ω)) P.force (p, (w p).I.Ω)) :
    TendsJet n l (fun i => (R i).source (v i)) x (P.source w) p :=
  ((TendsJet.id hx).prodMk (hw.post cd_omega.contDiffAt)).andThen hf

lemma tendsJet_resid' (hw : TendsJet (n+1) l v x w p)
    (ha : TendsJet (n+1) l (fun i => (R i).a) x P.a p)
    (hf : TendsJet n l (fun i => (R i).source (v i)) x (P.source w) p)
    (hc : Tendsto (fun i => (R i).c) l (𝓝 P.c))
    (hα : Tendsto (fun i => (R i).α) l (𝓝 P.α))
    (hd : (P.cof w p).det ≠ 0) :
    TendsJet n l (fun i => (R i).resid (v i)) x (P.resid w) p := by
  have a := (ha.of_le (Nat.le_succ _)).prodMk (tendsJet_slowParts hα ha)
  have s := (hw.of_le (Nat.le_succ _)).prodMk (tendsJet_slowParts hα hw)
  simp only [resid_eq]
  exact ((TendsJet.const hc).prodMk (a.prodMk (s.prodMk hf))).post (cd_residOp hd)

lemma tendsJet_resid (hx : Tendsto x l (𝓝 p)) (hw : TendsJet (n+1) l v x w p)
    (ha : TendsJet (n+1) l (fun i => (R i).a) x P.a p)
    (hf : TendsJet n l (fun i => (R i).force)
      (fun i => (x i, (v i (x i)).I.Ω)) P.force (p, (w p).I.Ω))
    (hc : Tendsto (fun i => (R i).c) l (𝓝 P.c))
    (hα : Tendsto (fun i => (R i).α) l (𝓝 P.α))
    (hd : (P.cof w p).det ≠ 0) :
    TendsJet n l (fun i => (R i).resid (v i)) x (P.resid w) p :=
  tendsJet_resid' hw ha (tendsJet_source hx (hw.of_le (Nat.le_succ _)) hf) hc hα hd

lemma tendsJet_gap (hx : Tendsto x l (𝓝 p)) (hw : TendsJet n l v x w p)
    (hz : TendsJet n l (fun i => (R i).shadow) x P.shadow p) :
    TendsJet n l (fun i => (R i).gap d (v i)) x (P.gap d w) p :=
  ((TendsJet.id hx).prodMk (hz.prodMk hw)).post (cd_traceOp (d := d)).contDiffAt

end
end Problem

namespace Problem

variable {R : Hy Problem} {v : Hy (V 4 → State)} {q : Hy (V 4)}

lemma nearJet_slowParts {f : Hy (V 4 → E)} {g : V 4 → E}
    {α : Hy ℝ} {β : ℝ} (ha : Near (𝓝 β) α)
    (hf : NearJet (n+1) f g q p) :
    NearJet n (slowParts α f) (slowParts β g) q p :=
  ⟨hf.point, tendsJet_slowParts ha hf.tendsJet⟩

lemma nearJet_cof (hw : NearJet n v w q p) (ha : NearJet n R.a P.a q p) :
    NearJet n (R.cof v) (P.cof w) q p :=
  ⟨hw.point, tendsJet_cof hw.tendsJet ha.tendsJet⟩

lemma nearJet_raw (hw : NearJet n v w q p) (ha : NearJet n R.a P.a q p)
    (hc : Near (𝓝 P.c) R.c) :
    NearJet n (R.raw v) (P.raw w) q p :=
  ⟨hw.point, tendsJet_raw hw.tendsJet ha.tendsJet hc⟩

lemma nearJet_metric (hw : NearJet n v w q p) (ha : NearJet n R.a P.a q p) :
    NearJet n (R.metric v) (P.metric w) q p :=
  ⟨hw.point, tendsJet_metric hw.tendsJet ha.tendsJet⟩

lemma nearJet_source (hw : NearJet n v w q p)
    (hf : NearJet n R.force P.force (q,(v q).I.Ω) (p,(w p).I.Ω)) :
    NearJet n (R.source v) (P.source w) q p :=
  ⟨hw.point, tendsJet_source hw.point hw.tendsJet hf.tendsJet⟩

lemma nearJet_resid' (hw : NearJet (n+1) v w q p) (ha : NearJet (n+1) R.a P.a q p)
    (hf : NearJet n (R.source v) (P.source w) q p)
    (hc : Near (𝓝 P.c) R.c) (hα : Near (𝓝 P.α) R.α) (hd : (P.cof w p).det ≠ 0) :
    NearJet n (R.resid v) (P.resid w) q p :=
  ⟨hw.point, tendsJet_resid' hw.tendsJet ha.tendsJet hf.tendsJet hc hα hd⟩

lemma nearJet_resid (hw : NearJet (n+1) v w q p) (ha : NearJet (n+1) R.a P.a q p)
    (hf : NearJet n R.force P.force (q,(v q).I.Ω) (p,(w p).I.Ω))
    (hc : Near (𝓝 P.c) R.c) (hα : Near (𝓝 P.α) R.α) (hd : (P.cof w p).det ≠ 0) :
    NearJet n (R.resid v) (P.resid w) q p :=
  ⟨hw.point, tendsJet_resid hw.point hw.tendsJet ha.tendsJet hf.tendsJet hc hα hd⟩

lemma nearJet_gap (hw : NearJet n v w q p) (hz : NearJet n R.shadow P.shadow q p) :
    NearJet n (R.gap d v) (P.gap d w) q p :=
  ⟨hw.point, tendsJet_gap hw.point hw.tendsJet hz.tendsJet⟩

end Problem

/-! ## Jets to all orders -/

lemma Agree.of_nearJet {f g : E → F} {a : E} (h : ∀ n, NearJet n g f a a) :
    Agree f g a :=
  .of_iter (contDiffAt_infty.mpr fun n => (h n).cd₀)
    (contDiffAt_infty.mpr fun n => ev_const.mp (h n).cd)
    (fun n => tendsto_nhds_unique ((h n).iter n le_rfl) tendsto_const_nhds)

lemma Agree.nearJet {f g : E → F} {a : E} (h : Agree f g a) (n : ℕ) :
    NearJet n g f a a := by
  refine ⟨.const _, h.left.of_le (cast_le_infty _),
    Eventually.of_forall (fun _ => h.right.of_le (cast_le_infty _)), fun j _ => ?_⟩
  rw [h.iter]
  exact tendsto_const_nhds

namespace Problem

lemma agree_raw (hw : Agree w u p) (ha : Agree P.a Q.a p) (hc : P.c = Q.c) :
    Agree (P.raw w) (Q.raw u) p :=
  .of_nearJet fun n => nearJet_raw (hw.nearJet n) (ha.nearJet n) (hc ▸ .const _)

lemma agree_source (hw : Agree w u p) (hf : Agree P.force Q.force (p,(w p).I.Ω)) :
    Agree (P.source w) (Q.source u) p :=
  hf.comp (f := fun q => (q,(w q).I.Ω)) (Agree.id.prodMk (hw.post cd_omega.contDiffAt))

lemma agree_resid' (hw : Agree w u p) (ha : Agree P.a Q.a p)
    (hf : Agree (P.source w) (Q.source u) p) (hc : P.c = Q.c) (hα : P.α = Q.α)
    (hd : (P.cof w p).det ≠ 0) :
    Agree (P.resid w) (Q.resid u) p :=
  .of_nearJet fun n => nearJet_resid' (hw.nearJet _) (ha.nearJet _) (hf.nearJet n)
    (hc ▸ .const _) (hα ▸ .const _) hd

lemma agree_resid (hw : Agree w u p) (ha : Agree P.a Q.a p)
    (hf : Agree P.force Q.force (p,(w p).I.Ω)) (hc : P.c = Q.c) (hα : P.α = Q.α)
    (hd : (P.cof w p).det ≠ 0) :
    Agree (P.resid w) (Q.resid u) p :=
  agree_resid' hw ha (agree_source hw hf) hc hα hd

lemma agree_gap (hw : Agree w u p) (hz : Agree P.shadow Q.shadow p) :
    Agree (P.gap d w) (Q.gap d u) p :=
  .of_nearJet fun n => nearJet_gap (hw.nearJet n) (hz.nearJet n)

end Problem

/-! ## Geometry -/

lemma isOpen_thread : IsOpen {m : Mat 4 4 | Thread m 0} := by
  have hc : Continuous (fun m : Mat 4 4 => m *ᵥ join 1 (0 : V 3)) := by poly_fam
  refine isOpen_iff_mem_nhds.mpr fun m (hm : Thread m 0) => ?_
  filter_upwards [hm.toTimeFrame.eventually, hc.continuousAt
    (isOpen_timelike.mem_nhds hm.time)] with _ ht hv using ⟨ht,hv⟩

lemma Robust.thread {m : Hy (Mat 4 4)} (h : Robust m) : Ev (Thread m 0) := by
  obtain ⟨m₀, ht, hn⟩ := h
  exact hn.tendsto (isOpen_thread.mem_nhds ht)

lemma Upright.of_thread {m : Mat 4 4} (h : Thread m 0) : Upright (pull (eta 4) m) :=
  ⟨h.toTimeFrame.sliced, (h.toTimeFrame.time_iff _).mpr (join_eq_tx .. ▸ h.time)⟩

namespace Problem

namespace Sol

variable (h : P.Sol d w p)
include h

lemma cd_cof : ContDiffAt ℝ 2 (P.cof w) p :=
  Problem.cd_cof h.cd h.valid.cd_a

lemma cd_metric : ContDiffAt ℝ 2 (P.metric w) p :=
  Problem.cd_metric h.cd h.valid.cd_a

lemma cd_raw : ContDiffAt ℝ 2 (P.raw w) p :=
  Problem.cd_raw h.cd h.valid.cd_a

lemma cd_source : ContDiffAt ℝ 2 (P.source w) p :=
  Problem.cd_source h.cd (h.valid.cd_force _)

lemma cd_resid : ContDiffAt ℝ 1 (P.resid w) p :=
  Problem.cd_resid' h.cd h.valid.cd_a (h.cd_source.of_le (by norm_num)) h.thread.det

lemma upright : Upright (P.metric w p) :=
  .of_thread h.thread

end Sol

lemma plumb {K : Set (V 4)}
    (h : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q) :
    Plumb d (P.lor w) K :=
  fun p hp => (h p hp).mono fun _ h => ⟨h.upright,rfl,h.cd_metric.continuousAt.continuousWithinAt⟩

end Problem

/-! ## Locality -/

section

variable {s : Set (V 4)} {κ : ℝ}

lemma parts_congr_rel {f g : V 4 → E} (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (he : f =ᶠ[𝓝[s] p] g) : parts f p = parts g p := by
  unfold parts pd
  rw [fderiv_congr_rel hs hp hf hg he]

lemma slowParts_congr_rel {f g : V 4 → E} {α : ℝ} (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (he : f =ᶠ[𝓝[s] p] g) : slowParts α f p = slowParts α g p := by
  unfold slowParts
  rw [parts_congr_rel hs hp hf hg he]

lemma unsplitAt_congr_rel {f g : V 4 → Raw} (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (he : f =ᶠ[𝓝[s] p] g) (Y : Current) :
    unsplitAt f p Y = unsplitAt g p Y := by
  unfold unsplitAt
  rw [he.eq_of_nhdsWithin hp]
  congr 1
  · exact parts_congr_rel hs hp hf.fst hg.fst (he.fun_comp Raw.I)
  · exact congrArg d₁ (parts_congr_rel hs hp hf.snd.fst hg.snd.fst (he.fun_comp Raw.A))
  · exact congrArg d₂ (parts_congr_rel hs hp hf.snd.snd hg.snd.snd (he.fun_comp Raw.r))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Exact.congr_rel {f g : V 4 → Raw} {Y : Current}
    (h : Exact f κ p Y) (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (he : f =ᶠ[𝓝[s] p] g) :
    Exact g κ p Y :=
  ⟨he.eq_of_nhdsWithin hp ▸ h.det, he.eq_of_nhdsWithin hp ▸ h.normEq,
    (unsplitAt_congr_rel hs hp hf hg he Y).symm.trans h.eqn⟩

namespace Problem

lemma resid_congr
    (hw : w p = u p)
    (hdw : slowParts P.α w p = slowParts Q.α u p)
    (ha : P.a p = Q.a p)
    (hda : slowParts P.α P.a p = slowParts Q.α Q.a p)
    (hc : P.c = Q.c)
    (hf : P.source w p = Q.source u p) :
    P.resid w p = Q.resid u p := by
  unfold resid cof
  rw [hw, hdw, ha, hda, hc, hf]

lemma resid_congr_rel (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hw : DifferentiableAt ℝ w p) (hu : DifferentiableAt ℝ u p)
    (he : w =ᶠ[𝓝[s] p] u) :
    P.resid w p = P.resid u p :=
  resid_congr (he.eq_of_nhdsWithin hp) (slowParts_congr_rel hs hp hw hu he)
    rfl rfl rfl (congrArg (fun s : State => P.force (p,s.I.Ω)) (he.eq_of_nhdsWithin hp))

lemma Sol.congr_rel (h : P.Sol d w p)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hu : ContDiffAt ℝ 2 u p) (he : w =ᶠ[𝓝[s] p] u) :
    P.Sol d u p := by
  refine ⟨h.valid, hu, ?_, ?_, fun hm => ?_⟩
  · unfold cof
    rw [← he.eq_of_nhdsWithin hp]
    exact h.thread
  · exact (resid_congr_rel hs hp (h.cd.differentiableAt (by norm_num))
      (hu.differentiableAt (by norm_num)) he).symm.trans h.eqn
  · unfold gap
    rw [← he.eq_of_nhdsWithin hp]
    exact h.bc hm

lemma Sol.congr (h : P.Sol d w p) (hp : p ∈ d.tube)
    (hu : ContDiffAt ℝ 2 u p) (he : w =ᶠ[𝓝[d.tube] p] u) :
    P.Sol d u p :=
  h.congr_rel d.uniqueDiffOn_tube hp hu he

lemma Sol.extend [Seeley.Theory] (h : P.Sol d w p) (hp : p ∈ d.tube) :
    P.Sol d (d.extend w) p :=
  h.congr hp (d.collar.cd_extend_here (cast_le_infty 2) hp h.cd.contDiffWithinAt)
    (eventually_mem_nhdsWithin.mono fun _ h => (d.collar.extend_eq h).symm)

lemma Full.congr_rel (h : P.Full w κ p) (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hw : DifferentiableAt ℝ (P.raw w) p) (hu : DifferentiableAt ℝ (P.raw u) p)
    (he : w =ᶠ[𝓝[s] p] u) :
    P.Full u κ p :=
  ⟨h.1.congr_rel hs hp hw hu (he.mono fun q h =>
      congrArg (fun s : State => s.raw P.c (P.a q)) h), he.eq_of_nhdsWithin hp ▸ h.2⟩

/-! ## Closedness of Full -/

lemma Full.defect (h : P.Full w κ p) : P.defect w κ p = 0 := by
  unfold Problem.defect
  have : (w p).I.dot (w p).I = κ := h.1.normEq
  rw [this, h.1.eqn, h.2]
  simp

lemma full_of_defect (hd : (P.cof w p).det ≠ 0)
    (h : P.defect w κ p = 0) : P.Full w κ p := by
  unfold defect at h
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    norm_eq_zero, norm_eq_zero, abs_eq_zero, sub_eq_zero] at h
  exact ⟨⟨hd,h.1.2,h.1.1⟩,h.2⟩

lemma cd_unsplit {f : V 4 → Raw} {Y : V 4 → Current}
    (hf : ContDiffAt ℝ (k+1) f p) (hy : ContDiffAt ℝ k Y p) :
    ContDiffAt ℝ k (fun q => unsplitAt f q (Y q)) p := by
  poly_fam [parts]
  · exact hf.of_le (by simp)
  · exact cd_parts hf.fst
  · exact cd_parts hf.snd.fst
  · exact cd_parts hf.snd.snd
  · exact hy

lemma Sol.cd_unsplit (h : P.Sol d w p) :
    ContDiffAt ℝ 1 (fun q => unsplitAt (P.raw w) q 0) p :=
  Problem.cd_unsplit h.cd_raw contDiffAt_const

lemma Sol.defect_continuous (h : P.Sol d w p) (κ : ℝ) :
    ContinuousAt (P.defect w κ) p := by
  have hI : ContinuousAt (fun q => (w q).I.dot (w q).I - κ) p := by
    poly_fam; exact h.cd.continuousAt
  have hψ : ContinuousAt (fun q => (w q).ψ) p := by
    poly_fam; exact h.cd.continuousAt
  exact (h.cd_unsplit.continuousAt.norm.add hI.abs).add hψ.norm

lemma Sol.full_of_closure (h : P.Sol d w p) (he : p ∈ closure {q | P.Full w κ q}) :
    P.Full w κ p := by
  refine full_of_defect h.thread.det ?_
  have := mem_closure_iff_nhdsWithin_neBot.mp he
  exact tendsto_nhds_unique_of_eventuallyEq
    ((h.defect_continuous κ).continuousWithinAt (s := {q | P.Full w κ q}))
    tendsto_const_nhds (eventually_mem_nhdsWithin.mono fun _ => Full.defect)

end Problem
end

/-! ## Bottom and corner -/

section

variable {s : Set (V 3)} {κ : ℝ}

lemma cd_bottom {m : ℕ} {x : V m} {t : ℝ} : ContDiffAt ℝ k (tx t) x :=
  contDiffAt_const.tx contDiffAt_id

lemma cd_slice {m : ℕ} {x : V m} {t : ℝ} {f : V (m+1) → E} (hf : ContDiffAt ℝ k f (tx t x)) :
    ContDiffAt ℝ k (f ∘ tx t) x :=
  hf.comp _ cd_bottom

lemma parts3_congr_rel {f g : V 3 → E} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : f =ᶠ[𝓝[s] x] g) : parts3 f x = parts3 g x := by
  unfold parts3 pd
  rw [fderiv_congr_rel hs hx hf hg he]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.SliceCons.congr_rel {f g : V 3 → RawSp} {Y₀ : V 4}
    (h : SliceCons f x Y₀) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : f =ᶠ[𝓝[s] x] g) : SliceCons g x Y₀ := by
  unfold SliceCons
  refine Eq.trans ?_ h
  symm
  congr 1
  · exact he.eq_of_nhdsWithin hx
  · exact parts3_congr_rel hs hx hf.fst hg.fst (he.fun_comp RawSp.I)
  · exact congrArg curl3 (parts3_congr_rel hs hx hf.snd.fst hg.snd.fst (he.fun_comp RawSp.A))
  · exact congrArg div3 (parts3_congr_rel hs hx hf.snd.snd hg.snd.snd (he.fun_comp RawSp.r))

namespace Problem

lemma cd_data (hb : ContDiffAt ℝ k b x) (ha : ContDiffAt ℝ k P.a (tx 0 x)) :
    ContDiffAt ℝ k (P.data b) x :=
  rawSpCL.contDiff.contDiffAt.comp _ (cd_stateRaw.contDiffAt.comp _
    (hb.prodMk (contDiffAt_const.prodMk (cd_slice ha))))

lemma Initial.congr_rel {b' : V 3 → State} (h : P.Initial b κ x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (ha : ContDiffAt ℝ 1 P.a (tx 0 x))
    (hb : ContDiffAt ℝ 1 b x) (hb' : ContDiffAt ℝ 1 b' x)
    (he : b =ᶠ[𝓝[s] x] b') :
    P.Initial b' κ x :=
  ⟨h.constraint.congr_rel hs hx ((cd_data hb ha).differentiableAt one_ne_zero)
      ((cd_data hb' ha).differentiableAt one_ne_zero)
      (he.mono fun y e => congrArg (fun z : State => (z.raw P.c (P.a (tx 0 y))).spatial) e),
    he.eq_of_nhdsWithin hx ▸ h.normEq,
    he.eq_of_nhdsWithin hx ▸ h.ψ⟩

lemma Sol.constraint_iff (hs : P.Sol d w (tx 0 x)) :
    SliceCons (P.data (w ∘ tx 0)) x 0 ↔
      (unsplitAt (P.raw w) (tx 0 x) 0).spatial = 0 :=
  sliceCons_iff (hs.cd_raw.differentiableAt (by norm_num)) 0

lemma Full.initial (h : P.Full w κ (tx 0 x)) (hs : P.Sol d w (tx 0 x)) :
    P.Initial (w ∘ tx 0) κ x :=
  ⟨hs.constraint_iff.mpr (by rw [h.1.eqn]; rfl), h.1.normEq, h.2⟩

lemma seed_zero {s : Set (V 3)} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hsol : P.Sol d w (tx 0 x))
    (hi : ∀ᶠ y in 𝓝[s] x, P.Initial (w ∘ tx 0) κ y) :
    P.seed w κ (tx 0 x) = 0 := by
  let f (q : V 4) := (w q).ψ
  have hf : DifferentiableAt ℝ f (tx 0 x) := by
    unfold f
    poly_fam
    exact hsol.cd.differentiableAt (by norm_num)
  have hz : f ∘ tx 0 =ᶠ[𝓝[s] x] fun _ => 0 := hi.mono fun _ h => h.ψ
  have ht : tail (parts f (tx 0 x)) = 0 := by
    rw [← parts3_slice hf]
    change parts3 (f ∘ tx 0) x = _
    rw [parts3_congr_rel hs hx
      (hf.comp _ ((cd_bottom (k := 1)).differentiableAt one_ne_zero))
      (differentiableAt_const _) hz]
    ext
    simp [parts3,pd]
  have h := hi.self_of_nhdsWithin hx
  unfold seed
  have hv : (w (tx 0 x)).I.dot (w (tx 0 x)).I = κ := h.normEq
  have hf0 : (w (tx 0 x)).ψ = 0 := h.ψ
  unfold f at ht
  rw [hsol.constraint_iff.mp h.constraint, hv, hf0, ht]
  simp

end Problem
end

namespace Problem

lemma resid_flat (hp : p ∈ d.tube) (hs : ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q)
    (hw : ContDiffAt ℝ ∞ w p) (ha : ContDiffAt ℝ ∞ P.a p)
    (hf : ContDiffAt ℝ ∞ P.force (p,(w p).I.Ω)) :
    FlatAt (P.resid w) p :=
  .of_zero_rel d.uniqueDiffOn_tube hp
    (cd_resid hw ha hf (hs.self_of_nhdsWithin hp).thread.det)
    (hs.mono fun _ h => h.eqn)

lemma gap_flat (hp : p ∈ d.wall) (hs : ∀ᶠ q in 𝓝[d.wall] p, P.gap d w q = 0) :
    FlatAt (P.gap d w ∘ d.retract) p :=
  .congr .zero (((Drum.tendsto_retract hp).eventually hs).mono fun _ => Eq.symm)

lemma corner (hx : x ∈ d.rim) (hs : ∀ᶠ q in 𝓝[d.tube] (tx 0 x), P.Sol d w q)
    (hw : ContDiffAt ℝ ∞ w (tx 0 x)) (ha : ContDiffAt ℝ ∞ P.a (tx 0 x))
    (hf : ContDiffAt ℝ ∞ P.force (tx 0 x,(w (tx 0 x)).I.Ω))
    (hb : Agree (w ∘ tx 0) b x) :
    P.Corner d b x := by
  have hp := Drum.tx_mem_wall (t := 0) |>.mpr hx
  refine ⟨w,hw,hb.flat,resid_flat (d.wall_subset_tube hp) hs hw ha hf,gap_flat hp ?_⟩
  filter_upwards [hs.filter_mono (nhdsWithin_mono _ d.wall_subset_tube),
    eventually_mem_nhdsWithin] with _ h hq using h.bc hq

lemma corner_of_sol (hx : x ∈ d.rim) (hs : ∀ᶠ q in 𝓝[d.tube] (tx 0 x), P.Sol d w q)
    (hw : ContDiffAt ℝ ∞ w (tx 0 x)) (ha : ContDiffAt ℝ ∞ P.a (tx 0 x))
    (hn : P.Nice d (tx 0 x)) (hb : ContDiffAt ℝ ∞ b x)
    (he : w ∘ tx 0 =ᶠ[𝓝[d.base] x] b) :
    P.Corner d b x :=
  corner hx hs hw ha (hn.smooth_force _).cd (.of_eq_rel d.uniqueDiffOn_base
    (d.rim_subset_base hx) (cd_slice hw) hb he)

lemma Corner.congr {b' : V 3 → State} (h : P.Corner d b x) (hb : Agree b b' x) :
    P.Corner d b' x := by
  obtain ⟨w,hw,hb₀,hr,hg⟩ := h
  exact ⟨w,hw,((Agree.of_flat (cd_slice hw) hb₀).trans hb).flat,hr,hg⟩

lemma Corner.agree (h : P.Corner d b x) (hx : x ∈ d.rim)
    (ha : Agree P.a Q.a (tx 0 x)) (hz : Agree P.shadow Q.shadow (tx 0 x))
    (hf : Agree P.force Q.force (tx 0 x,(b x).I.Ω)) (hc : P.c = Q.c) (hα : P.α = Q.α)
    (hd : ((b x).cof (P.a (tx 0 x))).det ≠ 0) :
    Q.Corner d b x := by
  obtain ⟨w,hw,hb,hr,hg⟩ := h
  rw [← sub_eq_zero.mp hb.val] at hd hf
  refine ⟨w,hw,hb,(agree_resid (.refl hw) ha hf hc hα hd).symm.flat_left hr,?_⟩
  have hp := Drum.tx_mem_wall (t := 0) |>.mpr hx
  have h : Agree (P.gap d w) (Q.gap d w) (d.retract (tx 0 x)) := by
    rw [Drum.retract_eq hp]
    exact agree_gap (.refl hw) hz
  exact (h.symm.comp (.refl (Drum.contDiffAt_retract hp))).flat_left hg

lemma Corner.gap (h : P.Corner d b x) (hx : x ∈ d.rim) :
    traceGap d x (P.shadow (tx 0 x)) (b x) = 0 := by
  obtain ⟨w,-,hb,-,hg⟩ := h
  have hp := Drum.tx_mem_wall (t := 0) |>.mpr hx
  simpa only [Function.comp_apply, Drum.retract_eq hp, Problem.gap, sp_tx,
    sub_eq_zero.mp hb.val] using hg.val

end Problem

/-! ## Bands of formal Taylor coefficients

Comparing smooth jets with time order ≤ k (all spatial orders).
For uniqueness of formal PEC solutions we write the equation in
evolution form, then induct on time order. -/

section

variable {m : ℕ} {t : ℝ} {a : V m} {f g : V (m+1) → E}

/-- Repeated time derivative. -/
def times (n : ℕ) (f : V (m+1) → E) : V (m+1) → E :=
  pds (List.replicate n 0) f

lemma times_zero : times 0 f = f := rfl

lemma times_succ : times (n+1) f = pd 0 (times n f) := rfl

lemma times_succ' : times (n+1) f = times n (pd 0 f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times_succ, ih]; rfl

lemma cd_times {z : V (m+1)} (hf : ContDiffAt ℝ (k+n) f z) :
    ContDiffAt ℝ k (times n f) z :=
  hf.pds _ (by simp)

/-- Compare smooth jets through a band. -/
structure Band (n : ℕ) (f g : V (m+1) → E) (t : ℝ) (a : V m) : Prop where
  left : ContDiffAt ℝ ∞ f (tx t a)
  right : ContDiffAt ℝ ∞ g (tx t a)
  eqs (j : ℕ) : j ≤ n → Agree (times j f ∘ tx t) (times j g ∘ tx t) a

lemma Agree.times (h : Agree f g (tx t a)) (n : ℕ) :
    Agree (times n f) (times n g) (tx t a) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.pd 0

lemma Agree.band (h : Agree f g (tx t a)) (n : ℕ) :
    Band n f g t a :=
  ⟨h.left,h.right,fun j _ => (h.times j).comp (.refl cd_bottom)⟩

lemma Agree.congr {f g f' g' : E → F} {z : E} (h : Agree f g z)
    (he : f =ᶠ[𝓝 z] f') (he' : g =ᶠ[𝓝 z] g') :
    Agree f' g' z :=
  (Agree.of_eq h.left he).symm.trans (h.trans (Agree.of_eq h.right he'))

namespace Band

lemma of_le {j : ℕ} (h : Band n f g t a) (hle : j ≤ n) : Band j f g t a :=
  ⟨h.left,h.right,fun k hk => h.eqs k (hk.trans hle)⟩

lemma bottom (h : Band n f g t a) : Agree (f ∘ tx t) (g ∘ tx t) a :=
  h.eqs 0 (Nat.zero_le n)

lemma val (h : Band n f g t a) : f (tx t a) = g (tx t a) :=
  h.bottom.val

lemma zero (hf : ContDiffAt ℝ ∞ f (tx t a)) (hg : ContDiffAt ℝ ∞ g (tx t a))
    (hb : Agree (f ∘ tx t) (g ∘ tx t) a) : Band 0 f g t a :=
  ⟨hf,hg,fun _ hj => by cases hj; exact hb⟩

lemma succ (h : Band n f g t a) (ht : Band n (pd 0 f) (pd 0 g) t a) :
    Band (n+1) f g t a := by
  refine ⟨h.left,h.right,fun j hj => ?_⟩
  cases j with
  | zero => exact h.bottom
  | succ j =>
    rw [times_succ',times_succ']
    exact ht.eqs j (Nat.le_of_succ_le_succ hj)

lemma time (h : Band (n+1) f g t a) : Band n (pd 0 f) (pd 0 g) t a := by
  refine ⟨h.left.pd 0 (by simp), h.right.pd 0 (by simp), fun j hj => ?_⟩
  rw [← times_succ', ← times_succ']
  exact h.eqs _ (Nat.succ_le_succ hj)

lemma refl (hf : ContDiffAt ℝ ∞ f (tx t a)) : Band n f f t a :=
  (Agree.refl hf).band n

lemma symm (h : Band n f g t a) : Band n g f t a :=
  ⟨h.right,h.left,fun j hj => (h.eqs j hj).symm⟩

lemma trans {g' : V (m+1) → E} (h : Band n f g t a) (h' : Band n g g' t a) :
    Band n f g' t a :=
  ⟨h.left,h'.right,fun j hj => (h.eqs j hj).trans (h'.eqs j hj)⟩

lemma congr {f' g' : V (m+1) → E} (h : Band n f g t a)
    (he : f =ᶠ[𝓝 (tx t a)] f') (he' : g =ᶠ[𝓝 (tx t a)] g') :
    Band n f' g' t a :=
  ((Agree.of_eq h.left he).symm.band n).trans (h.trans ((Agree.of_eq h.right he').band n))

private lemma ev_fin {z : E} {i : E → F} (hi : ContDiffAt ℝ ∞ i z) (j : ℕ) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ j i y :=
  (hi.of_le (cast_le_infty j)).eventually (by simp)

private lemma tx_tendsto : Tendsto (tx t) (𝓝 a) (𝓝 (tx t a)) :=
  (cd_bottom (k := ∞)).continuousAt

lemma prodMk {f' g' : V (m+1) → F} (h : Band n f g t a) (h' : Band n f' g' t a) :
    Band n (fun z => (f z,f' z)) (fun z => (g z,g' z)) t a := by
  refine ⟨h.left.prodMk h'.left,h.right.prodMk h'.right,fun j hj => ?_⟩
  let l := List.replicate j (0 : Fin (m+1))
  refine ((h.eqs j hj).prodMk (h'.eqs j hj)).congr ?_ ?_
  · filter_upwards [tx_tendsto.eventually (ev_fin h.left l.length),
      tx_tendsto.eventually (ev_fin h'.left l.length)]
      with _ hf hf' using (pds_prodMk hf hf').symm
  · filter_upwards [tx_tendsto.eventually (ev_fin h.right l.length),
      tx_tendsto.eventually (ev_fin h'.right l.length)]
      with _ hg hg' using (pds_prodMk hg hg').symm

lemma pi {ι : Type} [Fintype ι] {f g : V (m+1) → ι → E}
    (h : ∀ i, Band n (fun z => f z i) (fun z => g z i) t a) :
    Band n f g t a := by
  have hf := contDiffAt_pi.mpr fun i => (h i).left
  have hg := contDiffAt_pi.mpr fun i => (h i).right
  refine ⟨hf,hg,fun j hj => .pi fun i => ((h i).eqs j hj).congr ?_ ?_⟩
  · filter_upwards [tx_tendsto.eventually (ev_fin hf (List.replicate j (0 : Fin (m+1))).length)]
      with _ hf using pds_apply hf i
  · filter_upwards [tx_tendsto.eventually (ev_fin hg (List.replicate j (0 : Fin (m+1))).length)]
      with _ hg using pds_apply hg i

private lemma slide (hf : ContDiffAt ℝ ∞ f (tx t a)) (i : Fin m) (j : ℕ) :
    pd i (times j f ∘ tx t) =ᶠ[𝓝 a] times j (pd i.succ f) ∘ tx t := by
  let l := List.replicate j (0 : Fin (m+1))
  filter_upwards [tx_tendsto.eventually (ev_fin hf (l.length+1))] with x hx
  rw [Nat.cast_add, Nat.cast_one] at hx
  have hd := (hx.pds l (le_of_eq (add_comm 1 _))).differentiableAt one_ne_zero
  exact (pd_tx_right hd i).trans (pds_pd_comm hx i.succ).symm

lemma space (h : Band n f g t a) (i : Fin m) :
    Band n (pd i.succ f) (pd i.succ g) t a :=
  ⟨h.left.pd i.succ (by simp), h.right.pd i.succ (by simp),
    fun j hj => ((h.eqs j hj).pd i).congr (slide h.left i j) (slide h.right i j)⟩

private lemma diff {j : E → F}
    (hf : ContDiffAt ℝ ∞ f (tx t a)) (hj : ContDiffAt ℝ ∞ j (f (tx t a))) :
    (fun z => fderiv ℝ j (f z) (pd 0 f z)) =ᶠ[𝓝 (tx t a)] pd 0 (fun z => j (f z)) := by
  filter_upwards [ev_fin hf 1, hf.continuousAt.eventually (ev_fin hj 1)] with z hf hj
  exact (pd_comp (hj.differentiableAt (by simp)) (hf.differentiableAt (by simp))).symm

@[elab_without_expected_type]
lemma post {j : E → F} (h : Band n f g t a)
    (hj : ContDiffAt ℝ ∞ j (f (tx t a))) :
    Band n (fun z => j (f z)) (fun z => j (g z)) t a := by
  induction n generalizing E with
  | zero =>
    exact .zero (hj.comp _ h.left) ((h.val ▸ hj).comp _ h.right) (h.bottom.post hj)
  | succ n ih =>
    have b := h.of_le (Nat.le_succ _)
    refine (ih b hj).succ ?_
    have m := ih (j := fun y => fderiv ℝ j y.1 y.2) (b.prodMk h.time)
      (((hj.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).comp
        (f := @Prod.fst E E) (f (tx t a), pd 0 f (tx t a)) contDiffAt_fst).clm_apply contDiffAt_snd)
    exact m.congr (diff h.left hj) (diff h.right (h.val ▸ hj))

lemma pds_eq (h : Band n f g t a) (l : List (Fin (m+1))) (hl : l.length ≤ n) :
    pds l f (tx t a) = pds l g (tx t a) := by
  induction n generalizing f g l with
  | zero =>
    have : l = [] := by simpa using hl
    subst l
    exact h.val
  | succ n ih =>
    induction l using List.reverseRecOn with
    | nil => exact h.val
    | append_singleton l i _ =>
      rw [pds_append,pds_append]
      have he : Band n (pd i f) (pd i g) t a := by
        cases i using Fin.cases with
        | zero => exact h.time
        | succ i => exact (h.space i).of_le (Nat.le_succ _)
      exact ih he l (by simpa using hl)

lemma agree (h : ∀ n, Band n f g t a) : Agree f g (tx t a) := by
  refine .of_iter (h 0).left (h 0).right fun n => ?_
  apply ContinuousMultilinearMap.ext
  intro v
  rw [iteratedFDeriv_apply_eq_sum_pds ((h n).left.of_le (cast_le_infty _)),
    iteratedFDeriv_apply_eq_sum_pds ((h n).right.of_le (cast_le_infty _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h n).pds_eq _ (by simp)]

lemma add {f' g' : V (m+1) → E} (h : Band n f g t a) (h' : Band n f' g' t a) :
    Band n (fun z => f z + f' z) (fun z => g z + g' z) t a :=
  (h.prodMk h').post (contDiffAt_fst.add contDiffAt_snd)

lemma sub {f' g' : V (m+1) → E} (h : Band n f g t a) (h' : Band n f' g' t a) :
    Band n (fun z => f z - f' z) (fun z => g z - g' z) t a :=
  (h.prodMk h').post (contDiffAt_fst.sub contDiffAt_snd)

end Band

lemma Agree.add {f g f' g' : E → F} {y : E} (h : Agree f g y) (h' : Agree f' g' y) :
    Agree (fun z => f z + f' z) (fun z => g z + g' z) y := by
  have := (h.prodMk h').post (contDiffAt_fst.add contDiffAt_snd)
  exact this

lemma Agree.sub {f g f' g' : E → F} {y : E} (h : Agree f g y) (h' : Agree f' g' y) :
    Agree (fun z => f z - f' z) (fun z => g z - g' z) y := by
  have := (h.prodMk h').post (contDiffAt_fst.sub contDiffAt_snd)
  exact this
end

/-! ## Normal form and formal uniqueness -/

open Symbol

/-- The tuple of (slowed) spatial derivatives; zero in the time component. -/
def spaceParts (α : ℝ) (f : V 4 → E) (p : V 4) : Frm E :=
  Fin.cons 0 (tail (slowParts α f p))

lemma principal_split (m : Mat 4 4) (α : ℝ) (w : V 4 → State) (p : V 4) :
    principal m (slowParts α w p) =
      symbol m dt (pd 0 w p) + principal m (spaceParts α w p) := by
  rw [principal_eq, Fin.sum_univ_succ, principal_eq]
  conv_rhs => rw [Fin.sum_univ_succ]
  have : slowParts α w p 0 = pd 0 w p := one_smul ℝ _
  simp only [spaceParts, Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, this]
  rfl

lemma cd_spaceParts (α : ℝ) {f : V 4 → E} (hf : ContDiffAt ℝ (k+1) f p) :
    ContDiffAt ℝ k (spaceParts α f) p := by
  apply contDiffAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact contDiffAt_const
  | succ i =>
    simp only [spaceParts, Fin.cons_succ]
    exact contDiffAt_pi.mp (cd_slowParts α hf) i.succ

lemma Band.spaceParts {f g : V 4 → E} {t : ℝ} (h : Band n f g t x) (α : ℝ) :
    Band n (spaceParts α f) (spaceParts α g) t x := by
  apply Band.pi
  intro i
  cases i using Fin.cases with
  | zero => exact Band.refl (contDiffAt_const (c := (0 : E)))
  | succ i =>
    simp only [Sweep.spaceParts, Fin.cons_succ]
    exact (h.space i).post ((contDiffAt_const (c := slow α i.succ)).smul contDiffAt_id)

def slopeOp (x : ℝ × (TAlg × Frm TAlg) × (State × Frm State) × State) : State :=
  -(normalize (x.2.2.1.1.cof x.2.1.1) (residOp x))

lemma cd_slopeOp {x : ℝ × (TAlg × Frm TAlg) × (State × Frm State) × State}
    (h : TimeFrame (x.2.2.1.1.cof x.2.1.1)) :
    ContDiffAt ℝ ∞ slopeOp x := by
  have hn := (cd_normalize h).fun_comp x (f := fun y => y.2.2.1.1.cof y.2.1.1) (by poly_fam)
  exact (hn.clm_apply (cd_residOp h.det)).neg

namespace Problem

/-- Prescribed time derivative in normal form; only takes spatial derivatives of w. -/
def slope (P : Problem) (w : V 4 → State) (p : V 4) : State :=
  slopeOp (P.c, (P.a p, slowParts P.α P.a p), (w p, spaceParts P.α w p), P.source w p)

lemma cd_slope (hk : k ≤ ∞) (ht : TimeFrame (P.cof w p))
    (hw : ContDiffAt ℝ (k+1) w p) (ha : ContDiffAt ℝ (k+1) P.a p)
    (hf : ContDiffAt ℝ k P.force (p,(w p).I.Ω)) :
    ContDiffAt ℝ k (P.slope w) p := by
  have hl : k ≤ k+1 := by simp
  have a := (ha.of_le hl).prodMk (cd_slowParts P.α ha)
  have s := (hw.of_le hl).prodMk (cd_spaceParts P.α hw)
  have b := (contDiffAt_const (c := P.c)).prodMk
    (a.prodMk (s.prodMk (cd_source (hw.of_le hl) hf)))
  refine ((cd_slopeOp ?_).of_le hk).fun_comp p b
  exact ht

lemma normalize_resid (ht : TimeFrame (P.cof w p)) :
    normalize (P.cof w p) (P.resid w p) = pd 0 w p - P.slope w p := by
  rw [resid, principal_split, add_assoc, add_sub_assoc, map_add,
    ← mul_apply_eq_comp, normalize_dt ht, one_apply_eq_self,
    slope, slopeOp, sub_neg_eq_add]
  unfold residOp Problem.cof
  rfl

lemma resid_slope (ht : TimeFrame (P.cof w p)) :
    P.resid w p = symbol (P.cof w p) dt (pd 0 w p - P.slope w p) := by
  rw [← normalize_resid ht, ← mul_apply_eq_comp, dt_normalize ht]
  rfl

end Problem

lemma FlatAt.clm_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → F →L[ℝ] G} {y : E}
    (hf : FlatAt f y) (hg : ContDiffAt ℝ ∞ g y) :
    FlatAt (fun z => g z (f z)) y := by
  have := ((Agree.refl hg).prodMk hf.agree).post (contDiffAt_fst.clm_apply contDiffAt_snd)
  exact (this.congr .rfl (Eventually.of_forall fun _ => map_zero _)).zero

namespace Problem

lemma resid_flat_iff' (ht : TimeFrame (P.cof w p)) (hc : ContDiffAt ℝ ∞ (P.cof w) p) :
    FlatAt (P.resid w) p ↔ FlatAt (fun q => pd 0 w q - P.slope w q) p := by
  have he := hc.continuousAt.eventually ht.eventually
  constructor
  · intro h
    exact (h.clm_apply ((cd_normalize ht).fun_comp p hc)).congr
      (he.mono fun _ h => normalize_resid h)
  · intro h
    exact (h.clm_apply (((cd_symbol ht.det).fun_comp p hc).clm_apply
      (contDiffAt_const (c := dt)))).congr (he.mono fun _ h => (resid_slope h).symm)

lemma resid_flat_iff (ht : TimeFrame (P.cof w p)) (hw : ContDiffAt ℝ ∞ w p)
    (ha : ContDiffAt ℝ ∞ P.a p) :
    FlatAt (P.resid w) p ↔ Agree (pd 0 w) (P.slope w) p := by
  rw [resid_flat_iff' ht (cd_cof hw ha)]
  exact ⟨Agree.of_flat (hw.pd 0 (by simp)), Agree.flat⟩

variable {t : ℝ}

lemma band_source (h : Band n w u t x)
    (hf : ContDiffAt ℝ ∞ P.force (tx t x, (w (tx t x)).I.Ω)) :
    Band n (P.source w) (P.source u) t x :=
  ((Band.refl contDiffAt_id).prodMk (h.post cd_omega.contDiffAt)).post hf

lemma band_slope' (h : Band n w u t x) (ht : TimeFrame (P.cof w (tx t x)))
    (ha : ContDiffAt ℝ ∞ P.a (tx t x))
    (hf : Band n (P.source w) (P.source u) t x) :
    Band n (P.slope w) (P.slope u) t x := by
  have a := ha.prodMk (cd_slowParts P.α ha)
  have s := h.prodMk (h.spaceParts P.α)
  have b := (Band.refl (contDiffAt_const (c := P.c))).prodMk
    ((Band.refl a).prodMk (s.prodMk hf))
  exact b.post (cd_slopeOp ht)

lemma band_slope (h : Band n w u t x) (ht : TimeFrame (P.cof w (tx t x)))
    (ha : ContDiffAt ℝ ∞ P.a (tx t x))
    (hf : ContDiffAt ℝ ∞ P.force (tx t x, (w (tx t x)).I.Ω)) :
    Band n (P.slope w) (P.slope u) t x :=
  band_slope' h ht ha (band_source h hf)

/-- Formal uniqueness: agreement of full jets from agreement on the slice. -/
lemma formal_unique (ht : TimeFrame (P.cof w (tx t x)))
    (hw : ContDiffAt ℝ ∞ w (tx t x)) (hu : ContDiffAt ℝ ∞ u (tx t x))
    (ha : ContDiffAt ℝ ∞ P.a (tx t x))
    (hf : ContDiffAt ℝ ∞ P.force (tx t x, (w (tx t x)).I.Ω))
    (hr : FlatAt (P.resid w) (tx t x)) (hr' : FlatAt (P.resid u) (tx t x))
    (hb : Agree (w ∘ tx t) (u ∘ tx t) x) :
    Agree w u (tx t x) := by
  have ht' : TimeFrame (P.cof u (tx t x)) := by
    unfold cof
    rw [← show w (tx t x) = u (tx t x) from hb.val]
    exact ht
  rw [resid_flat_iff ht hw ha] at hr
  rw [resid_flat_iff ht' hu ha] at hr'
  apply Band.agree
  intro n
  induction n with
  | zero => exact .zero hw hu hb
  | succ n ih =>
    exact ih.succ (((hr.band n).trans (band_slope ih ht ha hf)).trans (hr'.symm.band n))

lemma Corner.gap_flat (h : P.Corner d b x) (hx : x ∈ d.rim)
    (ht : TimeFrame (P.cof w (tx 0 x))) (hw : ContDiffAt ℝ ∞ w (tx 0 x))
    (ha : ContDiffAt ℝ ∞ P.a (tx 0 x))
    (hf : ContDiffAt ℝ ∞ P.force (tx 0 x, (w (tx 0 x)).I.Ω))
    (hz : ContDiffAt ℝ ∞ P.shadow (tx 0 x))
    (hr : FlatAt (P.resid w) (tx 0 x)) (hb : Agree (w ∘ tx 0) b x) :
    FlatAt (P.gap d w ∘ d.retract) (tx 0 x) := by
  obtain ⟨u,hu,hb',hr',hg⟩ := h
  have he := formal_unique ht hw hu ha hf hr hr'
    (hb.trans (Agree.of_flat (cd_slice hu) hb').symm)
  have hp := Drum.tx_mem_wall (t := 0) |>.mpr hx
  have h : Agree (P.gap d w) (P.gap d u) (d.retract (tx 0 x)) := by
    rw [Drum.retract_eq hp]
    exact agree_gap he (.refl hz)
  exact (h.comp (.refl (Drum.contDiffAt_retract hp))).flat_left hg

end Problem

end ADS.Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
