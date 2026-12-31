module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Radial integration

For PRS I.D. A smooth ODE driven by continuous input, on any finite
interval. Dependence of the final value is smooth in the starting
value, duration and rescaled continuous drive. As in
`pathResidual`, we use a Volterra operator on unit paths.

* `Coil.final`: the smooth map.
* `Coil.ride`: apply it along the drive; paths involve
  only the data on the segment in question.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open scoped unitInterval

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Coil (F E : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : F × E → E
  cd : ContDiff ℝ ∞ v

namespace Coil
open SmoothBranching.Extensions

abbrev Param (F E : Type) [TopologicalSpace F] := E × ℝ × C(I,F)

variable (R : Coil F E)

structure Travels (p : Param F E) (y : C(I,E)) : Prop where
  init : y 0 = p.1
  derivative : PathDeriv y (fun u => p.2.1 • R.v (p.2.2 u, y u))

def Live (p : Param F E) : Prop := ∃ y, R.Travels p y

def final (p : Param F E) : E :=
  (Classical.epsilon (R.Travels p)) 1

lemma cd1 : ContDiff ℝ 1 R.v := R.cd.of_le (by simp)

private lemma drive_good [CompleteSpace E] {v : F × E → E} (hv : ContDiff ℝ 1 v)
    {J : Set ℝ} (hJ : IsOpen J) {c : ℝ → F} (hc : ContinuousOn c J) :
    (ode (J ×ˢ univ) (fun q => v (c q.1,q.2))).Good := by
  have ho := hJ.prod (isOpen_univ (X := E))
  let m (q : ℝ × E) := (c q.1,q.2)
  have cm : ContinuousOn m (J ×ˢ univ) :=
    (hc.comp continuousOn_fst (fun _ hx => hx.1)).prodMk continuousOn_snd
  apply ode_good ho
  intro q hq
  obtain ⟨K,U,hU,hl⟩ := (hv.contDiffAt (x := m q)).exists_lipschitzOnWith
  refine ⟨_, inter_mem (ho.mem_nhds hq) ((cm.continuousAt (ho.mem_nhds hq)).preimage_mem_nhds hU),
    (hv.continuous.comp_continuousOn cm).mono inter_subset_left,
    K, fun t => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    using hl.dist_le_mul (c t,x) hx.2 (c t,y) hy.2

variable {R} [CompleteSpace E]
variable {p : Param F E} {y z : C(I,E)}

lemma Travels.unique (h : R.Travels p y) (h' : R.Travels p z) : y = z := by
  let v (q : ℝ × E) := p.2.1 • R.v (p.2.2 (pathProj q.1), q.2)
  have hv : (ode (univ ×ˢ univ) v).Good :=
    drive_good (R.cd1.const_smul _) isOpen_univ
      (p.2.2.continuous.comp continuous_projIcc).continuousOn
  have key {w} (hw : R.Travels p w) : (ode (univ ×ˢ univ) v).flowPath (0,p.1,1) = w := by
    refine (hv.flowPath_eq ?_ (fun _ => ⟨trivial,trivial⟩) hw.init).2
    intro u
    simp only [v, pathTime_apply, zero_add, sub_zero, mul_one, pathProj_coe, one_smul]
    exact hw.derivative u
  exact (key h).symm.trans (key h')

lemma Travels.end (h : R.Travels p y) : R.final p = y 1 :=
  congrArg (· 1) ((Classical.epsilon_spec (Exists.intro _ h)).unique h)

section

open scoped FastInstances.Normed

private def residual (R : Coil F E) (q : Param F E × C(I,E)) : C(I,E) :=
  q.2 - pathPrimitive (q.1.2.1 • nem R.v (pathProdL (q.1.2.2, q.2))) - pathConstL I q.1.1

attribute [local irreducible] pathPrimitive nem

private lemma res_iff : R.residual (p,y) = 0 ↔ R.Travels p y := by
  rw [residual, sub_eq_zero, sub_eq_iff_eq_add]
  change y = .const I p.1 + _ ↔ _
  rw [eq_pathPrimitive_iff]
  have he : ⇑(p.2.1 • nem R.v (pathProdL (p.2.2,y))) =
      fun u => p.2.1 • R.v (p.2.2 u, y u) := by
    ext u
    rw [ContinuousMap.smul_apply, nem_apply_of_continuousAt
      (fun _ => R.cd1.continuous.continuousAt)]
    rfl
  rw [he]
  exact ⟨fun h => ⟨h.2,h.1⟩, fun h => ⟨h.derivative,h.init⟩⟩

private lemma cd_res : ContDiff ℝ ∞ R.residual := by
  have hn : ContDiff ℝ ∞ (nem (K := I) R.v) :=
    contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_nem (fun _ => R.cd.contDiffAt) (by simp)
  have f : ContDiff ℝ ∞ (Prod.fst : Param F E × C(I,E) → _) := contDiff_fst
  have g := f.snd.snd.prodMk (contDiff_snd (F := C(I,E)))
  have k := f.snd.fst.smul (hn.comp (pathProdL.contDiff.comp g))
  have h := (contDiff_snd.sub (pathPrimitive.contDiff.comp k)).sub
    ((pathConstL I).contDiff.comp f.fst)
  exact h

open ContinuousLinearMap in
private lemma inv_res (R : Coil F E) (p : Param F E) (y : C(I,E)) :
    (fderiv ℝ (fun z => R.residual (p,z)) y).IsInvertible := by
  have hp := (pathProdL (K:=I) (E:=F) (F:=E)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right p.2.2 y)
  have hn := ((hasFDerivAt_nem (fun _ => R.cd1.contDiffAt)).comp y hp).const_smul p.2.1
  have hd := ((hasFDerivAt_id y).sub
    ((pathPrimitive (E:=E)).hasFDerivAt.comp y hn)).sub_const (pathConstL I p.1)
  let d := nem (fderiv ℝ R.v) (pathProdL (p.2.2,y))
  let L := p.2.1 • (nemCLM d).comp (pathProdL.comp (inr ℝ _ _))
  have h : fderiv ℝ (fun z => R.residual (p,z)) y = pathVolterra L := hd.fderiv
  rw [h]
  let A : C(I, E →L[ℝ] E) := ⟨fun u => p.2.1 • (d u).comp (inr ℝ _ _),
    (d.continuous.clm_comp (continuous_const (y := inr ℝ F E))).const_smul p.2.1⟩
  refine (pathVolterra_inverse A.continuous (fun γ u => ?_) A.norm_coe_le_norm).1
  change p.2.1 • (nemCLM d (pathProdL (0,γ))) u = _
  rw [nemCLM_apply]
  rfl

end

lemma Live.local_data [CompleteSpace F] (h : R.Live p) :
    ContDiffAt ℝ ∞ R.final p ∧ ∀ᶠ q in 𝓝 p, R.Live q := by
  obtain ⟨γ,hγ⟩ := h
  obtain ⟨_,g,hg,_,_,e,_⟩ :=
    (R.cd_res.contDiffAt.tendsCAt (l := pure ())).exists_implicit (by simp)
      (res_iff.mpr hγ) (inv_res R p γ)
  have a := (ContinuousMap.evalCLM ℝ (1:I) : C(I,E) →L[ℝ] E).contDiff.contDiffAt.comp p hg.contDiffAt
  exact ⟨a.congr_of_eventuallyEq (e.mono fun _ he => (res_iff.mp he).end),
    e.mono fun _ he => ⟨_,res_iff.mp he⟩⟩

/-! ## Along a drive -/
/-- Drive c(s,r), with external parameter s. From a to t at fixed s. -/
def line (a : ℝ) (x : ℝ × ℝ) : C(I, ℝ × ℝ) :=
  pathProdL (pathConstL I x.1,pathTime a x.2)

def pack (a : ℝ) (c : ℝ × ℝ → F) (f : ℝ → E) (x : ℝ × ℝ) : Param F E :=
  (f x.1, x.2-a, nem c (line a x))

def ride (R : Coil F E) (a : ℝ) (c : ℝ × ℝ → F) (f : ℝ → E) (x : ℝ × ℝ) : E :=
  R.final (pack a c f x)

variable {a s t : ℝ} {c : ℝ × ℝ → F} {f : ℝ → E}

omit [CompleteSpace E] [NormedSpace ℝ F] [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma pack_apply (hc : ContinuousOn (fun r => c (s,r)) (uIcc a t)) (u : I) :
    (pack a c f (s,t)).2.2 u = c (s,pathTime a t u) :=
  nem_apply (hc.comp_continuous (pathTime a t).continuous (pathTime_mem a t)) u

lemma run (R : Coil F E) (hc : ContinuousOn (fun r => c (s,r)) (uIcc a t))
    {z : ℝ → E} (hz : z a = f s)
    (hd : ∀ r ∈ uIcc a t, HasDerivAt z (R.v (c (s,r),z r)) r) :
    R.Live (pack a c f (s,t)) ∧ R.ride a c f (s,t) = z t := by
  have h : ContinuousOn z (uIcc a t) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  let y := nem z (pathTime a t)
  have he (u) : y u = z (pathTime a t u) :=
    nem_apply (h.comp_continuous (pathTime a t).continuous (pathTime_mem a t)) u
  have tr : R.Travels (pack a c f (s,t)) y := by
    constructor
    · rw [he,pathTime_zero]
      exact hz
    intro u
    simp only
    rw [pack_apply hc, he u]
    exact pathDeriv_rescale (fun r hr => (hd r hr).hasDerivWithinAt) he u
  exact ⟨⟨_,tr⟩, tr.end.trans (by rw [he,pathTime_one])⟩

omit [CompleteSpace E] in
lemma ride_congr {d : ℝ × ℝ → F} {g : ℝ → E} {s' : ℝ}
    (hc : ∀ r ∈ uIcc a t, c (s,r) = d (s',r))
    (hf : f s = g s') :
    R.ride a c f (s,t) = R.ride a d g (s',t) := by
  unfold ride pack
  refine congrArg R.final (Prod.ext hf (Prod.ext rfl ?_))
  simp only [nem]
  exact congrArg (fun h => ContinuousMap.mkD h 0)
    (funext fun u => hc _ (pathTime_mem a t u))

lemma ride_start :
    R.ride a c f (s,a) = f s := by
  have tr : R.Travels (pack a c f (s,a)) (.const I (f s)) := by
    refine ⟨rfl, ?_⟩
    simp only [pack, sub_self, zero_smul]
    exact pathDeriv_const _
  exact tr.end

lemma ride_deriv {J : Set ℝ} (ho : IsOpen J) (hj : J.OrdConnected) (ha : a ∈ J)
    (hc : ContinuousOn (fun r => c (s,r)) J)
    (hl : ∀ u ∈ J, R.Live (pack a c f (s,u))) (ht : t ∈ J) :
    HasDerivAt (fun r => R.ride a c f (s,r)) (R.v (c (s,t), R.ride a c f (s,t))) t := by
  let o := ode (J ×ˢ univ) (fun q => R.v (c (s,q.1), q.2))
  have H : o.Good := drive_good R.cd1 ho hc
  have k (r) (hr : r ∈ J) : o.Lives a (f s) r ∧ o.flow a (f s) r = R.ride a c f (s,r) := by
    have hsub : uIcc a r ⊆ J := hj.uIcc_subset ha hr
    obtain ⟨y,tr⟩ := hl r hr
    obtain ⟨live,e⟩ := H.flowPath_eq (s:=a) (t:=r) (x:=f s) (by
      intro u
      have d := tr.derivative u
      simp only [pack_apply (hc.mono hsub)] at d
      exact d)
      (fun u => ⟨hsub (pathTime_mem a r u), trivial⟩) (γ:=y) tr.init
    refine ⟨live,?_⟩
    rw [← H.flowPath_one live, e]
    exact tr.end.symm
  rw [← (k _ ht).2]
  refine (H.hasDerivAt (k _ ht).1).congr_of_eventuallyEq ?_
  exact (ho.eventually_mem ht).mono fun _ hr => (k _ hr).2.symm

variable {ι : Type} {l : Filter ι} {g : ι → ℝ → E} {d : ι → ℝ × ℝ → F} {n : ℕ}

omit [CompleteSpace E] in
lemma tends_pack (hc : ∀ r ∈ uIcc a t, TendsCAt n l d c (s,r))
    (hf : TendsCAt n l g f s) :
    TendsCAt n l (fun i => pack a (d i) (g i)) (pack a c f) (s,t) := by
  have i := tendsCAt_id (l := l) (n := n) (x := (s,t))
  have j := tendsCAt_const (x := (s,t)) (l := l) (n := n) (c₀ := a) tendsto_const_nhds
  have v : TendsCAt n l (fun _ => line a) (line a) (s,t) :=
    ((i.fst.clm (pathConstL I)).prodMk ((j.prodMk i.snd).clm pathTimeL)).clm pathProdL
  have h (u : I) : TendsCAt n l d c (line a (s,t) u) := hc _ (pathTime_mem a t u)
  exact (i.fst.andThen hf).prodMk ((i.snd.sub j).prodMk
    (v.andThen (TendsCAt.nem h (by simp))))

variable [CompleteSpace F]

lemma tends_ride (hl : R.Live (pack a c f (s,t)))
    (hc : ∀ r ∈ uIcc a t, TendsCAt n l d c (s,r))
    (hf : TendsCAt n l g f s) :
    TendsCAt n l (fun i => R.ride a (d i) (g i)) (R.ride a c f) (s,t) :=
  (tends_pack hc hf).andThen ((hl.local_data.1.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).tendsCAt)

lemma cd_ride (hl : R.Live (pack a c f (s,t)))
    (hc : ∀ r ∈ uIcc a t, ContDiffAt ℝ n c (s,r))
    (hf : ContDiffAt ℝ n f s) :
    ContDiffAt ℝ n (R.ride a c f) (s,t) :=
  (tends_ride hl (fun _ hr => (hc _ hr).tendsCAt (l := pure ())) hf.tendsCAt).contDiffAt

end Coil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
