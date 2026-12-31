module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Full
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus.Sheet.Cross
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus

open Filter Set Metric Fold Transmit Symp
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-! ## Attachment -/

namespace Sheet

variable (D : Sheet)

/-- An aiming graph follows the walk to the stable branch, in U (to be used
when the station is ready over U, see `Ready`). -/
structure Attach (G : GateTest 2) (ε : ℝ) (p : Plane) (C : PC 2 ≃ PC 2)
    (U : Set Q) (b : Bool) (t : ℕ) (a : Rn 2 → Rn 2) : Prop where
  small : Small 1 G.D ε a
  incidence : ∀ᶠ d in 𝓝ˢ G.D,
    let z := D.endMap p C G b t (d, a d)
    z.1 ∈ U ∧ D.test p z = 0

def Attached (G : GateTest 2) (ε : ℝ) (p : Plane) (C : PC 2 ≃ PC 2) (U : Set Q) : Prop :=
  ∀ b : Bool, ∃ t a, D.Attach G ε p C U b t a

def baseWindow : Set Q := closedBall 0 (11 / 1000)

/-- If we can solve the strip incidence equation on the base window with
a small targeting function, we can again use the strip with its controlled
dependence on that window. -/
def Solved (U : Set Q) (p : Plane) (F : P4 → P4) : Prop :=
  ∃ g : Q → Q,
    Small 1 baseWindow (1 / 100) g ∧
      ∀ᶠ y in 𝓝ˢ baseWindow, (F (y, g y)).1 ∈ U ∧ D.test p (F (y, g y)) = 0

section

variable {D} {G : GateTest 2} {ε : ℝ} {U : Set Q}

theorem strip_attach {p : Plane} {C : PC 2 ≃ PC 2} {F}
    (h : D.Strip G ε p C F) (hs : D.Solved U p F) :
    D.Attached G ε p C U := by
  obtain ⟨g, hg, hge⟩ := hs
  intro b
  obtain ⟨t, a, x, ha, hx⟩ := h b
  let r := g ∘ x
  let y (d) := (d, fixed target r d)
  have hy (d) (hd : d ∈ G.D) :
      y d ∈ G.D ×ˢ target ∧ DOne y d 1 ∧ ∀ᶠ s in 𝓝 d, g (x (y s)) = (y s).2 := by
    have hf (u) (hu : u ∈ target) :
        r (d, u) ∈ interior target ∧ ContDiffAt ℝ 1 r (d, u) ∧ ‖fderiv ℝ r (d, u)‖ ≤ 1 / 100 := by
      obtain ⟨⟨hw, _⟩, hxd, _⟩ := hx (d, u) ⟨hd, hu⟩
      have h' := DOne.of (hxd.pull (hg.bound hw))
      exact ⟨mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds_of_mem
        (mem_ball_zero_iff.mpr (hg.norm_lt hw))), h'.cd, h'.bound⟩
    obtain ⟨hz, h1, h2, h3⟩ := fixed_contraction one_ne_zero compact_target
      ⟨_, zero_mem_target⟩ convex_target (by norm_num) hf
    exact ⟨⟨hd, hz⟩, (DOne.id d).prod ⟨h1, h2.trans (by norm_num)⟩, h3⟩
  refine ⟨t, a ∘ y, ?_, eventually_nhdsSet_iff_forall.mpr fun d hd => ?_⟩
  · obtain ⟨δ, hδ, ha⟩ := ha.exists_bound
    exact small_of_bound hδ fun d hd => (hy d hd).2.1.pull (ha _ (hy d hd).1)
  obtain ⟨hy0, hy1, hy2⟩ := hy d hd
  obtain ⟨⟨hw, _⟩, hxd, hend⟩ := hx _ hy0
  have hc := hy1.cd.continuousAt
  filter_upwards [hy2, hc.eventually hend,
    (hxd.cd.continuousAt.comp hc).eventually
      (eventually_nhdsSet_iff_forall.mp hge _ hw)] with s hfix he hg'
  simp only [Function.comp_apply, hfix] at hg'
  exact he.symm ▸ hg'

theorem solved {p : ℕ → Plane} {F : ℕ → P4 → P4} {f} {V : Set Q} {k}
    (h : D.Approach G k ε V p F f)
    (hU : U ∈ 𝓝 (f 0).1)
    (hv : ContDiffAt ℝ ω (Function.uncurry D.A.v) (D.S.p0, (f 0).1)) :
    ∀ᶠ i in atTop, D.Solved U (p i) (F i) := by
  let g (i : ℕ) (x : Q) := rootNear (fun y => D.test (p i) (F i (x, y))) 0
  have hi (x : Q) :
      ImplicitConv ω atTop x 0 (fun i z => D.test (p i) (F i z))
        (fun z => D.test D.S.p0 (f z.2)) g (fun _ => 0) :=
    (((cConv_const h.param).prodMk (h.conv x)).post
      (cConv_fixed ((D.smooth_test hv).eventually (by simp)))).implicit_graph
        (q := fun _ => 0) le_top continuousAt_const
        (.of_forall fun _ => h.contact) h.trans
  have hc : IsCompact baseWindow := isCompact_closedBall ..
  have he : ∀ᶠ z in atTop ×ˢ 𝓝ˢ baseWindow,
      (F z.1 (z.2, g z.1 z.2)).1 ∈ U ∧
      D.test (p z.1) (F z.1 (z.2, g z.1 z.2)) = 0 :=
    hc.mem_prod_nhdsSet_of_forall fun x _ =>
      ((((cConv_id.prodMk (hi x).conv).post (h.conv x)).fst.tendsto).eventually
        (eventually_mem_set.mpr hU)).and (hi x).solves
  have hs : ∀ᶠ i in atTop, Small 1 baseWindow (1 / 100) (g i) :=
    eventually_small (fun x _ => (hi x).conv.of_le le_top) hc (by norm_num)
  exact (hs.and he.curry).mono fun i ⟨hs', he'⟩ => ⟨g i, hs', he'⟩

end

/-- The chart, gate approximation, and stable attachment, with strict C¹ aim
bounds. Parameters and station endpoints are as close to base as desired. -/
theorem attach (hs : Stage.StaggeredSpec)
    (G : GateTest 2) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hA : Metric.closedBall 0 ε ⊆ G.A)
    {U : Set Q} (hU : U ∈ 𝓝 0)
    {P : Set Plane} (hP : P ∈ 𝓝 D.S.p0) :
    ∃ p ∈ P, ∃ C, G.Return k ε (std 2) (D.system p) C ∧ D.Attached G ε p C U := by
  have hv : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ω (Function.uncurry D.A.v) (D.S.p0, x) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (D.good.stable.smooth.eventually (by simp))
  obtain ⟨p, F, f, h⟩ := D.approach hs G k hε hA (inter_mem (interior_mem_nhds.mpr hU) hv)
  have hsol := solved h (mem_interior_iff_mem_nhds.mp h.mem.1) h.mem.2
  obtain ⟨i, hp, hi, C, hc, hstrip⟩ :=
    ((h.param.eventually (eventually_mem_set.mpr hP)).and (hsol.and h.gates)).exists
  exact ⟨p i, hp, C, hc, strip_attach hstrip hi⟩

/-! ## Neighborhood of the stable station -/

/-- Local service guarantees needed, specified at the perturbed parameter. -/
structure Ready (p : Plane) (U : Set Q) : Prop where
  ms : ContDiffAt ℝ ω D.m p
  bs : ContDiffAt ℝ ω D.b p
  chart : IsChart (canon Q) (canon Q) (D.A.g p) 1
  test (z : P4) (hz : z.1 ∈ U) : ContDiffAt ℝ ω (Function.uncurry D.test) (p, z)
  read (x : Q) (hx : x ∈ U) :
    ContDiffAt ℝ ω (fun y : Plane × P4 => (D.A.g y.1).symm y.2) (p, D.A.point p x)
  orbit (x : Q) (hx : x ∈ U) :
    Tendsto (fun z : ℕ × Q => (D.S.f p)^[z.1] (D.A.point p z.2)) (atTop ×ˢ 𝓝 x) (𝓝 0)

theorem Ready.subset {D : Sheet} {p U V} (h : D.Ready p U) (hs : V ⊆ U) : D.Ready p V where
  ms := h.ms
  bs := h.bs
  chart := h.chart
  test _ hz := h.test _ (hs hz)
  read _ hx := h.read _ (hs hx)
  orbit _ hx := h.orbit _ (hs hx)

/-- An open station neighborhood that is ready at all nearby parameters. -/
theorem ready : ∃ U : Set Q, 0 ∈ U ∧ IsOpen U ∧ ∀ᶠ p in 𝓝 D.S.p0, D.Ready p U := by
  have hg : ContDiffAt ℝ ω (Function.uncurry D.A.point) (D.S.p0, 0) := by
    have hi : ContDiffAt ℝ ω (fun z => z) (D.S.p0, (0 : Q)) := contDiffAt_id
    have hj := hi.fst.prodMk (hi.snd.prodMk D.good.stable.smooth)
    have h := ccomp (D.good.stable.family.smooth _) hj
    exact h
  have hv := D.good.stable.smooth.eventually (by simp)
  have hr := (continuousAt_fst.prodMk hg.continuousAt).eventually
    ((D.good.stable.family.symm.smooth _).eventually (by simp))
  have ho := (D.tr.branch D.good.stable).orbit
  simp only [D.good.origin] at ho
  have hs := hv.and (hr.and ho.eventually)
  rw [nhds_prod_eq] at hs
  obtain ⟨S, hS, U, hU, h⟩ := mem_prod_iff.mp hs
  refine ⟨interior U, mem_interior_iff_mem_nhds.mpr hU, isOpen_interior, ?_⟩
  filter_upwards [hS, D.good.stable.family.chart,
    D.good.m_smooth.eventually (by simp), D.good.b_smooth.eventually (by simp)]
      with p hp hc hm hb
  refine ⟨hm, hb, hc, fun z hz => ?_, fun x hx => (@h (p, x) ⟨hp, interior_subset hx⟩).2.1,
    fun x hx => ?_⟩
  · exact ((@h (p, z.1) ⟨hp, interior_subset hz⟩).1.comp
      (f := fun z : Plane × P4 => (z.1, z.2.1)) (p, z)
      (contDiffAt_id.fst.prodMk contDiffAt_id.snd.fst)).sub contDiffAt_id.snd.snd
  · exact (@h (p, x) ⟨hp, interior_subset hx⟩).2.2.tendsto.comp
      (f := fun z : ℕ × Q => (z.1, p, z.2))
      (tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))

/-! ## The walk endpoint is a local diffeomorphism in box coordinates -/

theorem flip_chart (p : Plane) (b : Bool) : ∃ a,
    IsChart (std 2) (std 2) (D.flip p b) a := by
  cases b
  · exact ⟨_, .refl _⟩
  · exact ⟨_, Soft.isChart_rev _⟩

theorem iter_chart (p : Plane) (t : ℕ) :
    IsChart (std 2) (std 2) (iter (D.system p) t) 1 := by
  induction t with
  | zero => exact .refl _
  | succ t ih =>
    rw [iter_succ]
    exact (Soft.isChart_T ..).trans_one ih

variable {D} {p : Plane} {U : Set Q} {G : GateTest 2} {ε : ℝ}
  {C : PC 2 ≃ PC 2} {b : Bool} {t : ℕ} {a : Rn 2 → Rn 2} {scale : ℝ}

theorem Ready.endpoint (h : D.Ready p U) (hc : IsChart (std 2) (std 2) C scale)
    (G : GateTest 2) (b : Bool) (t : ℕ) :
    ∀ᶠ z in 𝓝ˢ (G.D ×ˢ G.A),
      ContDiffAt ℝ ∞ (D.endMap p C G b t) z ∧
        (fderiv ℝ (D.endMap p C G b t) z).IsInvertible := by
  let e := (((C.trans (D.flip p b)).trans (iter (D.system p) t)).trans
    (pcIso 2).toEquiv).trans (D.A.g p).symm
  obtain ⟨s, hf⟩ := D.flip_chart p b
  have he : IsChart (std 2) (canon Q) e (scale * s) :=
    (((hc.trans hf).trans_one (D.iter_chart ..)).trans_one (isChart_pcIso _)).trans_one
      (h.chart.symm_one (isSymp_canon _))
  have hb := G.box_patch b
  filter_upwards [hb.smooth, hb.preserves] with z hz hz'
  change ContDiffAt _ _ (e ∘ _) _ ∧ (fderiv ℝ (e ∘ _) z).IsInvertible
  refine ⟨he.contDiff.contDiffAt.comp _ hz, ?_⟩
  rw [fderiv_comp _ (he.differentiable _) (hz.differentiableAt (by simp))]
  exact (he.isInvertible (isSymp_std _) _).comp (hz'.isInvertible (isSymp_std _))

theorem Ready.stable_test (h : D.Ready p U) (z : P4) (hz : z.1 ∈ U) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (D.test p) y :=
  have h₀ : ContDiffAt ℝ ω (D.test p) z :=
    ccomp (f := fun y => (p, y)) (h.test z hz) (contDiffAt_const.prodMk contDiffAt_id)
  (h₀.eventually (by simp)).mono fun _ hy => hy.of_le le_top

theorem Ready.test_onto (h : D.Ready p U) (z : P4) (hz : z.1 ∈ U) :
    Function.Surjective (fderiv ℝ (D.test p) z) := by
  have hd := (h.stable_test z hz).self_of_nhds.differentiableAt (by simp)
  intro v
  refine ⟨(0, -v), ?_⟩
  have h₁ := ((Dx.const _ _ z.1).prodMk (Dx.id z.2 (-v))).nextMap (Dx.fderiv hd _)
  exact h₁.eq.symm.trans (((Dx.id z.2 (-v)).const_sub (D.A.v p z.1)).eq.trans (neg_neg v))

/-! ## Transversality -/

namespace Attach

theorem transverse_of_graph {f : PC 2 → Q} {d : Rn 2}
    (ha : DifferentiableAt ℝ a d) (hf : DifferentiableAt ℝ f (d, a d))
    (he : ∀ᶠ x in 𝓝 d, f (x, a x) = 0)
    (hm : Function.Surjective (fderiv ℝ f (d, a d))) :
    (fderiv ℝ (fun y => f (d, y)) (a d)).IsInvertible := by
  have hr : Module.finrank ℝ (Rn 2) = Module.finrank ℝ Q :=
    (EuclideanSpace.equiv _ _).symm.toLinearEquiv.finrank_eq
  suffices Function.Surjective (fderiv ℝ (fun y => f (d, y)) (a d)) from
    Symp.isInvertible_of_injective ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ _ _).toLinearMap) hr).mpr this) hr
  intro v
  obtain ⟨⟨x, y⟩, h⟩ := hm v
  have ht := ((Dx.id d x).prodMk (Dx.fderiv ha x)).nextMap (Dx.fderiv hf _)
  have hz := ht.eq.symm.trans ((Dx.const d x (0 : Q)).congr_of_eventuallyEq he).eq
  rw [partial_right hf]
  refine ⟨y - fderiv ℝ a d x, ?_⟩
  change fderiv ℝ f (d, a d) (0, y - fderiv ℝ a d x) = v
  rw [← show (x, y) - (x, fderiv ℝ a d x) = (0, y - fderiv ℝ a d x) from Prod.ext (sub_self _) rfl,
    map_sub, h, hz, sub_zero]

theorem near (h : D.Attach G ε p C U b t a) {d} (hd : d ∈ G.D) :
    ∀ᶠ x in 𝓝 d,
      (D.endMap p C G b t (x, a x)).1 ∈ U ∧ D.test p (D.endMap p C G b t (x, a x)) = 0 :=
  eventually_nhdsSet_iff_forall.mp h.incidence d hd

theorem interior (h : D.Attach G ε p C U b t a) (hA : closedBall 0 ε ⊆ G.A)
    {d} (hd : d ∈ G.D) : a d ∈ interior G.A :=
  interior_mono hA (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds_of_mem
    (mem_ball_zero_iff.mpr (h.small.norm_lt hd))))

theorem box (h : D.Attach G ε p C U b t a) (hA : closedBall 0 ε ⊆ G.A)
    {d} (hd : d ∈ G.D) : (d, a d) ∈ G.D ×ˢ G.A :=
  ⟨hd, interior_subset (h.interior hA hd)⟩

theorem trans (h : D.Attach G ε p C U b t a) (hA : closedBall 0 ε ⊆ G.A)
    (hr : D.Ready p U) (hc : IsChart (std 2) (std 2) C scale)
    {d} (hd : d ∈ G.D) :
    (fderiv ℝ (fun y => D.test p (D.endMap p C G b t (d, y))) (a d)).IsInvertible := by
  have h₁ := (eventually_nhdsSet_iff_forall.mp (hr.endpoint hc G b t) _ (h.box hA hd)).self_of_nhds
  have he := h₁.1.differentiableAt (by simp)
  have hz := (h.near hd).self_of_nhds.1
  have ht := (hr.stable_test _ hz).self_of_nhds.differentiableAt (by simp)
  refine transverse_of_graph ((h.small.bound hd).contDiffAt.differentiableAt (by simp))
    (ht.comp _ he) ((h.near hd).mono fun _ s => s.2) ?_
  rw [fderiv_comp _ ht he]
  exact (hr.test_onto _ hz).comp h₁.2.surjective

theorem smooth (h : D.Attach G ε p C U b t a) (hA : closedBall 0 ε ⊆ G.A)
    (hr : D.Ready p U) (hc : IsChart (std 2) (std 2) C scale) :
    ∀ᶠ d in 𝓝ˢ G.D, ContDiffAt ℝ ∞ a d := by
  refine eventually_nhdsSet_iff_forall.mpr fun d hd => ?_
  have he : CConv ∞ (atTop (α := ℕ)) (d, a d) (fun _ => D.endMap p C G b t)
      (D.endMap p C G b t) :=
    cConv_fixed ((eventually_nhdsSet_iff_forall.mp (hr.endpoint hc G b t) _
      (h.box hA hd)).mono fun _ z => z.1)
  have ht := he.comp_left (hr.stable_test _ (h.near hd).self_of_nhds.1)
  have hi := ht.implicit_graph (q := a) (by simp) (h.small.bound hd).contDiffAt.continuousAt
    ((h.near hd).mono fun _ z => z.2) (h.trans hA hr hc hd)
  exact hi.conv.eventually.mono fun _ z => z.contDiffAt

end Attach

/-! ## Persistence under perturbing chart and parameters -/

section

variable {p' : ℕ → Plane} {C' : ℕ → PC 2 ≃ PC 2}

theorem cv_system (hr : D.Ready p U) (hp : Tendsto p' atTop (𝓝 p))
    (x : PC 2) :
    CConv ∞ atTop x (fun i => D.system (p' i)) (D.system p) :=
  cConv_param (a := fun i => (D.m (p' i), D.b (p' i))) (b := (D.m p, D.b p))
    (g := fun z : Plane × PC 2 => Soft.T z.1.1 z.1.2 z.2)
    (.of_forall fun _ =>
      (Soft.contDiff_T contDiff_fst.fst contDiff_fst.snd contDiff_snd).contDiffAt)
    ((hr.ms.continuousAt.prodMk hr.bs.continuousAt).tendsto.comp hp)

theorem cv_flip (hr : D.Ready p U) (hp : Tendsto p' atTop (𝓝 p))
    (b : Bool) (x : PC 2) :
    CConv ∞ atTop x (fun i => D.flip (p' i) b) (D.flip p b) := by
  cases b
  · exact cConv_id
  · exact cConv_param (g := fun z : ℝ × PC 2 => Soft.rev z.1 z.2)
      (.of_forall fun _ => (Soft.contDiff_rev contDiff_fst contDiff_snd).contDiffAt)
      (hr.ms.continuousAt.tendsto.comp hp)

/-- Zero incidence in station coordinates means landing on the stable station in
saddle coordinates. -/
theorem station_eq (y : PC 2) (h : D.test p (D.endMap p C G b t y) = 0) :
    pcIso 2 ((D.system p)^[t] (D.flip p b (C (G.box b y)))) =
      D.A.point p (D.endMap p C G b t y).1 := by
  rw [Station.point, sub_eq_zero.mp h]
  exact ((D.A.g p).apply_symm_apply _).symm

theorem Attach.cv_end (h : D.Attach G ε p C U b t a)
    (hA : closedBall 0 ε ⊆ G.A) (hr : D.Ready p U) (hp : Tendsto p' atTop (𝓝 p))
    (hc : CConvOn ∞ atTop univ (fun i => C' i) C) {d} (hd : d ∈ G.D) :
    CConv ∞ atTop (d, a d) (fun i => D.endMap (p' i) (C' i) G b t)
      (D.endMap p C G b t) := by
  have h0 := (G.cConv_box b _ (h.box hA hd)).post (hc _ trivial)
  have h1 := (h0.post (cv_flip hr hp b _)).post (cConv_iterate (cv_system hr hp) t _)
  have h2 := h1.post (fixed_cConv (pcIso 2).contDiff _)
  have hz := (h.near hd).self_of_nhds
  have hg := hr.read _ hz.1
  rw [← station_eq _ hz.2] at hg
  exact ((cConv_const hp).prodMk h2).post ((cConv_fixed (hg.eventually (by simp))).of_le le_top)

theorem Attach.persist (h : D.Attach G ε p C U b t a)
    (hA : closedBall 0 ε ⊆ G.A) (hr : D.Ready p U) (hU : IsOpen U)
    (hc : IsChart (std 2) (std 2) C scale)
    (hp : Tendsto p' atTop (𝓝 p)) (hc' : CConvOn ∞ atTop univ (fun i => C' i) C) :
    ∀ᶠ i in atTop, ∃ a', D.Attach G ε (p' i) (C' i) U b t a' := by
  let E i := D.endMap (p' i) (C' i) G b t
  let B i z := D.test (p' i) (E i z)
  let B₀ z := D.test p (D.endMap p C G b t z)
  let g i d := rootNear (fun x => B i (d, x)) (a d)
  have hi d (hd : d ∈ G.D) : ImplicitConv ∞ atTop d (a d) B B₀ g a := by
    have hf : CConv ∞ atTop (d, a d) B B₀ :=
      ((cConv_const hp).prodMk (h.cv_end hA hr hp hc' hd)).post
        ((cConv_fixed ((hr.test _ (h.near hd).self_of_nhds.1).eventually (by simp))).of_le le_top)
    exact hf.implicit_graph (by simp) (h.small.bound hd).contDiffAt.continuousAt
      ((h.near hd).mono fun _ hd => hd.2) (h.trans hA hr hc hd)
  have hs := h.small.eventually G.D_compact
    (fun x hx => (hi x hx).conv.of_le (by simp))
  have he : ∀ᶠ z in atTop ×ˢ 𝓝ˢ G.D,
      (E z.1 (z.2, g z.1 z.2)).1 ∈ U ∧ B z.1 (z.2, g z.1 z.2) = 0 :=
    G.D_compact.mem_prod_nhdsSet_of_forall fun d hd =>
      (((cConv_id.prodMk (hi d hd).conv).post
        (h.cv_end hA hr hp hc' hd)).fst.tendsto.eventually
          (eventually_mem_set.mpr (hU.mem_nhds (h.near hd).self_of_nhds.1))).and
        (hi d hd).solves
  exact (hs.and he.curry).mono fun i z => ⟨g i, z.1, z.2⟩

theorem persist {k : ℕ} (hA : closedBall 0 ε ⊆ G.A) (hr : D.Ready p U) (hU : IsOpen U)
    (h : G.Return k ε (std 2) (D.system p) C) (ha : D.Attached G ε p C U)
    (hp : Tendsto p' atTop (𝓝 p))
    (hc₀ : ∀ i, ∃ scale > 0, IsChart (std 2) (std 2) (C' i) scale)
    (hc : CConvOn ∞ atTop univ (fun i => C' i) C)
    (hc' : CConvOn ∞ atTop univ (fun i => (C' i).symm) C.symm) :
    ∀ᶠ i in atTop, G.Return k ε (std 2) (D.system (p' i)) (C' i) ∧
      D.Attached G ε (p' i) (C' i) U := by
  obtain ⟨⟨s, _, hc₁⟩, n, hn, hm⟩ := h
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))
  refine Eventually.and ?_ ?_
  · have hm' : ∀ᶠ i in atTop,
        G.Matches k ε ((C' i).symm ∘ (D.system (p' i))^[n] ∘ C' i) :=
      hm.eventually fun _ x _ =>
        (((hc x trivial).post (cConv_iterate (cv_system hr hp) n _)).post
          (hc' _ trivial)).of_le hk
    exact hm'.mono fun i z => ⟨hc₀ i, n, hn, z⟩
  · refine eventually_all.mpr fun b => ?_
    obtain ⟨t, a, h'⟩ := ha b
    exact (h'.persist hA hr hU hc₁ hp hc).mono fun i z => ⟨t, z⟩

end

/-! ## Interpretation in the original soft coordinates -/

section
variable (D p)

/-- From saddle coordinates to soft coordinates, with orientation. -/
def report (b : Bool) (z : P4) := D.flip p b ((pcIso 2).symm z)

def time : Bool → PC 2 ≃ PC 2
  | false => D.system p
  | true => (D.system p).symm

theorem report_zero (b : Bool) : D.report p b 0 = 0 := by
  rw [report, map_zero]
  cases b
  · rfl
  · exact Soft.rev_zero _

theorem report_smooth (b : Bool) : ContDiff ℝ ω (D.report p b) :=
  let ⟨_, h⟩ := D.flip_chart p b
  h.analytic.comp (pcIso 2).symm.contDiff

theorem report_time (b : Bool) :
    Function.Semiconj (D.report p b) (D.S.f p) (D.time p b) := by
  intro z
  obtain ⟨x, rfl⟩ := (pcIso 2).surjective z
  rw [← D.pc_semiconj p, report, report,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  cases b
  · rfl
  · exact Soft.rev_T ..

theorem report_entry (b : Bool) (t : ℕ) (z : PC 2) :
    D.report p b (D.A.g p (D.walk p b t z)) = (D.time p b)^[t] z := by
  have h : D.report p b (pcIso 2 (D.flip p b z)) = z := by
    rw [report, ContinuousLinearEquiv.symm_apply_apply]
    cases b
    · rfl
    · exact Soft.rev_rev ..
  rw [walk, Equiv.apply_symm_apply, (D.pc_semiconj p).iterate_right t,
    (D.report_time p b).iterate_right t, h]

end

/-- Attachment actually puts the graph on the stable (or unstable) manifold. -/
theorem Attach.decay (h : D.Attach G ε p C U b t a) (hA : closedBall 0 ε ⊆ G.A)
    (hr : D.Ready p U) (hc : IsChart (std 2) (std 2) C scale) :
    ∀ᶠ d in 𝓝ˢ G.D,
      Tendsto (fun z : ℕ × Rn 2 => (D.time p b)^[z.1] (C (G.box b (z.2, a z.2))))
        (atTop ×ˢ 𝓝 d) (𝓝 0) := by
  let q d := (D.endMap p C G b t (d, a d)).1
  have hcq : ∀ᶠ d in 𝓝ˢ G.D, ContinuousAt q d := by
    refine eventually_nhdsSet_iff_forall.mpr fun d hd => ?_
    have ha := eventually_nhdsSet_iff_forall.mp (h.smooth hA hr hc) d hd
    have hda := continuousAt_id.prodMk ha.self_of_nhds.continuousAt
    have he := hda.eventually
      (eventually_nhdsSet_iff_forall.mp (hr.endpoint hc G b t) _ (h.box hA hd))
    filter_upwards [ha, he] with y hy he'
    exact (he'.1.continuousAt.comp (f := fun z => (z, a z))
      (continuousAt_id.prodMk hy.continuousAt)).fst
  refine eventually_nhdsSet_iff_forall.mpr fun d hd => ?_
  filter_upwards [eventually_nhdsSet_iff_forall.mp hcq d hd,
    eventually_eventually_nhds.mpr (h.near hd)] with y hy hi
  have hcut : Tendsto (fun z : ℕ × Rn 2 => (z.1 - t, q z.2)) (atTop ×ˢ 𝓝 y)
      (atTop ×ˢ 𝓝 (q y)) :=
    ((tendsto_sub_atTop_nat t).comp tendsto_fst).prodMk (hy.tendsto.comp tendsto_snd)
  have ho := (hr.orbit _ hi.self_of_nhds.1).comp hcut
  have hz := ((D.report_smooth p b).continuous.continuousAt (x := 0)).tendsto
  rw [report_zero] at hz
  refine (hz.comp ho).congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop t),
    tendsto_snd.eventually hi] with z hge he
  have hst : D.A.point p (q z.2) = D.A.g p (D.endMap p C G b t (z.2, a z.2)) := by
    unfold Station.point
    exact congrArg (D.A.g p) (Prod.ext rfl (sub_eq_zero.mp he.2))
  simp only [Function.comp_apply]
  rw [hst, (D.report_time p b).iterate_right]
  unfold endMap
  simp only [Function.comp_apply]
  rw [report_entry, ← Function.iterate_add_apply, Nat.sub_add_cancel hge]

end Sheet

/-! ## Finite disk access -/

namespace Sheet

variable (D : Sheet)

/-- Also ready to add a tail link from station A to C. -/
structure Tail (p : Plane) (U : Set Q) : Prop extends D.Ready p U where
  chartC : IsChart (canon Q) (canon Q) (D.C.g p) 1
  conv (x : Q) (hx : x ∈ U) :
    CConv 1 atTop (x, D.curve 0) (fun n => link D.S D.A D.C n p)
      (fun z => (D.A.v p z.1, D.C.v p z.2))
  gen (x : Q) (hx : x ∈ U) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (x, D.curve 0),
      Spans (passage D.S D.A D.C z.1 p) z.2 (link D.S D.A D.C z.1 p z.2)

theorem tail : ∃ U ∈ 𝓝 (0 : Q), ∀ᶠ p in 𝓝 D.S.p0, D.Tail p U := by
  obtain ⟨W, h0, hW, hr⟩ := D.ready
  have hl := D.tr.single D.good.stable D.good.unstable_arc
  obtain ⟨a, ha, b, hb, hg⟩ := eventually_prod_iff.mp hl.gen
  have ht : Tendsto (fun z : Plane × Q => (z.1, z.2, D.curve 0))
      (𝓝 D.S.p0 ×ˢ 𝓝 0) (𝓝 (D.S.p0, 0, D.curve 0)) :=
    tendsto_fst.prodMk_nhds (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  obtain ⟨P, hP, U, hU, h⟩ := mem_prod_iff.mp
    (ht.eventually (hl.conv.eventually.and hb.eventually_nhds))
  refine ⟨W ∩ U, inter_mem (hW.mem_nhds h0) hU, ?_⟩
  filter_upwards [hP, hr, D.good.unstable_arc.family.chart] with p hp hr hc
  refine ⟨hr.subset inter_subset_left, hc, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((cConv_const tendsto_const_nhds).prodMk cConv_id).post
      ((@h (p, x) ⟨hp, hx.2⟩).1.of_le le_top)
  · refine eventually_prod_iff.mpr ⟨a, ha, _,
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (@h (p, x) ⟨hp, hx.2⟩).2,
        fun ha' _ hb' => (hg ha' hb').spans⟩

variable {D} {p : Plane} {U : Set Q} {G : GateTest 2} {ε δ : ℝ}
  {C : PC 2 ≃ PC 2} {b : Bool} {t : ℕ} {a : Rn 2 → Rn 2} {scale : ℝ}

theorem extend (n : ℕ) (y : PC 2) (z : Q) (v : P4)
    (hs : Spans (passage D.S D.A D.C n p) ((D.endMap p C G b t y).1, z) v)
    (h : v.1 - (D.endMap p C G b t y).2 = 0) :
    (D.time p b)^[n + t] (C (G.box b y)) = D.report p b (D.C.g p (z, v.2)) := by
  have ho : (D.S.f p)^[n] (D.A.g p (D.endMap p C G b t y)) = D.C.g p (z, v.2) := by
    rw [Spans, sub_eq_zero.mp h] at hs
    exact (D.C.g p).symm_apply_eq.mp hs
  rw [← ho, (D.report_time p b).iterate_right, Function.iterate_add_apply, ← report_entry D p b t]
  rfl

/-- Aim the walk + tail. Output converges, as a C¹ function of both aim
parameters, to the prescribed arc (independent of box input). -/
theorem Attach.aim (h : D.Attach G ε p C U b t a) (hA : closedBall 0 ε ⊆ G.A)
    (ht : D.Tail p U) (hc : IsChart (std 2) (std 2) C scale) :
    ∃ g : ℕ → Rn 2 × ℝ → Rn 2, ∀ d ∈ G.D,
      CConv 1 atTop (d, 0) g (a ∘ Prod.fst) ∧
      CConv 1 atTop (d, 0)
        (fun n z => (D.time p b)^[n + t] (C (G.box b (z.1, g n z))))
        (fun z => D.flip p b (D.arc p z.2)) := by
  let E (z : (Rn 2 × ℝ) × Rn 2) := D.endMap p C G b t (z.1.1, z.2)
  let P z := ((E z).1, D.curve z.1.2)
  let L n z := link D.S D.A D.C n p (P z)
  let F n z := (L n z).1 - (E z).2
  let g n (z : Rn 2 × ℝ) := rootNear (fun y => F n (z, y)) (a z.1)
  refine ⟨g, fun d hd => ?_⟩
  let w : (Rn 2 × ℝ) × Rn 2 := ((d, 0), a d)
  have hi : CConv 1 (atTop (α := ℕ)) w (fun _ => id) id := cConv_id
  have he : CConv 1 (atTop (α := ℕ)) w (fun _ => E) E :=
    (hi.fst.fst.prodMk hi.snd).post (cConv_fixed
      ((eventually_nhdsSet_iff_forall.mp (ht.endpoint hc G b t) _ (h.box hA hd)).mono
        fun _ hz => hz.1.of_le (by simp)))
  have hp : CConv 1 (atTop (α := ℕ)) w (fun _ => P) P :=
    he.fst.prodMk (hi.fst.snd.post (fixed_cConv (D.good.curve_smooth.of_le le_top) _))
  have hu := (h.near hd).self_of_nhds.1
  have hl := hp.post (ht.conv _ hu)
  have hf : CConv 1 atTop w F (D.test p ∘ E) := hl.fst.sub he.snd
  have him : ImplicitConv 1 atTop (d, 0) (a d) F (D.test p ∘ E) g (a ∘ Prod.fst) :=
    hf.implicit_graph (q := a ∘ Prod.fst) (x := (d, 0)) le_rfl
      ((h.small.bound hd).contDiffAt.continuousAt.comp continuousAt_fst)
      ((continuousAt_fst.eventually (h.near hd)).mono fun _ z => z.2)
      (h.trans hA ht.toReady hc hd)
  refine ⟨him.conv, ?_⟩
  have hq := cConv_id.prodMk him.conv
  have hlast := (hp.snd.prodMk hl.snd).post (fixed_cConv ht.chartC.contDiff _)
  have ho := (hq.post hlast).post (fixed_cConv ((D.report_smooth p b).of_le le_top) _)
  refine ho.congr ?_ (EventuallyEq.refl ..)
  exact (((hq.post hp).tendsto_nhds.eventually (ht.gen _ hu)).and him.solves).mono
    fun z hz => extend z.1 _ _ _ hz.1 hz.2

theorem tube {X : Type} [TopologicalSpace X] {K : Set X} {P : X × ℝ → Prop}
    (hk : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x, 0), P z) :
    ∃ r > 0, ∀ z ∈ K ×ˢ closedBall 0 r, P z := by
  have h₀ : ∀ᶠ z in 𝓝 0 ×ˢ 𝓝ˢ K, P (z.2, z.1) :=
    hk.mem_prod_nhdsSet_of_forall fun x hx =>
      (tendsto_snd.prodMk_nhds tendsto_fst).eventually (h x hx)
  obtain ⟨S, hS, T, hT, h⟩ := mem_prod_iff.mp h₀
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hS
  exact ⟨r, hr, fun z hz => @h (z.2, z.1) ⟨hsub hz.2, subset_of_mem_nhdsSet hT hz.1⟩⟩

theorem access (ha : D.Attached G ε p C U) (hA : closedBall 0 ε ⊆ G.A)
    (ht : D.Tail p U) (hc : IsChart (std 2) (std 2) C scale)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hle : ε ≤ δ / 3) (hD : closedBall 0 δ ⊆ G.D) (b : Bool) :
    DiskAccess (D.time p b) (C ∘ G.box b) δ (D.flip p b ∘ D.arc p) := by
  obtain ⟨t, a, h⟩ := ha b
  obtain ⟨g, hg⟩ := h.aim hA ht hc
  obtain ⟨r, hr, hw⟩ := tube G.D_compact
    (fun x hx => (hg x hx).1.eventually.and (hg x hx).2.eventually)
  refine diskAccess_of_aim hδ hδ' hr fun η hη => ?_
  let K := G.D ×ˢ closedBall (0 : ℝ) r
  have hk : IsCompact K := G.D_compact.prod (isCompact_closedBall ..)
  have hs : Small 1 K (δ / 3) (a ∘ Prod.fst) := by
    obtain ⟨s, hlt, hb⟩ := (h.small.mono hle).exists_bound
    exact small_of_bound hlt fun z hz => (DOne.id z).fst.pull (hb _ hz.1)
  have hg' := hs.eventually hk (fun z hz => (hw z hz).1)
  have ho := eventually_small_sub (k := 1) (fun z hz => (hw z hz).2) hk hη
  obtain ⟨n, hn, h₁, h₂⟩ := ((eventually_gt_atTop 0).and (hg'.and ho)).exists
  refine ⟨n + t, Nat.add_pos_left hn _, g n, fun z hz => ?_⟩
  have hz' : z ∈ K := ⟨hD hz.1, hz.2⟩
  exact ⟨h₁.bound hz', h₂.bound hz'⟩

end Sheet

public theorem focus (T : Transmission) (F : FoldSpec)
    (S : Stage.StaggeredSpec) : Spec := by
  obtain ⟨D, hD⟩ := F
  let D := Sheet.build hD T
  intro G k ε δ hε hδ hδ' hd ha
  let e := min ε (δ / 3)
  have he : 0 < e := lt_min hε (by positivity)
  have hle : e ≤ δ / 3 := min_le_right ..
  have hA : closedBall 0 e ⊆ G.A :=
    (closedBall_subset_closedBall (hle.trans (by linarith only [hδ]))).trans ha
  obtain ⟨U, hU, ht⟩ := D.tail
  obtain ⟨p, ⟨ht, hp, harc⟩, C, hr, h⟩ := D.attach S G k he hA hU
    (ht.and (D.good.params.and D.good.arc))
  obtain ⟨_, _, hc⟩ := hr.1
  have hs := Sheet.access h hA ht hc hδ hδ' hle hd
  exact ⟨D.m p, D.b p, C, D.arc p, hp, hr.mono (min_le_left ..), harc, hs false, hs true⟩

/-! ## Saddle tests for Lemma U -/

/-- Reparametrize a germ passing the arc test, using the last position. -/
theorem reparam {y : ℝ → Fin 4 → ℝ}
    (hy : ContDiffAt ℝ 1 y 0) (h : Soft.Cone (y 0) (deriv y 0)) :
    ∃ g : ℝ → ℝ, g (y 0 3) = 0 ∧ ContDiffAt ℝ 1 g (y 0 3) ∧
      ∀ᶠ x in 𝓝 (y 0 3), y (g x) 3 = x ∧ Soft.Cone (y (g x)) (deriv (y ∘ g) x) := by
  let f (x : ℝ) := y x 3
  have hd := (hy.differentiableAt one_ne_zero).hasDerivAt
  have hf : ContDiffAt ℝ 1 f 0 := contDiffAt_pi.mp hy 3
  have hv : deriv f 0 = deriv y 0 3 := (hasDerivAt_pi.mp hd 3).deriv
  have hp := hv.symm ▸ h.pos
  have hs := hf.hasStrictDerivAt one_ne_zero
  let g := hs.localInverse _ _ _ hp.ne'
  have h0 : g (f 0) = 0 := (hs.eventually_left_inverse hp.ne').self_of_nhds
  have hg : ContDiffAt ℝ 1 g (f 0) :=
    hf.to_localInverse (hs.hasStrictFDerivAt_equiv hp.ne').hasFDerivAt one_ne_zero
  refine ⟨g, h0, hg, (hs.eventually_right_inverse hp.ne').and ?_⟩
  have hy' : ContDiffAt ℝ 1 (y ∘ g) (f 0) := (by rwa [h0] : ContDiffAt ℝ 1 y _).comp _ hg
  suffices hc : Soft.Cone ((y ∘ g) (f 0)) (deriv (y ∘ g) (f 0)) from
    hc.eventually hy'.continuousAt
      ((hy'.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  have hd' : HasDerivAt y (deriv y 0) (g (f 0)) := by rwa [h0]
  have dg : HasDerivAt g (deriv f 0)⁻¹ (f 0) := (hs.to_localInverse hp.ne').hasDerivAt
  rw [(hd'.scomp _ dg).deriv, Function.comp_apply, h0]
  have hpos := inv_pos.mpr hp
  refine ⟨h.large, mul_pos hpos h.pos, h.value, fun i hi => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos, mul_left_comm]
  exact mul_lt_mul_of_pos_left (h.velocity i hi) hpos

theorem arc_from_germ {T : PC 2 ≃ PC 2} {F : ℝ → PC 2}
    (hf : ContDiffAt ℝ 1 F 0) (hy : ContDiffAt ℝ 1 (positions T ∘ F) 0)
    (hc : Soft.Cone (positions T (F 0)) (deriv (positions T ∘ F) 0))
    (hd : CConv 1 atTop 0 (fun n => T.symm^[n] ∘ F) (fun _ => 0)) :
    LargeArc T := by
  let x := positions T (F 0) 3
  obtain ⟨g, h0, hg, ht⟩ := reparam hy hc
  rw [← h0] at hf hd
  have h := (cConv_fixed (hg.eventually (by simp))).post hd
  have hall := h.eventually.and (((hf.comp _ hg).eventually (by simp)).and ht)
  obtain ⟨r, hr, hw⟩ := nhds_basis_closedBall.mem_iff.mp hall.eventually_nhds
  rw [Real.closedBall_eq_Icc] at hw
  have he := eventually_nhdsSet_iff_forall.mpr (fun _ hy => hw hy)
  exact ⟨F ∘ g, x - r, x + r, by linarith only [hr], he.mono fun _ hy => hy.1.tendsto,
    he.mono fun _ hy => hy.2⟩

namespace Sheet

variable (D : Sheet)

/-- The same positions apply after reversal. -/
theorem positions_flip (p : Plane) (b : Bool) (z : PC 2) :
    positions (D.time p b) (D.flip p b z) = Soft.obs (D.m p) (D.b p) z := by
  have h : Function.Semiconj (D.flip p b) (Soft.T (D.m p) (D.b p)) (D.time p b) := by
    cases b
    · intro; rfl
    · exact Soft.rev_T (D.m p) (D.b p)
  funext i
  rw [positions, ← h.iterate_right, Soft.obs_iterate]
  cases b <;> rfl

theorem arcs : ∀ᶠ p in 𝓝 D.S.p0, ∀ b, LargeArc (D.time p b) := by
  have ho := (D.tr.branch D.good.unstable_arc).orbit
  simp only [D.good.origin] at ho
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ho.eventually,
    D.good.arc] with p hp ha
  intro b
  obtain ⟨_, hf⟩ := D.flip_chart p b
  have he : positions (D.time p b) ∘ (D.flip p b ∘ D.arc p) =
      Soft.obs (D.m p) (D.b p) ∘ D.arc p := funext fun _ => D.positions_flip ..
  apply arc_from_germ (hf.contDiff.contDiffAt.comp _ ha.smooth)
  · rw [he]
    exact ((Soft.analytic_obs ..).of_le le_top).contDiffAt.comp _ ha.smooth
  · rw [he, Function.comp_apply, positions_flip]
    exact ha.cone
  · have h := ((cConv_const tendsto_const_nhds).prodMk
      (fixed_cConv D.good.curve_smooth 0)).post hp
    have hs := (D.report_time p b).inverses_right (D.S.f p).right_inv (D.time p b).left_inv
    exact ((h.post (fixed_cConv (D.report_smooth p b) _)).of_le le_top).congr
      (.of_forall fun z => (hs.iterate_right z.1 _).symm)
      (.of_forall fun _ => (D.report_zero p b).symm)

theorem semiconj_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E ≃L[ℝ] F} {f : E → E} {g : F → F}
    (h : Function.Semiconj L f g) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Function.Semiconj L (fderiv ℝ f 0) (fderiv ℝ g 0) := by
  have h₀ := congrArg (fun k => fderiv ℝ k 0) h.comp_eq
  rw [fderiv_comp _ L.differentiableAt (hf 0), fderiv_comp _ (hg _) L.differentiableAt,
    L.hasFDerivAt.fderiv, L.hasFDerivAt.fderiv, map_zero] at h₀
  exact fun x => congrArg (fun A => A x) h₀

theorem focus_form : ∀ᶠ p in 𝓝 D.S.p0, SaddleFocus (D.system p) := by
  have hr := D.good.rho_smooth.continuousAt.tendsto
  rw [D.good.rho_base] at hr
  have hs : Real.sin D.S.p0.2 ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    exact D.good.irrational.ne_int n ((div_eq_iff Real.pi_ne_zero).mpr hn.symm)
  filter_upwards [D.good.valid.frame, D.good.valid.family.chart,
    hr.eventually_const_lt D.good.valid.pos, hr.eventually_lt_const D.good.valid.lt,
    (Real.continuous_sin.comp continuous_snd).continuousAt.eventually_ne hs]
    with p hf hg hpos hlt hsin
  rw [D.good.origin, D.good.rotation] at hf
  obtain ⟨L, hL⟩ := hf.preserves.isInvertible (isSymp_canon _)
  rw [← hL] at hf
  refine ⟨Soft.T_zero .., D.rho p, p.2, L.trans (pcIso 2).symm, hpos, hlt, hsin, fun z => ?_⟩
  have hd : Function.Semiconj (pcIso 2) (fderiv ℝ (D.system p) 0) (fderiv ℝ (D.S.f p) 0) :=
    semiconj_deriv (D.pc_semiconj p) (Soft.isChart_T ..).differentiable hg.differentiable
  apply (pcIso 2).injective
  rw [hd]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  have he := hf.intertwine z.1 ((D.rho p)⁻¹ • rot p.2 z.2)
  rw [adj_smul, adj_rot, _root_.smul_apply, map_smul, ← rot_add_apply,
    neg_add_cancel, rot_zero, smul_inv_smul₀ hpos.ne'] at he
  exact he

theorem tests : ∀ᶠ p in 𝓝 D.S.p0, SaddleTests (D.m p) (D.b p) := by
  filter_upwards [D.good.params, D.focus_form, D.arcs] with p hm hf ha
  exact ⟨hm, hf, ha false, ha true⟩

/-! ## Persistence gives rational data, with C¹ aim bounds -/

theorem graphs {p : Plane} {U : Set Q} {G : GateTest 2} {e ε : ℝ}
    {C : PC 2 ≃ PC 2} {scale : ℝ}
    (ha : D.Attached G e p C U) (hA : closedBall 0 e ⊆ G.A)
    (hr : D.Ready p U) (hc : IsChart (std 2) (std 2) C scale)
    (hle : e ≤ ε) (b : Bool) :
    SaddleGraph (D.time p b) (C ∘ G.box b) G.D G.A 1 ε := by
  obtain ⟨t, a, h⟩ := ha b
  refine ⟨a, h.small.mono hle, Eventually.and ?_ (h.smooth hA hr hc), h.decay hA hr hc⟩
  refine eventually_nhdsSet_iff_forall.mpr fun d hd => ?_
  exact (h.small.bound hd).contDiffAt.continuousAt
    (isOpen_interior.mem_nhds (h.interior hA hd))

def parameter (p : Plane) := (D.m p, D.b p)

theorem dense_parameters {S : Set Plane} (hS : closure S ∈ 𝓝 (D.parameter D.S.p0)) :
    ∀ᶠ p in 𝓝 D.S.p0, p ∈ closure (D.parameter ⁻¹' S) := by
  have h : ContDiffAt ℝ ω D.parameter D.S.p0 := D.good.m_smooth.prodMk D.good.b_smooth
  have hd := h.hasStrictFDerivAt (by simp)
  obtain ⟨A, hA⟩ : (fderiv ℝ D.parameter D.S.p0).IsInvertible := D.good.regular
  rw [← hA] at hd
  let e := hd.toOpenPartialHomeomorph _
  filter_upwards [h.continuousAt hS, e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source]
    with p hp he
  have heq : map D.parameter (𝓝 p) = 𝓝 (D.parameter p) := e.map_nhds_eq he
  have hf : ∃ᶠ z in 𝓝 (D.parameter p), z ∈ S := mem_closure_iff_frequently.mp hp
  rw [← heq, frequently_map] at hf
  exact mem_closure_iff_frequently.mpr hf

theorem realize (hs : Stage.StaggeredSpec) (rat : RationalApprox)
    {S : Set Plane} (hS : closure S ∈ 𝓝 (D.parameter D.S.p0)) :
    WeakSpec S := by
  intro G k ε hε
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp G.A_nhds
  let e := min ε r
  have he : 0 < e := lt_min hε hr
  have hle : e ≤ ε := min_le_left ..
  have hA : closedBall 0 e ⊆ G.A :=
    (closedBall_subset_closedBall (min_le_right ..)).trans hr'
  obtain ⟨U, h0, hU, hready⟩ := D.ready
  obtain ⟨p, ⟨hp, ht⟩, C, hg, ha⟩ := D.attach hs G k he hA (hU.mem_nhds h0)
    ((D.dense_parameters hS).and (hready.and D.tests).eventually_nhds)
  obtain ⟨q, hq, hqp⟩ := mem_closure_iff_seq_limit.mp hp
  obtain ⟨a, hpos, hc⟩ := hg.1
  obtain ⟨X, hX, hf, hb⟩ := rat C a hpos hc
  have h := persist hA ht.self_of_nhds.1 hU hg ha hqp (fun i => (hX i).2) hf hb
  obtain ⟨i, ⟨hg', ha'⟩, hr, ht⟩ := (h.and (hqp.eventually ht)).exists
  obtain ⟨_, _, hc'⟩ := hg'.1
  have hgph := D.graphs ha' hA hr hc' hle
  exact ⟨D.parameter (q i), hq i, ht, X i, (hX i).1, hg'.mono hle, hgph false, hgph true⟩

end Sheet
end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
open Transmit Fold
open scoped Topology

/-- Like the full statement but with C¹ aim bounds. For any parameter
selection set dense near the midpoint of a good fold. -/
public theorem weak (T : Transmission) (hs : Stage.StaggeredSpec) (rat : RationalApprox)
    {D : Slide} (h : D.Good)
    {S : Set Plane} (hS : closure S ∈ 𝓝 (D.m D.S.p0, D.b D.S.p0)) :
    WeakSpec S :=
  (Sheet.build h T).realize hs rat hS

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
