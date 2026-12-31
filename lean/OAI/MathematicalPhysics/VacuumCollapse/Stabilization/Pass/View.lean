module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeviceWorks
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.FoldTimeLemmas
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-! # The viewing protocol: locality and plot laws -/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Cyl
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {j : Job} {c : Card} {g g' : Met} {u u' : Knob → ℝ} {m n : ℕ}

lemma periodic_revMet {P : ℝ} (hp : Function.Periodic g (tx P 0)) :
    Function.Periodic (revMet g) (tx P 0) := by
  intro x
  rw [revMet, revMet, revT_add, revT_tx,
      show tx (-P) (0 : V 3) = -tx P 0 by simp [← tx_neg], ← sub_eq_add_neg, hp.sub_eq]

lemma viewed_of_periodic (hp : Function.Periodic g (tx j.P 0)) :
    viewed j g = revMet g :=
  Bank.foldTime_eq (periodic_revMet hp)

lemma viewed_periodic (hp : 0 < j.P) : Function.Periodic (viewed j g) (tx j.P 0) :=
  Bank.periodic_foldTime hp _

lemma enclosure_interior : enclosure ⊆ interior eastWindow := by
  intro x hx
  have hb : 0.123 < radF (sp x) := (lt_radF_iff (by norm_num) (by norm_num)).mpr
    ((show rad (sp x) ≤ 0.125 from hx).trans_lt (by norm_num [rflip]))
  exact mem_interior_iff_mem_nhds.mpr
    ((continuous_radF.comp continuous_sp).continuousAt (le_mem_nhds hb))

lemma revT_enclosure {x} (hx : x ∈ enclosure) : revT x ∈ enclosure := by
  simpa [enclosure]

lemma revT_interior {x} (hx : x ∈ enclosure) : revT x ∈ interior eastWindow :=
  enclosure_interior (revT_enclosure hx)

lemma viewed_congr (he : EqOn g g' eastWindow) : EqOn (viewed j g) (viewed j g') eastWindow :=
  fun _ hx => Bank.foldTime_congr _ fun z hz =>
    congrArg (pull · revM) (he (show revT z ∈ eastWindow by simpa [eastWindow, hz]))

lemma localized [MarkAPI] {k : MarkKit} {U} {z : Knob → ℝ}
    (hw : k.Works j m) (ha : k.Accepts j U g z 0)
    (hr : MetricOn j.loss (interior U) g)
    (hp : Function.Periodic g' (tx j.P 0)) (he : EqOn g g' (interior U)) :
    k.Accepts j U g' z 0 ∧ k.Matches j g g' z z 0 0 :=
  MarkAPI.localized hw ha
    (fun _ _ ht => (hr _ ((ha.safe _ le_rfl).1.mem _ (Icc_subset_uIcc ht))).2) hp he

lemma score_congr {k : MarkKit} {z t} (hm : k.Matches j g g' z z 0 0) :
    score j k t g z = score j k t g' z :=
  Prod.ext (funext fun i => hm.detune _ i.property)
    (Prod.ext (funext fun i => hm.eval (v := 0) (v' := 0) (fun _ _ => rfl) i.property)
      (congrArg (· - t) hm.red))

lemma update_congr {k : MarkKit} {z} (hm : k.Matches j g g' z z 0 0) :
    (k.scan j g z 0).update j g z = (k.scan j g' z 0).update j g' z := by
  funext p
  refine Program.ext rfl (funext fun i => ?_) (funext fun i => ?_) hm.source
  · simp only [Readout.update]
    split
    · exact congrArg (fun s => s.dir 0) (hm.cell i ‹_›)
    · rfl
  · simp only [Readout.update]
    split
    · exact hm.direction _ (by rwa [j.c.mem_sockets, Cord.cord_socket])
    · rfl

lemma Card.Live.congr [MarkAPI] (hw : c.kit.Works j m) (hl : c.Live j g u)
    (he : EqOn g g' eastWindow) (hu : EqOn u u' ↑(c.device j).keys) :
    c.Live j g' u' ∧ (c.device j).val g u = (c.device j).val g' u' ∧
      (c.device j).update g u = (c.device j).update g' u' := by
  have hv := viewed_congr (j := j) he
  obtain ⟨ha, hm⟩ := localized hw hl.reads
    (fun _ h => hl.metric _ (interior_subset h)) (viewed_periodic hw.job.1)
    (fun _ h => hv (interior_subset (enclosure_interior (interior_subset h))))
  have he := c.knob_congr j hu
  have h : c.Live j g' u' := by
    refine ⟨he ▸ ha, fun y hy => ?_⟩
    have eq := hv.eventuallyEq_of_mem
      (mem_interior_iff_mem_nhds.mp (enclosure_interior hy))
    obtain ⟨hr,hc⟩ := hl.metric _ hy
    exact ⟨⟨hr.cd.congr_of_eventuallyEq eq.symm,
      (hr.sliced_near.and eq).mono fun _ h => h.2 ▸ h.1⟩, hc.congr_of_eventuallyEq eq.symm⟩
  rw [c.val_of_live _ hl, c.val_of_live _ h, c.update_of_live _ hl, c.update_of_live _ h, ← he]
  exact ⟨h, congrArg _ (score_congr hm), update_congr hm⟩

/-! ## Smooth dependence -/

def revCL : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := (pull · revM)
      map_add' := fun _ _ => add_pull ..
      map_smul' := fun _ _ => smul_pull .. }

lemma symm_revMet {x} (hg : (g (revT x)).IsSymm) :
    (revMet g x).IsSymm := by
  simp [revMet, pull, Matrix.IsSymm, hg.eq, Matrix.mul_assoc]

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : X → Met} {Gi : ι → X → Met} {l : Filter ι} {x : X}

lemma viewed_plot (hn : 2 ≤ n) (hp : 0 < j.P)
    (hs : ∀ y ∈ enclosure, Sliced (viewed j (G x) y))
    (hg : ∀ y ∈ eastWindow, PlotAt n l Gi G (x,y)) :
    MetricPlot j n enclosure l (fun i x => viewed j (Gi i x))
      (fun x => viewed j (G x)) x := by
  refine ⟨?_, .of_forall fun _ => viewed_periodic hp, .of_forall fun _ => viewed_periodic hp⟩
  intro y hy
  have plot z (he : sp z = sp y) := hg (revT z) (by
    exact interior_subset (revT_interior (by simpa [enclosure, he] using hy)))
  let k := ⌊y 0 / j.P⌋
  let f (a : ℤ) (w : X × V 4) := (w.1, revT (Bank.shift j.P a w.2))
  have tf a : ContinuousAt (f a) (x,y) := continuousAt_fst.prodMk <|
    contDiff_revT.continuous.continuousAt.comp (continuousAt_snd.sub continuousAt_const)
  have pf a := plot _ (Bank.sp_shift j.P a y)
  have pair := (continuousAt_snd (p := (x,y))).eventually
    (Bank.event_pair (E := Mat 4 4) y j.P)
  refine plotAt_of_symm ?_ (by exact_mod_cast hn) (hs y hy) ?_ ?_
  · refine Bank.foldTime_plot (f := fun i x => revMet (Gi i x)) (f₀ := fun x => revMet (G x))
      j.P (fun z he => ?_)
    have h : ContDiffAt ℝ n (fun w => (w.1, revT w.2)) (x,z) :=
      contDiffAt_fst.prodMk (contDiff_revT.contDiffAt.comp _ contDiffAt_snd |>.of_le
        (WithTop.coe_le_coe.mpr le_top))
    exact (h.tendsCAt.andThen (plot z he).tends).andThen revCL.contDiff.contDiffAt.tendsCAt
  · have h a := (tf a).eventually (pf a).regular
    filter_upwards [pair, h k, h (k+1)] with w e h₁ h₂
    rw [viewed, ← e]
    exact ((symm_revMet h₁.sliced.isSymm).smul _).add ((symm_revMet h₂.sliced.isSymm).smul _)
  · have h a := (tendsto_id.prodMap (tf a)).eventually (pf a).eventually_regular
    filter_upwards [tendsto_snd.eventually pair, h k, h (k+1)] with w e h₁ h₂
    rw [viewed, ← e]
    exact ((symm_revMet h₁.sliced.isSymm).smul _).add ((symm_revMet h₂.sliced.isSymm).smul _)

lemma enclosure_persistence {g : ι → Met} {P : ℝ} (hp : 0 < P)
    (hper : ∀ᶠ i in l, Function.Periodic (g i) (tx P 0))
    (hl : ∀ y ∈ enclosure, ∀ᶠ w in l ×ˢ 𝓝 y,
      Regular (g w.1) w.2 ∧ ContDiffAt ℝ n (g w.1) w.2) :
    ∀ᶠ i in l, MetricOn n enclosure (g i) := by
  let K := txCLE 3 '' (Icc 0 P ×ˢ {z | rad z ≤ 0.125})
  have hc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous
  have hs : K ⊆ enclosure := by
    rintro _ ⟨⟨t,z⟩,⟨_,hz⟩,rfl⟩
    change rad (sp (tx t z)) ≤ _
    rw [sp_tx]
    exact hz
  have h : ∀ᶠ w in l ×ˢ 𝓝ˢ K, Regular (g w.1) w.2 ∧ ContDiffAt ℝ n (g w.1) w.2 :=
    hc.mem_prod_nhdsSet_of_forall (fun _ hy => hl _ (hs hy))
  filter_upwards [hper, h.curry] with i he hi y hy
  obtain ⟨k,hk⟩ := (existsUnique_sub_zsmul_mem_Ico hp (y 0) 0).exists
  rw [zero_add] at hk
  let F (z : V 4) := z - k • tx P 0
  have hk' : F y ∈ K := by
    refine ⟨(y 0 - k • P, sp y), ⟨Ico_subset_Icc_self hk, hy⟩, ?_⟩
    change tx _ _ = F y
    funext a; cases a using Fin.cases <;> simp [F,sp]
  obtain ⟨hr,hd⟩ := hi.self_of_nhdsSet _ hk'
  have cd : ∀ m, ContDiffAt ℝ m F y := fun _ => contDiffAt_id.sub contDiffAt_const
  rw [← show g i ∘ F = g i from funext ((he.zsmul k).sub_eq)]
  exact ⟨⟨hr.cd.comp _ (cd _), (cd 0).continuousAt.eventually hr.sliced_near⟩,
    hd.comp _ (cd _)⟩

lemma persistence (hp : 0 < j.P) (hh : MetricPlot j n enclosure l Gi G x) :
    (∀ᶠ w in 𝓝 x, MetricOn n enclosure (G w)) ∧
    (∀ᶠ w in l ×ˢ 𝓝 x, MetricOn n enclosure (Gi w.1 w.2)) := by
  refine ⟨enclosure_persistence hp hh.periodic ?_,
    enclosure_persistence hp hh.eventuallyPeriodic ?_⟩
  · intro y hy
    rw [← nhds_prod_eq]
    have h := hh.plot y hy
    filter_upwards [h.regular, h.tends.contDiffAt.eventually (by simp)] with z r d
    exact ⟨r, d.comp (f := fun a => (z.1,a)) _ (contDiffAt_const.prodMk contDiffAt_id)⟩
  · intro y hy
    have h := hh.plot y hy
    have t : Tendsto (fun w => (w.1.1, w.1.2, w.2))
        ((l ×ˢ 𝓝 x) ×ˢ 𝓝 y) (l ×ˢ 𝓝 (x,y)) := by
      rw [nhds_prod_eq]
      exact tendsto_fst.fst.prodMk (tendsto_fst.snd.prodMk tendsto_snd)
    filter_upwards [t.eventually h.eventually_regular, t.eventually
      (h.tends.eventually_contDiffAt le_rfl (by simp))] with z r d
    exact ⟨r, d.comp (f := fun a => (z.1.2,a)) _ (contDiffAt_const.prodMk contDiffAt_id)⟩

lemma plot_score {k : MarkKit} {U z z₀}
    (h : k.Execution j m U l Gi G z z₀ (fun _ => 0) 0 x)
    (t : Frame.Rates) :
    TendsCAt m l (fun i y => score j k t (Gi i y) (z i y))
      (fun y => score j k t (G y) (z₀ y)) x := by
  have hz : TendsTiltsAt j m l (fun _ _ => 0) (fun _ => 0) x :=
    fun _ _ => tendsCAt_const tendsto_const_nhds
  unfold score
  refine .prodMk (.pi fun a => ?_) (.prodMk (.pi fun a => h.eval hz a.property)
    (h.red.sub (tendsCAt_const tendsto_const_nhds)))
  exact (h.detunePlot.detune _ a.property).of_le (Nat.cast_le.mpr (by omega))

lemma Card.works [MarkAPI] (hw : c.kit.Works j 6)
    (hn : 6 + j.loss ≤ n) : (c.device j).Works n where
  locality {g g' u u'} he hu := by
    have go := fun h => Live.congr hw h he hu
    have iff : c.Live j g u ↔ c.Live j g' u' :=
      ⟨fun h => (go h).1, fun h => (Live.congr hw h he.symm hu.symm).1⟩
    refine ⟨iff, ?_⟩
    by_cases hl : c.Live j g u
    · exact ⟨fun _ _ => congrFun (go hl).2.1 _, (go hl).2.2⟩
    · simp [device, hl, mt iff.mpr hl, EqOn]
  plot {ι l X} _ _ _ {x G Gi k ki m} hm hl hg hk := by
    change c.Live .. at hl
    have hp := hw.job.1
    have h := viewed_plot (by omega) hp (fun _ hy => (hl.metric _ hy).1.sliced) hg
    obtain ⟨mx,mi⟩ := persistence hp (h.of_le (show j.loss ≤ n by omega))
    have hz : TendsKnobsAt j m l (fun i y => c.knob j (ki i y))
        (fun y => c.knob j (k y)) x := by
      intro a _
      simp only [knob]
      split
      · exact hk _ (Finset.mem_image_of_mem _ ‹_›)
      · exact tendsCAt_const tendsto_const_nhds
    have he := MarkAPI.execute (hw.of_le hm) hl.reads
      ((h.mono interior_subset).of_le (by omega)) hz (tendsSlip_zero j l)
    have hx : ∀ᶠ y in 𝓝 x, c.Live j (G y) (k y) :=
      (he.accepts.and mx).mono fun _ h => ⟨h.1,h.2⟩
    have hi : ∀ᶠ y in l ×ˢ 𝓝 x, c.Live j (Gi y.1 y.2) (ki y.1 y.2) :=
      (he.eventually_accepts.and mi).mono fun _ h => ⟨h.1,h.2⟩
    refine ⟨hi, fun a _ => ?_⟩
    have s := (plot_score he c.target).andThen (wire j a).contDiff.contDiffAt.tendsCAt
    exact s.congr (hi.mono fun _ l => congrFun (c.val_of_live j l).symm a)
      (hx.mono fun _ l => congrFun (c.val_of_live j l).symm a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
