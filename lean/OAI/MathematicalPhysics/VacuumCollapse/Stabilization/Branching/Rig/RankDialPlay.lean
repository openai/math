module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RankAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.OnCell
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Dials calculus

* `Probe.OnCell`: calculus on a cell of metrics. The joint readings
  depend smoothly on metric and auxiliary parameters.
* Dial wrappers, including spin adjustment by disk.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Code _root_.Filter _root_.Set
open SmoothBranching.Hb hiding Phase Cell Aperture
open SmoothBranching.Bichar hiding inputs shift
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Probe.OnCell

-- Limit excessive unfolding of chamber and of the kit implementation.

attribute [local irreducible] Cyl.back Readout.linkSpin MarkKit.scan MarkKit.detune
  Sample.eval MarkKit.source Frame.read

namespace Probe.OnCell
open SmoothBranching.Rig.Probe
variable [Frame.ReadingAPI] {p n a : ℕ} {P : ℝ} {g : Probe.Cell p n} {e : Phase} {W : Set (V 4)}

lemma follow (hn : 2 ≤ n) (hp : P = shift p)
    (hit : Frame.Hit a P (chamber .i g) e W)
    (ho : IsOpen W) (hs : ∀ y ∈ W, Sliced (chamber .i g y)) :
    Frame.SeedFollow a n (⊥ : Filter Unit)
      (fun _ _ => P) (fun _ => chamber .i) (fun _ _ => e)
      (fun _ => P) (chamber .i) (fun _ => e) g W := by
  subst P
  refine Frame.continue_seed hn
    ⟨.of_forall (periodic .i), .of_forall (fun _ => periodic .i _), contDiffAt_const.tendsCAt⟩
    ho hit ?_ continuousAt_const tendsto_const_nhds
  intro f hf t ht
  have h := (sliced (hs _ ((hit.safe f hf).1.mem t (Icc_subset_uIcc ht)))).mono
    fun _ => regular hn
  exact ⟨(joint _).contDiffAt.tendsCAt, h, tendsto_snd.eventually h⟩

end Probe.OnCell

namespace Dials

variable {d : Dials} {j : Job} {m : ℕ} {U W : Set (V 4)}
    {x : X j} {a : A j} {q : Hb.Program}
    {p n : ℕ} {g : Probe.Cell p n}

/-- The opposite-chart map acts continuously on these metrics. -/
def Flip (p n : ℕ) : Prop :=
  ∃ f : Probe.Cell p n →L[ℝ] Probe.Cell p n, ∀ g, (f g).val = PRS.face true g.val

lemma cd_revRates [Frame.ReadingAPI] {seed : Phase}
    (hn : 4 ≤ n) (hp : j.P = shift p)
    (hit : Frame.Hit j.a j.P (gi (PRS.face true g.val)) seed W)
    (ho : IsOpen W) (hs : ∀ y ∈ W, Sliced (gi (PRS.face true g.val) y))
    (hf : Flip p n) :
    ContDiffAt ℝ 2 (fun u => revRates j seed u.val) g := by
  obtain ⟨f, hf⟩ := hf
  simp only [revRates, ← hf] at hit hs ⊢
  have hv := (follow (by omega) hp (g := f g) hit ho hs).follow.facts (by omega)
  exact ((hv.tends_read (k := 2) hn).contDiffAt.fun_comp _ f.contDiff.contDiffAt)

section

variable [MarkAPI]
    (hw : d.kit.Works j m)
    (hm : d.Mounted j U g.val x a q)
    (hn : m + j.loss ≤ n) (hp : j.P = shift p)
    (hi : ∀ y ∈ interior U, Sliced (chamber .i g y))

include hw hm hn hp hi

lemma exec :
    MarkKit.Execution d.kit j m U (⊥ : Filter Unit)
      (fun _ => chamber .i) (chamber .i)
      (fun _ _ => inputs j x a) (fun _ => inputs j x a) (fun _ => 0) 0 g :=
  MarkAPI.execute_path hw hm.kit.accepts
    (metric_path hp contDiffAt_id hn hi) (fun _ _ => contDiffAt_const)

lemma exec_inputs :
    MarkKit.Execution d.kit j m U (⊥ : Filter Unit)
      (fun _ u => chamber .i u.1) (fun u => chamber .i u.1)
      (fun _ u => inputs j u.2.1 u.2.2) (fun u => inputs j u.2.1 u.2.2) (fun _ => 0) 0
      (g,x,a) :=
  MarkAPI.execute_path hw hm.kit.accepts
    (metric_path hp contDiffAt_fst hn hi)
    (fun _ _ => (contDiff_inputs ..).contDiffAt.fun_comp _ contDiffAt_snd)

lemma cd_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {obs : Fabric → E}
    (hk : 2 ≤ m) (ho : ContDiffAt ℝ 2 (fun u => obs u.val) g) :
    ContDiffAt ℝ 2 (fun z => d.eval j obs z.1.val z.2.1 z.2.2) (g,x,a) := by
  have h := exec_inputs (hw.of_le hk) hm (by omega) hp hi
  unfold eval
  refine ContDiffAt.prodMk ?_ (.prodMk ?_ (.prodMk ?_ ?_))
  · exact ho.fun_comp (f := Prod.fst) (g,x,a) contDiffAt_fst
  · refine contDiffAt_pi.mpr fun i => ?_
    exact (h.detunePlot.detune i i.property).contDiffAt.of_le (by
      exact_mod_cast (show 2 ≤ 2 + j.depth + 20 by omega))
  · refine contDiffAt_pi.mpr fun r => ?_
    exact (h.eval (v := fun _ _ => 0) (v₀ := fun _ => 0)
      (fun _ _ => contDiffAt_const.tendsCAt) r.property).contDiffAt
  · refine contDiffAt_pi.mpr fun _ =>
      .prodMk h.red.contDiffAt (contDiffAt_pi.mpr fun i => ?_)
    exact Complex.imCLM.contDiff.contDiffAt.fun_comp _
      ((h.linkSpin i i.property).contDiffAt.mul contDiffAt_const)

end

section

variable [MarkAPI]

lemma restrict {k : MarkKit} (hw : k.Works j m) {g : Met} {z}
    (hm : k.Mounted j U g z q) :
    k.Mounted j U g (inputs j (fun i => z i) (fun i => z i)) q := by
  obtain ⟨ha, hb⟩ := MarkAPI.inactive hw hm.accepts
    (fun _ h => (inputs_restrict j z h).symm) (eqOn_refl ..)
  exact MarkAPI.mount_congr hw hm ha hb

lemma unit {k : MarkKit} (hw : k.Works j m) {g : Met} {z}
    (hm : k.Mounted j U g z q) {i} (hi : i ∈ j.c.links) :
    ‖k.linkSpin j g z 0 i‖ = 1 :=
  MarkAPI.linkSpin_unit hw.job hm.accepts.valid.basic hm.calibrated.rows hi

lemma mount {k : MarkKit} (hw : k.Works j m) {g : Fabric} {z}
    (hm : k.Mounted j U (gi g) z q) :
    ∃ axes x a, (mk k axes).Mounted j U g x a q := by
  replace hm := restrict hw hm
  refine ⟨k.linkSpin j (gi g) (inputs j (fun i => z i) (fun i => z i)) 0, _, _,
    hm, fun _ i hi => ?_⟩
  unfold angle
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, unit hw hm hi]
  norm_num

end

section

variable {ι : Type} {l : Filter ι} {xs : ι → X j} {bs : ι → A j}

lemma tendsKnobs (hx : Tendsto xs l (𝓝 x)) (ha : Tendsto bs l (𝓝 a)) :
    TendsKnobs j l (fun i => inputs j (xs i) (bs i)) (inputs j x a) := by
  intro k _
  have h := ((contDiff_inputs j 1 k).continuous.tendsto (x,a)).comp (hx.prodMk_nhds ha)
  exact h

variable [MarkAPI] {g : Fabric} {gs : ι → Fabric}
    (hw : d.kit.Works j m) (hm : d.Mounted j U g x a q)
    (hg : TendsMetric j j.loss (interior U) l (gi ∘ gs) (gi g))

include hw hm hg

lemma angle_margin (hx : Tendsto xs l (𝓝 x)) (ha : Tendsto bs l (𝓝 a)) :
    ∀ᶠ i in l, j.tier = .top → ∀ k ∈ j.c.links, 0 < (d.angle j (gs i) (xs i) (bs i) k).re := by
  rw [eventually_imp_distrib_left]
  intro ht
  have h := MarkAPI.execute_dummy (g := gi ∘ gs) (hw.of_le m.zero_le) hm.kit.accepts
    (by simpa only [zero_add] using hg) (tendsKnobs hx ha) (tendsSlip_zero j l)
  refine (eventually_all_finset _).mpr fun k hk => ?_
  have ht' : Tendsto (fun i => d.angle j (gs i) (xs i) (bs i) k) l (𝓝 (d.angle j g x a k)) :=
    ((h.linkSpin k hk).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)).mul_const
      (star (d.axes k))
  exact ((Complex.continuous_re.tendsto _).comp ht').eventually (lt_mem_nhds (hm.angle ht k hk))

lemma recover {qs : ι → Hb.Program}
    (hq : Tendsto qs l (𝓝 q))
    (hi : ∀ᶠ i in l, IsMarked j (gi (gs i)) (qs i))
    (hb : ProgramBundle j l (gi ∘ gs) qs q) :
    ∃ xs bs, Tendsto xs l (𝓝 x) ∧ Tendsto bs l (𝓝 a) ∧
      ∀ᶠ i in l, d.Mounted j U (gs i) (xs i) (bs i) (qs i) := by
  obtain ⟨z, hz, hm'⟩ := MarkAPI.recover hw hm.kit hg hq hi hb
  have hx : Tendsto (fun i (k : j.presets) => z i k) l (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    rw [← inputs_preset j x a k.property]
    exact hz _ (Finset.mem_union_left _ k.property)
  have ha : Tendsto (fun i (k : j.knobs) => z i k) l (𝓝 a) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    rw [← inputs_knob j x a k.property]
    exact hz _ (Finset.mem_union_right _ k.property)
  refine ⟨_, _, hx, ha, ?_⟩
  filter_upwards [hm', angle_margin hw hm hg hx ha] with i hkit hangle
  exact ⟨restrict hw hkit, hangle⟩

end

/-! ## Adjusting link spins -/

private lemma spin_sequence {I : Type} [Fintype I]
    (s : I → ℂ) (hs : ∀ i, ‖s i‖ = 1) :
    ∃ u : ℕ → I → ℂ, Tendsto u atTop (𝓝 s) ∧ (∀ n i, ‖u n i‖ = 1) ∧
      ∀ᶠ n in atTop, Function.Injective fun i => u n i ^ 4 := by
  -- Rotate each link spin with a different (nonnegative) angular velocity.
  let v (i : I) : ℝ := ((Fintype.equivFin I i).val : ℝ)
  let f (i : I) (t : ℝ) := s i * Spin.cis (t * v i)
  have hman (i : I) (t : ℝ) : ‖f i t‖ = 1 := by
    simp only [f, norm_mul, hs, Spin.cis, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hbase (i : I) : f i 0 = s i := by simp [f, Spin.cis]
  have hd (i : I) : HasDerivAt (f i) (s i * (v i * Complex.I)) 0 := by
    simpa [-Complex.ofReal_mul] using! ((((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).ofReal_comp
      |>.mul_const Complex.I).cexp.const_mul (s i))
  have hh (i : I) := (hd i).fun_pow 4
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Injective fun i => f i t ^ 4 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    have hne := ((hh i).sub (hh j)).eventually_ne (c := 0)
      (sub_ne_zero.mpr <| fun e' => by
        have h' := congrArg norm e'
        simp [hman, hs, v] at h'
        exact h ((Fintype.equivFin I).injective (Fin.ext h')))
    filter_upwards [hne] with t ht
    exact fun he => False.elim (ht (sub_eq_zero.mpr he))
  obtain ⟨t, ht⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  refine ⟨fun n i => f i (t n), tendsto_pi_nhds.mpr fun i => ?_,
    fun n i => hman _ _, ht.eventually he⟩
  rw [← hbase]
  exact (hd i).continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)

private lemma restore {z w a : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (pz : 0 < (z * a).re) (pw : 0 < (w * a).re)
    (h : (z * a).im = (w * a).im) : z = w := by
  have hsq : Complex.normSq (z * a) = Complex.normSq (w * a) := by
    simp only [Complex.normSq_eq_norm_sq, norm_mul, hz, hw]
  rw [Complex.normSq_apply, Complex.normSq_apply, h, add_left_inj,
    ← sq, ← sq, sq_eq_sq₀ pz.le pw.le] at hsq
  exact mul_right_cancel₀ (by rintro rfl; simp at pz) (Complex.ext hsq h)

variable {E : Type} {obs : Fabric → E}
/-- Prescribed reading with the specified spins. -/
private def target (d : Dials) (opp : E) (red : Frame.Rates) (s : j.c.links → ℂ) : Y j E :=
  (opp, 0, 0, fun _ => (red, fun k => (s k * star (d.axes k)).im))

private lemma continuous_target [TopologicalSpace E] (d : Dials) (opp : E) (red : Frame.Rates) :
    Continuous (target (j := j) d opp red) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
    (continuous_pi fun _ => continuous_const.prodMk (continuous_pi fun k =>
      Complex.continuous_im.comp ((continuous_apply k).mul continuous_const)))))

private lemma target_eq {g} (hm : d.Mounted j U g x a q) :
    target d (obs g) (d.kit.red j (gi g))
      (fun k => d.kit.linkSpin j (gi g) (inputs j x a) 0 k) = d.eval j obs g x a := by
  obtain ⟨h₂, h₃⟩ := hm.zero (obs := obs)
  symm
  exact Prod.ext rfl (Prod.ext h₂ (Prod.ext h₃ rfl))

section

variable [MarkAPI] {g : Fabric} {o : E} {r : Frame.Rates} {s : j.c.links → ℂ}

/-- Recover calibration from exact readings. -/
private lemma realize (hw : d.kit.Works j m) (ht : j.tier = .top)
    (hk : d.kit.Accepts j U (gi g) (inputs j x a) 0)
    (ha : ∀ i ∈ j.c.links, 0 < (d.angle j g x a i).re)
    (hs : ∀ i, ‖s i‖ = 1)
    (hpos : ∀ i, 0 < (s i * star (d.axes i)).re)
    (hv : Function.Injective fun i => s i ^ 4)
    (hy : d.eval j obs g x a = target d o r s)
    (q₀ : Hb.Program) :
    let z := inputs j x a
    let q := (d.kit.scan j (gi g) z 0).update j (gi g) z q₀
    d.Mounted j U g x a q ∧ SpinOK j (gi g) q := by
  intro z q
  have hmark : d.kit.Mounted j U (gi g) z q := MarkAPI.solve hw hk
    (fun n hn => congrArg (fun y => y.2.1 ⟨n, hn⟩) hy)
    (fun i hi => congrArg (fun y => y.2.2.1 ⟨i, hi⟩) hy) q₀
  refine ⟨⟨hmark, fun _ => ha⟩, ?_⟩
  have he (i : Link) (hi : i ∈ j.c.links) : d.kit.linkSpin j (gi g) z 0 i = s ⟨i,hi⟩ :=
    restore (unit hw hmark hi) (hs _) (ha _ hi) (hpos _)
      (congrArg (fun y => (y.2.2.2 ⟨(),ht⟩).2 ⟨i,hi⟩) hy)
  refine ⟨_, _, hmark.calibrated, hmark.represents, hw.coherent _ _ _, hk.spinning hw, ?_⟩
  change SpinsSeparated _ (d.kit.linkSpin _ _ _ _)
  intro i hi k hk' h _ _
  rw [he i hi, he k hk']
  exact fun h' => h (congrArg Subtype.val (hv h'))

end

/-- A disk lets us move to any nearby reading and keep a disk. -/
private lemma follow {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Fabric → F → Y}
    {α p h g} {a : F} (hd : Probe.Disc α p h f g a)
    {ι : Type} {l : Filter ι} {y : ι → Y} (hy : Tendsto y l (𝓝 (f g a))) :
    ∃ g₀ : Probe.Cell p h, g₀.val = g ∧ ∃ gs bs, Tendsto gs l (𝓝 g₀) ∧ Tendsto bs l (𝓝 a) ∧
      ∀ᶠ i in l, f (gs i).val (bs i) = y i ∧ Probe.Disc α p h f (gs i).val (bs i) := by
  obtain ⟨d, h₁, h₂, hc, he⟩ := hd
  let w i := y i - f g a
  have hw : Tendsto w l (𝓝 0) := sub_self (f g a) ▸ hy.sub_const _
  have h := hc.continuousAt.tendsto.comp hw
  refine ⟨_, h₁, _, fun i => (d (w i)).2, h.fst_nhds, ?_, ?_⟩
  · exact h₂ ▸ h.snd_nhds
  filter_upwards [hw.eventually (hc.eventually (by simp)), hw.eventually he.eventually_nhds]
    with i hc' he'
  have hj := he'.self_of_nhds.1
  refine ⟨hj.trans (add_sub_cancel ..), fun z => d (w i + z), by simp,
    by simp, ?_, ?_⟩
  · exact ContDiffAt.fun_comp _ (by simpa using hc') (contDiffAt_const.add contDiffAt_id)
  have ht : Tendsto (fun z => w i + z) (𝓝 0) (𝓝 (w i)) := by
    simpa using tendsto_id.const_add (w i) (a := (0 : Y))
  filter_upwards [ht.eventually he'] with z hz
  exact ⟨hz.1.trans ((add_assoc ..).symm.trans (congrArg (· + z) hj.symm)), hz.2⟩

end Dials

open Dials in
theorem dialAPI [MarkAPI] : DialAPI where
  recover hw hm _ _ _ _ hg := Dials.recover hw hm hg
  adjust {d j m U g x a q α p h} {_} _ _ {obs} hw hm hd hp hh ht hi := by
    -- Pick target unit spins and follow disk.
    obtain ⟨s, htend, hs, hv⟩ :=
      spin_sequence (fun k : j.c.links => d.kit.linkSpin j (gi g) (inputs j x a) 0 k)
        (fun k => unit hw hm.kit k.property)
    obtain ⟨g₀, rfl, gs, bs, hgs, hbs, hdisc⟩ := follow hd
      (target_eq hm ▸ ((continuous_target d (obs g) (d.kit.red j (gi g))).tendsto _).comp htend)
    -- Gather convergence, including eventual positivity of the real parts
    -- (both actual angles and requested targets).
    have hn : 2 ≤ h := by have := j.loss_bound; omega
    have hg : TendsMetric j j.loss (interior U) atTop
        (gi ∘ fun n => (gs n).val) (gi g₀.val) :=
      (Probe.OnCell.tendsMetric hn (c := .i) hi hgs hp).of_le hh
    have hz := tendsKnobs (x := x) tendsto_const_nhds hbs
    have hk := MarkAPI.eventually_accepts hw hm.kit.accepts hg hz (tendsSlip_zero j atTop)
    have hq := MarkAPI.tendsto_update hw hm.kit hg hz
    have ha := angle_margin hw hm hg tendsto_const_nhds hbs
    have hpos : ∀ᶠ n in atTop, ∀ k, 0 < (s n k * star (d.axes k)).re := by
      refine eventually_all.mpr fun k => ?_
      exact ((Complex.continuous_re.tendsto _).comp
        ((tendsto_pi_nhds.mp htend k).mul_const _)).eventually
        (lt_mem_nhds (hm.angle ht k k.property))
    -- Recover solutions.
    refine ⟨_, _, _, Cyc.tends hgs, hbs, hq, ?_⟩
    filter_upwards [hk, ha, hpos, hv, hdisc] with n hk' ha' hpos' hv' hd'
    obtain ⟨hm', hspin⟩ := realize hw ht hk' (ha' ht) (hs n) hpos' hv' hd'.1 q
    exact ⟨hm', hspin, congrArg Prod.fst hd'.1, hd'.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.dialAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
