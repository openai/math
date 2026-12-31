module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMRankAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal

/-!
# Setting up the rank test

* `Probe.OnCell`: calculus on a cell of metrics. The joint readings
  depend smoothly on metric and auxiliary parameters.
* Dial wrappers, including spin adjustment by disk.
* `Play`: combining clearance and symbolic probe rules we can play
  shots (dots) with specified scattering.
* Pin rank test.
* `Match` data and reduction to winning every match (showing the cost
  functional is zero): we set up the Hb kit at enough depth and with
  extra privacy properties for choosing probes.
* Infrastructure for proving a win in stages: block decomposition of
  the cost, auxiliary tests, held values under privacy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig

set_option autoImplicit false
@[expose] public section

noncomputable section
open SmoothBranching.Extensions

open Cyl Code _root_.Filter _root_.Set
open Hb hiding Phase Cell Aperture
open Bichar hiding inputs shift
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed Probe.FastFinite

namespace Probe.OnCell

variable {p n : ℕ}

/-- The metric in the chamber, as a function of the cell metric. -/
abbrev chamber (c : Ch) (g : Cell p n) : Met := back c g.val

lemma periodic (c : Ch) (g : Cell p n) :
    Function.Periodic (chamber c g) (tx (shift p) 0) := g.echo.back c

lemma joint (c : Ch) :
    ContDiff ℝ n (fun z : Cell p n × V 4 => chamber c z.1 z.2) := by
  have hn : (n : ℕ∞ω) ≤ ∞ := by
    rw [← WithTop.coe_natCast]
    exact WithTop.coe_le_coe.mpr le_top
  have h : ContDiff ℝ n (fun z : Cell p n × V 4 => z.1.val (place c z.2)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (Cyc.joint z.1 (place_ne c z.2)).comp z
      (contDiffAt_fst.prodMk ((((contDiff_place c).of_le hn).comp contDiff_snd).contDiffAt))
  have e : ContDiff ℝ n (fun z : Cell p n × V 4 => Cyl.frame c z.2) :=
    ((contDiff_frame c).of_le hn).comp contDiff_snd
  exact (e.matrix_transpose.matrix_mul (EAlg.mat.contDiff.comp h)).matrix_mul e

variable {c : Ch} {g : Cell p n} {ι : Type} {l : Filter ι} {U : Set (V 4)}

attribute [local irreducible] Cyl.back

lemma smooth (c : Ch) (g : Cell p n) : ContDiff ℝ n (chamber c g) :=
  (joint c).fun_comp ((contDiff_const (c := g)).prodMk contDiff_id)

lemma sliced {y} (h : Sliced (chamber c g y)) :
    ∀ᶠ z in 𝓝 (g,y), Sliced (chamber c z.1 z.2) :=
  (joint c).continuous.continuousAt.tendsto.eventually_sliced h
    (.of_forall fun _ => back_symm ..)

lemma tendsC {f : ι → Cell p n} (hf : Tendsto f l (𝓝 g)) (c : Ch) (y : V 4) :
    TendsCAt n l (chamber c ∘ f) (chamber c g) y :=
  ((tendsCAt_const hf).prodMk contDiffAt_id.tendsCAt).andThen
    (joint c).contDiffAt.tendsCAt

lemma regular (hn : 2 ≤ n) {y} (h : Sliced (chamber c g y)) :
    Regular (chamber c g) y :=
  ⟨((smooth _ _).of_le (by exact_mod_cast hn)).contDiffAt,
   (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (sliced h)⟩

lemma plus (hn : 2 ≤ n) (ho : IsOpen U) (hs : ∀ y ∈ U, Sliced (chamber c g y))
    {f : ι → Cell p n} (hf : Tendsto f l (𝓝 g)) :
    Plus l (chamber c ∘ f) (fun _ => Corr.unit) (chamber c g) U := by
  have ht : TendsCOn 2 l (chamber c ∘ f) (chamber c g) U :=
    fun y _ => (tendsC hf c y).of_le (by exact_mod_cast hn)
  exact plus_of_tends (baseLimit_of_symm ho ht hs
    (fun _ _ => Eventually.of_forall fun _ => back_symm ..)) ht

lemma tendsMetric (hn : 2 ≤ n) (hs : ∀ y ∈ U, Sliced (chamber c g y))
    {f : ι → Cell p n} (hf : Tendsto f l (𝓝 g))
    {j : Job} (hp : j.P = shift p) :
    TendsMetric j n U l (chamber c ∘ f) (chamber c g) where
  tends y _ := tendsC hf c y
  base y hy := regular hn (hs y hy)
  sliced y hy := ((hf.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually (sliced (hs y hy))
  periodic := hp.symm ▸ periodic c g
  eventuallyPeriodic := .of_forall fun i => hp.symm ▸ periodic c (f i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Cell p n} {b : E} {k : ℕ}

lemma joint_path (hf : ContDiffAt ℝ k f b) (hk : k ≤ n) (c : Ch) (y : V 4) :
    ContDiffAt ℝ k (fun z => chamber c (f z.1) z.2) (b,y) :=
  (((joint c).contDiffAt).of_le (Nat.cast_le.mpr hk)).fun_comp _
    ((hf.fun_comp (b,y) contDiffAt_fst).prodMk contDiffAt_snd)

omit [NormedSpace ℝ E] in
lemma sliced_path (hf : ContinuousAt f b) {y} (h : Sliced (chamber c (f b) y)) :
    ∀ᶠ z in 𝓝 (b,y), Sliced (chamber c (f z.1) z.2) :=
  ((ContinuousAt.comp (x := (b,y)) hf continuousAt_fst).prodMk_nhds continuousAt_snd).eventually
    (sliced h)

lemma metric_path {j : Job} (hp : j.P = shift p) (hf : ContDiffAt ℝ k f b) (hk : k ≤ n)
    (hs : ∀ y ∈ U, Sliced (chamber c (f b) y)) :
    MetricPath j k U (chamber c ∘ f) b where
  cd y _ := joint_path hf hk c y
  sliced y hy := sliced_path hf.continuousAt (hs y hy)
  periodic := .of_forall fun i => hp.symm ▸ periodic c (f i)

section

variable [Pin.DeviceAPI] {D : Pin.Device} {P : ℝ} {W : Set (V 4)}

lemma armed (hn : 2 ≤ n) (hs : ∀ y ∈ interior W, Sliced (chamber c g y))
    (h : D.Armed (chamber c g) P 1 W) :
    ∀ᶠ u in 𝓝 g, D.Armed (chamber c u) P 1 W :=
  (h.persists (plus hn isOpen_interior hs tendsto_id)
    tendsto_const_nhds tendsto_const_nhds).1

lemma cd_shot (hn : 3 ≤ n) (hs : ∀ y ∈ interior W, Sliced (chamber c g y))
    (h : D.Armed (chamber c g) P 1 W) :
    ContDiffAt ℝ 2 (fun u => D.shot (chamber c u) P 1) g :=
  h.cd_shot (g := chamber c) (n := 2) (by decide) (fun y hy => sliced (hs y hy))
    (fun _ _ => (joint c).contDiffAt.of_le (by exact_mod_cast hn))
    contDiffAt_const contDiffAt_const

end
end Probe.OnCell

open Probe.OnCell

-- Limit excessive unfolding of chamber and of the kit implementation.

attribute [local irreducible] Cyl.back Readout.linkSpin MarkKit.scan MarkKit.detune
  Sample.eval MarkKit.source Frame.read Pin.Device.shot

namespace Dials

variable {d : Dials} {j : Job} {m : ℕ} {U W : Set (V 4)}
    {x : X j} {a : A j} {q : Hb.Program} {e : Bichar.Phase}

section

variable {p n : ℕ} {g : Probe.Cell p n} [MarkAPI]
    (hw : d.kit.Works j m)
    (hm : d.Mounted j U W g.val x a q e)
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

lemma cd_eval [Pin.DeviceAPI] (hk : 2 ≤ m)
    (he : ∀ y ∈ interior W, Sliced (chamber .e g y)) :
    ContDiffAt ℝ 2 (fun z => d.eval j z.1.val z.2.1 z.2.2) (g,x,a) := by
  have h := exec_inputs (hw.of_le hk) hm (by omega) hp hi
  unfold eval
  refine ContDiffAt.prodMk ?_ (.prodMk ?_ (.prodMk ?_ ?_))
  · refine contDiffAt_pi.mpr fun i => ?_
    exact (cd_shot (by have := j.loss_bound; omega) he (hm.pin i.property).toArmed).snd.fun_comp
      (f := Prod.fst) (g,x,a) contDiffAt_fst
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
    (hm : k.Mounted j U (gi g) z q)
    {D : Pin.Device} (he : j.pinned = true → D.Centered (ge g) j.P W e) :
    ∃ axes x a, (mk k D axes).Mounted j U W g x a q e := by
  replace hm := restrict hw hm
  refine ⟨k.linkSpin j (gi g) (inputs j (fun i => z i) (fun i => z i)) 0, _, _,
    hm, he, fun _ i hi => ?_⟩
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
    (hw : d.kit.Works j m) (hm : d.Mounted j U W g x a q e)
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

lemma recover {qs : ι → Hb.Program} {es : ι → Bichar.Phase}
    (hq : Tendsto qs l (𝓝 q))
    (hi : ∀ᶠ i in l, IsMarked j (gi (gs i)) (qs i))
    (hb : ProgramBundle j l (gi ∘ gs) qs q)
    (he : ∀ᶠ i in l, j.pinned = true → d.pin.Centered (ge (gs i)) j.P W (es i)) :
    ∃ xs bs, Tendsto xs l (𝓝 x) ∧ Tendsto bs l (𝓝 a) ∧
      ∀ᶠ i in l, d.Mounted j U W (gs i) (xs i) (bs i) (qs i) (es i) := by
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
  filter_upwards [hm', he, angle_margin hw hm hg hx ha] with i hkit hpin hangle
  exact ⟨restrict hw hkit, hpin, hangle⟩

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

/-- Prescribed reading with the specified spins. -/
private def target (d : Dials) (red : Frame.Rates) (s : j.c.links → ℂ) : Y j :=
  (0, 0, 0, fun _ => (red, fun k => (s k * star (d.axes k)).im))

private lemma continuous_target (d : Dials) (red : Frame.Rates) :
    Continuous (target (j := j) d red) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
    (continuous_pi fun _ => continuous_const.prodMk (continuous_pi fun k =>
      Complex.continuous_im.comp ((continuous_apply k).mul continuous_const)))))

private lemma target_eq {g} (hm : d.Mounted j U W g x a q e) :
    target d (d.kit.red j (gi g))
      (fun k => d.kit.linkSpin j (gi g) (inputs j x a) 0 k) = d.eval j g x a := by
  obtain ⟨h₁, h₂, h₃⟩ := hm.zero
  symm
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ rfl))

section

variable [MarkAPI] {g : Fabric} {r : Frame.Rates} {s : j.c.links → ℂ}

/-- Recover calibration from exact readings. -/
private lemma realize (hw : d.kit.Works j m) (ht : j.tier = .top)
    (hk : d.kit.Accepts j U (gi g) (inputs j x a) 0)
    (hp : j.pinned = true → d.pin.Armed (ge g) j.P 1 W)
    (ha : ∀ i ∈ j.c.links, 0 < (d.angle j g x a i).re)
    (hs : ∀ i, ‖s i‖ = 1)
    (hpos : ∀ i, 0 < (s i * star (d.axes i)).re)
    (hv : Function.Injective fun i => s i ^ 4)
    (hy : d.eval j g x a = target d r s)
    (q₀ : Hb.Program) :
    let z := inputs j x a
    let q := (d.kit.scan j (gi g) z 0).update j (gi g) z q₀
    d.Mounted j U W g x a q (d.pin.state (ge g) j.P) ∧ SpinOK j (gi g) q := by
  intro z q
  have hmark : d.kit.Mounted j U (gi g) z q := MarkAPI.solve hw hk
    (fun n hn => congrArg (fun y => y.2.1 ⟨n, hn⟩) hy)
    (fun i hi => congrArg (fun y => y.2.2.1 ⟨i, hi⟩) hy) q₀
  refine ⟨⟨hmark, fun h => ⟨hp h, rfl, congrArg (fun y => y.1 ⟨(),h⟩) hy⟩, fun _ => ha⟩, ?_⟩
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
theorem dialAPI [MarkAPI] [Pin.DeviceAPI] : DialAPI where
  recover hw hm _ _ _ _ _ hg := Dials.recover hw hm hg
  adjust {d j m U W g x a q e α p h} hw hm hd hp hh ht hi he := by
    -- Pick target unit spins and follow disk.
    obtain ⟨s, htend, hs, hv⟩ :=
      spin_sequence (fun k : j.c.links => d.kit.linkSpin j (gi g) (inputs j x a) 0 k)
        (fun k => unit hw hm.kit k.property)
    obtain ⟨g₀, rfl, gs, bs, hgs, hbs, hdisc⟩ := follow hd
      (target_eq hm ▸ ((continuous_target d (d.kit.red j (gi g))).tendsto _).comp htend)
    -- Gather convergence, including eventual positivity of the real parts
    -- (both actual angles and requested targets).
    have hn : 2 ≤ h := by have := j.loss_bound; omega
    have hg : TendsMetric j j.loss (interior U) atTop
        (gi ∘ fun n => (gs n).val) (gi g₀.val) :=
      (Probe.OnCell.tendsMetric hn (c := .i) hi hgs hp).of_le hh
    have hz := tendsKnobs (x := x) tendsto_const_nhds hbs
    have hk := MarkAPI.eventually_accepts hw hm.kit.accepts hg hz (tendsSlip_zero j atTop)
    have hq := MarkAPI.tendsto_update hw hm.kit hg hz
    have persists (hj : j.pinned = true) := (hm.pin hj).toArmed.persists
      (plus hn isOpen_interior (c := .e) he hgs) tendsto_const_nhds tendsto_const_nhds
    have hpin : ∀ᶠ n in atTop, j.pinned = true → d.pin.Armed (ge (gs n).val) j.P 1 W :=
      if hj : j.pinned = true then (persists hj).1.mono fun _ h _ => h
      else .of_forall fun _ hj' => (hj hj').elim
    have ha := angle_margin hw hm hg tendsto_const_nhds hbs
    have hpos : ∀ᶠ n in atTop, ∀ k, 0 < (s n k * star (d.axes k)).re := by
      refine eventually_all.mpr fun k => ?_
      exact ((Complex.continuous_re.tendsto _).comp
        ((tendsto_pi_nhds.mp htend k).mul_const _)).eventually
        (lt_mem_nhds (hm.angle ht k k.property))
    -- Recover solutions.
    refine ⟨_, _, _, fun n => d.pin.state (ge (gs n).val) j.P, Cyc.tends hgs, hbs, hq, ?_, ?_⟩
    · intro hj
      exact (hm.pin hj).state_eq ▸ (persists hj).2.fst_nhds
    filter_upwards [hk, hpin, ha, hpos, hv, hdisc] with n hk' hp' ha' hpos' hv' hd'
    obtain ⟨hm', hspin⟩ := realize hw ht hk' hp' (ha' ht) (hs n) hpos' hv' hd'.1 q
    exact ⟨hm', hspin, hd'.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.dialAPI

/-! ## Available tests -/

namespace Probe.OnCell

variable {p n : ℕ} {m : Cell p n} {c : Ch} {Z : Set (V 4)} {z : V 4}

lemma plots {k} (hk : k + 3 ≤ n) : Plots k (chamber c) m :=
  fun _ hz => ⟨(joint c).contDiffAt.of_le (Nat.cast_le.mpr hk), sliced hz.sliced⟩

lemma held (hz : place c z ∈ Z) : z ∈ fixed (chamber c) m (away Z) := by
  intro w hw
  rw [fixedSet, mem_interior_iff_mem_nhds]
  filter_upwards [(contDiff_place c).continuous.continuousAt.eventually (mem_away.mp hw _ hz)]
    with y hy
  intro u
  unfold chamber back met
  rw [Cyc.val_add, Cyc.val_smul, Pi.add_apply, Pi.smul_apply, hy, Pi.zero_apply, smul_zero,
    add_zero]

lemma held_germ {w : Cell p n} (hw : w ∈ away Z) (u : ℝ) (hz : place c z ∈ Z) :
    chamber c (m + u • w) =ᶠ[𝓝 z] chamber c m :=
  fixed_germ _ _ (fixed_sub hw (held hz))

end Probe.OnCell

namespace Rank

open Probe

variable {p n : ℕ} {m : Cell p n}

section

/-- A scatter test realized on some arc, with spin slot at positive order. -/
def Hit (D : Dot m) (Z : Set (V 4)) (c : Ch) (s : ℝ) (e : Phase) (q t : ℝ)
    (k : ℕ) (C : ℝ) (r : V 3) (σ : ℝ) : Prop :=
  ∃ a b, Strike (chamber c) m D (away Z) s e q a t b k
      (powerBeat k C r (ray (chamber c m) s e t)) ∧
    ∃ i, (∀ u ∈ uIcc a b, (ray (chamber c m) s e u).2 i ≠ 0) ∧
      (0 < k → D.Has (fun u =>
        Spin.turnAngle i (chamber c u) a (ray (chamber c m) s e a) b) σ)

/-- Availability of probes for the flight at interior times in an interval.
We add goals (such as protection) on the dot and its footprint. -/
def Play (c : Ch) (s : ℝ) (e : Phase) (q : ℝ)
    (goal : Dot m → Set (V 4) → Prop) : Prop :=
  ∃ lo hi, lo < hi ∧ Ioo lo hi ⊆ uIcc s q ∧
    ∀ t ∈ Ioo lo hi, ∀ k, k + 8 ≤ n → ∀ C r σ, (1 < k → σ = 0) →
      ∃ D Z, goal D Z ∧ Hit D Z c s e q t k C r σ

variable {s q t : ℝ}

private lemma arc {S : Set ℝ} (h : S ∈ 𝓝 t) (hs : S ⊆ uIcc s q) :
    ∃ a b, t ∈ uIoo a b ∧ uIcc a b ⊆ S ∧
      (∀ u ∈ uIcc s a, u ∉ uIoo a b) ∧ (∀ u ∈ uIcc b q, u ∉ uIoo a b) := by
  obtain ⟨l, r, ht, hn, sub⟩ := exists_Icc_mem_subset_of_mem_nhds h
  have hlr := ht.1.trans ht.2
  have ht' : t ∈ Ioo l r := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hn
  have hl := hs (sub (left_mem_Icc.mpr hlr))
  have hr := hs (sub (right_mem_Icc.mpr hlr))
  rcases le_total s q with hsq|hsq
  · rw [uIcc_of_le hsq] at hl hr
    refine ⟨l,r,?_⟩
    rw [uIoo_of_le hlr, uIcc_of_le hlr, uIcc_of_le hl.1, uIcc_of_le hr.2]
    exact ⟨ht', sub, fun _ hu hv => hu.2.not_gt hv.1, fun _ hu hv => hu.1.not_gt hv.2⟩
  · rw [uIcc_of_ge hsq] at hl hr
    refine ⟨r,l,?_⟩
    rw [uIoo_of_ge hlr, uIcc_of_ge hlr, uIcc_of_ge hr.2, uIcc_of_ge hl.1]
    exact ⟨ht', sub, fun _ hu hv => hu.1.not_gt hv.2, fun _ hu hv => hu.2.not_gt hv.1⟩

theorem Band.play {c x protect} {α ν : ℝ} {F : Cell p n → ℝ}
    (h : Band α p m.val ν c (uIcc s q) x protect)
    (rules : Rules α ν m F)
    {e} (l : Lives (chamber c m) s e q)
    (he : ∀ u ∈ uIcc s q, x u = tx u (ray (chamber c m) s e u).1) :
    Play (m := m) c s e q (fun D Z => D.Has F 0 ∧ protect Z) := by
  obtain ⟨lo, hi, hlt, hsub, h⟩ := h
  refine ⟨lo, hi, hlt, hsub, fun t ht k hk C r σ hσ => ?_⟩
  have lt := l.sub (hsub ht)
  let f := ray (chamber c m) s e
  obtain ⟨i, hi⟩ : ∃ i, (f t).2 i ≠ 0 := by
    by_contra! h'
    exact lt.finish.2 (funext h')
  obtain ⟨a,b,ht',hab,ha,hb⟩ := arc
    (inter_mem (isOpen_Ioo.mem_nhds ht)
      ((continuousAt_pi.mp lt.deriv.continuousAt.snd i).eventually (eventually_ne_nhds hi)))
    (inter_subset_left.trans hsub)
  have sub := hab.trans inter_subset_left
  obtain ⟨Z,hap,hz,hp⟩ := h a t b ht' sub
  have hfull := sub.trans hsub
  have ua := hfull left_mem_uIcc
  have ub := hfull right_mem_uIcc
  have la := l.sub ua
  have lb := l.sub ub
  have he' (u) (hu : u ∈ uIcc a b) : ray (back c m.val) t (f t) u = f u :=
    lt.comp (l.sub (hfull hu))
  have htr : Probe.trace c m.val a t b (f t) = (place c ∘ x) '' uIcc a b := by
    refine image_congr fun u hu => ?_
    rw [Function.comp_apply, he u (hfull hu), he' u hu]
  rw [he t (hsub ht), ← htr] at hap
  obtain ⟨D,hD,h0,hjet,hspin⟩ := rules.scatter hap ht'
    (lt.changeStart la) (lt.changeStart lb)
    (k := i) (fun u hu => by rw [he' u hu]; exact (hab hu).2) hk r C σ hσ
  refine ⟨D, Z, ⟨h0,hp⟩, a, b, ⟨plots (by omega), hD, ?_, hjet⟩, i, fun _ hu => (hab hu).2, ?_⟩
  · refine ⟨⟨la, ?_⟩, lt, lb, lb.changeStart l, ?_⟩
    · intro u hu
      have us := uIcc_subset_uIcc left_mem_uIcc ua hu
      rw [← he u us]
      exact held (hz u us (ha u hu))
    · intro u hu
      have us := uIcc_subset_uIcc ub right_mem_uIcc hu
      rw [lb.comp (l.sub us), ← he u us]
      exact held (hz u us (hb u hu))
  · rw [← lt.comp la]
    exact hspin

variable {c : Ch} {e : Phase} {goal : Dot m → Set (V 4) → Prop}
    {k : ℕ} {C σ : ℝ} {D : Dot m} {Z : Set (V 4)} {r : V 3}

lemma Hit.support (h : Hit D Z c s e q t k C r σ) : D.In (away Z) := by
  obtain ⟨_, _, hs, _⟩ := h
  exact hs.support

lemma Play.some (h : Play c s e q goal)
    (hk : k + 8 ≤ n) (C : ℝ) (r : ℝ → V 3) (σ : ℝ) (hσ : 1 < k → σ = 0) :
    ∃ t D Z, goal D Z ∧ Hit D Z c s e q t k C (r t) σ := by
  obtain ⟨_,_,hlt,_,hr⟩ := h
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hlt
  exact ⟨t, hr t ht k hk C _ σ hσ⟩

lemma Play.value (h : Play c s e q goal) (hn : 8 ≤ n) :
    ∃ D Z v, goal D Z ∧ D.In (away Z) ∧ D.Has (fun u => ray (chamber c u) s e q) v ∧
      taut (ray (chamber c m) s e q) v = 1 := by
  obtain ⟨_, _, _, hg, _, _, hs, _⟩ := h.some (k := 0) hn 1 (fun _ => 0) 0 (fun _ => rfl)
  obtain ⟨_, hv, h1⟩ := hs.value
  exact ⟨_, _, _, hg, hs.support, hv, by simpa [powerBeat] using h1⟩

end

/-! ## Pin test -/

section

variable [Pin.DeviceAPI]
    {d : Pin.Device} {P : ℝ} {W : Set (V 4)} {e : Phase}
    (hn : 3 ≤ n) (hm : d.Centered (ge m.val) P W e)
    (he : ∀ y ∈ interior W, Sliced (ge m.val y))

include hm

omit [Pin.DeviceAPI] in
lemma pin_lives : Lives (ge m.val) 0 e P :=
  hm.state_eq ▸ hm.path_state.lives

include he

include hn in
lemma cd_pin : ContDiffAt ℝ 2 (fun u => d.read (ge u.val) P) m :=
  (cd_shot hn (c := .e) he hm.toArmed).snd

include hn in
/-- Dot of pin detuning, from flight variation at fixed starting point. -/
lemma pin_response {D : Dot m} {v : Phase} {b : ℝ}
    (hv : D.Has (fun u => ray (ge u.val) 0 e P) v)
    (hb : D.Has (fun u => d.read (ge u.val) P) b) :
    taut (ray (ge m.val) 0 e P) v = b * (e.2 ⬝ᵥ d.dir) := by
  obtain rfl := hm.state_eq.symm
  let e := d.state (ge m.val) P
  have l := pin_lives hm
  have heq : ray (ge m.val) 0 e P = e := by
    simpa [e, hm.read_zero] using hm.endpoint_state
  obtain ⟨w, hw⟩ : ∃ w, D.Has (fun u => d.state (ge u.val) P) w :=
    ⟨_, (D.has (cd_shot hn (c := .e) he hm.toArmed)).fst⟩
  have hf : Joint 2 (fun u y => ray (ge u.val) 0 y P) m e :=
    (plots (c := .e) (k := 0) hn).compose l contDiffAt_id contDiffAt_const
  have hu := hw.fst.add (hb.smul (Dot.Has.const d.dir))
  simp only [smul_zero, zero_add] at hu
  have hr : v + phaseD (ray (ge m.val)) 0 e P w = (w.1 + b • d.dir, w.2) :=
    (hw.chain hf hv).unique ((hu.prodMk hw.snd).congr
      ((armed (by omega) (c := .e) he hm.toArmed).mono fun _ h => h.endpoint_state))
  apply add_right_cancel (b := taut e w)
  rw [← l.taut_ray, taut_eq, taut_eq _ (phaseD _ _ _ _ _), ← map_add, hr, ← taut_eq,
    ← taut_eq, l.taut_ray, heq]
  simp [taut, add_comm, e]

include hn in
lemma pin_zero {D : Dot m} {b : ℝ} {Z}
    (hb : D.Has (fun u => d.read (ge u.val) P) b)
    (hZ : D.In (away Z)) (hP : 0 ≤ P)
    (hp : ∀ t ∈ Icc 0 P, ofE (Frame.point (ge m.val) e t) ∈ Z) :
    b = 0 := by
  have ht : Through (chamber .e m) (fixed (chamber .e) m (away Z)) 0 e P :=
    ⟨pin_lives hm, fun t h => held (hp t ((uIcc_of_le hP) ▸ h))⟩
  have hv : D.Has (fun u => ray (ge u.val) 0 e P) 0 := by
    refine (Dot.Has.const _).congr_line hZ ?_ (fun w hw => .of_forall (fixed_ray ht hw))
    exact ((plots (c := .e) (k := 0) hn).joint ht.lives).param
  have hs := hm.sign_state
  rw [hm.state_eq] at hs
  exact (mul_eq_zero.mp ((pin_response hn hm he hv hb).symm.trans
    (by simp [taut_eq]))).resolve_right hs.ne

lemma pin_test {α ν} {F} (rules : Rules α ν m F)
    (hp : PinClear α p m.val ν P e) (hn : 8 ≤ n) (hP : 0 ≤ P) :
    ∃ D : Dot m, D.Has F 0 ∧ ∃ b, b ≠ 0 ∧ D.Has (fun u => d.read (ge u.val) P) b := by
  unfold PinClear at hp
  rw [← uIcc_of_le hP] at hp
  obtain ⟨D, _, v, ⟨hD, _⟩, _, hv, h1⟩ := (hp.play rules (pin_lives hm) (fun _ _ => rfl)).value hn
  have hb := D.has (cd_pin (by omega) hm he)
  rw [pin_response (by omega) hm he hv hb] at h1
  exact ⟨D, hD, _, left_ne_zero_of_mul (h1.symm ▸ one_ne_zero), hb⟩

end

/-! ## Choosing the kit -/

def armPath (j : Job) (q : Hb.Program) (x : Socket) (k : ℕ) : Set ℝ :=
  uIcc (signed x.side (k * j.P)) (q.time x.cord)

/-- Other marks protected for the arm test. -/
def Guard (j : Job) (g : Fabric) (q : Hb.Program) (e : Phase) (tube : Node → Set (V 4))
    (x : Socket) (Z : Set (V 4)) : Prop :=
  (∀ y ∈ j.c.sockets, y ≠ x → ∀ t ∈ q.half y, ofI (q.point (gi g) y.cord t) ∈ Z) ∧
  (∀ n ∈ j.c.nodes, ∀ z ∈ tube n, ofI z ∈ Z) ∧
  (∀ a ∈ j.c.emitters, ofI (logicEvent q.knob a) ∈ Z) ∧
  (∀ t ∈ Icc 0 j.P, ofI (Frame.point (gi g) q.source t) ∈ Z) ∧
  (j.pinned = true → ∀ t ∈ Icc 0 j.P, ofE (Frame.point (ge g) e t) ∈ Z)

/-- Seams deep enough to test before reaching them. -/
def Deep (α : ℝ) (p : ℕ) (g : Fabric) (ν : ℝ) (j : Job) (q : Hb.Program) (e : Phase)
    (tube : Node → Set (V 4)) (k : ℕ) : Prop :=
  ∀ x ∈ j.c.sockets,
    armPath j q x k ⊆ q.half x ∧
    Band α p g ν .i (armPath j q x k) (q.point (gi g) x.cord) (Guard j g q e tube x)

lemma ClearWith.deep {α g ν j q e tube}
    (h : ClearWith α p g ν j q e tube) (hP : 0 < j.P) :
    ∀ᶠ k in atTop, Deep α p g ν j q e tube k := by
  have ht : Tendsto (fun k : ℕ => k * j.P) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const' hP
  unfold Deep
  refine (eventually_all_finset _).mpr fun x hx => ?_
  obtain ⟨r,s,hrs,hsub,hband⟩ := h.arm x hx
  have hu : ∀ᶠ k in atTop, Ioo r s ⊆ armPath j q x k ∧ armPath j q x k ⊆ q.half x := by
    unfold armPath Program.half
    unfold Program.half at hsub
    cases hc : x.side with
    | stable =>
      rw [hc] at hsub
      filter_upwards [ht.eventually (eventually_ge_atTop s),
        ht.eventually (eventually_ge_atTop (q.time x.cord))] with k h₁ h₂
      rw [signed, uIcc_of_ge h₂]
      exact ⟨fun _ hy => ⟨sub_nonneg.mp (hsub hy), hy.2.le.trans h₁⟩,
        fun _ hy => sub_nonneg.mpr hy.1⟩
    | unstable =>
      rw [hc] at hsub
      filter_upwards [ht.eventually (eventually_ge_atTop (-r)),
        ht.eventually (eventually_ge_atTop (-q.time x.cord))] with k h₁ h₂
      rw [signed, uIcc_of_le (neg_le.mp h₂)]
      exact ⟨fun _ hy => ⟨(neg_le.mp h₁).trans hy.1.le,
        sub_nonpos.mp (neg_nonneg.mp (hsub hy))⟩,
        fun _ hy => neg_nonneg.mpr (sub_nonpos.mpr hy.2)⟩
  filter_upwards [hu] with k hk
  refine ⟨hk.2, r, s, hrs, hk.1, fun a t b ht' hs => ?_⟩
  obtain ⟨Z, hZ, ha, hp⟩ := hband a t b ht' hs
  exact ⟨Z, hZ, fun u hu => ha u (hk.2 hu), hp⟩

set_option genSizeOf false
set_option genInjectivity false

/-- Data for a joint rank test. The main claim will be that in every
such test, `cost` (the output covector) vanishes. -/
structure Match where
  p : ℕ
  n : ℕ
  g : Cell p n
  j : Job
  d : Dials
  x : Dials.X j
  a : Dials.A j
  cost : Dials.Y j →L[ℝ] ℝ
  α : ℝ
  ν : ℝ

  period : j.P = shift p
  budget : j.loss + 10 ≤ n
  aux : fderiv ℝ (fun b => cost (d.eval j g.val x b)) a = 0
  rules : Rules α ν g (fun u => cost (d.eval j u.val x a))

  q : Hb.Program
  e : Phase
  U : Set (V 4)
  W : Set (V 4)
  works : d.kit.Works j 5
  mount : d.Mounted j U W g.val x a q e
  slicedI : ∀ y ∈ interior U, Sliced (gi g.val y)
  slicedE : ∀ y ∈ interior W, Sliced (ge g.val y)

  tube : Node → Set (V 4)
  clear : ClearWith α p g.val ν j q e tube
  seed : d.kit.seed = q.source
  keep : ∀ i ∈ j.c.nodes, (d.kit.setting i).keep ⊆ tube i
  deep : Deep α p g.val ν j q e tube d.kit.depth

private lemma tests [MarkAPI] [Pin.DeviceAPI] {α ν}
    (hp : 0 < p) (hn : 10 ≤ n)
    (rules : ∀ {F}, CanProbe α p n F m.val → Rules α ν m F)
    (win : ∀ w : Match, w.cost = 0) :
    Tests α p n m.val ν where
  pin hm he hc := by
    refine ⟨?_, fun f _ hf => ?_⟩
    · rw [Cyc.lift_val]
      exact (cd_pin (by omega) hm he).fun_comp
        (f := Prod.fst) (m, (0 : ℝ), (0 : ℝ)) contDiffAt_fst
    have hP : 0 < shift p := shift_pos (by exact_mod_cast hp)
    obtain ⟨D, h, b, hne, hb⟩ := pin_test hm he (rules hf) hc (by omega) hP.le
    have h0 : f b = 0 := (hb.clm f).unique h
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨c,rfl⟩ : ∃ c : ℝ, c • b = z := ⟨_, div_mul_cancel₀ z hne⟩
    rw [map_smul, h0, smul_zero]
    rfl
  joint {j} hP budget {D W e} hm he {U q} hq hr hi hc k := by
    obtain ⟨tube, ht⟩ := hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.deep hq.job.1)
    let app : Hb.Aperture := { Hb.Aperture.simple U with keep := tube, minDepth := N }
    have ha : app.Open j (gi m.val) q := { Hb.Aperture.open_simple hr with keep := ht.around }
    have hreg : MarkReg j.loss j.c (gi m.val) q :=
      fun _ _ => ((smooth .i m).of_le (Nat.cast_le.mpr (by omega))).contDiffAt
    obtain ⟨kit, z, hk⟩ := MarkAPI.build hq hreg ha (max k 5)
    obtain ⟨axes, x, a, hmount⟩ := Dials.mount hk.works hk.mounted hm
    let d : Dials := ⟨kit, D, axes⟩
    have works : d.kit.Works j 5 := hk.works.of_le (le_max_right ..)
    refine ⟨d, x, a, rfl, hk.works.of_le (le_max_left ..), hmount, ?_, fun f aux hf => ?_⟩
    · rw [Cyc.lift_val]
      exact Dials.cd_eval works hmount (by omega) hP hi (by decide) he
    exact win
      ⟨p, n, m, j, d, x, a, f, α, ν, hP, budget, aux, rules hf,
       q, e, U, W, works, hmount, hi, he, tube, ht, hk.seed, hk.keep, hN _ hk.depth⟩

theorem api_of_win [Probe.API] [MarkAPI] [Pin.DeviceAPI]
    (win : ∀ w : Match, w.cost = 0) : Rank.API where
  threshold n hn hn' := by
    obtain ⟨k, ε, hε, h⟩ := Probe.API.threshold n hn
    refine ⟨max n k, ε, hε, ?_⟩
    intro α p hp g hg he hc ν hν
    obtain ⟨m,rfl⟩ : ∃ m : Cell p n, m.val = g :=
      ⟨_, Cyc.val_lift hp he (hc.of_le (Nat.cast_le.mpr (le_max_left ..)))⟩
    exact tests hp hn' (h hν hg (hc.of_le (Nat.cast_le.mpr (le_max_right ..)))) win

/-! ## Running a match -/

namespace Match

variable (w : Match)

abbrev M := Cell w.p w.n
abbrev k := w.d.kit
abbrev z := Dials.inputs w.j w.x w.a
abbrev G (u : w.M) := chamber .i u
abbrev s (u : w.M) := w.k.sample w.j (w.G u) w.z 0

theorem job : w.j.Good := w.works.job

lemma P : 0 < w.j.P := w.job.1

lemma levels : w.j.depth + 160 ≤ w.n := by
  have := w.budget
  have := w.j.loss_bound
  omega

lemma plots (c : Ch) : Plots (w.j.depth + 5) (chamber c) w.g :=
  Probe.OnCell.plots (by have := w.levels; omega)

section

variable [MarkAPI]

lemma marks : IsMarked w.j (w.G w.g) w.q :=
  MarkAPI.mounted w.works w.mount.kit

lemma run :
    MarkKit.Execution w.k w.j 5 w.U (⊥ : Filter Unit) (fun _ => w.G) w.G
      (fun _ _ => w.z) (fun _ => w.z) (fun _ => 0) 0 w.g :=
  Dials.exec w.works w.mount (by have := w.budget; omega) w.period w.slicedI

lemma sample :
    TendsSampleAt w.j (5 + w.j.depth) (⊥ : Filter Unit) (fun _ => w.s) w.s w.g :=
  w.run.sample_more (fun _ _ => contDiffAt_const.tendsCAt)

lemma regular : (w.s w.g).Regular w.j :=
  w.run.regular.self_of_nhds

end

lemma rows : (w.s w.g).ZeroRows w.j 0 :=
  w.mount.kit.calibrated.rows

lemma tendsMetric {ι : Type} {l : Filter ι} {f : ι → w.M} (hf : Tendsto f l (𝓝 w.g)) :
    TendsMetric w.j w.j.loss (interior w.U) l (w.G ∘ f) (w.G w.g) :=
  (Probe.OnCell.tendsMetric (by have := w.levels; omega) w.slicedI hf w.period).of_le
    (by have := w.budget; omega)

-- Split the scalar cost into five pieces.

def pinL : Dials.PinRead w.j →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod .id 0)

def bridgeL : (w.j.c.nodes → ℝ) →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod 0 (.prod .id 0))

def rowL : (w.j.rows → ℝ) →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod 0 (.prod 0 (.prod .id 0)))

def redL : Frame.Rates →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod 0 (.prod 0 (.prod 0 (.pi (fun _ => .prod .id 0)))))

def spinL : (w.j.c.links → ℝ) →ₗ[ℝ] ℝ :=
  w.cost.toLinearMap.comp (.prod 0 (.prod 0 (.prod 0 (.pi (fun _ => .prod 0 .id)))))

lemma split (p b y r s) :
    w.cost (p,b,y,fun _ => (r,s)) = w.pinL p + w.bridgeL b + w.rowL y + w.redL r + w.spinL s := by
  have h : (p,b,y,fun _ => (r,s)) = (p,0) + (0,b,0) + (0,0,y,0) +
      (0,0,0,fun _ : Dials.Top w.j => (r,0)) + (0,0,0,fun _ => (0,s)) := by
    ext <;> simp
  rw [h]
  simp only [map_add]
  rfl

lemma red_base (h : w.j.tier ≠ .top) : w.redL = 0 := by
  refine LinearMap.ext fun r => ?_
  change w.cost (0,0,0,fun _ => (r,0)) = 0
  rw [show (fun _ => (r,0)) = (0 : Dials.Extra w.j) from
    funext fun i => False.elim (h i.property)]
  exact map_zero w.cost

lemma spin_base (h : w.j.tier ≠ .top) : w.spinL = 0 := by
  refine LinearMap.ext fun r => ?_
  change w.cost (0,0,0,fun _ => (0,r)) = 0
  rw [show (fun _ => (0,r)) = (0 : Dials.Extra w.j) from
    funext fun i => False.elim (h i.property)]
  exact map_zero w.cost

variable (D : Dot w.g)

/-- The dot ignores the cost. -/
def Balanced : Prop :=
  D.Has (fun u => w.cost (w.d.eval w.j u.val w.x w.a)) 0

-- Blocks of the effect of a dot. Include red and spin even when their costs are zero.

def pin (_ : Dials.PinIndex w.j) : ℝ :=
  D.on fun u => w.d.pin.read (ge u.val) w.j.P

def bridge (i : w.j.c.nodes) : ℝ :=
  D.on fun u => w.k.detune w.j (w.G u) i

def row (r : w.j.rows) : ℝ :=
  D.on fun u => w.k.eval w.j (w.G u) w.z 0 0 r

def red : Frame.Rates :=
  D.on fun u => w.k.red w.j (w.G u)

def spin (i : w.j.c.links) : ℝ :=
  D.on fun u => (w.d.angle w.j u.val w.x w.a i).im

lemma hasPin [Pin.DeviceAPI] (i : Dials.PinIndex w.j) :
    D.Has (fun u => w.d.pin.read (ge u.val) w.j.P) (w.pin D i) :=
  D.has (cd_pin (by have := w.levels; omega) (w.mount.pin i.property) w.slicedE)

section

variable [MarkAPI]

lemma hasBridge (i : w.j.c.nodes) :
    D.Has (fun u => w.k.detune w.j (w.G u) i) (w.bridge D i) :=
  D.has ((w.run.detunePlot.detune _ i.property).contDiffAt.of_le (by
    exact_mod_cast (show 2 ≤ 5 + w.j.depth + 20 by omega)))

lemma hasRow (r : w.j.rows) :
    D.Has (fun u => w.k.eval w.j (w.G u) w.z 0 0 r) (w.row D r) :=
  D.has ((w.run.eval (v := fun _ _ => 0) (v₀ := fun _ => 0)
    (fun _ _ => contDiffAt_const.tendsCAt) r.property).contDiffAt.of_le (by decide))

lemma hasRed :
    D.Has (fun u => w.k.red w.j (w.G u)) (w.red D) :=
  D.has (w.run.red.contDiffAt.of_le (by decide))

lemma hasSpin (i : w.j.c.links) :
    D.Has (fun u => (w.d.angle w.j u.val w.x w.a i).im) (w.spin D i) :=
  D.has (Complex.imCLM.contDiff.contDiffAt.fun_comp _
    (((w.run.linkSpin _ i.property).contDiffAt.of_le (by decide)).mul contDiffAt_const))

variable [Pin.DeviceAPI]

lemma cd_eval : ContDiffAt ℝ 2 (fun z => w.d.eval w.j z.1.val z.2.1 z.2.2) (w.g,w.x,w.a) :=
  Dials.cd_eval w.works w.mount (by have := w.budget; omega) w.period w.slicedI (by decide)
    w.slicedE

lemma balance (h : w.Balanced D) :
    w.pinL (w.pin D) + w.bridgeL (w.bridge D) + w.rowL (w.row D)
      + w.redL (w.red D) + w.spinL (w.spin D) = 0 := by
  rw [← w.split]
  obtain ⟨y,hy⟩ : ∃ y, D.Has (fun u => w.d.eval w.j u.val w.x w.a) y :=
    ⟨_, D.has (w.cd_eval.fun_comp (f := fun u => (u,w.x,w.a)) w.g
      (contDiffAt_id.prodMk contDiffAt_const))⟩
  have h' : y = (w.pin D, w.bridge D, w.row D, fun _ => (w.red D, w.spin D)) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (funext fun t => ?_)))
    · exact (hy.fst.clm (.proj i)).unique (w.hasPin D i)
    · exact (hy.snd.fst.clm (.proj i)).unique (w.hasBridge D i)
    · exact (hy.snd.snd.fst.clm (.proj i)).unique (w.hasRow D i)
    · have h'' := hy.snd.snd.snd.clm (.proj t)
      exact Prod.ext (h''.fst.unique (w.hasRed D))
        (funext fun i => (h''.snd.clm (.proj i)).unique (w.hasSpin D i))
  rw [← h']
  exact (hy.clm w.cost).unique h

end

lemma held_pin [Pin.DeviceAPI] {Z} (hZ : D.In (away Z))
    (hp : w.j.pinned = true → ∀ t ∈ Icc 0 w.j.P, ofE (Frame.point (ge w.g.val) w.e t) ∈ Z) :
    w.pin D = 0 :=
  funext fun i => pin_zero (by have := w.levels; omega) (w.mount.pin i.property)
    w.slicedE (w.hasPin D i) hZ w.P.le (hp i.property)

/-- Last grade: only pin remains. -/
theorem finish [MarkAPI] [Pin.DeviceAPI]
    (hb : w.bridgeL = 0) (hy : w.rowL = 0) (hr : w.redL = 0) (hs : w.spinL = 0) :
    w.cost = 0 := by
  refine ContinuousLinearMap.ext ?_
  rintro ⟨p,b',y,f⟩
  obtain ⟨r,s,rfl⟩ : ∃ r s, f = fun _ => (r,s) := by
    by_cases ht : w.j.tier = .top
    · refine ⟨(f ⟨(),ht⟩).1, (f ⟨(),ht⟩).2, funext ?_⟩
      rintro ⟨⟨⟩, -⟩
      rfl
    · exact ⟨0, 0, funext fun t => False.elim (ht t.property)⟩
  have hp : w.pinL p = 0 := by
    by_cases hj : w.j.pinned = true
    · obtain ⟨D, hD, b, hn, hv⟩ := pin_test (w.mount.pin hj) w.slicedE w.rules (w.clear.pin hj)
        (by have := w.levels; omega) w.P.le
      have h := w.balance D hD
      rw [hb, hy, hr, hs] at h
      simp only [LinearMap.zero_apply, add_zero] at h
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c • w.pin D = p := by
        refine ⟨p ⟨(),hj⟩ / b, funext ?_⟩
        rintro ⟨⟨⟩, -⟩
        rw [Pi.smul_apply, (w.hasPin D _).unique hv, smul_eq_mul, div_mul_cancel₀ _ hn]
      rw [← hc, map_smul, h, smul_zero]
    · rw [show p = 0 from funext fun i => (hj i.property).elim, map_zero]
  rw [w.split, hb, hy, hr, hs, hp]
  simp

/-- The cost doesn't notice gauge-polynomial knobs, to first order.
Here we test against just the rows of a modified sample. -/
lemma aux_row [MarkAPI] [Pin.DeviceAPI]
    (dz : Knob → ℝ) (hd : ∀ i, dz i ≠ 0 → i ∈ w.j.knobs ∧ i.localChart) :
    HasDerivAt (fun t => w.rowL fun r =>
      ({ w.s w.g with z := w.z + t • dz } : Sample).eval w.j.d 0 r) 0 (0 : ℝ) := by
  let da : Dials.A w.j := fun i => dz i
  let f b := w.d.eval w.j w.g.val w.x b
  let b (t : ℝ) := w.a + t • da
  have hb : HasDerivAt b da 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const da).const_add w.a
  have hf : ContDiffAt ℝ 2 f w.a :=
    w.cd_eval.fun_comp (f := fun a => (w.g,w.x,a)) w.a
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have h0 : HasFDerivAt (fun a => w.cost (f a)) (0 : Dials.A w.j →L[ℝ] ℝ) (b 0) := by
    rw [show b 0 = w.a by simp [b], ← w.aux]
    exact ((w.cost.contDiff.contDiffAt.fun_comp w.a hf).differentiableAt (by decide)).hasFDerivAt
  have ht : HasDerivAt (fun t => w.cost (f (b t)) - w.cost (f w.a)) 0 (0 : ℝ) :=
    (h0.comp_hasDerivAt 0 hb).sub_const _
  refine ht.congr_of_eventuallyEq (.of_forall fun t => ?_)
  have hz : Dials.inputs w.j w.x (b t) = w.z + t • dz := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply]
    by_cases hi : i ∈ w.j.knobs
    · unfold z; rw [Dials.inputs_knob _ _ _ hi, Dials.inputs_knob _ _ _ hi]; rfl
    rw [show dz i = 0 from not_not.mp (fun h => hi (hd _ h).1), smul_zero, add_zero]
    simp [z, Dials.inputs, hi]
  have he : ∀ i, ¬ i.localChart → w.z i = Dials.inputs w.j w.x (b t) i := by
    intro i hi
    rw [hz, Pi.add_apply, Pi.smul_apply,
      show dz i = 0 from not_not.mp (fun h => hi (hd _ h).2), smul_zero, add_zero]
  obtain ⟨_, hs, hl⟩ := MarkAPI.aux w.k w.j (w.G w.g) 0 he
  have hj : (fun r : w.j.rows =>
      w.k.eval w.j (gi w.g.val) (Dials.inputs w.j w.x (b t)) 0 0 r) =
      (fun r : w.j.rows => ({ w.s w.g with z := w.z + t • dz } : Sample).eval w.j.d 0 r) := by
    rw [← hz]
    exact congrArg (fun s : Sample => fun r : w.j.rows => s.eval w.j.d 0 r) hs
  have hj0 : (fun r : w.j.rows =>
      w.k.eval w.j (gi w.g.val) (Dials.inputs w.j w.x w.a) 0 0 r) = 0 := w.mount.zero.2.2
  dsimp only [f, Dials.eval, Dials.angle]
  rw [w.split, w.split, hj, hj0, hl]
  rw [map_zero, add_zero, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    add_sub_cancel_left]

end Match
end Rank

/-! ## Privacy -/
namespace Probe

variable {p n : ℕ} {m : Cell p n} {Z : Set (V 4)}

/-- Nearby metrics differing off the protected points only. -/
abbrev off (m : Cell p n) (Z : Set (V 4)) : Filter (Cell p n) :=
  𝓝[{u | u - m ∈ away Z}] m

lemma off_germ {u} (hu : u - m ∈ away Z) {c z} (hz : place c z ∈ Z) :
    chamber c u =ᶠ[𝓝 z] chamber c m := by
  simpa using held_germ (m := m) hu 1 hz

lemma offI {u} (hu : u - m ∈ away Z) {z} (hz : ofI z ∈ Z) :
    chamber .i u =ᶠ[𝓝 z] chamber .i m := off_germ hu hz

lemma off_mem : ∀ᶠ u in off m Z, u - m ∈ away Z :=
  self_mem_nhdsWithin

lemma off_le : off m Z ≤ 𝓝 m := nhdsWithin_le_nhds

lemma off_line {v : Cell p n} (hv : v ∈ away Z) :
    Tendsto (fun t : ℝ => m + t • v) (𝓝 0) (off m Z) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_line .., .of_forall fun t => by
    change m + t • v - m ∈ away Z
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hv⟩

variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : Dot m}

lemma Dot.Has.unique_off {F G : Cell p n → X} {v w}
    (h : D.Has F v) (h' : D.Has G w)
    (hs : D.In (away Z)) (he : F =ᶠ[off m Z] G) : v = w :=
  h.unique (h'.congr_line hs h.cd (fun _ hu => (off_line hu).eventually he))

lemma Dot.Has.zero_off {F : Cell p n → X} {v w}
    (h : D.Has F v)
    (hs : D.In (away Z)) (he : ∀ᶠ u in off m Z, F u = w) : v = 0 :=
  h.unique_off (const w) hs he

lemma Dot.Jet.off {F G : Cell p n → X → Y} {k f x}
    (h : D.Jet k F f x)
    (hs : D.In (away Z)) (hg : Joint (k + 2) G m x)
    (he : ∀ᶠ u in Probe.off m Z, G u =ᶠ[𝓝 x] F u) :
    D.Jet k G f x :=
  h.congr_line hs hg (fun _ hu => (off_line hu).eventually he)

end Probe

namespace Rank.Match

open Probe

variable (w : Match) {Z : Set (V 4)}

abbrev cell (i : Node) (u : w.M) : Hb.Cell :=
  (w.k.setting i).cell (w.G u)

lemma rate_formula (i : Node) (u : w.M) :
    w.k.eval w.j (w.G u) w.z 0 0 (.rate i) =
      (w.cell i u).chart.exponent / w.j.P - w.j.d.rate i := by
  unfold MarkKit.eval
  rw [Sample.eval]
  unfold MarkKit.sample MarkKit.scan
  rfl

lemma cell_off {i : Node} (hi : i ∈ w.j.c.nodes)
    (hz : ∀ z ∈ w.tube i, ofI z ∈ Z) {u} (hu : u - w.g ∈ away Z) :
    w.cell i u = w.cell i w.g :=
  ((w.works.setting i hi).localized (w.mount.kit.accepts.bridges.pass i hi)
    (fun z hz' => (offI hu (hz z (w.keep i hi hz'))).symm)).2.symm

variable [MarkAPI]

lemma detune_off {D : Dot w.g} (h : D.In (away Z)) (i : w.j.c.nodes)
    (hz : ∀ z ∈ w.tube i, ofI z ∈ Z) : w.bridge D i = 0 :=
  (w.hasBridge D i).zero_off (w := (w.cell i w.g).chart.d) h <|
    off_mem.mono fun u hu => by
      unfold MarkKit.detune
      exact congrArg (fun c => c.chart.d) (w.cell_off i.property hz hu)

lemma rate_off {D : Dot w.g} (h : D.In (away Z)) {i : Node} (hi : i ∈ w.j.c.nodes)
    (hr : Row.rate i ∈ w.j.rows) (hz : ∀ z ∈ w.tube i, ofI z ∈ Z) :
    w.row D ⟨_, hr⟩ = 0 :=
  (w.hasRow D ⟨_, hr⟩).zero_off
    (w := (w.cell i w.g).chart.exponent / w.j.P - w.j.d.rate i) h <|
    off_mem.mono fun u hu => (w.rate_formula i u).trans (by rw [w.cell_off hi hz hu])

lemma arm_private {x}
    (hg : Guard w.j w.g.val w.q w.e w.tube x Z) :
    ∀ᶠ u in off w.g Z, w.k.Private w.j {x}ᶜ (w.G w.g) (w.G u) w.z := by
  refine MarkAPI.privacy w.works w.mount.kit
    (w.tendsMetric (tendsto_id'.mpr off_le)) ?_
  obtain ⟨hx, hb, hl, hr, _⟩ := hg
  filter_upwards [off_mem] with u hu
  exact {
    bridges i hi t ht := (offI hu (hb i hi _
      (interior_subset (w.clear.around i hi t ht)))).symm
    red t ht := (offI hu (hr t ht)).symm
    logic i hi := (offI hu (hl i hi)).symm
    socket y hy hne t ht := (offI hu (hx y hy hne t ht)).symm
  }

end Rank.Match

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig
