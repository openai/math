module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUModelSpectral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbSound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.LiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSpots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketNarrowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.ScopedNS

/-!
# Presenting spectral arrays

The first part is a soundness and weak regularity check on the dynamics.
It supports selection arguments on the array system.
The second part looks at presentation of spectral array slots in physical
space. The synthesis of a single component, in the phase/side coordinates,
has the correct packet frequency because a narrow detection traces back
through the pullback to a frequency in label-time; thus one gets both the
radial and *finer* angle estimate. The lift on the logic shelf therefore
yields lit signals, with cost preserved, and also path regularity.
For the shot on a write terminal we also check exterior decay: thus
even after charging the write envelope one still has enough margin to
pass to ideal ending inputs. See Cm3, Cm6, Ve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

noncomputable section
open scoped Ultra.Grow

section
open scoped Ultra.LocalTactic

open Ultra Param Code Cal MeasureTheory

/-! ## Soundness -/

section Tests

variable {X : Type}

private lemma some_not {p : Hy X → Prop} (hp : AllTests p) :
    SomeTest (fun x => ¬ p @x) := by
  obtain ⟨f, h⟩ := hp
  exact ⟨fun n x => ¬ f n x, fun x => by simp only [h, ev_not, not_forall, exists_prop]⟩

variable [Clock] [ClockOK]

private lemma negligible_tests (t h f : Hy (X → ℝ)) :
    AllTests (fun x => letI : Scale := ⟨h x⟩; Alive (t x) → f x ≺[powb] 1) := by
  have base : AllTests (fun x =>
      ∀ n : Hy ℕ, Std YY n → Ev (|f x| < (h x) ^ (n:ℝ))) :=
    ⟨fun n x => |f x| < (h x) ^ (n:ℝ), fun _ => Iff.rfl⟩
  refine ((SomeTest.alive t h).imp base).congr fun x => imp_congr_right fun ht => ?_
  let : Scale := ⟨h x⟩
  rw [ht.ok.powb_strict_iff]
  refine ⟨fun b a ha => ?_, fun b n hn => b _ (hn.map _)⟩
  filter_upwards [b _ (ha.map (⌈·⌉₊)), ht.ok.pos, ht.ok.lt_one] with _ b' p r
  exact b'.trans_le (Real.rpow_le_rpow_of_exponent_ge p r.le (Nat.le_ceil _))

private lemma band_tests (t h a : Hy (X → ℝ)) (f : Hy (X → Spec1)) :
    AllTests (fun x => letI : Scale := ⟨h x⟩; Alive (t x) → Band (a x) (f x)) := by
  simp only [band_iff, imp_and]
  refine ((SomeTest.alive t h).imp (.ev (fun x => Rapid (f x)))).and (.and ?_ ?_)
  · simp_rw [imp_forall_iff]
    apply AllTests.forall_hy
    exact AllTests.cost (X := X × ℝ) (fun z => t z.1) (fun z => h z.1)
      (fun z => a z.1) (fun z => ‖f z.1 z.2‖)
  · have o := some_not (AllTests.cost (X := X × ℝ) (fun z => t z.1)
      (fun z => h z.1) (fun _ => e) (fun z => z.2 - 1))
    have n := (SomeTest.std_nat.comp Prod.snd).imp (negligible_tests (X := (X × ℝ) × ℕ)
      (fun z => t z.1.1) (fun z => h z.1.1) (fun z => ‖f z.1.1 z.1.2‖ * (1+|z.1.2|)^z.2))
    simp_rw [imp_forall_iff]
    apply AllTests.forall_hy
    apply AllTests.forall_hy
    refine ((o.comp Prod.fst).imp n).congr ?_
    intro z
    exact ⟨fun h ht off std => h (fun g => off (g ht)) std ht,
      fun h off std ht => h ht (fun g => off (fun _ => g)) std⟩

end Tests

/- For clarity, test the array at single coordinates. -/

section Arrays

private abbrev Sample := ℤ × Terminal × Chan × ℝ

variable [Device] [Built]

private def when : Hy (Sample → ℝ) := fun z => cal.time z.1
private def whereTest (s : Hy Sample) :=
  Ev (s.2.1 ∈ layout.terms) ∧ Ev (s.2.2.1 ∈ channels)
private def value : Arr →ₗ[ℝ] Sample → ℂ where
  toFun f s := f s.1 s.2.1 s.2.2.1 s.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DeviceOK]

omit [Built] in
private lemma alive_coord [Scale] {i : Hy ℤ} : AliveCycle i ↔ Alive (cal.time i) := by
  rw [← aliveYear_iff_alive]
  simp only [Calendar.year_time]

private lemma arr_tests : AllTests (fun z : Hy (ℝ × Arr) => ArrBall z.1 z.2) := by
  unfold ArrBall Scaled SignalOK
  simp_rw [imp_forall_iff]
  iterate 4 apply AllTests.forall_hy
  simp_rw [alive_coord]
  let X := ((((ℝ × Arr) × ℝ) × ℤ) × Terminal) × Chan
  have b := band_tests (X := X)
    (fun z => cal.time z.1.1.2) (fun z => z.1.1.1.2)
    (fun z => z.1.1.1.1.1) (fun z => z.1.1.1.1.2 z.1.1.2 z.1.2 z.2)
  have b := (SomeTest.ev (X := X) (fun z => z.2 ∈ channels)).imp b
  refine ((SomeTest.ev (X := X) (fun z => z.1.2 ∈ layout.terms)).imp b).congr fun z =>
    ⟨fun f h t c => f t c h, fun f t c h => f h t c⟩

private lemma arr_sound [SpecTheory] : Sound ArrBall ArrPath := by
  let P : [Scale] → Hy ℝ → Hy (ℝ → Arr) → Prop := ArrPath
  have eq : @P = fun [S : Scale] => Samples.Path whereTest when value := by
    funext S c f
    exact propext ⟨fun h z ht ha hz => h z.1 (alive_coord.mpr ha) hz z.2.1 ht.1 z.2.2.1 ht.2 z.2.2.2,
      fun h i hi hz t ht u hu q => h (i, t, u, q) ⟨ht, hu⟩ (alive_coord.mp hi) hz⟩
  change Sound _ P
  rw [eq]
  refine Samples.sound (by unfold whereTest; show_local) arr_tests
    (fun _ => .zero) (fun _ => ArrBall.add) ?_ ?_ ?_ ?_
  · intro a s x _ hs hx
    refine ArrBall.mk fun i hi t ht c hc => ?_
    have : Fact Scale.Ok := ⟨hi.year.ok⟩
    exact (hx.get hi ht c hc).smul₀ (c := s) (by simp; ugrow [hs.mono level_le_sub])
  · intro a x _ hx
    exact Scaled.mk fun z ht ha =>
      (hx.get (alive_coord.mpr ha) ht.1 z.2.2.1 ht.2).bound z.2.2.2
  · intro a b x _ _ hx bd
    exact ArrBall.mk fun i hi t ht c hc =>
      (hx.get hi ht c hc).price fun q => Scaled.now bd (i, t, c, q) ⟨ht, hc⟩ (alive_coord.mp hi)
  · intro a d x _ hd _ hx
    refine ⟨fun i => (hc (cal.time i) ^ (-d)) • x i, ?_, fun _ _ _ => .of_forall rfl⟩
    refine ArrBall.mk fun i hi t ht c hchan => ?_
    have : Fact Scale.Ok := ⟨hi.year.ok⟩
    have n := hd.map (-·)
    simpa only [add_neg_cancel_right] using!
      (hx.get hi ht c hchan).smul (c := ↑(hc (cal.time i) ^ (-d))) n
        (by simp; ugrow [((alive_coord.mp hi).same_rpow n).1.mono level_le_sub])

end Arrays

/-! ## Linear and nonlinear path operations -/

section Paths

variable [Scale] [Fact Scale.Ok] [SpecTheory]

/-- Regular path taking values in `Band` with given cost. -/
public structure BandPath (a : Hy ℝ) (f : Hy (ℝ → Spec1)) : Prop where
  signal (t : Hy ℝ) (ht : Lim t) : Band a (f t)
  reg (q : Hy ℝ) : Regular (fun t => f t q)

namespace BandPath

variable {a b : Hy ℝ} {f g : Hy (ℝ → Spec1)}

omit [SpecTheory] in
public theorem regAt (hf : BandPath a f) (ha : Std YY a) (q : Hy ℝ) :
    RegularAt a (fun t => f t q) :=
  (hf.reg q).sharpen ha (fun t ht => (hf.signal t ht).bound q)

public theorem test (hf : BandPath a f) (ha : Std YY a)
    {r : Hy FDTest} (hr : FDTest.OK r) :
    Band (a+r.cost) (r.onPath f) := by
  have h : Band a (r.onPath f) := by
    simp only [FDTest.formula]
    refine Band.sum ?_ fun j hj => ?_
    · exact ((hr.n.map (fun n => ((Finset.range (n+1)).card : ℝ))).level_bound).mono level_le_sub
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
    exact (hf.signal _ (hr.pt hj)).smul₀ (c := r.weight j)
      (((hr.weight (hr.n.of_le hj)).map (fun x => ‖(x : ℂ)‖)).level_bound.mono level_le_sub)
  exact h.price (fun q => by simp only [FDTest.apply]; exact (hf.regAt ha q).test hr)

public theorem map (hf : BandPath a f) (ha : Std YY a)
    (m : Hy (Spec1 →ₗ[ℂ] Spec1))
    (hm : ∀ (b : Hy ℝ) (g : Hy Spec1), Std YY b → Band b g → Band b (m g)) :
    BandPath a (fun t => m (f t)) := by
  refine ⟨fun t ht => hm _ _ ha (hf.signal t ht), fun q => ⟨a, ha, .of_test (fun r hr => ?_)⟩⟩
  simpa only [← FDTest.map, FDTest.apply] using (hm _ _ (ha.map₂ hr.cost _) (hf.test ha hr)).bound q

public theorem syn (hf : BandPath a f) (ha : Std YY a) (h u : Hy ℝ) :
    RegularAt a (fun t => syn h (f t) u) := by
  refine .of_test (fun r hr => ?_)
  simpa only [← FDTest.map, FDTest.apply] using (hf.test ha hr).syn_bound (ha.map₂ hr.cost _) h u

public theorem mul (hf : BandPath a f) (hg : BandPath b g) :
    BandPath (a+b) (fun t => f t * g t) :=
  ⟨fun t ht => (hf.signal t ht).mul (hg.signal t ht), fun q => (hf.reg q).mul (hg.reg q)⟩

omit [SpecTheory] in
public theorem conj (hf : BandPath a f) : BandPath a (fun t => star (f t)) :=
  ⟨fun t ht => (hf.signal t ht).star, fun q => (hf.reg q).map Complex.conjCLE.toContinuousLinearMap⟩

private lemma unit_mul {f g : Hy (ℝ → Spec1)} (hf : BandPath 0 f) (hg : BandPath 0 g) :
    BandPath 0 (fun t => f t * g t) := by
  simpa only [zero_add] using hf.mul hg

public theorem pulse {F : Hy Frame} {p : Hy Powers}
    {f : Hy (ℝ → Fin 4 → Spec1)}
    (h : FrameOK F) (hp : Std YY p)
    (hf : ∀ i : Fin 4, BandPath 0 (fun t => f t i)) :
    BandPath 0 (fun t => F.pulse p (f t)) := by
  have g (i : Fin 4) := (hf i).map (.const _) (mask F.hIn (F.HIn i) (moment (p.1 i)))
    (fun _ _ ha hu => hu.mask_moment ha h.waveIn (h.aperIn i) (hp.map (fun p => p.1 i)))
  have prod := (((g 0).unit_mul (g 1)).unit_mul (g 2).conj).unit_mul (g 3).conj
  have shift := prod.map (.const _) (LinearMap.mulLeft ℂ (F.X ^ p.2))
    (fun _ _ ha hu => h.mul_X_pow ha (hp.map _) hu)
  exact shift.map (.const _) (warp F.h F.d F.ξ) (fun _ _ _ hu => hu.warp h.dil)

end BandPath
end Paths

section Terminal

variable [Scale] [Fact Scale.Ok]

/-- Project an integrable path given regularity with a quadratic weight. -/
public theorem proj_path {a h : Hy ℝ} {z : Hy (ℝ → Spec1)}
    (hw : WaveOK h)
    (hi : ∀ t : Hy ℝ, Lim t → Ev (Integrable (z t)))
    (hz : ∀ u : Hy ℝ, RegularAt a (fun t => (1 + |u|)^2 • z t u))
    (q : Hy ℝ) :
    RegularAt (-1+a) (fun t => proj h (z t) q) := by
  let c : Hy ℂ := (2 * Real.pi * (h : ℂ))⁻¹
  let y : Hy Spec1 := fun u => Micro.cis (-(q*u/h))
  have cn : ‖c‖ ≲[sub] hh ^ (-1 : ℝ) := by
    simp [c, Real.rpow_neg_one]
    ugrow [hw.pos, hw.size, Real.pi_pos]
  refine RegularAt.congr ((RegularAt.const cn).mul (w := fun t => ∫ u, y u * z t u) ?_)
    (fun t ht => (hi t ht).mono fun h => (proj_apply _ h _).symm)
  rw [show @a = (fun [UIdx] => a+0) by simp]
  refine RegularAt.integral_weight (fun _ => True) (fun u => (1+|u|)^2)
    (fun t ht => (hi t ht).mono fun h => h.bdd_mul (c := 1)
      ((show Continuous y from by unfold y Micro.cis; fun_prop).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => by simp [y, Micro.cis, Complex.norm_exp]))
    (.of_forall (Filter.Eventually.of_forall fun _ => ⟨trivial, by positivity⟩))
    (.of_forall integrable_weight) ?_ (fun u _ => ?_)
  · simp only [Real.rpow_zero]; ugrow []
  · have yn : ‖y u‖ ≲[sub] hh ^ (0 : ℝ) := by
      simp [y, Micro.cis, Complex.norm_exp]; ugrow []
    simpa only [mul_smul_comm, zero_add] using (RegularAt.const yn).mul (hz u)

variable [SpecTheory] [ReaderAPI]

/-- Path estimate for the terminal mask stage jointly with a reader parameter. -/
public theorem BandPath.mask {h H : Hy ℝ} {k : Hy ℕ}
    {m : Hy (Fld → Mask)} {n : Hy (ℝ → Fld)} {f : Hy (ℝ → Spec1)}
    (hf : BandPath 0 f)
    (hw : WaveOK h) (ha : ApertureOK H) (hk : Std YY k) (hk' : Ev (2 ≤ k))
    (hm : ∀ x : Hy Fld, ReadCost 0 x → Shell k 0 (m x))
    (hp : ReadPoly m) (hn : ReadPath n) :
    BandPath 0 (fun t => mask h H (m (n t)).1 (f t)) := by
  refine ⟨fun t ht => ?_, fun q => ?_⟩
  · simpa only [add_zero] using (hf.signal t ht).mask (hm _ (hn.unit ht))
      hw ha hk hk' (.const _) (.const _)
  simp_rw [mask_apply]
  refine ⟨_, .const _, proj_path (a := 0+0) hw (fun t ht => ?_) (fun u => ?_) q⟩
  · filter_upwards [(hf.signal t ht).rapid, (hm _ (hn.unit ht)).fit, hk', ha.pos]
      with _ r fit hk' pos
    exact ((fit.integrable hk').comp_div pos.ne').mul_bdd
      (continuous_syn r.integrable h).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_syn_le r.integrable h))
  simp_rw [Pi.mul_apply, ← smul_mul_assoc]
  refine RegularAt.mul ?_ (hf.syn (.const _) h u)
  have pm : ReadPoly (fun z => (1 + |u|)^2 • (m z).1 (u/H)) :=
    fun w hw => (APoly.const _).smul ((hp w hw).fst.apply _)
  refine pm.regularAt Fact.out (fun z hz => ?_) hn
  have e : Ev ((max 1 |u/H|)^2 ≤ (max 1 |u/H|)^k) :=
    hk'.mono fun h => pow_le_pow_right₀ (le_max_left _ _) h
  have ex : Ev (1 ≤ max 1 |u/H| ∧ |u/H| ≤ max 1 |u/H|) :=
    .of_forall ⟨le_max_left _ _, le_max_right _ _⟩
  have gg : (1 + |u|)^2 ≲[sub] (max 1 |u/H|)^k := by ugrow [e, ex, ha.pos, ha.upper]
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [(hm z hz).weight hk (u/H), gg]

end Terminal

variable [SpecTheory] [ReaderAPI]

section Play

variable [Scale] [Fact Scale.Ok]

omit [ReaderAPI] in
public theorem BandPath.sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {a : Hy ℝ}
    {f : Hy (ℝ → I → Spec1)}
    (ha : Std YY a) (hs : ↑s.card ≲[sub] 1)
    (hf : ∀ i : Hy I, Ev (i ∈ s) → BandPath a (fun t => f t i)) :
    BandPath a (fun t => ∑ i ∈ s, f t i) := by
  refine ⟨fun t ht => Band.sum hs (fun i hi => (hf i hi).signal t ht), fun q => ?_⟩
  simp_rw [Finset.sum_apply]
  have e : ↑s.card ≲[sub] hh ^ (0 : ℝ) := by simpa
  exact ⟨a+0, by simpa, RegularAt.sum (fun i hi => (hf i hi).regAt ha q) e⟩

omit [ReaderAPI] in
private lemma sum_ok {I : Type} [Nonempty I] {s : Hy (Finset I)}
    {f : Hy (ℝ → I → Spec1)} (hs : Std YY s) :
    (∀ i : Hy I, Ev (i ∈ s) → BandPath 0 (fun t => f t i)) →
    BandPath 0 (fun t => ∑ i ∈ s, f t i) :=
  BandPath.sum (.const _) ((hs.map (fun s => (s.card : ℝ))).level_bound.mono level_le_sub)

public theorem play_path {F : Hy Frame} {k : Hy ℕ}
    {m : Hy (Fld → Table)} {n : Hy (ℝ → Fld)} {f : Hy (ℝ → Fin 4 → Signal)}
    (h : FrameOK F) (hk : Std YY k) (hk' : Ev (2 ≤ k))
    (hm : ∀ x : Hy Fld, ReadCost 0 x → TableOK k 0 (m x))
    (hp : ReadPoly m) (hn : ReadPath n)
    (hb : ∀ t : Hy ℝ, Lim t → ∀ i : Fin 4, SignalOK 0 (f t i))
    (hf : ∀ i : Fin 4, SignalReg (fun t => f t i)) :
    SignalReg (fun t => play F (m (n t)) (f t)) := by
  intro c hc
  apply BandPath.reg (a := 0)
  unfold play
  refine sum_ok std_inputs fun j hj => sum_ok std_powers fun p hp' => ?_
  have y (i) := hj.mono (fun g => (mem_inputs _).mp g i)
  exact BandPath.mask (m := fun x => m x c j p) (BandPath.pulse (f := fun t i => f t i (j i)) h (std_power hp') fun i =>
      ⟨fun t ht => hb t ht i _ (y i), hf i _ (y i)⟩)
    h.wave h.aper hk hk' (fun x hx => hm x hx c hc j hj p hp')
    (fun z hz => (((hp z hz).apply c).apply j).apply p) hn

end Play

variable [Device] [Built] [Schedule] [Cabinet] [Pilot] [Shapes]
    [WriterMap] [DeviceOK] [BuiltOK] [WireOK] [ScheduleOK] [CabinetOK] [ScanAPI]

private lemma shot_reg [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ}
    {c : Hy ℝ} {n : Hy (ℝ → Fld)} {f : Hy (ℝ → Fin 4 → Signal)}
    (hw : Send w i y) (hc : Alive c) (hz : Zone c (cal.time (arrive w i y)))
    (hv : ∀ t : Hy ℝ, Lim t → ValidN (n t)) (hn : ChPath c n)
    (hb : ∀ t : Hy ℝ, Lim t → ∀ j : Hy (Fin 4), SignalOK 0 (f t j))
    (hf : ∀ j : Hy (Fin 4), SignalReg (fun t ↦ f t j)) :
    SignalReg (fun t ↦ shot w i y (n t) (f t)) :=
  letI : Fact Scale.Ok := ⟨hc.ok⟩
  have d := mem_dst hw.mem
  play_path (m := instr i w) (n := fun t => wireReader w i y (n t))
    hw.frame (std_trainK d) (trainK_two d) (fun _ => CabinetOK.unit hw)
    (CabinetOK.poly hw) (wire_path hw hc hz hv hn)
    (fun t ht j => hb t ht j) (fun j => hf j)

public theorem makeRuntimeAPI : RuntimeAPI where
  arr_sound := arr_sound
  shot_path := shot_reg
  update_path := by
    intro _ c n f hc hv hn hb hf j hj hz t ht k hk
    have : Fact Scale.Ok := ⟨hc.ok⟩
    apply BandPath.reg (a := 0)
    simp only [update, Finset.sum_apply]
    refine sum_ok (std_incoming ht) fun w hw => ?_
    have hm := hw.mono (fun h => (Finset.mem_filter.mp h).1)
    refine ⟨fun u hu => line_ok hm hj (hv u hu) (hb u hu) k hk, ?_⟩
    suffices SignalReg (fun u ↦ line w j (n u) (f u)) from this k hk
    rcases recv_cases hm hj with h|⟨i, y, h⟩
    · exact SignalReg.congr (f := fun _ => 0) (fun _ _ _ => Regular.zero)
        ((line_none h).mono fun g => funext fun _ => (g _ _).symm)
    · have a : Zone c (cal.time (arrive w i y)) :=
        ((show Local YY (fun j : Hy ℤ => Zone c (cal.time j)) from by show_local).congr
          h.at_arrival).mp hz
      have hi := h.sends.emits.alive
      exact (shot_reg (f := fun u j => f u i ⟨w.src, j⟩) h.sends hc a hv hn
        (fun u hu j => (hb u hu).get hi (mem_src hm j))
        (fun j => hf i hi (hz.trans h.zone_sender) _ (mem_src hm j))).congr
          ((line_recv h).mono fun g => funext fun _ => (g _ _).symm)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.makeRuntimeAPI

end

open scoped FilterAll Ultra.UPar

open Ultra Param Code Cal
open Ribbons (mark)
open scoped FastInstances FastInstances.Normed

section
variable [Scale]

/-! ## Presentation at one point -/

public lemma side_mic {p : Hy ℝ} {f : Hy Face} {x : Hy (V 4)}
    (hf : SharpFace f) (hx : Mic p f.center x) : Mic p 0 (sideCoord f x) := by
  have e : Mic p (f.side (sp f.center)) (f.side (sp x)) :=
    hx.sp.smaller (halo_lipschitz (fun _ h => (hf.side.halo h).of_le (by upar))
      hx.sp.tiny ((Mic.refl (p := 0) _).tiny))
  have t : Mic p 0 (x 0 - f.center 0) := hx.time.smaller (by simp only [sub_zero]; exact .rfl)
  simpa only [tx_zero_zero, sideCoord] using t.tx ((Mic.of_eq hf.side_center).symm.trans e)

public lemma mon_bound [Fact Scale.Ok] {y : Hy (V 3)} {s : Hy (Multiset (Fin 3))}
    (hy : ‖y‖ ≲[sub] 1) (hs : Std YY s) :
    ‖Taylor.powMon s y‖ ≲[sub] 1 := by
  have t := pow_bound (hs.map Multiset.card) hy
  simp only [one_pow] at t
  exact Budget.Bound.trans (.of_abs_le (.of_forall (by
    simp only [abs_norm, abs_pow]
    exact Taylor.norm_powMon_le _ _))) t

variable [Device] [Built] [Annual] {g : Hy Gate} {i : Hy ℤ}

public lemma gate_wave [Program] [AnnualOK] (h : Stamp g i) : WaveOK (gateH g i) :=
  ⟨h.alive.gateH_pos _, (h.alive.gateH_same _).1.mono level_le_sub,
    (h.alive.gateH_same _).2.mono level_le_sub⟩

public lemma lip_bound (j : Hy (Fin 4)) (u : Hy ℝ) :
    ‖lip g i j u‖ ≲[sub] 1 := by
  refine .of_abs_le (.of_forall ?_)
  intro _
  unfold lip win
  simp only [abs_norm, abs_one]
  split
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · simp

variable [Ribbons]

omit [Built] in
public lemma cut_bound (p : Hy ℝ) (x : Hy (V 4)) :
    ‖stampCut p g i x‖ ≲[sub] 1 := by
  refine .of_abs_le (.of_forall ?_)
  intro _
  rw [abs_norm, abs_one]
  simp only [stampCut, chi, norm_prod,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
    (fun _ _ => Real.smoothTransition.le_one _)

open Stab (Bench Stock)

variable [Program] [Bench] [Stock] [Colors] [RibbonsOK]

public lemma in_soft (h : Stamp g i) (j : Hy (Fin 4)) : SoftFace (inFace g i j) := by
  refine RibbonsOK.soft h.alive ?_
  filter_upwards [h.mem] with _ hg
  simpa [circuit, layout.mem_terms] using hg

variable [AnnualOK] [StampOK] {x : Hy (V 4)}

public lemma side_small (h : Stamp g i) (hx : Mic σ0 (mark g i) x) (j : Hy (Fin 4)) :
    ‖(gateH g i ^ σ0)⁻¹ • sideCoord (inFace g i j) x‖ ≲[sub] 1 := by
  have : Fact Scale.Ok := ⟨h.ok⟩
  have t := (side_mic (in_soft h j).sharp ((Mic.of_eq (h.inCenter j)).trans hx)).bound
  simp only [sub_zero] at t
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [t, ((gate_wave h).rpow_size (a := σ0) (by upar)).2]

lemma port_est (h : Stamp g i) (hx : Mic σ0 (mark g i) x)
    {j : Hy (Fin 4)} {f : Hy Signal} {v : Hy ℝ}
    (hs : ∀ c : Hy Chan, Ev (c ∈ channels) →
      ‖syn (gateH g i) (f c) ((inFace g i j).phase x)‖ ≲[sub] v) :
    ‖port g i j f x‖ ≲[sub] v := by
  have : Fact Scale.Ok := ⟨h.ok⟩
  simp only [port_apply, norm_smul]
  refine (cut_bound _ _).mul_left ?_
  have : Ev (∃ p, ‖corePort g i j f x‖ ≤ ‖corePort g i j f x p‖) := by
    apply Filter.Eventually.of_forall
    intro _
    obtain ⟨p, -, e⟩ := Finset.univ.exists_max_image
      (fun p => ‖corePort g i j f x p‖) Finset.univ_nonempty
    exact ⟨p, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun q => e q (Finset.mem_univ _))⟩
  obtain ⟨p, hp⟩ := ev_exists.mp this
  apply Budget.Bound.trans (y := ‖corePort g i j f x p‖) (by
    apply Budget.Bound.of_abs_le
    simp only [abs_norm]
    exact hp)
  simp only [corePort_apply, norm_mul]
  refine (lip_bound _ _).mul_left ?_
  have st := std_order.map (Taylor.through (Fin 3))
  refine .norm_sum_of_card
    ((st.map (fun s => (s.card : ℝ))).level_bound.mono level_le_sub) (fun s e => ?_)
  simp only [norm_smul]
  exact (mon_bound (side_small h hx j) (st.of_mem_fs e)).mul_left
    (hs _ (e.mono (fun he => Finset.mem_product.mpr ⟨Finset.mem_univ _, he⟩)))

end

/-! ## Exterior envelope payment -/

section

variable [Built] [BuiltOK] {t : Hy Terminal}

lemma train_full (ht : Ev (t ∈ layout.terms)) (hw : Ev (t.gate.kind = .write))
    (hs : Ev (t.slot = 0)) :
    Ev (layout.aperture t = .E ∧ S ≤ trainK t) := by
  filter_upwards [ht, hw, hs, BuiltOK.valid, BuiltOK.nE, apM_large .E]
    with _ ht hw hs hv hn hm
  have e : layout.aperture t = .E := by rw [hv.write ht hw, ite_eq_left hs]
  refine ⟨e, ?_⟩
  unfold trainK
  rw [e, Layout.count, ite_eq_right (not_not.mpr hw), ite_eq_left hs, hn, Nat.mul_comm]
  have h : 0 < 2 * apM .E := by omega
  exact (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)

variable [Scale] [Fact Scale.Ok]

public lemma env_weight (ht : Ev (t ∈ layout.terms)) (hw : Ev (t.gate.kind = .write))
    {j : Fin 4} (hs : Ev (t.slot = j))
    {u b H : Hy ℝ} (he : EnvTag j u b)
    (ha : H ≐[sub] hh ^ apσ (layout.aperture t)) :
    hh ^ (-b) ≲[sub] (max 1 |u / H|)^trainK t := by
  rcases he with e | ⟨rfl, c, -, -, hc, hb⟩
  · exact .of_abs_le (e.mono (fun h => by
      change b = 0 at h
      rw [h, neg_zero, Real.rpow_zero, abs_one]
      exact (one_le_pow₀ (le_max_left _ _)).trans (le_abs_self _)))
  have okay : Scale.Ok := Fact.out
  have f := train_full ht hw hs
  have z : hh ^ (-(σE-c)) ≲[sub] |u / H| := by
    have r : Ev (hh ^ (-(σE - c)) = hh ^ c / hh ^ σE) := by
      filter_upwards [okay.pos] with _ hp
      rw [neg_sub, Real.rpow_sub hp]
    have a : Ev (hh ^ apσ (layout.aperture t) = hh ^ σE) :=
      f.mono fun t => by rw [t.1]; rfl
    ugrow [a, ha, r, okay.rpow_pos σE, hc]
  refine Budget.Bound.trans ?_ ((pow_bound (j := S) (by upar) z).trans ?_)
  · refine .of_abs_le ?_
    filter_upwards [okay.pos, hb] with _ hp hb
    change b = _ at hb
    rw [hb, ← neg_mul, Real.rpow_mul_natCast hp.le]
  · refine .of_le (.of_forall (by intro; positivity)) ?_
    filter_upwards [f] with _ h
    exact le_trans (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) _)
      (pow_le_pow_right₀ (le_max_left _ _) h.2)

end

section
variable [Built] [Device] [WriterMap] [Schedule] [ScheduleOK]

section

variable [Scale] [Program] [Annual] [AnnualOK] [DeviceOK] [BuiltOK]
variable {w : Hy Wire} {g : Hy Gate} {i m : Hy ℤ} {y : Hy ℕ}

public lemma recv_wave (r : Recv w i m y) (he : Ev (w.dst.gate = g)) :
    Ev (gateH g i = (pulseFrame w y).h) :=
  AliveCycle.gateH_eq r.alive r.active (by
    filter_upwards [he, r.sends.dst_bank] with _ he e
    exact he ▸ e)

open Stab (Bench Stock)

lemma recv_port [Bench] [Stock] [Colors] [Ribbons] [RibbonsOK] [StampOK] [WireOK]
    (r : Recv w i m y) (st : Stamp g i) (ht : Ev (g.kind = .write))
    {j : Fin 4} (hd : Ev (w.dst = ⟨g, j⟩))
    {x : Hy (V 4)} (hx : Mic σ0 (mark g i) x)
    {b : Hy ℝ} (hb : EnvTag j ((inFace g i j).phase x) b)
    {a : Hy ℝ} {f : Hy Signal}
    (hf : OutOK (pulseFrame w y) (trainK w.dst) a f) :
    ‖port g i j f x‖ ≲[sub] hh ^ (a+b) := by
  have : Fact Scale.Ok := ⟨st.ok⟩
  have he : Ev (w.dst.gate = g) := hd.mono (congrArg Terminal.gate)
  have hw : Ev (w.dst.gate.kind = .write) := filter_all _ => ¡he ▸ ¡ht
  apply port_est st hx
  intro c hc
  have cost : ‖syn (pulseFrame w y).h (f c) ((inFace g i j).phase x)‖ *
      hh ^ (-b) ≲[sub] hh ^ a :=
    Budget.Bound.trans (.mul .rfl (env_weight (mem_dst r.mem) hw
      (hd.mono (congrArg Terminal.slot)) hb
      (r.sends.frame.wave.rpow_size (std_apσ _)))) (hf.decay c hc _)
  refine Budget.Bound.trans (y := (‖syn (pulseFrame w y).h (f c) ((inFace g i j).phase x)‖ *
    hh ^ (-b)) * hh ^ b) ?_ ((cost.mul .rfl).trans ?_)
  · refine .of_abs_le ?_
    filter_upwards [recv_wave r he, st.ok.pos] with _ e hp
    rw [e, mul_assoc, ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, mul_one]
  · refine .of_abs_le ?_
    filter_upwards [st.ok.pos] with _ hp
    rw [Real.rpow_add hp]

end

/-! ## Terminal precision -/

variable [Cabinet]

section

variable [Scale]

lemma update_write [WriterOK] {k : Hy ℤ} {l : Hy Lane} (hj : Job k l)
    (j : Hy (Fin 4)) :
    Ev (∀ n f, update n f (cal.write k) ⟨jobGate k l, j⟩ =
      shot (jobWire k l j) (cal.ending k l) (cal.yearOfStack k) n
        (fun a => f (cal.ending k l) ⟨(jobWire k l j).src, a⟩)) := by
  have : Ev ({w ∈ layout.wires | w.dst = ⟨jobGate k l, j⟩} = {jobWire k l j}) := by
    filter_upwards [WriterOK.valid, hj.pen_mem] with _ hv hp
    exact Finset.ext (fun _ => Finset.mem_filter.trans
      ((hv.incoming _ hp _).trans Finset.mem_singleton.symm))
  filter_upwards [this, line_recv (hj.receives j)] with _ e h n f
  simp only [update, e, Finset.sum_singleton]
  exact h _ _

variable [Annual] [Ribbons]

public lemma mid_off [RunsModel] {g : Hy Gate} {i : Hy ℤ} (h : StampOn .write g i)
    (off : ¬ ∃ (k : Hy ℤ) (l : Hy Lane), Job k l ∧ Ev (g = jobGate k l ∧ i = cal.write k))
    (n : Hy Fld) : Ev (mid g i n = 0) := by
  have hw : Ev (g.kind = .write) := by
    filter_upwards [h.shelf] with _ h
    unfold Gate.shelf at h
    split at h
    · assumption
    · contradiction
  have e : Ev (∀ w ∈ layout.wires, w.dst.gate = g → ∀ n f, line w i n f = 0) := by
    refine ev_forall.mpr (fun w => ev_imp.mpr (fun hm => ev_imp.mpr (fun hd => ?_)))
    rcases recv_cases hm h.alive with he|⟨m, y, hr⟩
    · exact line_none he
    obtain ⟨k, l, hj, e⟩ := ScheduleOK.job hr (filter_all _ => ¡hd ▸ ¡hw)
    exact (off ⟨k, l, hj, filter_all _ => ¡hd ▸ ¡e⟩).elim
  filter_upwards [e] with _ e
  have z : ∀ f j, update n f i ⟨g, j⟩ = 0 := by
    intro f j
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hw
    exact e w hm (congrArg Terminal.gate hd) _ _
  funext j
  simp only [mid, render_apply, z, map_zero, Pi.zero_apply]

end

variable [Shapes] [Pilot] [CabinetOK] [ScanAPI]
variable [SpecTheory] [DeviceOK] [BuiltOK] [WireOK]

lemma shot_stable [Scale] {w : Hy Wire} {m : Hy ℤ} {y : Hy ℕ}
    {n : Hy Fld} (hw : Send w m y) (hn : ValidN n)
    {a : Hy ℝ} (sa : Std YY a) (ha : Ev (0 ≤ a))
    {f z : Hy (Fin 4 → Signal)}
    (hf : ∀ j : Hy (Fin 4), SignalOK 0 (f j))
    (hz : ∀ j : Hy (Fin 4), SignalOK a (f j - z j)) :
    OutOK (pulseFrame w y) (trainK w.dst) a (shot w m y n f - shot w m y n z) := by
  have : Fact Scale.Ok := ⟨hw.emits.alive.ok⟩
  have d := mem_dst hw.mem
  refine hw.frame.stable sa (std_trainK d) (trainK_two d) (patch_ok hw hn)
    (patch_ok hw hn) ?_ hf (fun j => ?_) hz
  · simp only [sub_self]; exact TableOK.zero
  simpa only [sub_sub_cancel] using (hf j).sub ((hz j).mono ha)

open Stab (Bench Stock)
variable [Program] [Bench] [Stock] [Colors] [Annual] [AnnualOK]
variable [Ribbons] [RibbonsOK] [StampOK] [RunsModel] [RunsModelOK] [WriterOK]

public theorem makeTerminalPrecision : TerminalPrecision := by
  refine ⟨?_⟩
  intro sc k l hj n hn j z hz x hx b hb
  have : Fact Scale.Ok := ⟨hj.write.ok⟩
  let f : Hy (Fin 4 → Signal) := fun a =>
    RunsModel.solve n 0 (cal.ending k l) ⟨(jobWire k l j).src, a⟩
  have hr := hj.receives j
  have hf : ∀ a : Hy (Fin 4), SignalOK 0 (f a) := fun a =>
    (RunsModelOK.ball hn ArrBall.zero).get hr.sends.emits.alive (mem_src hr.mem a)
  have out := shot_stable hr.sends hn (a := 2 * (A : ℝ)) (by upar) (by upar) hf
    (z := z) (fun a => (hz a).mono (by upar))
  refine Budget.Bound.trans ?_ (recv_port hr ⟨hj.gate_mem, hj.write⟩ hj.kind (hj.dst j) hx hb out)
  refine .of_abs_le ?_
  filter_upwards [update_write hj j] with _ e
  unfold mid
  rw [render_apply, map_sub, Pi.sub_apply, e]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.makeTerminalPrecision

end

/-! ## Synthesis is typed; after demodulation its type improves by the bandwidth -/

open scoped ContDiff Topology

def de (h : ℝ) (f : Spec1) (u : ℝ) : ℂ := Micro.cis (-h⁻¹ * u) * syn h f u

def off (d : ℝ) (q : ℝ) : ℂ := ↑((q-1)/d)

lemma de_smooth {f : Spec1} (hf : Rapid f) (h : ℝ) : ContDiff ℝ ∞ (de h f) :=
  .mul ((contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp) (hf.syn_smooth h)

lemma de_deriv {f : Spec1} (hf : Rapid f) (h : ℝ) {d : ℝ} (hd : 0 < d) (u : ℝ) :
    HasDerivAt (de h f) ((Complex.I * d / h) * de h (off d * f) u) u := by
  have e : arg * f = (d:ℂ) • (off d * f) + f := by
    ext q
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, arg, off]
    push_cast
    have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [← mul_assoc (d:ℂ), mul_div_cancel₀ _ this]
    ring
  have s := ((hf.syn_smooth h).differentiable (by simp) u).hasDerivAt
  rw [deriv_syn hf, e, map_add, map_smul, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul] at s
  have c := (((hasDerivAt_id' u).const_mul (-h⁻¹)).ofReal_comp.const_mul Complex.I).cexp
  refine (c.mul s).congr_deriv ?_
  simp only [de, Micro.cis]
  push_cast
  ring

lemma de_iter (f : Spec1) (h : ℝ) {d : ℝ} (hd : 0 < d) (j : ℕ)
    (hf : ∀ m ≤ j, Rapid (off d ^ m * f)) :
    iteratedDeriv j (de h f) = fun u =>
      (Complex.I * d / h) ^ j * de h (off d ^ j * f) u := by
  induction j with
  | zero => simp
  | succ j ih =>
    ext u
    rw [iteratedDeriv_succ, ih (fun m hm => hf m (Nat.le_succ_of_le hm)),
      pow_succ, pow_succ', mul_assoc, mul_assoc]
    exact ((de_deriv (hf j (Nat.le_succ j)) h hd u).const_mul _).deriv

section
variable [Scale] [Fact Scale.Ok] [SpecTheory]
variable {f : Hy Spec1} {a h : Hy ℝ}

lemma syn_typed (hf : Band a f) (sa : Std YY a) (hw : WaveOK h) (u : Hy ℝ) :
    Typed 1 a (syn h f) u := by
  refine fun k sk => ⟨hf.rapid.mono fun r =>
    ((r.syn_smooth _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, fun j le => ?_⟩
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_one]
  exact hf.syn_deriv sa hw (sk.of_le le) _

lemma de_typed (hf : Band a f) (sa : Std YY a) (hw : WaveOK h) (u : Hy ℝ) :
    Typed (1-e) a (de h f) u := by
  refine fun k sk => ⟨hf.rapid.mono fun r =>
    ((de_smooth r _).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, fun j le => ?_⟩
  let d : Hy ℝ := hh ^ e
  have sj := sk.of_le le
  have B (m : Hy ℕ) (sm : Std YY m) : Band a (off d ^ m * f) :=
    hf.mul_offset_pow sa .rfl sm
  have p := scaleOk.pos
  have pd : Ev (0 < d) := p.mono fun z => Real.rpow_pos_of_pos z _
  have hf' : Ev (∀ m ≤ j, Rapid (off d ^ m * f)) :=
    ev_forall.mpr fun m => ev_imp.mpr fun hm => (B m (sj.of_le hm)).rapid
  have eq : Ev (‖iteratedDeriv j (de h f) u‖ =
      (d/h)^j * ‖syn h (off d ^ j * f) u‖) := by
    filter_upwards [pd, hw.pos, hf'] with _ pd ph r
    rw [de_iter f h pd j r]
    have nc (r : ℝ) : ‖Micro.cis r‖ = 1 := by simp [Micro.cis, Complex.norm_exp]
    simp [de, nc, abs_of_pos pd, abs_of_pos ph]
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have fee : d/h ≲[sub] hh ^ (-(1-e)) := by
    unfold d
    ugrow [p, hw.size]
  refine (Budget.Bound.of_ev_eq eq).trans (((pow_bound sj fee).mul
    ((B j sj).syn_bound sa _ _)).trans <| .of_ev_eq ?_)
  filter_upwards [p] with _ p
  rw [← Real.rpow_mul_natCast p.le, ← Real.rpow_add p]
  exact congrArg _ (by ring)

lemma syn_freq [FocusTheory] (hf : Band a f) (sa : Std YY a) (hw : WaveOK h)
    {l : Hy (V 1)} {t : Hy ℝ} (st : Std YY t)
    (fr : Found 0 (fun x : V 1 => syn h f (x 0)) 0 l t) :
    h * l 0 - 1 ≲[sub] hh ^ e := by
  let z : Hy (V 1) := fun _ => -h⁻¹
  have sd : MicTyped 0 (1-e) (fun x : V 1 => de h f (x 0)) 0 :=
    ⟨a, sa, fun _ _ => (de_typed hf sa hw _).comp_centered (Typed.id_sub.apply 0)⟩
  have d : Found 0 (fun x : V 1 => de h f (x 0)) 0 (l+z) t := by
    have g := (found_cis_mul_iff (k := l+z) z).mpr
      (by simp only [add_sub_cancel_right]; exact fr)
    simpa only [dotProduct, Fin.sum_univ_one, de, z] using g
  have fee : ‖l+z‖ ≲[sub] hh ^ (-(1-e)) :=
    (d.freq scaleOk (.const _) (by upar) st (by upar) sd).trans
      (scaleOk.rpow_le (Ev.mono (show Ev (0 ≤ 1-e) from by upar) fun p => by rw [max_eq_right p]))
  have t : l 0 - h⁻¹ ≲[sub] hh ^ (-(1-e)) :=
    Budget.Bound.trans (.of_abs_le (.of_forall (by
      intro; rw [abs_norm]; exact norm_le_pi_norm (l+z) 0))) fee
  have eq : Ev (h * (l 0 - h⁻¹) = h * l 0 - 1) :=
    hw.pos.mono fun p => by rw [mul_sub, mul_inv_cancel₀ p.ne']
  ugrow [eq, t, hw.size, scaleOk.pos]

end

/-! ## Smooth face estimates -/

local notation "yc" => Budget.level YY

section
variable [Scale] {f : Hy Face} {x : Hy (V 4)}

public lemma phase_basic (h : SoftFace f) (hx : Mic 0 f.center x) :
    Typed (b0/10) 0 f.phase x ∧ Jet 2 0 0 f.phase x := by
  refine ⟨(h.phase.halo hx.tiny).2, ?_⟩
  rw [Jet.zero_iff]
  simp only [Real.rpow_zero]
  exact ((h.sharp.phase.halo hx.tiny).of_le (by upar)).mono_budget level_le_sub

omit [Scale] in
lemma slope_jet (h : SharpFace f) (hx : ‖x - f.center‖ ≺[yc] 1) :
    JetAt yc 1 1 f.slope x :=
  .pi fun _ => ((h.phase.halo hx).of_le (by upar)).pd _

public lemma slope_err (h : SharpFace f) (hx : Mic σ0 f.center x) :
    ‖f.slope x - f.stamp.k‖ ≲[sub] hh ^ σ0 :=
  ((halo_lipschitz (fun _ => slope_jet h) hx.tiny
    (Mic.refl (p := 0) _).tiny).mono level_le_sub).trans hx.bound

lemma slope_size (h : SharpFace f) (hx : Mic 0 f.center x) :
    ‖f.slope x‖ ≐[yc] 1 := by
  refine ⟨(slope_jet h hx.tiny).val, (h.covGrad.halo hx.tiny).2.trans (.of_le
    (.of_forall (norm_nonneg _)) ?_)⟩
  filter_upwards [((h.phase.halo hx.tiny).of_le (show Ev (1 ≤ J) from by upar)).cd] with _ cd
  rw [f.covGrad_eq (cd.differentiableAt (by simp))]
  exact norm_sp_le _

variable [Fact Scale.Ok]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : Hy (E → F)} {y : Hy E} {p : Hy ℝ}

public lemma boost (h : Typed (b0/10) 0 u y) (lo : Jet 1 0 0 u y)
    (pv : Ev (b0/5 ≤ p)) :
    Typed p p (fun z => u z - u y) y := by
  intro k sk
  refine ⟨(h.center _ sk).cd, fun i le => ?_⟩
  by_cases hi : Ev (2 ≤ i)
  · refine ((h.center _ sk).iter le).trans (scaleOk.rpow_le ?_)
    filter_upwards [pv, hi, show Ev (0 < b0) from by upar] with _ pv hi hb
    have z : (2:ℝ) ≤ i := by exact_mod_cast hi
    have w := mul_le_mul_of_nonneg_right z (show 0 ≤ p - b0/10 from by linarith only [pv, hb])
    linarith only [pv, w]
  by_cases hz : Ev (i = 0)
  · refine .of_abs_le ?_
    filter_upwards [hz] with _ e
    rw [e]; simp
  have e : Ev (i = 1) := by
    filter_upwards [ev_not.mpr hi, ev_not.mpr hz] with _ a b
    omega
  exact (lo.center.iter (e.mono le_of_eq)).trans
    (scaleOk.rpow_le (e.mono fun e => by simp [e]))

public lemma phase_centered (h : SoftFace f) (hx : Mic 0 f.center x)
    (pv : Ev (b0/5 ≤ p)) :
    Typed p p (fun y => f.phase y - f.phase x) x :=
  boost (phase_basic h hx).1 ((phase_basic h hx).2.of_le (by upar)) pv

lemma side_typed (h : SoftFace f) (hx : Mic σ0 f.center x) :
    Ev (ContDiffAt ℝ ∞ (sideCoord f) x) ∧ Typed (1/3) σ0 (sideCoord f) x := by
  obtain ⟨cd, t⟩ := h.side.halo hx.sp.tiny
  have lo : Jet 1 0 0 f.side (sp x) := by
    rw [Jet.zero_iff]
    simp only [Real.rpow_zero]
    exact ((h.sharp.side.halo hx.sp.tiny).of_le (by upar)).mono_budget level_le_sub
  have ty := boost t lo (p := 1/3) (by upar)
  constructor
  · filter_upwards [cd] with _ cd
    unfold sideCoord
    exact (txCLE 2).contDiff.contDiffAt.comp x (((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.sub
      contDiffAt_const).prodMk (cd.comp x (spCLM 3).contDiff.contDiffAt))
  have sy : Typed (1/3) (1/3) (fun z => f.side (sp z) - f.side (sp x)) x :=
    ty.comp_centered (Typed.id_sub.map (spCLM 3))
  have vy : Typed (1/3) (1/3) (fun z => tx (z 0 - x 0) (f.side (sp z) - f.side (sp x))) x :=
    ((Typed.id_sub.apply 0).prodMk sy).map (txCLE 2).toContinuousLinearMap
  have cost := (side_mic h.sharp hx).bound
  simp only [sub_zero] at cost
  refine ((vy.mono_cost (by upar)).add (Typed.const cost)).congr (.of_forall ?_)
  intro _
  refine Filter.Eventually.of_forall fun z => ?_
  unfold sideCoord
  dsimp only
  rw [← tx_add, sub_add_sub_cancel, sub_add_cancel]

end

/-! ## Scalar weights on a stamp -/

lemma typed_mon [Scale] [Fact Scale.Ok] {y : Hy (V 4 → V 3)} {p : Hy ℝ}
    {x : Hy (V 4)} (hy : Typed p 0 y x) {s : Hy (Multiset (Fin 3))} (hs : Std YY s) :
    Typed p 0 (fun z => Taylor.powMon s (y z)) x := by
  -- Scale the argument back to a compact, then use homogeneity.
  let c : Hy ℝ := 1 + ‖y x‖
  have b : c ≲[sub] 1 := Budget.Bound.add .rfl (by simpa using hy.val)
  have v := pow_bound (hs.map Multiset.card) b
  simp only [one_pow] at v
  have a : Ev (1 ≤ c) := .of_forall (le_add_of_nonneg_right (norm_nonneg _))
  have w : Lim ‖c⁻¹ • y x‖ := by
    simp only [norm_smul, Real.norm_eq_abs]
    have g : Ev (‖y x‖ ≤ c) := .of_forall (le_add_of_nonneg_left zero_le_one)
    unfold Lim
    ugrow [a, g]
  have t := (Warm.of_lim w).typed (hs.map Taylor.powMon)
    (.of_forall (fun _ _ => (Taylor.contDiff_powMon _).contDiffAt))
  have m : c⁻¹ ≲[sub] 1 := by ugrow [a]
  have q := t.comp (f := fun z => c⁻¹ • y z) (hy.const_smul m)
  refine (q.const_smul v).congr ?_
  filter_upwards [a] with _ ha
  exact .of_forall fun z => by
    dsimp only
    rw [smul_eq_mul, ← Taylor.powMon_smul, smul_inv_smul₀ (zero_lt_one.trans_le ha).ne']

lemma win_base [Scale] [Fact Scale.Ok] (t : Hy ℝ) : Typed 0 0 win t := by
  by_cases e : Ev (|t| ≤ 2)
  · have lim : Lim ‖t‖ := by unfold Lim; simp only [Real.norm_eq_abs]; ugrow [e]
    exact (Warm.of_lim lim).typed (.const _) (.of_forall (fun _ _ => win_smooth.contDiffAt))
  · refine Typed.zero.congr ?_
    filter_upwards [ev_not.mpr e] with _ ht
    filter_upwards [lt_mem_nhds (not_le.mp ht) |>.filter_mono
      continuous_abs.continuousAt] with x hx
    exact win_zero hx.le

public lemma win_typed [Scale] [Fact Scale.Ok] {p u : Hy ℝ} (fee : u⁻¹ ≲[sub] hh ^ (-p)) (t : Hy ℝ) :
    Typed p 0 (fun x => win (x/u)) t := by
  refine (win_base _).comp_centered ?_
  refine (Typed.id_sub.const_smul_cost fee |>.congr_cost (by upar)).congr ?_
  exact .of_forall (Filter.Eventually.of_forall fun x => by dsimp only; rw [smul_eq_mul]; ring)

public lemma lift_window (ap : Hy Aperture) : Ev (σ0 < liftσ ap ∧ liftσ ap ≤ 1/3) :=
  have u (a : Aperture) : Ev (σ0 < liftσ a ∧ liftσ a ≤ 1/3) := by cases a <;> upar
  ev_forall.mp (Filter.eventually_all.mpr u) ap

public lemma lip_temporal [Scale] [Fact Scale.Ok] {h : Hy ℝ} (w : WaveOK h)
    (ap : Hy Aperture) (t : Hy ℝ) :
    Typed (1/3) 0 (fun x => win (x / (h ^ liftσ ap))) t := by
  refine win_typed (Budget.Bound.trans ?_ (scaleOk.rpow_le
    (Ev.mono (lift_window ap).right fun z => neg_le_neg z))) _
  have p : Ev (0 < h ^ liftσ ap) := w.pos.mono (fun z => Real.rpow_pos_of_pos z _)
  ugrow [scaleOk.pos, p, w.rpow_size (std_liftσ ap)]

open Stab (Bench Stock)

local notation "ix" => Taylor.through (Fin 3) order

section

public lemma ix_std : Std YY ix := std_order.map (Taylor.through _)

public lemma ix_fee [Scale] : (ix).card ≲[sub] 1 :=
  (ix_std.map (fun s => (s.card : ℝ))).level_bound.mono level_le_sub

public lemma mem_chan {s : Hy (Multiset (Fin 3))} (p : Hy EAlg.SymIx) (hs : Ev (s ∈ ix)) :
    Ev ((p, s) ∈ channels) :=
  hs.mono fun z => Finset.mem_product.mpr ⟨Finset.mem_univ _, z⟩

variable [Device] [Built]

public lemma term [Scale] {g : Hy Gate} {i : Hy ℤ} (h : Stamp g i) (j : Hy (Fin 4)) :
    Ev (⟨g, j⟩ ∈ layout.terms) :=
  h.mem.mono fun z => layout.mem_terms.mpr z

variable [Annual] [Ribbons]

def amp : Hy (Gate → ℤ → Fin 4 → Multiset (Fin 3) → V 4 → ℂ) :=
  fun g i j s x => lip g i j ((inFace g i j).phase x) *
    ↑(Taylor.powMon s ((gateH g i ^ σ0)⁻¹ • sideCoord (inFace g i j) x))

lemma core_split [UIdx] (g : Gate) (i : ℤ) (j : Fin 4) (f : Signal) (x : V 4)
    (p : EAlg.SymIx) :
    corePort g i j f x p =
      ∑ s ∈ ix, amp g i j s x * syn (gateH g i) (f (p, s)) ((inFace g i j).phase x) := by
  simp only [corePort_apply, Finset.mul_sum, amp, Complex.real_smul, mul_assoc]

variable [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK] [StampOK]

section
variable [Scale] {g : Hy Gate} {i : Hy ℤ} {j : Fin 4} {x : Hy (V 4)}

omit [Annual] [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK] in
public lemma center_mic {q : Hy ℝ} (hs : Stamp g i) (hx : Mic q (mark g i) x) (j : Fin 4) :
    Mic q (inFace g i j).center x :=
  (Mic.of_eq (hs.inCenter j)).trans hx

lemma amp_ok (h : StampOn .logic g i) (hx : Mic σ0 (mark g i) x)
    {s : Hy (Multiset (Fin 3))} (hs : Std YY s) :
    Ev (ContDiffAt ℝ ∞ (amp g i j s) x) ∧ Typed (1/3) 0 (amp g i j s) x := by
  have := h.ok.fact
  have sf := in_soft h.toStamp j
  have mx := center_mic h.toStamp hx j
  have w := gate_wave h.toStamp
  obtain ⟨cd, t⟩ := side_typed sf mx
  constructor
  · filter_upwards [cd, (sf.phase.halo mx.tiny).1, h.shelf] with _ cd cp e
    unfold amp
    simp only [lip, e, ↓reduceIte]
    exact (win_smooth.contDiffAt.comp x (cp.div_const _)).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((Taylor.contDiff_powMon s).contDiffAt.comp x (cd.const_smul _)))
  have tl : Typed (1/3) 0 (lip g i j) ((inFace g i j).phase x) := by
    refine (lip_temporal w (layout.aperture ⟨g, j⟩) _).congr ?_
    filter_upwards [h.shelf] with _ e
    exact Filter.Eventually.of_forall (fun _ => ite_eq_left e)
  have fee : (gateH g i ^ σ0)⁻¹ ≲[sub] hh ^ (-σ0) := by
    have p : Ev (0 < gateH g i ^ σ0) := w.pos.mono (fun u => Real.rpow_pos_of_pos u _)
    ugrow [p, w.rpow_size (a := σ0) (by upar), scaleOk.pos]
  have tm := typed_mon ((t.const_smul_cost fee).congr_cost (by upar)) hs
  exact ((tl.comp_centered (phase_centered sf mx.zero (by upar))).mul
    (tm.map Complex.ofRealCLM)).congr_cost (by upar)

lemma voice [SpecTheory] (h : Stamp g i) (hx : Mic 0 (mark g i) x)
    {a : Hy ℝ} (sa : Std YY a) {f : Hy Spec1} (hf : Band a f) :
    Ev (ContDiffAt ℝ ∞ (syn (gateH g i) f ∘ (inFace g i j).phase) x) ∧
    Typed 1 a (syn (gateH g i) f ∘ (inFace g i j).phase) x := by
  have := h.ok.fact
  have sf := in_soft h j
  have mx := center_mic h hx j
  exact ⟨filter_all _ => ((¡hf.rapid).syn_smooth _).contDiffAt.comp x
      ¡(sf.phase.halo mx.tiny).1,
    (syn_typed hf sa (gate_wave h) _).comp_centered (phase_centered sf mx (by upar))⟩

lemma core_ok [SpecTheory] (h : StampOn .logic g i) (hx : Mic σ0 (mark g i) x)
    {a : Hy ℝ} (sa : Std YY a) {f : Hy Signal} (hf : SignalOK a f) :
    Ev (ContDiffAt ℝ ∞ (corePort g i j f) x) ∧ Typed 1 a (corePort g i j f) x := by
  have := h.ok.fact
  let v : Hy (EAlg.SymIx → Multiset (Fin 3) → V 4 → ℂ) := fun p s z =>
    amp g i j s z * syn (gateH g i) (f (p, s)) ((inFace g i j).phase z)
  have ok (p : Hy EAlg.SymIx) (s : Hy (Multiset (Fin 3))) (hs : Ev (s ∈ ix)) :
      Ev (ContDiffAt ℝ ∞ (v p s) x) ∧ Typed 1 a (v p s) x := by
    have u := amp_ok (j := j) h hx (ix_std.of_mem_fs hs)
    have z := voice (j := j) h.toStamp hx.zero sa (hf _ (mem_chan p hs))
    exact ⟨filter_all _ => (¡u.1).mul (¡z.1),
      ((u.2.mono_p (by upar)).mul z.2).congr_cost (.of_forall (zero_add _))⟩
  have eq [UIdx] : corePort g i j f = fun z p => ∑ s ∈ ix, v p s z :=
    funext fun z => funext fun p => core_split ..
  simp only [eq]
  constructor
  · have : Ev (∀ p, ∀ s ∈ ix, ContDiffAt ℝ ∞ (v p s) x) :=
      ev_forall.mpr fun p => ev_forall.mpr fun s => ev_imp.mpr fun hs => (ok p s hs).1
    exact this.mono fun e => contDiffAt_pi.mpr fun p => ContDiffAt.sum (e p)
  · refine Typed.pi fun p => ?_
    exact (Typed.sum (b := 0) (fun s hs => (ok p s hs).2)
      (by simp only [Real.rpow_zero]; exact ix_fee)).congr_cost (.of_forall (add_zero _))

variable [SpecTheory]
variable {a : Hy ℝ} {f : Hy Arr}

lemma focal_ok (h : Stamp g i) (hx : Mic σ0 (mark g i) x)
    (sa : Std YY a) (hf : ArrBall a f) :
    Ev (ContDiffAt ℝ ∞ (focal j f g i) x) ∧ Typed 1 a (focal j f g i) x := by
  have := h.ok.fact
  simp only [focal_apply]
  by_cases e : Ev (g.shelf = .logic)
  · have t := core_ok (j := j) ⟨h, e⟩ hx sa (hf.get h.alive (term h j))
    exact ⟨filter_all _ => by rw [ite_eq_left ¡e]; exact ¡t.1,
      t.2.congr (filter_all _ => by rw [ite_eq_left ¡e])⟩
  · have n := ev_not.mpr e
    exact ⟨filter_all _ => by rw [ite_eq_right ¡n]; exact contDiffAt_const,
      Typed.zero.congr (filter_all _ => by rw [ite_eq_right ¡n]; exact .rfl)⟩

lemma lift_stamp (sa : Std YY a) (hf : ArrBall a f) (h : Stamp g i)
    (hx : Mic 0 (mark g i) x) (j : Fin 4) :
    Ev (lift f j x =
      stampCut σ0 g i x • if g.shelf = .logic then corePort g i j (f i ⟨g, j⟩) x else 0) := by
  simp only [lift_apply]
  have e := h.spot_eq (by upar) (by upar) (fun _ hy => (focal_ok (j := j) h hy sa hf).1) hx
  exact e.mono fun e => by rw [e, focal_apply]; split <;> rfl

lemma lift_eq (sa : Std YY a) (hf : ArrBall a f) (h : StampOn .logic g i)
    (hx : Mic 0 (mark g i) x) (j : Fin 4) :
    Ev (lift f j x = render g i f j x) :=
  filter_all _ => by
    rw [¡(lift_stamp sa hf h.toStamp hx j), ite_eq_left ¡h.shelf, render_apply, port_apply]

lemma lit_stamp (sa : Std YY a) (hf : ArrBall a f) (h : Stamp g i)
    (hx : Mic 0 (mark g i) x) (nz : Ev (lift f j x ≠ 0)) :
    Ev (g.shelf = .logic) ∧ Mic σ0 (mark g i) x := by
  have e : Ev (g.shelf = .logic ∧ stampCut σ0 g i x ≠ 0) := by
    filter_upwards [nz, lift_stamp sa hf h hx j] with _ nz t
    rw [t] at nz
    split at nz
    · exact ⟨by assumption, fun z => nz (by rw [z, zero_smul])⟩
    · exact (nz (smul_zero _)).elim
  exact ⟨e.left, h.cut_mic (by upar) (by upar) e.right⟩

public lemma lift_support [DeviceOK] (sa : Std YY a) (hf : ArrBall a f)
    (hx : InCh x) (nz : Ev (lift f j x ≠ 0)) :
    ∃ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i ∧ Mic σ0 (mark g i) x := by
  have e := nz
  simp only [lift_apply] at e
  obtain ⟨g, i, h, m⟩ := spot_support (by upar) (by upar) hx e
  exact ⟨g, i, ⟨h, (lit_stamp sa hf h m.zero nz).1⟩, m⟩

public lemma lift_near (sa : Std YY a) (hf : ArrBall a f) (h : Stamp g i)
    (hx : Mic 0 (mark g i) x) (nz : Ev (lift f j x ≠ 0)) :
    Mic σ0 (mark g i) x :=
  (lit_stamp sa hf h hx nz).2

public lemma lift_slot (sa : Std YY a) (hf : ArrBall a f) (h : StampOn .logic g i)
    (hx : Mic 0 (mark g i) x) {b : Hy ℝ} (sb : Std YY b)
    (cheap : SignalOK b (f i ⟨g, j⟩)) :
    ‖lift f j x‖ ≲[sub] hh ^ b := by
  by_cases z : Ev (lift f j x = 0)
  · exact .of_abs_le (z.mono fun e => by simp [e])
  have := h.ok.fact
  exact Budget.Bound.trans (.of_ev_eq ((lift_eq sa hf h hx j).mono fun e =>
      congrArg _ (e.trans (congrFun (render_apply ..) x))))
    (port_est h.toStamp (lift_near sa hf h.toStamp hx (ev_not.mpr z))
      (fun _ hc => (cheap _ hc).syn_bound sb _ _))

end

lemma lift_ball [SpecTheory] [DeviceOK] {a : Hy ℝ} {f : Hy Arr}
    (sa : Std YY a) (hf : ArrBall a f) :
    SignalBall a (lift f) := by
  intro j
  simp only [lift_apply]
  exact ch_spot (by upar) (by upar) (by upar) (fun _ _ h _ hx => focal_ok h hx sa hf)

omit [Annual] [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK] in
public lemma zone_iff [DeviceOK] [Scale] {g : Hy Gate} {i : Hy ℤ} {x : Hy (V 4)}
    (h : Stamp g i) (hx : Mic 0 (mark g i) x) (c : Hy ℝ) :
    Zone c (x 0) ↔ Zone c (cal.time i) := by
  have ht : Ev (|x 0 - cal.time i| ≤ cal.P) := by
    filter_upwards [h.here hx.time] with _ e
    rw [← e, abs_of_nonneg (sub_nonneg.mpr (cal.time_le _))]
    exact sub_le_iff_le_add'.mpr (by rw [← cal.time_add_one]; exact (cal.lt_time_add_one _).le)
  have p := std_cal_P.level_bound
  constructor
  · have ht' : Ev (|cal.time i - x 0| ≤ cal.P) := ht.mono fun e => by rwa [abs_sub_comm]
    exact fun z => z.trans (.of_lim h.ok (by unfold Lim; ugrow [ht', p]))
  · exact fun z => z.trans (.of_lim h.ok (by unfold Lim; ugrow [ht, p]))

public lemma lift_path [DeviceOK] [Scale] [SpecTheory] {a c : Hy ℝ} {f : Hy (ℝ → Arr)}
    (sa : Std YY a) (hf : ∀ t : Hy ℝ, Lim t → ArrBall a (f t)) (path : ArrPath c f) :
    SignalPath c (fun t => lift (f t)) := by
  intro j
  simp only [lift_apply]
  refine path_spot (by upar) (by upar) (fun g i h y hy hz => ?_)
  have := h.ok.fact
  refine ⟨fun t ht => (focal_ok h hy sa (hf t ht)).1, ?_⟩
  simp only [focal_apply]
  by_cases e : Ev (g.shelf = .logic)
  swap
  · exact Regular.zero.congr (fun _ _ => (ev_not.mpr e).mono fun n => by rw [ite_eq_right n]; rfl)
  have m := term h j
  have z := path i h.alive ((zone_iff h hy.zero _).mp hz) _ m
  refine Regular.pi fun p => ?_
  refine Regular.congr (z := fun t =>
    ∑ s ∈ ix, amp g i j s y * syn (gateH g i) (f t i ⟨g, j⟩ (p, s)) ((inFace g i j).phase y)) ?_
    (fun _ _ => e.mono fun e => by rw [ite_eq_left e, core_split])
  refine ⟨0+a+0, sa.map (fun x => 0+x+0), .sum ?_ (by simp only [Real.rpow_zero]; exact ix_fee)⟩
  intro s hs
  have hm := mem_chan p hs
  have w : BandPath a (fun t => f t i ⟨g, j⟩ (p, s)) :=
    ⟨fun t ht => (hf t ht).get h.alive m _ hm, z _ hm⟩
  exact RegularAt.mul (.const (amp_ok ⟨h, e⟩ hy (ix_std.of_mem_fs hs)).2.val) (w.syn sa _ _)

end

/-! ## Microlocal bound on presentation -/

section
open scoped Ultra.ShowStd
variable [Scale]

public lemma charge_add {E : Type} [NormedAddCommGroup E] {x y z : Hy E} {p : Hy ℝ}
    (h : ‖x-y‖ ≲[sub] p) (g : ‖y-z‖ ≲[sub] p) :
    ‖x-z‖ ≲[sub] p :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (by intro; simpa only [← dist_eq_norm] using dist_triangle x y z))) (h.add g)

variable {h : Hy ℝ} {f : Hy Face} {b : Hy Beam} {p r : Hy ℝ}

/-- Identify the narrow carrier even when label frequency is slightly
offset. The remaining frequency error uses the spatial spot scale. -/
public lemma trace_carrier [Clock] [Drum] [NarrowAPI] (sf : SoftFace f)
    (wv : WaveOK h) (hx : InCh b.x) (hm : Mic σ0 f.center b.x)
    (hr : r ≲[sub] 1) (sp : Std YY p)
    (d : Narrow (fun y => Micro.cis (r * f.phase y / h)) b p) :
    ‖h • b.k - r • f.stamp.k‖ ≲[sub] hh ^ σ0 := by
  have := hx.ok.fact
  have d' : Narrow (fun y => Micro.cis ((r • f.phase) y / h) • (1:ℂ)) b p :=
    NarrowK.congr_ev d (.of_forall (funext (fun y => (mul_one _).symm)))
  apply charge_add (y := grad (r • f.phase) b.x)
  · refine (NarrowK.carrier (f := fun _ => (1:ℂ)) d' hx sp
      (.const 0) (by upar) (.const 0) wv.size ?_).trans (scaleOk.rpow_le ?_)
    · intro y hy
      obtain ⟨ty, lo⟩ := phase_basic sf (hm.zero.trans hy.zero)
      refine ⟨(ty.const_smul hr).mono_p (by upar), lo.const_smul hr, .const ?_⟩
      simp only [norm_one, Real.rpow_zero]; exact .rfl
    · rw [max_eq_left (by norm_num)]
      upar
  · refine Budget.Bound.trans ?_ (Budget.Bound.mul_left hr (slope_err sf.sharp hm))
    refine .of_abs_le ?_
    filter_upwards [(sf.phase.halo hm.tiny).1] with _ cd
    have g : grad (r • f.phase) b.x = r • f.slope b.x := by
      funext i
      unfold grad pd
      rw [fderiv_const_smul (cd.differentiableAt (by simp))]
      rfl
    rw [g, ← smul_sub, norm_smul, abs_mul, Real.norm_eq_abs, abs_abs, abs_mul]

def Aimed (f : Hy Face) (h : Hy ℝ) (b : Hy Beam) : Prop :=
  ‖h • b.k - f.stamp.k‖ ≲[sub] hh ^ e ∧
  dirErr b.k f.stamp.k ≲[sub] hh ^ (0.20 * σ0)

lemma finish [Fact Scale.Ok] (sf : SharpFace f) (wv : WaveOK h)
    (dr : r - 1 ≲[sub] hh ^ e)
    (d : ‖h • b.k - r • f.stamp.k‖ ≲[sub] hh ^ σ0) :
    Aimed f h b := by
  have sm : hh ^ e ≺[sub] 1 := by
    simpa using (scaleOk.rpow_lt_rpow (a := e) (by upar) (.const 0)).mpr (by upar)
  have lt : Ev (|r-1| < 0.5) := by ugrow [dr, sm]
  have rp : Ev (0.5 < r) := lt.mono fun z => by rw [abs_lt] at z; linarith only [z.1]
  have sz : ‖f.stamp.k‖ ≐[yc] 1 := slope_size sf (.refl _)
  constructor
  · refine charge_add (d.trans (scaleOk.rpow_le (by upar))) ?_
    have v (r : ℝ) (x : V 4) : r • x - x = (r-1) • x := by rw [sub_smul, one_smul]
    simp only [v, norm_smul, Real.norm_eq_abs]
    ugrow [dr, sz, level_le_sub]
  · have di : Ev (|dirErr b.k f.stamp.k * (r * ‖f.stamp.k‖)| ≤
        2 * ‖h • b.k - r • f.stamp.k‖) := by
      filter_upwards [wv.pos, rp] with _ hp q
      have r0 : 0 < r := lt_trans (by norm_num) q
      rw [← dirErr_smul hp, dirErr_symm, ← dirErr_smul r0,
        ← Real.norm_of_nonneg r0.le, ← norm_smul]
      rw [Real.norm_of_nonneg r0.le, norm_sub_rev,
        abs_of_nonneg (mul_nonneg (dirErr_nonneg ..) (norm_nonneg _))]
      exact dirErr_le ..
    refine Budget.Bound.trans ?_ (scaleOk.rpow_le (show Ev (0.20 * σ0 ≤ σ0) from by upar))
    ugrow [sz, level_le_sub, di, d, rp]

lemma phase_small (sf : SharpFace f) {x : Hy (V 4)} (hx : Mic 0 f.center x) :
    Mic 0 (0 : Hy (V 1)) (fun _ => f.phase x) := by
  have v : Mic 0 (0 : Hy ℝ) (f.phase x) := by
    have z : Mic 0 (0 : Hy ℝ) (f.phase f.center) :=
      .of_zero (by simp only [sub_zero, Real.norm_eq_abs]; ugrow [sf.phase_center])
    exact z.trans (hx.smaller (halo_lipschitz
      (fun _ e => (sf.phase.halo e).of_le (by upar))
      hx.tiny ((Mic.refl (p := 0) _).tiny)))
  refine v.smaller ?_
  simp only [sub_zero]
  exact .of_le (.of_forall (norm_nonneg _))
    (.of_forall ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl))

variable [Clock] [Drum] [NarrowAPI] [BoxChartAPI] [FocusTheory] [SpecTheory]

lemma voice_aim {g : Hy Spec1} {a : Hy ℝ} (sf : SoftFace f)
    (wv : WaveOK h) (hx : InCh b.x) (hm : Mic σ0 f.center b.x)
    (sa : Std YY a) (hg : Band a g) (sp : Std YY p)
    (d : Narrow (syn h g ∘ f.phase) b p) :
    Aimed f h b := by
  have := hx.ok.fact
  let v : Hy (V 4 → V 1) := fun z _ => f.phase z
  let w : Hy (V 1 → ℂ) := fun z => syn h g (z 0)
  have c : MicCont (1/3) v b.x := fun _ hy =>
    (sf.phase.halo (hm.zero.trans hy.zero).tiny).1.mono
      (fun cd => continuousAt_pi.mpr (fun _ => cd.continuousAt))
  have t : MicTyped 0 1 w 0 := ⟨a, sa, fun _ _ =>
    (syn_typed hg sa wv _).comp_centered (Typed.id_sub.apply 0)⟩
  have dd : Found (1/3) (fun y => w (pulled b.x v y)) 0 b.k p := d
  obtain ⟨l, q, sq, here, there⟩ := dd.of_comp scaleOk (.const _) (by upar) sp (.const _)
    (by upar) (.const _) t (c.pull hx) (fun _ hy =>
      phase_small sf.sharp (hm.zero.trans (fromBox.mic hx hy).zero))
  have there' : Narrow (fun z => Micro.cis (l ⬝ᵥ v z)) b (p + ↑(1:ℕ) * max 0 1 - q) := there
  have debt := syn_freq hg sa wv sq here
  refine finish sf.sharp wv debt (trace_carrier sf wv hx hm ?_
    (by show_std [sp, sq]) (NarrowK.congr_ev there' ?_))
  · have u : hh ^ e ≲[sub] 1 := by
      simpa using scaleOk.rpow_le (show Ev (0 ≤ e) from by upar)
    have eq : Ev (h * l 0 = (h * l 0 - 1) + 1) := .of_forall (sub_add_cancel ..).symm
    ugrow [eq, debt, u]
  · filter_upwards [wv.pos] with _ hp
    funext z
    dsimp only [v]
    rw [dotProduct, Fin.sum_univ_one, mul_assoc, mul_div_cancel_left₀ _ hp.ne']

end

variable [Device] [Built] [Annual] [Ribbons]
variable [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK] [StampOK]
variable [Drum] [BoxChartAPI] [FocusTheory] [NarrowAPI] [DeviceOK] [SpecTheory]

lemma lit [Scale] {a : Hy ℝ} (sa : Std YY a) {f : Hy Arr} (hf : ArrBall a f)
    {g : Hy Gate} {i : Hy ℤ} (h : Stamp g i) (j : Fin 4) :
    Lit g i j (lift f j) := by
  intro b hm p sp d
  have := h.ok.fact
  have hx := h.ch.mic hm
  have both : Ev (g.shelf = .logic) ∧ Mic σ0 (mark g i) b.x := by
    by_contra bad
    refine not_narrowK_zero scaleOk (NarrowK.congr d hx (fun y my => ?_))
    by_contra nz
    have t := lit_stamp sa hf h (hm.zero.trans my.zero) (ev_not.mpr nz)
    exact bad ⟨t.1, t.2.trans (my.symm.mono (by upar))⟩
  refine ⟨both.2, ?_⟩
  have hg : StampOn .logic g i := ⟨h, both.1⟩
  obtain ⟨l, dl⟩ := (narrowK_pi_iff scaleOk).mp d
  let β : Hy (Multiset (Fin 3) → V 4 → ℂ) := fun s y =>
    (stampCut σ0 g i y : ℂ) * amp g i j s y
  let v : Hy (Multiset (Fin 3) → V 4 → ℂ) := fun s =>
    syn (gateH g i) (f i ⟨g, j⟩ (l, s)) ∘ (inFace g i j).phase
  have sum : Narrow (fun y => ∑ s ∈ ix, β s y • v s y) b p := by
    refine dl.congr hx fun y my => ?_
    filter_upwards [lift_eq sa hf hg (hm.zero.trans my.zero) j] with _ eq
    rw [eq, render_apply, port_apply, Pi.smul_apply, Complex.real_smul, core_split]
    simp only [Finset.mul_sum, β, v, Function.comp_apply, smul_eq_mul, mul_assoc]
  obtain ⟨s, hs, ds⟩ := NarrowK.of_sum_small
    (f := fun s y => β s y • v s y) sum scaleOk ix_fee
  have bg := hf.get h.alive (term h j) _ (mem_chan l hs)
  have t : MicTyped (1/3) 1 (v s) b.x :=
    ⟨a, sa, fun _ my => (voice h (hm.zero.trans my.zero) sa bg).2⟩
  have dv : Narrow (v s) b (p - 0) := by
    refine ds.of_smul_slow hx sp (.const _) (fun y my => ?_) (t.mod scaleOk)
    have u := (h.cut (p := σ0) (by upar) y).map Complex.ofRealCLM
    have z := (amp_ok (j := j) hg (both.2.trans (my.mono (by upar))) (ix_std.of_mem_fs hs)).2
    exact ((u.mono_p (by upar)).mul z).congr_cost (.of_forall (add_zero _))
  exact voice_aim (in_soft h j) (gate_wave h) hx (center_mic h both.2 j)
    sa bg (sp.map (· - 0)) dv

public theorem makeLiftAPI : LiftAPI where
  lift_ball := by intro _ sa _ hf; exact lift_ball sa hf
  lift_eq := by intro _ _ sa _ hf _ _ h _ hx; exact lift_eq sa hf h hx
  lit := lit

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.makeLiftAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
