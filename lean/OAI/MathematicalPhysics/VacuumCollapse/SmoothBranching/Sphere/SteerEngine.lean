module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SmoothGas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonParameter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Build
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SteerMotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Boxes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Probe.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Extensions.ContDiffAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts

/-!
# Completing the steering theorem (SB Ab, Xb3)

The engine is `Steer.System` with `eqn` the Euler equation (Einstein = Gas),
keeping brightness as a signed variable. Here we verify its hypotheses
(`Smooth`, `Cover`). For cover, we obtain local correctors by applying
the Render gas retraction at a **single CSS seed**. We use not just the
projection but its fake correction, smooth jointly in the state and
a residual slot.

We first bridge the two regularity notions: joint (parameters + evaluation
point) vs gauge-smooth maps between field spaces in C^k norms.

Finally we supply the tangent generators ("tickets") of both types
using the linear solver and probes; apply the layer rank lemma; and
conclude by the construction of `Steer.Build`. All regularity
requirements are taken care of here.

* `smoothGas`: joint smoothness of gas stress and its linearization
* `makeAPI`: the steering theorem
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Render Render.Gas Gauge

/-! ## Joint vs cube smooth regularity -/

section
open Gauge.Extensions

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n l k d j : ℕ} {p : P}

lemma RegAt.smoothNear {f : P → V n → E} (h : RegAt j f p) (hj : k+d ≤ j) :
    ofNorm.SmoothNear (cdGauge k) d f p := by
  have H : ContDiffAt ℝ d (fun q => Cyc.lift 1 k (f q)) p :=
    Cyc.cd_lift Nat.one_pos (h.prop.mono fun _ h => ⟨(h.2.loops 1).echo, h.1⟩)
      (fun _ => (h.of_le hj).smooth)
  have H' : ofNorm.SmoothNear ofNorm d (fun q => Cyc.lift 1 k (f q)) p := H.smoothNear
  refine (H'.map (cdGauge_valid _) Cyc.valₗ ⟨1, zero_le_one, ?_⟩).congr ?_
  · intro x _ hx
    rw [one_mul, Cyc.valₗ_apply]
    exact x.norm_le.mp hx
  · rw [around_ofNorm]
    exact (h.of_le (Nat.le_trans (Nat.le_add_right k d) hj)).eventually.mono
      fun _ h => (Cyc.valₗ_apply _).trans (Cyc.val_lift Nat.one_pos (h.css.loops 1).echo h.isCd)

lemma RegAt.of_smoothNear {f : P → V n → E} (h : ofNorm.SmoothNear (cdGauge k) d f p)
    (hc : ∀ᶠ q in 𝓝 p, IsCSS (f q)) (hj : j ≤ k) (hd : j < d) : RegAt j f p := by
  let g := fun q => Cyc.lift 1 k (f q)
  have near := h.eventually
  rw [around_ofNorm] at near
  have eq : ∀ᶠ q in 𝓝 p, (g q).val = f q := by
    filter_upwards [near, hc] with q h hq
    exact Cyc.val_lift Nat.one_pos (hq.loops 1).echo (CdBall.isCd h.apply_mem.choose_spec)
  have H : ofNorm.SmoothNear ofNorm d g p := by
    refine h.lift ofNorm_valid Cyc.valₗ (fun A => ⟨A, fun y _ => ?_⟩) ?_
    · rw [Cyc.valₗ_apply]
      exact y.norm_le.mpr
    rw [around_ofNorm]
    exact eq.mono fun q hq => ⟨⟨‖g q‖, le_rfl⟩, (Cyc.valₗ_apply _).trans hq⟩
  refine ⟨fun {x} hx => ?_, (eq.and hc).mono fun q ⟨he, hc⟩ =>
    ⟨he ▸ (g q).at_zero, hc⟩⟩
  exact (((Cyc.joint (g p) hx).of_le (by exact_mod_cast hj)).comp (p, x)
    (((H.contDiffAt hd).comp _ contDiffAt_fst).prodMk contDiffAt_snd)).congr_of_eventuallyEq
      ((continuousAt_fst.eventually eq).mono fun z hz => congrFun hz.symm z.2)

lemma PhaseAt.smoothNear {f : P → Gas.Phase n} (h : PhaseAt l j f p)
    (hl : l ≠ 0) (hj : k+d ≤ j) :
    ofNorm.SmoothNear (phaseGauge l k) d f p := by
  obtain ⟨C, hC, H⟩ := unpack_bound n k l hl
  refine (((h.pack hl).smoothNear hj).map phaseGauge_valid (unpack l)
    ⟨C, hC.le, fun _ _ => H⟩).congr ?_
  rw [around_ofNorm]
  exact (h.eventually hl).mono fun _ h => h.unpack_pack

lemma PhaseAt.of_smoothNear {f : P → Gas.Phase n} (h : ofNorm.SmoothNear (phaseGauge l k) d f p)
    (hc : ∀ᶠ q in 𝓝 p, IsCSS (f q)) (hl : l ≠ 0) (hj : j ≤ k) (hd : j < d) :
    PhaseAt l j f p := by
  obtain ⟨C, hC, H⟩ := pack_bound n k l hl
  have h₁ := h.map (cdGauge_valid _) pack ⟨C, hC.le, fun _ _ => H⟩
  have h₂ : ∀ᶠ q in 𝓝 p, IsCSS (pack (f q)) :=
    hc.mono fun _ h _ ha => by rw [← pack_dilate ha, h _ ha]
  refine ((RegAt.of_smoothNear h₁ h₂ hj hd).unpack hl).congr ?_
  have near := h.eventually
  rw [around_ofNorm] at near
  filter_upwards [near] with q h
  have ph := PhaseBall.isPhase h.apply_mem.choose_spec
  exact (Gas.unpack_pack ph.at_zero ph.profile).symm

lemma SeedAt.smoothNear {f : P → Seed} (h : SeedAt l j f p)
    (hl : l ≠ 0) (hj : k+d ≤ j) :
    ofNorm.SmoothNear (srcG l k) d f p :=
  (h.fst.smoothNear hj).pair (h.snd.smoothNear hl hj)

lemma RegAt.cssNear {f : P → V n → E} (h : RegAt j f p) (hj : k+d ≤ j) :
    ofNorm.SmoothNear (cssG (cdGauge k)) d f p :=
  (h.smoothNear hj).pullOn (cssG_valid (cdGauge_valid _)) (by
    rw [around_ofNorm]
    exact h.eventually.mono fun _ e => e.css)

variable {α : ℝ} {f : P → Seed}

lemma SeedAt.cssNear (h : SeedAt 1 j f p) (hj : k+d ≤ j) :
    ofNorm.SmoothNear (cssG (seedC (gasMode α) k)) d f p := by
  rw [gas_seedC]
  refine (h.smoothNear one_ne_zero hj).pullOn (cssG_valid srcG_valid) ?_
  rw [around_ofNorm]
  exact (h.eventually one_ne_zero).mono fun _ e => e.css

lemma SeedAt.of_cssNear
    (h : ofNorm.SmoothNear (cssG (seedC (gasMode α) k)) d f p)
    (hj : j ≤ k) (hd : j < d) : SeedAt 1 j f p := by
  rw [gas_seedC] at h
  have a : ofNorm.SmoothNear (srcG 1 k) d f p :=
    h.change_tgt srcG_valid ⟨1, zero_le_one, fun _ _ e => by rw [one_mul]; exact e.2⟩
  have c : ∀ᶠ q in 𝓝 p, IsCSS (f q) := by
    rw [← around_ofNorm]
    exact h.eventually.mono fun _ e => (mem_cssG.mp e.apply_mem).1
  exact ⟨RegAt.of_smoothNear (a.fst (cdGauge_valid _)) (c.mono fun _ e => e.fst) hj hd,
    PhaseAt.of_smoothNear (a.snd phaseGauge_valid) (c.mono fun _ e => e.snd) one_ne_zero hj hd⟩

end

open Damping

section SmoothGas

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n k : ℕ} {x y : P → Seed} {p : P}

lemma SeedAt.law [CoreAPI] (hx : SeedAt 2 n x p) (hg : Gentle n (x p).1) (hn : 8 ≤ n) :
    ∀ᶠ q in 𝓝 p, OutputLaw n 2 (x q) := by
  have hx := hx.of_le hn
  have hs := sound_of_echo hn Nat.one_pos (hx.fst.css.loops 1).echo
    (by simpa using hx.fst.isCd) hg
  obtain ⟨r, hr, H⟩ := hs.near
  filter_upwards [hx.eventually (by decide), hx.fst.tendsto r hr] with q h hq
  exact (H _ hq).law₂ (h.snd.mem (by decide))

lemma both [CoreAPI] [BoxAPI] [TransferAPI]
    (hx : SeedAt 2 n x p) (hy : SeedAt 2 n y p) (hg : Gentle n (x p).1)
    (hn : k + (k+1) + 8 + (k+1) ≤ n) :
    RegAt k (fun p => (output 2 (x p)).2) p ∧
      RegAt k (fun p => (dOutput 2 (x p) (y p)).2) p := by
  have h₁ := hx.smoothNear (by decide) hn
  have h₂ := hy.smoothNear (by decide) hn
  have sm := Anchor.smooth (Anchor.of_echo Nat.one_pos (hx.fst.css.loops 1).echo hg)
    (.inr rfl) h₁.apply_mem (by omega) le_rfl
  have law := hx.law hg (by omega)
  constructor
  · refine .of_smoothNear ((sm.output.comp h₁ (by omega)).snd (cdGauge_valid _))
      ?_ le_rfl (by omega)
    filter_upwards [law, hx.eventually (by decide)] with q law hx
    apply IsCSS.snd
    intro a ha
    rw [law.dilate_output ha, hx.css _ ha]
  · have h := (sm.linear h₂.apply_mem).comp (f := fun q => (x q, y q)) (h₁.pair h₂) (by omega)
    refine .of_smoothNear (h.snd (cdGauge_valid _)) ?_ le_rfl (by omega)
    filter_upwards [law, hx.eventually (by decide), hy.eventually (by decide)] with q law hx hy
    apply IsCSS.snd
    intro a ha
    rw [law.dilate_dOutput ha ((hy.of_le (by omega)).src_mem (by decide)),
      hx.css _ ha, hy.css _ ha]

public theorem smoothGas [CoreAPI] [BoxAPI] [TransferAPI] : SmoothGas where
  exists_order k := ⟨k + (k+1) + 8 + (k+1), by omega, {
    stress hx hg := (both hx hx hg le_rfl).1
    dStress hx hy hg := (both hx hy hg le_rfl).2
  }⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.smoothGas

end SmoothGas

namespace Steer

variable {δ ε : ℝ} {n k l d j : ℕ} {W : Stage.Show δ ε n}

lemma baseAt (W : Stage.Show δ ε n) (a) :
    SeedAt 1 n (engine W).base a :=
  (W.seedAt (W.allowed a)).comp (m := fun b => (b, 0))
    (contDiffAt_id.prodMk contDiffAt_const)

namespace Motor

/-- A renderer projection near seed b provides a correction in the steering engine. -/
lemma via {α : ℝ} {base : ℝ → Seed} {b : ℝ} {π : Seed → Seed} {fake : Seed × Tensor → Seed}
    (hd : k+1 < d) (hj : k+1 ≤ j - loss d) (hl : j+d ≤ l)
    (near : ∀ᶠ y in (seedC (gasMode α) j).around ((motor α base).base b),
      IsCSS y → GasRetracts α 1 d j π fake y) :
    (motor α base).ViaFake k l b (fun y => π y - y) (fun y r => fake (y, r)) := by
  intro P _ _ _ p x r hx hb hr h0
  have e := (hx.of_le (show j ≤ l by omega)).seed_tendsto (α := α)
  rw [hb] at e
  have good := ((e.around.eventually near).and (hx.eventually one_ne_zero)).mono
    fun q ⟨H, h⟩ => H h.css
  constructor
  · have sm := good.self_of_nhds.fake_smooth
    rw [← h0] at sm
    exact .of_cssNear (sm.comp (f := fun q => (x q, r q))
      ((hx.cssNear hl).pair (hr.cssNear (by omega))) (by omega)) hj hd
  · filter_upwards [good, hr.eventually] with q g h
    rw [solves, solves]
    refine ⟨g.fake_zero, fun h => sub_eq_zero.mpr (g.fixes h), fun he => ⟨?_, ?_⟩⟩
    · have cap : Cap α (stressOp (x q) - r q) :=
        fun _ ha => sub_eq_zero.mpr (by unfold stressOp; exact he ha)
      rw [g.fake_eq (h.isCd.of_le (by simp)) cap, add_sub_cancel_left]
    · rw [add_sub_cancel]
      exact g.reg.exactSeed

lemma pay_cover [RetractAPI] : Pay System.Cover := by
  intro k
  let d := k + 2
  let j := max coreLevel d + loss d
  have hj : coreLevel + loss d ≤ j := Nat.add_le_add_right (le_max_left ..) _
  have hd : k+1 < d := by omega
  have cost : k+1 ≤ j - loss d := by omega
  let l := max (gasBudget j) (j + d)
  refine ⟨l, by omega, ?_⟩
  intro n α base hn hw
  refine ⟨by omega, fun a => ?_⟩
  let s := seedC (gasMode α) j
  have hs : s.Valid := seedC_solid.valid
  have ha := (hw.baseAt a).of_le (show j ≤ n by omega)
  obtain ⟨r, hr, π, F, H⟩ := RetractAPI.gas (α := α) (hw.reg a).hα Nat.one_pos
    (by omega) hj (hs.compact_singleton ha.seed_mem)
    (by rintro _ rfl; exact ha.css) (by rintro _ rfl; exact hw.reg a)
    (by rintro _ rfl; exact (hw.gentle a).of_le (by omega))
  have near : ∀ᶠ y in s.around ((motor α base).base a),
      IsCSS y → GasRetracts α 1 d j π F y :=
    (hs.around_ball hr).mono fun _ h css => H _ css ⟨_, rfl, h⟩
  exact ⟨fun y => π y - y,
    (ha.seed_tendsto.around.eventually (hs.around_around near)).mono fun _ e =>
      System.ViaFake.can (F := fun y r => F (y, r)) (via (l := l) hd cost (by omega) e)⟩

section Gravity

open EAlg WJ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {g : P → Tensor}

lemma pd_joint (i) {x}
    (h : ContDiffAt ℝ (k+1 : ℕ) (Function.uncurry g) (p, x)) :
    ContDiffAt ℝ k (Function.uncurry fun b => pd i (g b)) (p, x) := by
  have h' : ContDiffAt ℝ (k+1 : ℕ)
      (Function.uncurry fun z : P × V 4 => g z.1) ((p, x), x) :=
    h.comp (f := fun z => (z.1.1, z.2)) ((p, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h'.fderiv contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma reg_grav (h : RegAt (k+2) g p) (hg : Good (g p)) :
    RegAt k (grav ∘ g) p where
  prop := h.prop.mono fun _ e => ⟨grav_at_zero _, fun a ha => by
    rw [Function.comp_apply, ← grav_dilate ha, e.2 a ha]⟩
  smooth {x} hx := by
    have hj : ContDiffAt ℝ k (fun z : P × V 4 => j2 (g z.1) z.2) (p, x) :=
      (((h.of_le (Nat.le_add_right k 2)).smooth hx).prodMk
        (contDiffAt_pi.mpr fun i => pd_joint i ((h.of_le (by omega)).smooth hx))).prodMk
          (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
            pd_joint i (pd_joint j (h.smooth hx)))
    have hr : ContDiffAt ℝ k (fun z : P × V 4 => rad z.2) (p, x) :=
      (contDiffAt_rad hx).comp (g := rad) _ contDiffAt_snd
    exact ((hr.pow 2).smul
      (ein_cd (contDiffAt_const (c := 0)) hj (det_ne_of_good hg hx))).congr_of_eventuallyEq
        ((continuousAt_snd.eventually (eventually_ne_nhds hx)).mono fun _ hz =>
          grav_physical hz _)

end Gravity

theorem pay_smooth [SmoothGas] : Pay System.Smooth := by
  intro k
  obtain ⟨l, hl, h⟩ := SmoothGas.exists_order (k+2)
  refine ⟨l+2, by omega, ?_⟩
  intro n α base hn hw
  refine ⟨by omega, ?_⟩
  intro P _ _ _ a p y hy hb
  have hg : Gentle l (y p).1 := hb.symm ▸ (hw.gentle a).of_le (by omega)
  exact (reg_grav (hy.fst.of_le (by omega)) hg.base.good).sub (h.stress (hy.of_le (by omega)) hg)

theorem pay_step [SmoothGas] [RetractAPI] : Pay System.Step := by
  intro k
  obtain ⟨i, hi, ci⟩ := pay_cover k
  obtain ⟨j, hj, sj⟩ := pay_smooth i
  obtain ⟨l, hl, cl⟩ := pay_cover j
  obtain ⟨m, hm, sm⟩ := pay_smooth l
  exact ⟨m, by omega, fun hn hw =>
    ⟨l, ⟨i, j, ci (by omega) hw, sj (by omega) hw, cl (by omega) hw⟩, sm hn hw⟩⟩

end Motor

/-! ## Turning a tangent into an admissible direction -/

lemma grav_line {g h : Tensor} (hg : IsCd 2 g) (hh : IsCd 2 h) (good : Good g)
    {x} (hx : x ≠ 0) :
    HasDerivAt (fun r : ℝ => grav (g + r • h) x) (gravLin g h x) 0 := by
  have H : HasDerivAt (fun r : ℝ => rj2 (g + r • h) x) (rj2 h x) 0 := by
    simp_rw [rj2_linear.add hg (hh.const_smul _), rj2_linear.smul, Pi.add_apply, Pi.smul_apply]
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (rj2 h x)).const_add (rj2 g x)
  simpa only [zero_smul, add_zero] using
    grav_deriv hx (det_ne_of_good (by simpa using good) hx) H

lemma equation_line [CoreAPI] {s t : ℝ → Seed} {f : ℝ → Launch} {a : ℝ}
    (hs : SeedAt 1 8 s a) (ht : SeedAt 1 8 t a) (hf : PhaseAt 2 8 f a)
    (hg : Gentle 8 (s a).1) {x} (hx : x ≠ 0) :
    HasDerivAt (fun r : ℝ => equation (lit (s a) + r • bend (s a) (t a) (f a)) x)
      ((stressLin (s a) (t a) - stressField (s a).1 (f a)) x) 0 := by
  have law := (hs.lit.law hg le_rfl).self_of_nhds
  let b := bend (s a) (t a) (f a)
  let b₁ := bend (s a) (t a) 0
  have e : b = b₁ + (0, f a) := by simp [b, b₁, bend]
  have split : (dOutput 2 (lit (s a)) b).2 =
      dStressSeed (s a) (t a) + stressField (s a).1 (f a) := by
    have l : (srcG 2 8).mem b₁ := (hs.bend ht .zero).src_mem (by decide)
    rw [e, law.add l ((SeedAt.pair (f := fun _ => 0) .zero hf).src_mem (by decide)),
      dOutput_two, dOutput_two]
    simp only [Prod.snd_add, dStress_zero_metric, b₁, bend, add_zero]
    rfl
  rw [stressLin, sub_sub, ← split]
  exact (grav_line (hs.fst.isCd.of_le (by decide)) (ht.fst.isCd.of_le (by decide))
    hg.base.good hx).sub (law.deriv_snd ((hs.bend ht hf).src_mem (by decide)) x)

public theorem motorAPI [CoreAPI] [SmoothGas] [RetractAPI] : Motor.API where
  smooth := Motor.pay_smooth
  step := Motor.pay_step
  line := equation_line

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Steer.motorAPI

/-! ## Labelled disjoint probe energies

We use a lacunary sequence of probe widths. Its two colors can each supply
the rank test, even if finitely many terms are discarded. This allows both
the greedy choice of basis and the parameter glue step of `Build`, without
overlapping root slots.
-/

def number (s : Slot) := 2*s.2 + s.1.toNat
def width (s : Slot) : ℝ := (1/2)^number s
def interval (s : Slot) := Icc (width s ^ 10) (2*width s ^ 10)

lemma small_width (c : Bool) :
    Tendsto (fun n : ℕ => width (c, n)) atTop (𝓝[>] 0) := by
  have hn : Tendsto (fun n => number (c, n)) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+_ by omega) tendsto_id
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hn)
    (.of_forall fun _ => pow_pos (by norm_num : (0:ℝ) < 1/2) _)

lemma unique_slot {x : ℝ} {s t : Slot} (hs : x ∈ interval s) (ht : x ∈ interval t) : s = t := by
  have le {a b : Slot} (ha : x ∈ interval a) (hb : x ∈ interval b) : number b ≤ number a := by
    by_contra! h
    have he : width b ≤ width a * (1/2) := by
      rw [width, width, ←pow_succ]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    have p (i : Slot) : 0 < width i := pow_pos (by norm_num) _
    have hp := pow_le_pow_left₀ (p b).le he 10
    rw [mul_pow] at hp
    linarith only [ha.1, hb.2, hp, pow_pos (p a) 10]
  have hn := le_antisymm (le hs ht) (le ht hs)
  rcases s with ⟨_ | _, i⟩ <;> rcases t with ⟨_ | _, j⟩ <;> simp [number] at hn ⊢ <;> omega

def tag (S : Stage) (x v : V 3) : Option Slot := by
  classical
  exact if h : Linear.ProbeArea S x v ∧ ∃ s, Probe.energy S x v ∈ interval s
    then some h.2.choose else none

lemma tag_some {S : Stage} {x v : V 3} {s : Slot}
    (h : Linear.ProbeArea S x v ∧ Probe.energy S x v ∈ interval s) :
    tag S x v = some s := by
  unfold tag
  split
  next hh => exact congrArg some (unique_slot hh.2.choose_spec h.2)
  next hh => exact (hh ⟨h.1, s, h.2⟩).elim

/-! ## The booth of available tickets -/

structure Desk (W : Stage.Show δ ε n) where
  /-- Level for ticket membership. -/
  level : ℕ
  smooth : (engine W).Smooth 8 level
  good : Excellent W
  inp : ℕ
  out : ℕ
  order : level ≤ out
  high : out ≤ n
  solver : Linear.TangentSolver out inp (fun a => W.stage a 0)
  pack : Probe.Packed inp (fun a => W.stage a 0)
  in_high : out ≤ inp

namespace Desk
open SmoothBranching.Extensions

variable (D : Desk W) {a : ℝ}

include D in
lemma area {a x v} (hl : tag (W.stage a 0) x v ≠ none) :
    Linear.ProbeArea (W.stage a 0) x v ∧ ((engine W).base a).2 x v = 0 := by
  unfold tag at hl
  split at hl
  next he => exact ⟨he.1, D.pack.quiet _ _ _ he.1⟩
  · contradiction

abbrev Static (t : Seed) :=
  SeedAt 1 D.level (fun _ => t) (0 : ℝ × ℝ)

lemma level_le : D.level ≤ n := D.order.trans D.high

structure Ticket (a : ℝ) (t : Seed) (f : Launch) (i e : Datum) : Prop where
  reg : D.Static t
  reg_f : PhaseAt 2 D.level (fun _ => f) (0 : ℝ × ℝ)
  admits : (engine W).Admits ((engine W).base a) t f
  i : framed (atI (W.stage a 0) t) = i
  e : framed (atE (W.stage a 0) t) = e
  slots {x v} : tag (W.stage a 0) x v ≠ none → t.2 x v = 0

def view (m : Meter) (c : Ch) (t : Seed) : Datum :=
  framed (m.read (back c t.1))

lemma view_smul (m : Meter) (c : Ch) (t : Seed) (r : ℝ) :
    view m c (r • t) = r • view m c t := by
  unfold view
  rw [Prod.smul_fst, back_smul, ← framed_smul]
  exact congrArg framed (funext fun _ => m.read_smul ..)

lemma view_zero (m : Meter) (c : Ch) : view m c 0 = 0 := by
  simpa only [zero_smul] using view_smul m c 0 0

lemma view_add {m : ℝ → Meter} (hr : Meter.Ready n m a) {t u : Seed}
    (ht : D.Static t) (hu : D.Static u) (c : Ch) :
    view (m a) c (t+u) = view (m a) c t + view (m a) c u := by
  have rd {t} (ht : D.Static t) : (m a).Readable (back c t.1) :=
    ((hr.of_le D.level_le).comp (b := (0 : ℝ × ℝ))
      (a := fun _ => a) contDiffAt_const).readable
        (chamberAt_back (f := fun _ : ℝ × ℝ => t.1) (fun _ => ht.fst.smooth) c)
        ((by decide : 1 ≤ 8).trans D.smooth.le)
  unfold view
  rw [Prod.fst_add, back_add, ← framed_add]
  exact congrArg framed (funext fun _ => Meter.read_add (rd ht) (rd hu) _)

lemma meterI_ready (W : Stage.Show δ ε n) (a) :
    Meter.Ready n (fun a => meterI (W.stage a 0)) a :=
  (readyI (W.smooth_zero a).toSoftAt (W.valid_zero a).toDry).of_le (by omega)

lemma meterE_ready (W : Stage.Show δ ε n) (a) :
    Meter.Ready n (fun a => meterE (W.stage a 0)) a :=
  (readyE (W.smooth_zero a).toSoftAt (W.valid_zero a).toDry).of_le (by omega)

def booth : Booth where
  ticket := D.Ticket
  zero a := ⟨.zero, .zero, System.Admits.zero _,
    view_zero (meterI _) .i, view_zero (meterE _) .e, fun _ => rfl⟩
  smul r h := {
    reg := h.reg.smul contDiffAt_const
    reg_f := h.reg_f.smul contDiffAt_const
    admits := h.admits.smul r
    i := h.i ▸ view_smul (meterI _) .i _ r
    e := h.e ▸ view_smul (meterE _) .e _ r
    slots hl := by rw [Prod.smul_snd, Pi.smul_apply, Pi.smul_apply, h.slots hl, smul_zero]
  }
  add h g := {
    reg := h.reg.add g.reg
    reg_f := h.reg_f.add g.reg_f
    admits := D.smooth.add_admits
      (((baseAt W _).of_le D.level_le).comp contDiffAt_const)
      h.reg g.reg h.reg_f g.reg_f h.admits g.admits
    i := h.i ▸ g.i ▸ D.view_add (meterI_ready W _) h.reg g.reg .i
    e := h.e ▸ g.e ▸ D.view_add (meterE_ready W _) h.reg g.reg .e
    slots hl := by
      rw [Prod.snd_add, Pi.add_apply, Pi.add_apply, h.slots hl, g.slots hl, add_zero]
  }
  label a := tag (W.stage a 0)

lemma accurate : Accurate W D.booth where
  admits h := h.admits
  slots h hl := ⟨(D.area hl).2, h.slots hl⟩
  i h ht _ hθ := framed_ext h.i hθ (Meter.dot_drift _ _ hθ _) (ht _ hθ)
  e h ht _ hθ := framed_ext h.e hθ (Meter.dot_drift _ _ hθ _) (ht _ hθ)

open Layer

/-! ## Matching meters with layer response -/

lemma view_cd {m : ℝ → Meter} (hr : Meter.Ready l m a) {t : ℝ → Seed}
    (h : SeedAt 1 l t a) (c : Ch) (g : SO) (hk : k+1 ≤ l) :
    ContDiffAt ℝ k (fun b => view (m b) c (t b) g) a := by
  have sm := hr.read
    (chamberAt_back (f := fun b => (t b).1) (fun _ => h.fst.smooth) c)
    (contDiffAt_const (c := SO.ang g)) hk
  exact sm.fst.prodMk (sm.snd.fst.prodMk (contDiffAt_const.matrix_mulVec sm.snd.snd))

lemma view_eq {m : Meter} {c : Ch} {t : Seed} (h : IsCd 1 t.1)
    {P : Panel} {a : ℝ × ℝ → ℝ} {f : Layer.Field} {μ : ℕ}
    (hp : ∀ g, P.RegularAt (μ+2 : ℕ) (0, m.x0) g)
    (hne : ∀ g, P.atFrame (0, m.x0) g ≠ 0)
    (ha : ContDiffAt ℝ (μ+2 : ℕ) a (0, m.x0)) (hpos : 0 < a (0, m.x0))
    (def_f : f = fun x g => (a (0, x))⁻¹ • P.read (met t.1) (0, x) g)
    (exp : ∀ᶠ x in 𝓝 m.x0, m.Express (back c t.1) x (f x))
    (zero : ∀ g, f m.x0 g 0 1 = 0) :
    view m c t = response f m.x0 := by
  funext g
  have hg := exp.self_of_nhds
  refine Prod.ext (hg.value_eq g) (Prod.ext ?_ (funext (hg.drift_eq g)))
  change m.slope _ _ m.x0 = dx f m.x0 g 0 0 / 2
  rw [Meter.slope, hg.radial_eq g, zero, mul_zero, add_zero]
  rw [((show (m.value (back c t.1) (SO.ang g)) =ᶠ[𝓝 m.x0] fun x => f x g 0 0 / 2 from
    exp.mono fun _ h => h.value_eq g).deriv_eq)]
  have cd : ContDiffAt ℝ 1 (fun x => f x g) m.x0 := by
    have hc : ContDiffAt ℝ 1 (met t.1) (P.atFrame (0, m.x0) g) :=
      EAlg.mat.contDiff.contDiffAt.comp _ (h.contDiffAt (hne g))
    have two : (1:ℕ∞ω)+1 ≤ (μ+2 : ℕ) := by exact_mod_cast (by omega : 1+1 ≤ μ+2)
    have h₁ := (((hp g).of_le two).read_iff _).mp hc
    have h₂ : ContDiffAt ℝ 1 (fun y => P.read (met t.1) y g) (0, m.x0) := by
      simpa only [Function.comp_def, head2_center4, tail2_center4, SO.r_zero, mul_one]
        using h₁.comp (0, m.x0) contDiff_center4.contDiffAt
    rw [def_f]
    exact (((ha.of_le (le_self_add.trans two)).inv hpos.ne').smul h₂).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have d := (cd.differentiableAt (by decide)).hasDerivAt
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp d 0) 0).div_const 2).deriv

open Linear

variable {m : ℕ}

def RI (W : Stage.Show δ ε n) (a : ℝ) (t : Seed) :=
  response (metricI (W.stage a 0) t.1) (W.stage a 0).c

def RE (W : Stage.Show δ ε n) (a : ℝ) (t : Seed) :=
  response (metricE (W.stage a 0) t.1) 0

lemma issue [CoreAPI] {t : ℝ → Seed} {f : ℝ → Launch}
    (ht : SeedAt 1 D.level t a) (hf : PhaseAt 2 D.level f a)
    (tan : Linear.Tangent (W.stage a 0) (t a) (f a))
    (zero : ∀ x v, ProbeArea (W.stage a 0) x v → (t a).2 x v = 0)
    (hi : AtMark m (metricI (W.stage a 0) (t a).1) (W.stage a 0).c)
    (he : AtMark m (metricE (W.stage a 0) (t a).1) 0) :
    D.Ticket a (t a) (f a) (RI W a (t a)) (RE W a (t a)) := by
  have h8 := D.smooth.le
  have cd := (ht.fst.isCd).of_le (show (1:ℕ∞ω) ≤ D.level by
    exact_mod_cast (show 1 ≤ D.level by omega))
  have hom : Homogeneous (t a).1 := fun _ hr => congrFun (ht.fst.css _ hr)
  have H := (W.valid_zero a).toSetUp
  refine ⟨ht.comp contDiffAt_const, hf.comp contDiffAt_const,
    fun x hx => ?_, ?_, ?_, fun hl => zero _ _ (D.area hl).1⟩
  · have le := h8.trans D.level_le
    have deriv := equation_line ((baseAt W a).of_le le) (ht.of_le h8) (hf.of_le h8)
      ((D.good.gentle a).of_le le) hx.1
    exact deriv.congr_deriv (tan x hx)
  · have p := H.double.c_lt
    exact view_eq (m := meterI _) (c := .i) cd (H.regularI p) (Stage.atFrameI_ne _ _)
      (H.aI_cd p) (H.aI_pos p) rfl (exprI H hom) (fun g => hi.2 g 0)
  · have p := edgeE H.toDry
    exact view_eq (m := meterE _) (c := .e) cd (H.regularE p) (Stage.atFrameE_ne _ _)
      (H.aE_cd p) (H.aE_pos p) rfl (exprE H hom) (fun g => he.2 g 0)

variable {Fd f : ℝ → Launch} {H : ℝ → Seed} {C r : ℝ}

lemma data [CoreAPI] (hk : k+1 ≤ D.out) (hf : PhaseAt 2 D.level f a)
    (h : Output D.out (fun a => W.stage a 0) a m C r Fd f H) :
    (∀ᶠ b in 𝓝 a,
      D.Ticket b (H b) (f b) (RI W b (H b)) (RE W b (H b)) ∧
      RI W b (H b) ∈ Steer.good m ∧ RE W b (H b) ∈ Steer.good m) ∧
    (∀ g, ContDiffAt ℝ k (fun b => RI W b (H b) g) a) ∧
    (∀ g, ContDiffAt ℝ k (fun b => RE W b (H b) g) a) := by
  have ticket : ∀ᶠ b in 𝓝 a, D.Ticket b (H b) (f b) (RI W b (H b)) (RE W b (H b)) := by
    filter_upwards [h.seedAt.eventually one_ne_zero, hf.eventually (by decide),
      h.tangent, h.area, h.markI, h.markE] with b reg hf tan area hi he
    exact D.issue (reg.of_le D.order) hf tan area hi he
  refine ⟨?_, fun g => ?_, fun g => ?_⟩
  · filter_upwards [ticket, h.markI, h.markE] with b t hi he
    exact ⟨t, mem_good.mpr ⟨hi.1, _, t.i⟩, mem_good.mpr ⟨he.1, _, t.e⟩⟩
  · exact (view_cd ((meterI_ready W a).of_le D.high) h.seedAt .i g hk).congr_of_eventuallyEq
      (ticket.mono fun _ t => congrFun t.i.symm g)
  · exact (view_cd ((meterE_ready W a).of_le D.high) h.seedAt .e g hk).congr_of_eventuallyEq
      (ticket.mono fun _ t => congrFun t.e.symm g)

lemma genI [CoreAPI] (hk : k+1 ≤ D.out)
    (inp : Input D.inp (fun a => W.stage a 0) a m Fd f)
    (h : Output D.out (fun a => W.stage a 0) a m C r Fd f H) :
    ∃ u : D.booth.Gen k m a f, u.v a = RI W a (H a) := by
  obtain ⟨near, si, se⟩ := D.data hk (inp.phaseD.of_le (D.order.trans D.in_high)) h
  exact ⟨⟨⟨H, _, h.seedAt.of_le (by omega), si, near.mono fun _ t => t.2.1⟩,
    _, near.mono (fun _ t => ⟨t.1, t.2.2⟩), se⟩, rfl⟩

lemma genE [CoreAPI] (hk : k+1 ≤ D.out)
    (early : ∀ᶠ b in 𝓝 a, EarlyI (W.stage b 0) (direct (W.stage b 0) (Fd b) 0) (W.stage b 0).c 0)
    (h : Output D.out (fun a => W.stage a 0) a m C r Fd 0 H) :
    ∃ u : Booth.SpanData k m a, D.booth.EGood u ∧ u.v a = RE W a (H a) := by
  obtain ⟨near, -, se⟩ := D.data hk .zero h
  refine ⟨⟨H, _, h.seedAt.of_le (by omega), se, near.mono fun _ t => t.2.2⟩, ?_, rfl⟩
  filter_upwards [near, h.quietI, early] with b t q e
  have zero : RI W b (H b) = 0 := q e
  exact zero ▸ t.1

/-! ## Span from the layer rank lemma -/

lemma thin {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t^19 ∈ Ioc 0 r := by
  have hh : ContinuousWithinAt (fun t : ℝ => t^19) (Ioi 0) 0 :=
    (continuous_id.pow 19).continuousWithinAt
  have hl : (0:ℝ)^19 < r := by simpa
  filter_upwards [eventually_mem_nhdsWithin, hh.eventually (ge_mem_nhds hl)] with t ht h
  exact ⟨pow_pos ht _, h⟩

variable [CoreAPI] [RankAPI]

lemma span_E (hk : k+1 ≤ D.out) : D.booth.ESpan k := by
  intro a m M hm all
  obtain ⟨C, hC, r, hr, solve⟩ := D.solver a m
  refine RankAPI.rank (x0 := 0) (.inr rfl) zero_lt_one hC M hm ?_
  intro A b h
  obtain ⟨c, hc, p⟩ := D.pack.e a m A b h
  refine ⟨c, hc, Eventually.frequently ?_⟩
  filter_upwards [p, thin hr] with t hp ht
  obtain ⟨Fd, inp, quiet, early, prof⟩ := hp
  obtain ⟨H, out⟩ := solve _ _ inp
  obtain ⟨u, hu, e⟩ := D.genE hk quiet out
  exact ⟨_, _, prof, out.layers.layerE _ ht _ (by positivity) early,
    (e ▸ all u hu : RE W a (H a) ∈ M)⟩

lemma span_I (hk : k+1 ≤ D.out) : D.booth.ISpan k m := by
  intro a color N M hm all
  obtain ⟨C, hC, r, hr, solve⟩ := D.solver a m
  have hv := W.valid_zero a
  have hp : 0 < 1-(W.stage a 0).shot.κ :=
    sub_pos.mpr (hv.double.κ_small.trans
      (lt_of_le_of_lt hv.ε_range.2 (by norm_num)))
  refine RankAPI.rank (x0 := (W.stage a 0).c) (.inl rfl) hp hC M hm ?_
  intro A b h
  obtain ⟨c, hc, p⟩ := D.pack.i a m A b h
  have sm := small_width color
  refine ⟨c, hc, sm.frequently (Eventually.frequently ?_)⟩
  filter_upwards [sm.eventually p, sm.eventually (thin hr), eventually_ge_atTop N]
    with n hp ht hn
  obtain ⟨P, F, pp, inp, ⟨ψ, hψ⟩, early, prof⟩ := hp
  obtain ⟨H, out⟩ := solve _ _ inp
  obtain ⟨u, e⟩ := D.genI hk inp out
  obtain ⟨_, _, _, _, solve₀⟩ := D.solver a 0
  obtain ⟨_, out₀⟩ := solve₀ _ _ pp
  obtain ⟨u₀, -⟩ := D.genI hk pp out₀
  obtain ⟨s, eq, num⟩ := (D.span_E hk).stroke u₀ u ψ (c := color) (tag := n)
    (hψ.mono (fun b hb x hx => by
      obtain ⟨reg, sq, supp⟩ := hb x hx
      exact ⟨reg.of_le ((Nat.le_of_succ_le hk).trans D.in_high), sq,
        fun y z h => tag_some (supp y z h)⟩))
  refine ⟨_, _, prof, out.layers.layerI _ ht _ (by positivity) early, ?_⟩
  change RI _ _ _ ∈ M
  rw [← e, ← eq]
  exact all s (by rwa [num])

end Desk

/-! ## Steering -/

open Linear Layer Geometry.Sheet

lemma enlarge {k l L : ℕ} {S : ℝ → Stage}
    (hs : TangentSolver k l S) (hle : l ≤ L) : TangentSolver k L S := by
  intro p m
  obtain ⟨C, hC, r, hr, h⟩ := hs p m
  exact ⟨C, hC, r, hr, fun _ _ i => h _ _
    { i with phaseFd := i.phaseFd.of_le hle, phaseD := i.phaseD.of_le hle }⟩

public theorem makeAPI [TangentAPI] [Probe.Theory] [SmoothGas] [RetractAPI] [CoreAPI]
    [RankAPI] [ParameterAPI] [RayAPI] [CSSAPI] : API where
  steer k := by
    -- Pay for the engine and the two successively lower-order retractions.
    obtain ⟨l, hl, second⟩ := Motor.pay_step (k+6)
    obtain ⟨m, hm, first⟩ := Motor.pay_step l
    obtain ⟨i, _, smooth⟩ := Motor.pay_smooth 8
    -- The solver must produce smooth enough tickets and readings.
    let j := max i (m+1)
    obtain ⟨L, start⟩ := TangentAPI.tangent_solver j
    -- Probes must be sufficiently regular for the solver.
    filter_upwards [start, Probe.Theory.make (max j L), eventually_ge_atTop (j+2)]
      with n tn pn nn
    obtain ⟨ε₁, h₁, t⟩ := tn
    obtain ⟨ε₂, h₂, p⟩ := pn
    refine ⟨min ε₁ ε₂, lt_min h₁ h₂, ?_⟩
    intro ε he δ W hw Ω _ _ _ _ design spec η cont pos
    have hyp := fun a => And.intro (hw.matched a) (hw.gentle a)
    have ref : Motor.Reference n (cut 0.206) (engine W).base :=
      ⟨baseAt W, hw.reg, hw.gentle⟩
    let D : Desk W := {
      level := i
      smooth := smooth (by omega) ref
      good := hw
      inp := max j L
      out := j
      order := le_max_left ..
      high := by omega
      solver := enlarge (t ε ⟨he.1, le_of_le_min_left he.2⟩ δ W hyp) (le_max_right ..)
      pack := p ε ⟨he.1, le_of_le_min_right he.2⟩ δ W hyp
      in_high := le_max_left .. }
    have h : m+1 ≤ D.out := le_max_right ..
    have A : Tools W D.booth k l m :=
      ⟨D.accurate, first (by omega) ref, second (by omega) ref, by omega,
       D.span_E h, D.span_E (by omega), D.span_I h⟩
    exact Build.steer A hw spec cont pos

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Steer.makeAPI

end Steer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
