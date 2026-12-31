module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Skein.SecondTailRay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTransportBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondTailWinding
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Ret
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds

/-!
# Incoming transport on the rig (internal)

All ODE here in the reference ray chart (time, label). For the
amplitude transport, `Clocked` gives a model generator exponentially
close to the actual one toward the past. Consequently the
growth bound holds also for the actual generator at the **same**
rate (needed in `SeedAPI` to obtain exact constraint conditions on
the seed). For the phase transport the generator is just zero.

`Engine` packages the estimates on such a system. Shifting to the
target weight the system becomes uniformly exponentially stable on
the past; use retarded solution estimates including dependence on
label. The spare patch width gives the label neighborhoods needed
for these parameter derivatives. This yields ambient regularity and
the equation through endpoints.

`Band` and `Reg` stand for a regime of tests (including gauge, echo
and possible lid on echo time) and a corresponding symbol bound of
given width and exponent. In particular, driving the transport with
uniform data up to a lid gives uniform output all the way up to
that lid (at the cost of some patch width, not time width).

See `Transport` and `SeedAPI` for the solutions built with these tools.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.Wind

set_option autoImplicit false

open StableAttractors.Extensions

open Veil ER Set _root_.Filter Topology Gauge _root_.Function Skein
open scoped Accelerate FastAdditive

variable {c : Source.Config} {j : Job c} {v : Venue j} {i : j.Id}
variable {G : Gauge} {a b w w' : ℝ}

local notation "W" => (24*j.w)
local notation "β" => (bonus c)
local notation "κ" => (j.D.b.κ)

/-! ### Depth weights -/

section
variable (j) (t : ℝ)

theorem depth (b : ℝ) : depthSize j t b = Real.exp (κ * b * t) := by
  rw [depthSize, Wedge.depth_rpow, sub_zero, mul_comm κ]

theorem depthPos (b : ℝ) : 0 < depthSize j t b := by rw [depth]; positivity

@[simp] theorem depthZero : depthSize j t 0 = 1 := by simp [depth]

theorem depthAdd (a b : ℝ) : depthSize j t (a+b) = depthSize j t a * depthSize j t b := by
  simp [depth, mul_add, add_mul, Real.exp_add]

theorem d_depth (b : ℝ) :
    HasDerivAt (fun t => depthSize j t b) (κ * b * depthSize j t b) t := by
  rw [mul_comm (κ * b)]
  simpa [depth] using ((hasDerivAt_id' t).const_mul (κ * b)).exp

end

theorem κpos (h : Play v) : 0 < κ :=
  h.deck.nest.sturdy.choose_spec.toSound.κ_pos

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem id1 {ι : Type} [Axes E ι] (G : Gauge) (x : ℋ E) :
    G.Drift ⊤ (fun y => y) x 1 1 := Drift.id

theorem time (G : Gauge) (z : ℋ Pt) :
    G.Drift ⊤ (fun y => y 0) z 1 1 := (id1 G z).apply 0

theorem symDepth (G : Gauge) (j : Job c) (z : ℋ Pt) (b : ℝ) :
    G.Sym ⊤ (fun y => depthSize j (y 0) b) z 1 (depthSize j (z 0) b) := by
  exact without_expected_type (Wedge.sym_depth G j.D.b 0 _ b).comp (time G z).fits_one

theorem depthMono (h : Play v) (hab : a ≤ b) {t : ℋ ℝ} {u : ℝ} (ht : Ev (t ≤ u)) :
    G.Dom (depthSize j t b) (depthSize j t a) := by
  apply Dom.of_const (C := depthSize j u (b-a))
  evt [ht]
  rw [Real.norm_of_nonneg (depthPos ..).le, abs_of_pos (depthPos ..)]
  rw [depth, depth, depth, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (κpos h).le (sub_nonneg.mpr hab))]

/-! ### Bounds through an optional time lid -/

structure Band (v : Venue j) (i : j.Id) where
  G : Gauge
  I : Set ℝ
  n : ℋ ℤ
  lid : Lid I

def full (v : Venue j) (i : j.Id) : Band v i := ⟨ordinary, univ, 0, .inl rfl⟩

variable {B : Band v i}

def Mem (B : Band v i) (w : ℝ) (z : ℋ Pt) : Prop :=
  Ev (z ∈ v.rig B.I i B.n w)

namespace Mem
variable {z : ℋ Pt} (hz : Mem B w z)
include hz

theorem cut : Ev (z 0 ≤ v.cut i) := Ev.mono hz fun h => h.1

theorem mono (hw : w ≤ w') : Mem B w' z :=
  Ev.mono hz fun h => ⟨h.1, v.patch_mono _ hw h.2.1, h.2.2⟩

theorem base : Mem (full v i) w z :=
  Ev.mono hz fun h => ⟨h.1, h.2.1, trivial⟩

theorem rectangle {ζ : ℋ (X 3)} (hζ : Ev (ζ ∈ v.patch i w')) {r : ℋ ℝ} (hr : Ev (r ≤ z 0)) :
    Mem B w' (X.cons r ζ) := by
  unfold Mem at *
  evt [hz, hζ, hr]
  change _ ∧ _ ∧ _
  rw [X.cons_zero, X.tail_cons]
  refine ⟨hr.trans hz.1, hζ, ?_⟩
  have h := hz.2.2
  rcases B.lid with hb | ⟨_, hb⟩ <;> rw [hb] at h ⊢
  · trivial
  · exact lt_of_le_of_lt (add_le_add_left hr _) h

end Mem

def Reg (B : Band v i) (w b : ℝ) (f : ℋ (Pt → E)) : Prop :=
  ∀ z, Mem B w z → B.G.Sym ⊤ f z 1 (depthSize j (z 0) b)

variable {f g : ℋ (Pt → E)}

namespace Reg

theorem unit : Reg B w 0 f ↔ ∀ z, Mem B w z → B.G.Sym ⊤ f z 1 1 := by
  simp [Reg]

theorem const (e : E) : Reg B w 0 (fun _ => e) :=
  unit.mpr fun _ _ => .const (.const e)

theorem any (hf : Reg (full v i) w b f) (hw : w' ≤ w) : Reg B w' b f :=
  fun z hz => (hf z ((hz.mono hw).base)).of_ordinary

theorem mono (hf : Reg B w b f) (h : Play v) (hab : a ≤ b) : Reg B w a f :=
  fun z hz => (hf z hz).mono (depthMono h hab hz.cut)

theorem add (hf : Reg B w b f) (hg : Reg B w b g) :
    Reg B w b (fun z => f z + g z) :=
  fun z hz => (hf z hz).add (hg z hz)

theorem sub (hf : Reg B w b f) (hg : Reg B w b g) :
    Reg B w b (fun z => f z - g z) :=
  fun z hz => (hf z hz).sub (hg z hz)

theorem clm (hf : Reg B w b f) (L : E →L[ℝ] F) :
    Reg B w b (fun z => L (f z)) :=
  fun z hz => (hf z hz).clm L

theorem smul {r : ℋ (Pt → ℝ)} (hr : Reg B w a r) (hf : Reg B w b f) :
    Reg B w (a+b) (fun z => r z • f z) := by
  intro z hz
  simp only [depthAdd]
  exact (hr z hz).smul (hf z hz)

theorem eval {L : ℋ (Pt → E →L[ℝ] F)} (hl : Reg B w a L) (hf : Reg B w b f) :
    Reg B w (a+b) (fun z => L z (f z)) := by
  intro z hz
  simp only [depthAdd]
  exact (hl z hz).eval (hf z hz)

theorem weight (B : Band v i) (w b : ℝ) :
    Reg B w b (fun z => depthSize j (z 0) b) :=
  fun _ _ => symDepth ..

theorem pd0 (hf : Reg B w b f) : Reg B w b (pd 0 f) :=
  fun z hz => by simpa using (hf z hz).pd 0 (show ⊤ + 1 ≤ (⊤ : ℕ∞) from le_top)

theorem smooth {f : Pt → E} (hf : Reg (full v i) w b f) {z : Pt}
    (hz : z ∈ v.rig univ i 0 w) : CAt ⊤ f z :=
  UCAt.cAt (hf z (Ev.all hz)).uc

end Reg

def ray {A : Type} (f : Pt → A) (ζ : X 3) (r : ℝ) := f (X.cons r ζ)

theorem cons {ι : Type} [Axes E ι] {y : ℋ E} {t : ℋ (E → ℝ)} {ζ : ℋ (E → X 3)}
    (ht : G.Drift ⊤ t y 1 1) (hζ : G.Drift ⊤ ζ y 1 1) :
    G.Drift ⊤ (fun x => X.cons (t x) (ζ x)) y 1 1 :=
  (ht.prodMk hζ).clm (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem chain {ι d H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Axes E ι] [Axes F d] [Fintype d]
    {f : ℋ (E → F)} {g : ℋ (F → H)} {x : ℋ E} {s : ℋ ℝ}
    (hf : G.Drift ⊤ f x 1 1) (hg : G.Sym ⊤ g (f x) 1 s) :
    G.Sym ⊤ (fun y => g (f y)) x 1 s :=
  hg.comp hf.fits_one

theorem Reg.raySym (hf : Reg B w 0 f) (q : ℋ (X 3 × ℝ))
    (hq : Mem B w (X.cons q.2 q.1)) :
    B.G.Sym ⊤ (uncurry (ray f)) q 1 1 :=
  have h := id1 B.G q
  without_expected_type chain (cons h.snd h.fst) (Reg.unit.mp hf _ hq)

theorem Reg.past (hf : Reg B w 0 f) (h : Play v)
    (h' : w' < w) (hw : w ≤ W) {z : ℋ Pt} (hz : Mem B w' z) :
    Ode.UPastReg ⊤ (ray f) (X.tail z) (z 0) := by
  have hu : Ev (v.patch i w ∈ 𝓝 (X.tail z)) :=
    Ev.mono hz fun hz => mem_interior_iff_mem_nhds.mp
      (h.patch_interior (hw.trans (widen h).le) h' hz.2.1)
  exact .of_local B.G hu fun _ hζ _ hr => hf.raySym _ (hz.rectangle hζ hr)

/-! ### Weighted retarded propagator -/

/-- Sharp growth to the cut. -/
structure Engine (v : Venue j) (i : j.Id) (a : ℝ) (M : Pt → E →L[ℝ] E) : Prop where
  reg : Reg (full v i) W 0 M
  growth : ∃ C : ℝ, ∀ ζ ∈ v.patch i W, ∀ t ≤ v.cut i, ∀ s ≤ t,
    ‖Ode.prop (ray M ζ) s t‖ ≤ C * Real.exp (κ * a * (t-s))

/-- Shift generator and force to a weight beyond the growth rate.
After solving, put the weight back. -/
def shift (j : Job c) (b : ℝ) (M : Pt → E →L[ℝ] E) (z : Pt) :=
  M z - (j.D.b.κ*b) • ContinuousLinearMap.id ℝ E

def weight (j : Job c) (b : ℝ) (f : Pt → E) (z : Pt) :=
  depthSize j (z 0) b • f z

def ret0 (A : Pt → E →L[ℝ] E) (f : Pt → E) (z : Pt) :=
  Ode.ret (ray A (X.tail z)) (ray f (X.tail z)) (z 0)

def ret (j : Job c) (b : ℝ) (M : Pt → E →L[ℝ] E) (f : Pt → E) :=
  weight j b (ret0 (shift j b M) (weight j (-b) f))

theorem ret_congr (j : Job c) (b : ℝ) (M : Pt → E →L[ℝ] E) {f g : Pt → E}
    {z : Pt} (he : ∀ r ≤ z 0, ray f (X.tail z) r = ray g (X.tail z) r) :
    ret j b M f z = ret j b M g z := by
  unfold ret weight ret0 Ode.ret
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Iic
  intro r hr
  unfold ray at *
  simp only [he r hr]

theorem ret_zero (j : Job c) (b : ℝ) (M : Pt → E →L[ℝ] E) (z : Pt) :
    ret j b M 0 z = 0 := by
  simp [ret, weight, ret0, Ode.ret, ray]

variable {ζ : X 3} {s t : ℝ}

theorem rigCons (hζ : ζ ∈ v.patch i w) (ht : t ≤ v.cut i) :
    X.cons t ζ ∈ v.rig univ i 0 w := by
  simpa [rig] using And.intro ht hζ

theorem catCons (ζ : X 3) (t : ℝ) : CAt ⊤ (fun r => X.cons r ζ) t :=
  contDiffAt_id.xcons contDiffAt_const

theorem Reg.rayCat {f : Pt → E} (hf : Reg (full v i) w b f)
    (hζ : ζ ∈ v.patch i w) (ht : t ≤ v.cut i) : CAt 0 (ray f ζ) t :=
  ((hf.smooth (rigCons hζ ht)).chain (f := fun r => X.cons r ζ) (catCons ζ t)).lower le_top

variable {M : Pt → E →L[ℝ] E}

theorem Reg.coeff (hM : Reg (full v i) w b M)
    (hζ : ζ ∈ v.patch i w) (ht : t ≤ v.cut i) (hs : s ≤ t) : Ode.Coeff (ray M ζ) s t :=
  fun _ hr => hM.rayCat hζ (((uIcc_of_le hs).subset hr).2.trans ht)

namespace Engine
variable (e : Engine v i a M)
include e

theorem shifted (b : ℝ) : Reg (full v i) W 0 (shift j b M) :=
  e.reg.sub (.const _)

variable [CompleteSpace E]

theorem prop (b : ℝ) (hζ : ζ ∈ v.patch i W) (ht : t ≤ v.cut i) (hs : s ≤ t) :
    Ode.prop (ray (shift j b M) ζ) s t =
      depthSize j (t-s) (-b) • Ode.prop (ray M ζ) s t := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h := ((e.shifted b).coeff hζ ht hs).eq_prop_apply
    (f := fun r => depthSize j (r-s) (-b) • Ode.prop (ray M ζ) s r x) (by
      intro r hr
      have hM := ((e.reg.coeff hζ ht hs).mono left_mem_uIcc hr).hasDerivAt_apply x
      have hw := (d_depth j (r-s) (-b)).comp r ((hasDerivAt_id' r).sub_const s)
      rw [map_smul]
      apply HasDerivAt.hasDerivWithinAt
      refine (hw.smul hM).congr_deriv ?_
      simp only [comp_apply, ray, shift, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
      module)
  simpa [depth] using h.symm

variable (h : Play v) (hb : a < b)
include h hb

theorem stable {z : ℋ Pt} (hz : Mem B W z) :
    Ode.UStable B.G (ray (shift j b M) (X.tail z)) (z 0) := by
  unfold Mem at hz
  refine ⟨?_, κ * (b-a), mul_pos (κpos h) (sub_pos.mpr hb), ?_⟩
  · exact hz.mono fun hz _ hr => (e.shifted b).rayCat hz.2.1 (le_trans hr hz.1)
  obtain ⟨C, hC⟩ := e.growth
  intro t ht s hs
  apply Dom.of_const (C := C)
  evt [hz, ht, hs]
  rw [e.prop b hz.2.1 (ht.trans hz.1) hs, norm_smul, Real.norm_of_nonneg (depthPos ..).le]
  refine (mul_le_mul_of_nonneg_left (hC _ hz.2.1 _ (ht.trans hz.1) _ hs) (depthPos ..).le).trans ?_
  rw [depth, mul_left_comm, ← Real.exp_add, abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (by ring_nf)

variable (hw : w ≤ 24*j.w) (h' : w' < w)
include hw h'

theorem reg0 (hf : Reg B w 0 f) : Reg B w' 0 (ret0 (shift j b M) f) := by
  apply Reg.unit.mpr
  intro z hz
  have hs := e.stable h hb (hz.mono (h'.le.trans hw))
  have hM := (e.shifted b).any (B := B) hw
  have hsym := hs.sym_ret (c := 1) (σ := 1) (m := ⊤)
    le_top (hM.past h h' hw hz) (hf.past h h' hw hz) fun r hr => by
      have hr' := hz.rectangle (w' := w) (ζ := X.tail z)
        (Ev.mono (hz.mono h'.le) fun h => h.2.1) hr
      exact ⟨(hM.raySym _ hr').drift, hf.raySym _ hr'⟩
  exact without_expected_type
    chain (((id1 B.G z).clm (X.tailL 3)).prodMk (time B.G z)) hsym

theorem estimate (hf : Reg B w b f) : Reg B w' b (ret j b M f) := by
  have hf' : Reg B w 0 (weight j (-b) f) := by
    simpa only [neg_add_cancel] using! (Reg.weight _ _ (-b)).smul hf
  simpa only [add_zero] using! (Reg.weight _ _ b).smul (e.reg0 h hb hw h' hf')

theorem deriv {f : Pt → E} (hf : Reg (full v i) w b f) {z : Pt}
    (hz : z ∈ v.rig univ i 0 w') :
    HasDerivAt (ray (ret j b M f) (X.tail z))
      (M z (ret j b M f z) + f z) (z 0) := by
  have hz' : Mem (full v i) w' z := Ev.all hz
  let A := shift j b M
  let g := weight j (-b) f
  have hg : Reg (full v i) w 0 g := by
    simpa only [neg_add_cancel] using! (Reg.weight _ _ (-b)).smul hf
  have hs : Ode.Stable (ray A (X.tail z)) (z 0) := by
    simpa using! (e.stable h hb (hz'.mono (h'.le.trans hw))).stable
  have d := (d_depth j (z 0) b).smul (hs.hasDerivAt (g := ray g (X.tail z)) (by
    simpa using (hg.past h h' hw hz').past))
  refine d.congr_deriv ?_
  let y := ret0 A g z
  change _ • (ray A (X.tail z) (z 0) y + _) + _ • y = M z (depthSize j (z 0) b • y) + f z
  rw [ray, X.cons_tail, ray, X.cons_tail]
  simp only [A, g, shift, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, weight, map_smul, smul_add, smul_sub, smul_smul]
  rw [← depthAdd, add_neg_cancel, depthZero, one_smul]
  module

end Engine

/-! ### Engines from the geometry -/

theorem zeroEngine : Engine v i 0 (fun _ => (0 : ℝ →L[ℝ] ℝ)) := by
  have h := Reg.const (B := full v i) (w := W) (0 : ℝ →L[ℝ] ℝ)
  exact ⟨h, 1, fun ζ hζ t ht s hs => by simpa [ray] using (h.coeff hζ ht hs).norm_le_exp⟩

def baseGen (v : Venue j) (i : j.Id) : ℝ → MatrixE :=
  Classical.epsilon (v.Clocked i)

section Clocked
variable [c.Ready] (h : Play v) (i : j.Id)
include h

local notation "A" => (gen v i)
local notation "R" => (baseGen v i)

theorem clock : v.Clocked i R := Classical.epsilon_spec (h.clocked h.deck i)

theorem approx : Reg (full v i) W β (fun z => A z - R (z 0)) := (clock h i).approx

theorem reg : Reg (full v i) W 0 A := by
  have hb : Reg (full v i) W 0 (fun z => R (z 0)) :=
    Reg.unit.mpr fun z _ => chain (time ordinary z) ((clock h i).bounded _)
  simpa using ((approx h i).mono h (bonusPos c).le).add hb

theorem approx_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ v.rig univ i 0 W,
    ‖A z - R (z 0)‖ ≤ C * |depthSize j (z 0) β| := by
  obtain ⟨C, _, hb⟩ := Dom.uniform
    (p := fun z => z ∈ v.rig univ i 0 W)
    (x := fun z => A z - R (z 0)) (a := fun z => depthSize j (z 0) β)
    (fun z hz => (approx h i z hz).val)
  apply Ev.const_iff.mp
  exact Ev.exists_iff.mpr ⟨C, hb⟩

theorem coeffBase : Ode.Coeff R s t :=
  fun r _ => (UCAt.cAt ((clock h i).bounded r).uc).lower le_top

/- The perturbation is integrable from minus infinity, uniformly.
Thus growth at the **exact** indicial rate is preserved. -/

open MeasureTheory

theorem mass : ∃ D, ∀ ζ ∈ v.patch i W, ∀ t ≤ v.cut i, ∀ s ≤ t,
    ∫ r in uIcc s t, ‖ray A ζ r - R r‖ ≤ D := by
  obtain ⟨C, hC, hb⟩ := approx_bound h i
  have hp := mul_pos (κpos h) (bonusPos c)
  let L := C / (κ * β)
  have hL : 0 ≤ L := div_nonneg (zero_le_one.trans hC) hp.le
  refine ⟨L * depthSize j (v.cut i) β, fun ζ hζ t ht s hs => ?_⟩
  rw [uIcc_of_le hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have hi : IntervalIntegrable (fun r => L * (κ * β * depthSize j r β)) volume s t := by
    simp only [depth]
    apply Continuous.intervalIntegrable; fun_prop
  refine (intervalIntegral.integral_mono_on hs
    ((((reg h i).coeff hζ ht hs).cont.sub (coeffBase h i).cont).norm.intervalIntegrable)
    hi ?_).trans ?_
  · intro r hr
    have e := hb _ (rigCons hζ (hr.2.trans ht))
    rw [X.cons_zero, abs_of_pos (depthPos ..)] at e
    rwa [← mul_assoc, show L * (κ * β) = C from div_mul_cancel₀ _ hp.ne']
  · rw [Ode.ftc_uIcc (fun r _ => ((d_depth j r β).const_mul L).hasDerivWithinAt) hi]
    refine (sub_le_self _ (mul_nonneg hL (depthPos ..).le)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hL
    rw [depth, depth, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left ht hp.le

theorem engine : Engine v i j.m A := by
  obtain ⟨C, hC⟩ := (clock h i).growth
  obtain ⟨D, hD⟩ := mass h i
  have hc : 0 ≤ C := zero_le_one.trans (by simpa using hC 0 0 le_rfl)
  refine ⟨reg h i, C * Real.exp (C * D), fun ζ hζ t ht s hs => ?_⟩
  -- Gronwall against the clock. Normalize weight to one at s.
  let p := fun r => Real.exp (κ * j.m * (r-s))
  have hgr := ((reg h i).coeff hζ ht hs).norm_prop_le_of_close
    (coeffBase h i) hc (w := p) (by unfold p; fun_prop) (fun _ _ => Real.exp_pos _)
    (fun y hy x hx => by
      rw [uIcc_of_le hs] at hy
      rw [uIcc_of_le hy.1] at hx
      refine (mul_le_mul_of_nonneg_right (hC x y hx.2) (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      unfold p
      exact le_of_eq (by ring_nf))
  rw [show p s = 1 by simp [p], mul_one] at hgr
  refine hgr.trans ?_
  unfold p
  gcongr
  exact hD ζ hζ t ht s hs

end Clocked

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.Wind
