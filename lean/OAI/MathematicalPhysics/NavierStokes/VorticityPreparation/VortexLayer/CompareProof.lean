module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.BasicEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Compare.ComparisonForSmoothKernels

/-!
# Closing the comparison bootstrap

Paper I, comparison with Euler after launch. The local estimate
(contained in `Line.Transfer`) reduces comparison in the interior
to the effect of the far part of the induced velocity. This in turn
has a small gain by depth, so we can bootstrap on the interior
discrepancy, uniformly over the common time interval. To organize a
hierarchy similar to the text's, we use resolution Δ² for comparing
values and Δ for comparing variations.

Instead of working explicitly with suprema we just reason about upper
bounds.
-/

open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.VortexLayer

open Analysis.AsymptoticField Set
open scoped FastVector

namespace Compare

/-!
## Comparison setup for direct planar launch

Regard a `Line` at a fixed time as an instance of the abstract comparison.
Of the spectral control `Resolved` we only need the zeroth-order terms
of the graph-state jet estimates (values and secants).

The potential is simply the impulse. It's reconstructed in the core and
pointwise tiny outside by physical localization. This is where direct
launch simplifies the argument in Paper I using gauges and off-core
reset estimates.
-/

section

/-- Inputs from the physical estimates and single-fluid propagation. -/
structure Setup [Scale] (l : RepresentativeSequence Line) (K : RepresentativeSequence ℝ) : Prop where
  scales : Scales (fun i => (l i).p)
  schedule : Ev i, (l i).s.Good (l i).p
  regular : Ev i, ∃ h k, (l i).Regular h k
  cheap : K ≼ 1
  one : Ev i, 1 ≤ K i
  bounds : Ev i, ∀ f, ∀ t ∈ (l i).p.I f, ∀ x ∈ (l i).p.strip 8,
    Graph.Both (l i).p.factor (fun b => (l i).states f t b x) (K i) (K i)

def sheet (l : Line) (t : ℝ) : Sheet where
  fr := l.frame .visc
  I := Icc 0 1
  t := t
  K := l.p.geom
  L := l.s.L
  region := l.p.strip 4

def sample (l : Line) (t : ℝ) (f : Fluid) (b : Bool) : Sample where
  g := l.states f t b
  m := (l.pair b).m f t
  ω := (l.pair b).ω f t

lemma sheet_fits {l : Line} (hs : l.s.Good l.p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (sheet l t).Fits where
  time := ht
  bounds := hs.chart
  fits := hs.fits
  region := hs.vertical
  frame := rfl

lemma sample_on {l : Line} (hs : l.s.Good l.p) {h : ℕ} {k : ℝ}
    (hr : l.Regular h k) {f : Fluid} {t : ℝ} (ht : t ∈ l.p.I f) (b : Bool) :
    (sample l t f b).On (sheet l t) := by
  have ha := hr.pair b f
  have ho := ha.readout hs ht
  have hm := ha.m_crude t ht
  have hd : ContDiff ℝ 1 ((l.pair b).m f t) :=
    hm.contDiff.of_le (by exact_mod_cast (by omega : 1 ≤ h + 64))
  exact ⟨hd, ha.m_reg.per t ht, ha.curl_eq t ht, ho.chg, ho.impulse⟩

abbrev sheets (l : RepresentativeSequence Line) (t : RepresentativeSequence ℝ) :
    RepresentativeSequence Sheet := fun i => sheet (l i) (t i)

abbrev samples (l : RepresentativeSequence Line) (t : RepresentativeSequence ℝ)
    (f : Bool → RepresentativeSequence Fluid) (j b : Bool) : RepresentativeSequence Sample :=
  fun i => sample (l i) (t i) (f j i) b

def fluids (j : Bool) : RepresentativeSequence Fluid := fun _ => if j then .visc else .euler

abbrev R (l : RepresentativeSequence Line) (t : RepresentativeSequence ℝ) :
    RepresentativeSequence ℝ := fun i => (l i).p.R (t i)
abbrev step (l : RepresentativeSequence Line) : RepresentativeSequence ℝ := fun i => (l i).p.eps 5
/-- Bottom of the bootstrap range for Δ (a small negative power of Euler launch depth). -/
abbrev low (l : RepresentativeSequence Line) :
    RepresentativeSequence ℝ := fun i => (l i).p.S ^ (-1e-9 : ℝ)
abbrev radius (l : RepresentativeSequence Line) (t : RepresentativeSequence ℝ) :
    RepresentativeSequence ℝ := fun i => (l i).p.ρ / R l t i

lemma both_times {l : RepresentativeSequence Line}
    {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ (l i).p.I .euler) :
    Ev i, ∀ j, t i ∈ (l i).p.I (fluids j i) := by
  internal i
  rintro (_ | _)
  · exact ht
  · exact (l i).p.I_subset _ ht

lemma Rpos (l t) : Ev i, 0 < R l t i := holds_of_all fun i => (l i).p.R_pos _

lemma step_pos (l) : Ev i, 0 < step l i := holds_of_all fun i => (l i).p.eps_pos _

lemma low_range (l) : Ev i, 0 < low l i ∧ low l i ≤ 1 := by
  refine holds_of_all fun i => ?_
  exact ⟨Real.rpow_pos_of_pos (l i).p.S_pos _,
    Real.rpow_le_one_of_one_le_of_nonpos ((by norm_num : (1 : ℝ) ≤ 2).trans (l i).p.two_S)
      (by norm_num)⟩

variable [Scale]

namespace Setup

variable {l : RepresentativeSequence Line} {K : RepresentativeSequence ℝ}

lemma mk' {h : ℕ} {σ : ℝ} {Λ : RepresentativeSequence Carriers}
    {silent : RepresentativeSequence (R2 → Prop)} {Kr : RepresentativeSequence ℝ}
    (good : GoodSeq l h σ)
    (regular : Ev i, (l i).Regular h (Kr i))
    (hK : K ≼ 1)
    (resolved : Ev i, (l i).Resolved h (Λ i) (silent i) (K i)) :
    Setup l K where
  scales := good.scales
  schedule := by
    obtain ⟨_, _, hok⟩ := good.ok
    exact hok.mono fun _ h => h.schedule
  regular := regular.mono fun _ h => ⟨_, _, h⟩
  cheap := hK
  one := resolved.mono fun _ h => h.one
  bounds := by
    internal i
    intro f t ht x hx
    have hj := resolved.jet f t ht
    exact ⟨fun b => (hj.1 b x hx).norm_le, (hj.2 x hx).norm_le⟩

variable (hs : Setup l K)
include hs

lemma depth_eq (t) : Ev i, depth (sheets l t) i = R l t i :=
  hs.schedule.mono fun _ h => congrFun h.depth _

lemma c_eq (t) :
    Ev i, ((l i).frame .visc).c (t i) = R l t i ^ (0.05 : ℝ) :=
  (hs.depth_eq t).mono fun _ h => congrArg (· ^ (0.05 : ℝ)) h

/-! ### Scales -/

lemma S_large : (1 : RepresentativeSequence ℝ) ≺ (fun i => (l i).p.S) := by
  have h : Ev i, scalePower 1 i ≤ (l i).p.S := by
    refine (hs.scales.n_Rf 1 zero_lt_one).mono fun i h => ?_
    rw [Real.rpow_one] at h
    rw [scalePower_one]
    exact h.trans (l i).p.Rf_S.le
  growth [h]

lemma deep {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ Icc (0 : ℝ) 1) :
    scalePower 50 ≼ R l t := by
  have h : Ev i, scalePower 1 i ≤ R l t i ^ (0.01 : ℝ) := by
    simp only [scalePower_one]
    have h := hs.scales.n_Rf 0.01 (by norm_num)
    internal i
    exact h.trans (Real.rpow_le_rpow (l i).p.Rf_pos.le ((l i).p.Rf_R ht.2) (by norm_num))
  growth [h, Rpos l t]

lemma G_cheap : (fun i => (l i).p.G) ≼ 1 := by
  have h : Ev i, 0 < (l i).p.G ∧ (l i).p.G ≤ (l i).p.P :=
    holds_of_all fun i => ⟨(l i).p.G_pos, (l i).p.G_κ.trans (l i).p.κ_P⟩
  growth [hs.scales.P, h]

lemma geom_cheap : (fun i => (l i).p.geom) ≼ 1 := by
  unfold Param.geom
  growth [hs.G_cheap, show Ev i, 0 < (l i).p.G from holds_of_all fun i => (l i).p.G_pos]

lemma period : (fun i => (l i).s.L) ≼ 1 := by
  have h : Ev i, 0 < (l i).s.L ∧ (l i).s.L ≤ (l i).p.geom :=
    hs.schedule.mono fun _ h => ⟨h.L_pos, h.cost⟩
  growth [h, hs.geom_cheap]

lemma secant_cost {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ Icc (0 : ℝ) 1) :
    Ev i, ((l i).p.eps 4)⁻¹ * step l i ≤ low l i / R l t i ^ 2 := by
  have h := hs.scales.rich
  internal i
  pay [(l i).p.range ht]

lemma step_le : Ev i, step l i ≤ low l i := by
  have h := hs.scales.rich
  internal i
  pay []

lemma background {t : RepresentativeSequence ℝ}
    (ht : Ev i, t i ∈ Icc (0 : ℝ) 1) : Background (sheets l t) where
  fit := by
    have hok := hs.schedule
    internal i
    exact sheet_fits hok ht
  cheap := hs.geom_cheap
  deep := by growth [hs.depth_eq t, hs.deep ht]

lemma split {t : RepresentativeSequence ℝ}
    (ht : Ev i, t i ∈ Icc (0 : ℝ) 1) : Split (sheets l t) (radius l t) := by
  have h : Ev i, 0 < radius l t i ∧ radius l t i ≤ (l i).s.L ∧
      0 ≤ Real.log (2 * (l i).s.L / radius l t i) ∧
      Real.log (2 * (l i).s.L / radius l t i) ≤ (l i).p.G := by
    have hr := hs.scales.rich
    have hs := hs.schedule
    internal i
    have hR := (l i).p.range ht
    have hL : 1 ≤ (l i).s.L := by linarith only [hs.room, hs.r_one]
    unfold radius Param.ρ
    have hratio : (1 : ℝ) ≤ 2 * (l i).s.L / ((l i).p.G ^ (-2000 : ℝ) / R l t i) :=
      by pay [hR, hL]
    refine ⟨by pay [hR], by pay [hR, hL], Real.log_nonneg hratio,
      (Real.log_le_log (zero_lt_one.trans_le hratio) (y := (l i).p.V) ?_).trans ?_⟩
    · pay [hR, hL, hs.cost]
    · pay []
  constructor
  · exact h.mono fun _ h => ⟨h.1, h.2.1⟩
  · have hG : Ev i, 0 < (l i).p.G := holds_of_all fun i => (l i).p.G_pos
    unfold radius Param.ρ
    growth [hs.depth_eq t, hs.G_cheap, hG]
  · change (fun i => Real.log (2 * (l i).s.L / radius l t i)) ≼ 1
    growth [h, hs.G_cheap]

/-! ### States -/

abbrev values (l : RepresentativeSequence Line)
    (f : RepresentativeSequence Fluid) (t : RepresentativeSequence ℝ)
    (x : RepresentativeSequence R3) (b : Bool) : RepresentativeSequence GS :=
  fun i => (l i).states (f i) (t i) b (x i)

omit hs in
lemma both {A B : RepresentativeSequence ℝ} {u : Bool → RepresentativeSequence GS}
    (h : Ev i, Graph.Both (l i).p.factor (fun b => u b i) (A i) (B i)) :
    (∀ b, u b ≼ A) ∧ u true - u false ≼ B * step l := by
  constructor
  · intro b
    growth [h.mono fun _ h => h.1 b]
  · have h' : Ev i, ‖(step l i)⁻¹ • (u true - u false) i‖ ≤ B i :=
      h.mono fun _ h => h.2
    growth [h', step_pos l]

lemma row {t : RepresentativeSequence ℝ}
    {x : RepresentativeSequence R3} {f : RepresentativeSequence Fluid}
    (ht : Ev i, t i ∈ (l i).p.I (f i))
    (hx : Ev i, x i ∈ (l i).p.strip 8) :
    (∀ b, values l f t x b ≼ 1) ∧ values l f t x true - values l f t x false ≼ step l := by
  have hb : Ev i, Graph.Both (l i).p.factor (fun b => values l f t x b i) (K i) (K i) := by
    have h := hs.bounds
    internal i
    exact h _ _ ht _ hx
  obtain ⟨hu, hv⟩ := both hb
  exact ⟨fun b => (hu b).trans hs.cheap, hv.trans (by growth [hs.cheap])⟩

lemma compared {t : RepresentativeSequence ℝ} {f : Bool → RepresentativeSequence Fluid}
    (ht : Ev i, ∀ j, t i ∈ (l i).p.I (f j i))
    {Δ : RepresentativeSequence ℝ} (hd : Δ ≼ 1) (hlo : Ev i, low l i ≤ Δ i)
    (h : Ev i, ∀ x ∈ (l i).p.strip 5, Graph.Both (l i).p.factor
      (fun b => (l i).states (f true i) (t i) b x - (l i).states (f false i) (t i) b x)
      (Δ i ^ 2) (Δ i)) :
    Compared (sheets l t) (samples l t f) Δ (step l) := by
  have ht' : Ev i, t i ∈ Icc (0 : ℝ) 1 := ht.mono fun i h => (l i).p.I_subset _ (h true)
  have hstep : step l ≼ Δ := by growth [hs.step_le, step_pos l, hlo]
  have hr := hs.regular
  have hok := hs.schedule
  refine ⟨hs.background ht', ?_, hd, hstep, ?_, ?_⟩
  · internal i
    obtain ⟨_, _, hr⟩ := hr
    exact fun j b => sample_on hok hr (ht j) b
  · intro x hx
    change Ev i, x i ∈ (l i).p.strip 4 at hx
    have rows (j : Bool) := hs.row (x := x) (ht.mono fun _ h => h j)
      (hx.mono fun i h => (l i).p.strip_mono (by norm_num) h)
    let u j := values l (f j) t x
    have jump := both (l := l) (u := fun b => u true b - u false b)
      (A := Δ ^ 2) (B := Δ) (by
        internal i
        exact h _ ((l i).p.strip_mono (by norm_num) hx))
    apply Grid.mk fun j => (rows j).1
    · rw [mul_one]; exact fun j => (rows j).2
    · rw [mul_one]; exact jump.1
    · rw [mul_one, sub_sub_sub_comm]; exact jump.2
  intro y hy j b
  -- Physical localization: tiny despite secant magnification.
  apply Growth.of_le
  have hrich := hs.scales.rich
  internal i
  obtain ⟨_, _, hr⟩ := hr
  have outside : y i ∉ (l i).s.c.inside (l i).s.L (t i) ((l i).p.strip 4) := by
    rintro ⟨x, hx, h⟩
    exact hy.2 ⟨x, hx, ((hok.fits.labelAt_of_mem ht' hy.1).mp h).2.symm⟩
  refine ((hr.pair b _).tail _ (ht j) (y i) outside).1.trans ?_
  have e : depth (sheets l t) i = R l t i := congrFun hok.depth _
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, e]
  change (l i).p.eps 20 ≤ _
  pay [(l i).p.range ht', hlo]

/-- Single-fluid setting; no comparison. -/
lemma single {f : RepresentativeSequence Fluid}
    {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ (l i).p.I (f i)) :
    Compared (sheets l t) (samples l t (fun _ => f)) 1 (step l) := by
  apply hs.compared (ht.mono fun _ h _ => h) (Growth.refl 1) ((low_range l).mono fun _ h => h.2)
  internal i
  simp [Graph.Both]

/-- Comparison on the common time interval under a graph-state
discrepancy estimate. -/
lemma post {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ (l i).p.I .euler)
    {Δ : RepresentativeSequence ℝ} (hd : Δ ≼ 1) (hlo : Ev i, low l i ≤ Δ i)
    (h : Ev i, (l i).Near (Δ i ^ 2) (Δ i)) :
    Compared (sheets l t) (samples l t fluids) Δ (step l) := by
  apply hs.compared (both_times ht) hd hlo
  internal i
  exact h _ ht

end Setup
end

/-! ## Bootstrap -/

namespace Setup

lemma weaken {l : Line} {a b c d : ℝ}
    (h : l.Near a b) (ha : a ≤ c) (hb : b ≤ d) : l.Near c d := by
  exact fun t ht x hx => (h t ht x hx).mono ha hb

variable [Scale] {l : RepresentativeSequence Line} {K : RepresentativeSequence ℝ} (hs : Setup l K)
include hs

lemma initial : Ev i, (l i).Near ((2 * K i) ^ 2) (2 * K i) := by
  have h := hs.bounds
  have hK := hs.one
  internal i
  refine weaken ?_ (le_self_pow₀ (show 1 ≤ 2 * K i by linarith) (by decide)) le_rfl
  intro t ht x hx
  replace hx : x ∈ (l i).p.strip 8 := (l i).p.strip_mono (by norm_num) hx
  rw [two_mul]
  exact (h .visc t ((l i).p.I_subset _ ht) _ hx).sub (h _ t ht _ hx)

variable [KernelTheory]

/-- Apply the weak estimate; note evaluation at the **same** (moving)
point on the two sides of the comparison of far velocities. -/
lemma gain
    {Δ : RepresentativeSequence ℝ} (hd : Δ ≼ 1) (hlo : Ev i, low l i ≤ Δ i)
    (h : Ev i, (l i).Near (Δ i ^ 2) (Δ i))
    {t : RepresentativeSequence ℝ} (ht : Ev i, t i ∈ (l i).p.I .euler)
    {x : RepresentativeSequence R3} (hx : Ev i, x i ∈ (l i).p.strip 6) :
    (∀ b, (fun i => (l i).farDiff (t i) (x i) b) ≼ Δ ^ 2 / R l t) ∧
    (fun i => (l i).p.factor • ((l i).farDiff (t i) (x i) true -
      (l i).farDiff (t i) (x i) false)) ≼ Δ / R l t := by
  have hc := hs.post ht hd hlo h
  have hr := hs.split (ht.mono fun i h => (l i).p.I_subset _ h)
  let u := values l (fluids false) t x
  have hu : Grid Δ (step l) (fun _ => u) 1 := by
    obtain ⟨h₁, h₂⟩ := hs.row (f := fluids false) (x := x) ht
      (hx.mono fun i h => (l i).p.strip_mono (by norm_num) h)
    exact Grid.of_row h₁ (by rwa [mul_one])
  have hx' : Valid (sheets l t) x := by
    apply hc.valid_cyl
    have hs := hs.schedule
    internal i
    exact fun d => hs.strip_subset_dom (by norm_num) ((l i).p.strip_add_smul_ez d |>.mpr hx)
  let s := sheets l t
  let v j b i := (samples l t fluids j b i).far (s i) (radius l t i)
  let y j b i :=
    (s i).fr.beta (t i) ((s i).fr.flat (t i) (x i) (u b i)) (v j b i)
  have hy : Grid Δ (step l) y (R l t)⁻¹ :=
    (hc.far_beta hr hx' hu).weaken (by growth [hs.depth_eq t])
  have e : Ev i, ∀ b, (l i).farDiff (t i) (x i) b = y true b i - y false b i := by
    have hok := hs.regular
    have hf := hc.fit
    have ha := hc.ok
    have hr := hr.interval
    internal i [hok, hf, ha, hr, ht, hx]
    obtain ⟨_, _, hok⟩ := hok
    intro b
    have he : (s i).fr.flat (t i) (x i) (u b i) = ((l i).pair b).flat .euler (t i) (x i) :=
      (hok.pair b .euler).flat_state hf.pos ht ((l i).p.strip_mono (by norm_num) hx) .visc
    have hv j : Differentiable ℝ (v j b i) :=
      ((ha j b).far_smooth hf hr.1).differentiable (by simp)
    unfold y
    rw [he, ← Frame.beta_sub _ _ _ (hv true _) (hv false _)]
    rfl
  constructor
  · intro b
    rw [div_eq_mul_inv]
    exact (hy.jump b).congr (e.mono fun _ h => (h b).symm)
  have hh := (Growth.refl (step l)⁻¹).smul hy.mixed
  apply (hh.trans (by growth)).congr
  internal i [e]
  rw [e true, e false, sub_sub_sub_comm]
  rfl

/-- Feed gain through `Line.Transfer`. Here we spend depth (even final depth suffices)
to more than cover powers of the scaling parameter. -/
lemma transfer
    (htr : Ev i, (l i).Transfer (Scale.n i))
    {Δ : RepresentativeSequence ℝ} (hd : Δ ≼ 1) (hlo : Ev i, low l i ≤ Δ i)
    (h : Ev i, (l i).Near (Δ i ^ 2) (Δ i)) :
    Ev i, (l i).Near (Δ i ^ 2 / Scale.n i) (Δ i / Scale.n i) := by
  have hpos : Ev i, 0 < Δ i :=
    ((low_range l).and hlo).mono fun _ h => h.1.1.trans_le h.2
  have hhi : Ev i, Δ i ≤ (Scale.n i : ℝ) ^ 2 := by growth [hd]
  refine holds_mp ?_ (((htr.and hlo).and hhi).mono
    fun i h => h.1.1 _ ⟨h.1.2, h.2⟩)
  simp only [holds_all, holds_imp]
  intro t ht x hx
  obtain ⟨h₁, h₂⟩ := hs.gain hd hlo h ht hx
  have hR := hs.deep (ht.mono fun i h => (l i).p.I_subset _ h)
  have hc : Ev i, 0 < ((l i).frame .visc).c (t i) := by
    have hc := hs.c_eq t
    have hpos := Rpos l t
    internal i [hc, hpos]
    rw [hc]
    exact Real.rpow_pos_of_pos hpos _
  simp only [Graph.Both, holds_and, holds_all_fin]
  constructor
  · intro b
    growth [h₁ b, hR, hs.c_eq t, hpos, hc, Rpos l t]
  · growth [h₂, hR, hs.c_eq t, hpos, hc, Rpos l t]

/-- Global state comparison on the common time interval. Descend from a crude Δ. -/
lemma near (htr : Ev i, (l i).Transfer (Scale.n i)) :
    Ev i, (l i).Near (low l i ^ 2) (low l i) := by
  let P i d := (l i).Near (d ^ 2) d
  have step : Ev i, ∀ d ∈ Icc (low l i) (2 * K i), P i d → P i (max (low l i) (d / 2)) := by
    simp only [mem_Icc, holds_all, holds_imp, holds_and]
    intro Δ hb h
    have hd : Δ ≼ 1 := by growth [hb, low_range l, hs.cheap]
    have h₁ : Ev i, Δ i ^ 2 / Scale.n i ≤ (max (low l i) (Δ i / 2)) ^ 2 :=
      by growth [hb.1, low_range l]
    have h₂ : Ev i, Δ i / Scale.n i ≤ max (low l i) (Δ i / 2) :=
      by growth [hb.1, low_range l]
    have h' := hs.transfer htr hd hb.1 h
    internal i [h₁, h₂, h']
    exact weaken h' h₁ h₂
  have hi := hs.initial
  have hlo := low_range l
  have hone := hs.one
  internal i [step, hi, hlo, hone]
  exact absorb_halving (P := P i) hlo.1 (hlo.2.trans (by linarith)) hi
    fun _ lo hi => step _ ⟨lo, hi⟩

lemma close (htr : Ev i, (l i).Transfer (Scale.n i)) :
    Ev i, (l i).Close ((l i).p.S ^ (-1e-10 : ℝ)) := by
  have h := hs.near htr
  have hlo := low_range l
  internal i [h, hlo]
  have hb : low l i ≤ (l i).p.S ^ (-1e-10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ 2).trans (l i).p.two_S)
      (by norm_num)
  refine weaken h (le_trans ?_ hb) hb
  rw [sq]
  exact mul_le_of_le_one_left hlo.1.le hlo.2

end Setup
end Compare

/-!
## Moment conclusions and comparison theorem

Paper I, comparison of smooth moments. The weak estimate applies
directly to moments: integrate by parts to move one derivative (curl)
to the test, leaving two derivatives to compare also through variation.

To obtain actual variations from the secant comparison we use the crude
physical bounds.
-/

open _root_.MeasureTheory

lemma MomentTest.reg {L : ℝ} {φ : R3 → R3} (h : MomentTest L φ) : ContDiff ℝ 1 φ :=
  h.2.contDiff.of_le (by decide)

namespace Compare

def kernel (φ : R3 → R3) (x : R3) := (dotCLM ℝ).flip (curl φ (-x))

lemma kernel_continuous {L : ℝ} {φ : R3 → R3} (h : MomentTest L φ) :
    Continuous (kernel φ) :=
  (dotCLM ℝ).flip.continuous.comp
    (((h.2.curl zero_lt_one).contDiff).continuous.comp continuous_neg)

lemma kernel_integral {s : Sheet} {a : Sample} (hs : s.Fits) (ha : a.On s)
    {φ : R3 → R3} (h : MomentTest s.L φ) :
    (∫ y in s.cell, integrand s 0 (kernel φ) a.m 0 y) = samplePair s.L a.ω φ := by
  rw [samplePair, ← ha.identity,
    ← integral_perBox_dot_curl hs.fits.pos ha.reg h.reg ha.period h.1]
  simp only [integrand, kernel, smul_zero, add_zero, zero_sub, neg_neg]
  rfl

section
variable [Scale] {s : RepresentativeSequence Sheet} {φ : RepresentativeSequence (R3 → R3)}

lemma tame
    (hφ : Ev i, MomentTest (s i).L (φ i))
    (hs : Background s) (hL : (fun i => (s i).L) ≼ 1) :
    Tame s 0 (fun i => kernel (φ i)) (fun _ _ => 1) 1 := by
  constructor
  · exact hφ.mono fun _ h => kernel_continuous h
  · exact holds_of_all fun _ => continuous_integrableOn_perBox (hf := continuous_const) _
  · exact holds_of_all fun _ _ _ => zero_le_one
  · have e : Ev i, (∫ y in (s i).cell, (1 : ℝ)) = (s i).L ^ 3 := by
      have hs := hs.fit
      internal i
      rw [setIntegral_const, Sheet.cell, real_volume_perBox hs.fits.pos, smul_eq_mul, mul_one]
    growth [hL, e]
  intro y _ z _
  have hc : Jet2 (depth s)⁻¹ (fun i => curl (φ i)) (-z) 1 := by
    refine GJetAt.of_jetNorm (fun k hk =>
      ⟨1, (fun _ => 3 * pdCost 2 1 1 * 1), hs.invDepth, by growth, ?_⟩)
    change Ev i, k i ≤ 2 at hk
    internal i
    rw [Pi.one_apply, abs_one]
    exact (hφ.2.curl zero_lt_one _ trivial).mono hk (by norm_num) le_rfl
  refine (((hc.comp (x := z) (f := fun _ x => -x) HAt.id.neg).map_const (dotCLM ℝ).flip).weaken ?_)
  growth

/-- Moment comparison, including both variations as secants. The test is
the same for both fluids and both parameter values. -/
lemma Compared.pairing_grid
    {a : Bool → Bool → RepresentativeSequence Sample} {Δ h : RepresentativeSequence ℝ}
    (hc : Compared s a Δ h) (hφ : Ev i, MomentTest (s i).L (φ i)) (hL : (fun i => (s i).L) ≼ 1) :
    Grid Δ h (fun j b i => samplePair (s i).L (a j b i).ω (φ i)) (depth s ^ 2)⁻¹ := by
  have hw := hc.weak (tame hφ hc.toBackground hL) Grid.zero
  rw [one_div] at hw
  apply hw.congr
  have hs := hc.fit
  have ha := hc.ok
  internal i
  exact fun j b => kernel_integral hs (ha j b) hφ

end

/-! ### Passage to actual derivative -/

section Variation
variable {L : ℝ} {φ : R3 → R3} (hφ : MomentTest L φ)
include hφ

variable {u : ℝ → R3 → R3} {k : ℕ} {B : ℝ}
    (hL : 0 < L) (hu : Slopes (k + 1) u univ B)
include hL hu

lemma sec_error {a : ℝ} (ha : a ≠ 0) (ha1 : |a| ≤ 1) :
    ‖sec0 (fun b => samplePair L (u b) φ) a - samplePair L (var0 u) φ‖ ≤ B * |a| * L ^ 3 := by
  have c := hφ.reg.continuous
  rw [sec0, smul_eq_mul, ← samplePair.sub L (hu.slice ha1).contDiff.continuous
    hu.zero_slice.contDiff.continuous c, ← samplePair.smul]
  rw [← sec0, ← samplePair.sub L (hu.sec ha ha1).contDiff.continuous
    (hu.variation isOpen_univ).contDiff.continuous c]
  refine samplePair.bound_of hL (fun x _ => ?_)
  exact (mul_le_of_le_one_right (norm_nonneg _) (hφ.2 x trivial).norm_le).trans
    (hu.error isOpen_univ ha ha1 x trivial).norm_le

end Variation

lemma variation {l : Line} {h : ℕ} {k : ℝ} (hr : l.Regular h k)
    (hL : 0 < l.s.L) {f : Fluid} {t : ℝ} (ht : t ∈ l.p.I f)
    {φ : R3 → R3} (hφ : MomentTest l.s.L φ) :
    ‖l.p.factor • (Dr.moment (l.pair true) f t φ - Dr.moment (l.pair false) f t φ) -
        Dr.momentVar l f t φ‖ ≤ (l.p.eps 4)⁻¹ * l.p.eps 5 * l.s.L ^ 3 := by
  have hu := hr.ω_slopes f t ht
  have he := sec_error hφ hL hu (l.p.eps_pos 5).ne'
    (by rw [abs_of_pos (l.p.eps_pos _)]; exact (l.p.eps_lt_one _).le)
  rw [abs_of_pos (l.p.eps_pos 5)] at he
  exact he

variable [Scale]

abbrev value (l : RepresentativeSequence Line) (f : RepresentativeSequence Fluid) (t :
    RepresentativeSequence ℝ) (φ : RepresentativeSequence (R3 → R3)) : RepresentativeSequence ℝ :=
  fun i => Dr.moment (l i).toRun (f i) (t i) (φ i)

abbrev slope (l : RepresentativeSequence Line) (f : RepresentativeSequence Fluid) (t :
    RepresentativeSequence ℝ) (φ : RepresentativeSequence (R3 → R3)) : RepresentativeSequence ℝ :=
  fun i => Dr.momentVar (l i) (f i) (t i) (φ i)

/-- Use the linearized step for moments. -/
def tangentPair (l : RepresentativeSequence Line) (f : RepresentativeSequence Fluid)
    (t : RepresentativeSequence ℝ) (φ : RepresentativeSequence (R3 → R3)) :
    Bool → RepresentativeSequence ℝ
  | false => value l f t φ
  | true => value l f t φ + step l * slope l f t φ

namespace Setup

variable {l : RepresentativeSequence Line} {K : RepresentativeSequence ℝ} (hs : Setup l K)
include hs

/-- Replace the secant in the moment comparison by the actual variation,
paying the error by the crude physical estimates and tiny step size. -/
lemma tangent_grid {t : RepresentativeSequence ℝ} {f : Bool → RepresentativeSequence Fluid}
    (ht : Ev i, ∀ j, t i ∈ (l i).p.I (f j i))
    {φ : RepresentativeSequence (R3 → R3)} (hφ : Ev i, MomentTest (l i).s.L (φ i))
    {Δ : RepresentativeSequence ℝ} (hΔ : low l ≼ Δ)
    (hc : Compared (sheets l t) (samples l t f) Δ (step l)) :
    Grid Δ (step l) (fun j => tangentPair l (f j) t φ) (R l t ^ 2)⁻¹ := by
  let u j b i := Dr.moment ((l i).pair b) (f j i) (t i) (φ i)
  have hu : Grid Δ (step l) u (R l t ^ 2)⁻¹ :=
    (hc.pairing_grid hφ hs.period).weaken (by growth [hs.depth_eq t])
  apply hu.perturb hc.allowance hc.step
  intro j b
  have hf : u j false = value l (f j) t φ := by
    funext i
    simp only [u, Line.pair_false, value]
  cases b
  · rw [tangentPair, hf, sub_self]
    exact Growth.zero
  rw [tangentPair, ← hf]
  let err := (step l)⁻¹ * (u j true - u j false) - slope l (f j) t φ
  have he : Ev i, ‖err i‖ ≤ low l i / (R l t i) ^ 2 * (l i).s.L ^ 3 := by
    have hr := hs.regular
    have hL := hc.fit
    have hcost := hs.secant_cost (ht.mono fun i h => (l i).p.I_subset _ (h j))
    internal i
    obtain ⟨_, _, hr⟩ := hr
    exact (variation hr hL.fits.pos (ht j) hφ).trans
      (mul_le_mul_of_nonneg_right hcost (pow_nonneg hL.fits.pos.le _))
  have he' : -(step l * err) ≼ Δ * step l * (R l t ^ 2)⁻¹ := by
    growth [he, hΔ, hs.period]
  apply he'.congr
  have hp := step_pos l
  internal i [hp]
  simp only [err, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.inv_apply]
  rw [mul_sub, mul_inv_cancel_left₀ hp.ne']
  abel

lemma size {K' : RepresentativeSequence ℝ} (hpos : Ev i, 0 < K' i)
    (hout : (1 : RepresentativeSequence ℝ) ≺ K') :
    Ev i, ∀ f, ∀ t ∈ (l i).p.I f, ∀ φ, MomentTest (l i).s.L φ →
      |Dr.moment (l i).toRun f t φ| ≤ K' i / (l i).p.R t ^ 2 ∧
      |Dr.momentVar (l i) f t φ| ≤ K' i / (l i).p.R t ^ 2 := by
  simp only [holds_all, holds_imp]
  intro f t ht φ hφ
  have hlo : low l ≼ 1 := by growth [low_range l]
  have hg := hs.tangent_grid (f := fun _ => f) (ht.mono fun _ h _ => h) hφ hlo (hs.single ht)
  have hv := hg.size false false
  have hs := hg.step false
  rw [tangentPair] at hv
  rw [tangentPair, tangentPair, add_sub_cancel_left] at hs
  rw [holds_and]
  constructor
  · growth [hv, hpos, hout, Rpos l t]
  · growth [hs, hpos, hout, Rpos l t, step_pos l]

variable [KernelTheory]

lemma jump (htr : Ev i, (l i).Transfer (Scale.n i)) :
    Ev i, ∀ t ∈ (l i).p.I .euler, ∀ φ, MomentTest (l i).s.L φ →
      |Dr.moment (l i).toRun .visc t φ - Dr.moment (l i).toRun .euler t φ| ≤
        (l i).p.S ^ (-1e-15 : ℝ) / (l i).p.R t ^ 2 ∧
      |Dr.momentVar (l i) .visc t φ - Dr.momentVar (l i) .euler t φ| ≤
        (l i).p.S ^ (-1e-15 : ℝ) / (l i).p.R t ^ 2 := by
  simp only [holds_all, holds_imp]
  intro t ht φ hφ
  have hc := hs.post ht (Δ := low l) (by growth [low_range l]) (holds_of_all fun _ => le_rfl)
    (hs.near htr)
  have hg := hs.tangent_grid (both_times ht) hφ (Growth.refl _) hc
  have hv := hg.jump false
  have hm := hg.mixed
  simp only [tangentPair, add_sub_cancel_left, ← mul_sub] at hv hm
  rw [show fluids true = (fun _ => .visc) from rfl,
    show fluids false = (fun _ => .euler) from rfl] at hv hm
  have hpos : Ev i, 0 < (l i).p.S := holds_of_all fun i => (l i).p.S_pos
  rw [holds_and]
  constructor
  · growth [hv, Rpos l t, hpos, hs.S_large]
  · growth [hm, Rpos l t, hpos, hs.S_large, step_pos l]

lemma moments (htr : Ev i, (l i).Transfer (Scale.n i))
    {K' : RepresentativeSequence ℝ} (hpos : Ev i, 0 < K' i)
      (hout : (1 : RepresentativeSequence ℝ) ≺ K') :
    Ev i, Dr.Moments (l i) (K' i) ((l i).p.S ^ (-1e-15 : ℝ)) := by
  filter_upwards [hs.size hpos hout, hs.jump htr] with i h₁ h₂ using ⟨h₁, h₂⟩

end Setup
end Compare

public theorem comparisonAPI [KernelTheory] : ComparisonAPI where
  compare good regular hK resolved transfer hpos hout :=
    let hs := Compare.Setup.mk' good regular hK resolved
    (hs.close transfer).and (hs.moments transfer hpos hout)

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
