module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohAperture
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfVenue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovSpectrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Gas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRootSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The mass symbol (D6)

Loop integral and smooth symbol estimates at a hard output
frequency; even extension to a compact band; cube continuity.
The sharp estimates are after change of variables by align; the
logarithmic loss fits the subpower convention. See Cone (geometry)
and Aperture (vertex/response estimates) for the two inputs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Angle

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance StableAttractors.Price

open Stat Tay.Component
attribute [local instance] Run.curr

open First.Mass
open Filter MeasureTheory Topology

/-! ### Mass formula -/

@[expose] public section

def polar (g : Mat 4) (η : X 3) (t : Polar) := Root.pol g (cone g η) t

variable [Trial]

/-- One polarized loop test, component i for unit input j.
ξ is the output, η is to be integrated out. -/
def probe (g : Mat 4) (ξ : X 3) (b : Bool) (i j : Index) (a : Bool)
    (t : Polar) (η : X 3) : ℝ :=
  coil g (sign a (cone g η)) (polar g η t) (sign b (cone g ξ)) (unit j) i.1 i.2

def integrand (c : Cell) (x : X 4) (ξ : X 3) (b : Bool) (i j : Index)
    (a : Bool) (t : Polar) (η : X 3) : ℝ :=
  (spectrum c).d x η * probe (c.g x) ξ b i j a t η

def core (c : Cell) (x : X 4) (ξ : X 3) (b : Bool) (i j : Index) : ℝ :=
  ∑ a, ∑ t, ∫ η, integrand c x ξ b i j a t η

/-- Read off the future sheet, cutting to a fixed hard band. -/
def positive (c : Cell) (W : ℝ) (i j : Index) (x k : X 4) : ℝ :=
  ball (W⁻¹ • k) * (1 - ball (W • k.tail)) *
    Real.smoothTransition (W * (c.g x).inv.mv k 0) *
    core c x k.tail false i j

/-- The mass multiplier. -/
def sensor (c : Cell) (W : ℝ) : Box :=
  fun i j z =>
    let k := freq⁻¹ • z.2
    positive c W i j z.1 k + positive c W i j z.1 (-k)

def Coverage (c : Cell) (W : ℝ) : Prop :=
  ∀ x, x ≠ 0 → ∀ η, (spectrum c).d x η ≠ 0 →
    len η ≤ W ∧ 2 ≤ W * len η ∧ len (cone (c.g x) η) ≤ W ∧
      1 ≤ W * Ray.vel (c.g x) 0 η 0

end

section
variable [Trial] (c : Cell)

lemma core_symm (x : X 4) (ξ : X 3) (b : Bool) (i j : Index) :
    core c x ξ b i.swap j = core c x ξ b i j := by
  have h (a t η) : probe (c.g x) ξ b i.swap j a t η = probe (c.g x) ξ b i j a t η :=
    coil_symm ..
  simp only [core, integrand, h]

lemma sensor_symm (W : ℝ) (i : Index) :
    sensor c W i.swap = sensor c W i := by
  funext j z
  simp [sensor, positive, core_symm]

lemma sensor_echo (hg : DSS.Per per c.g) (hd : DSS.Per per (spectrum c).d)
    (W : ℝ) (i j : Index) :
    DSS.echoSym per (entry (sensor c W) i j) := by
  intro k x
  simp only [entry, sensor, positive, core, integrand, hg x, hd x]

lemma sensor_even (W : ℝ) (i j : Index) (x k : X 4) :
    sensor c W i j (x, -k) = sensor c W i j (x, k) := by
  simp [sensor, add_comm]

lemma sensor_real (W : ℝ) (i j : Index) :
    DSS.realSym (entry (sensor c W) i j) := by
  intro x _ k
  simp [entry, sensor_even]

lemma core_even {x : X 4} (hg : Temporal (c.g x)) (ξ : X 3) (i j : Index) :
    core c x ξ true i j = core c x ξ false i j := by
  have h (a t η) :
      probe (c.g x) ξ true i j a t η = probe (c.g x) ξ false i j (!a) t η := by
    have s : sign a (cone (c.g x) η) = -sign (!a) (cone (c.g x) η) := by
      cases a <;> simp [sign]
    rw [probe, probe, s]
    simp [sign, coil_neg _ _ _ _ hg]
  simp [core, integrand, h, add_comm]

omit [Trial] in
lemma cone_tail (g : Mat 4) (ξ : X 3) : (cone g ξ).tail = ξ := by simp [cone, Ray.cov]

public lemma sensor_core {c : Cell} {W : ℝ} (hw : 0 < W) (h : Coverage c W)
    {x : X 4} (hx : x ≠ 0) (hg : Temporal (c.g x)) {ξ : X 3} (hd : (spectrum c).d x ξ ≠ 0)
    (b : Bool) (i j : Index) :
    sensor c W i j (x, freq • sign b (cone (c.g x) ξ)) = core c x ξ b i j := by
  let k := cone (c.g x) ξ
  obtain ⟨_, hlo, hhi, hv⟩ := h x hx ξ hd
  change 1 ≤ W * (c.g x).inv.mv k 0 at hv
  have hv' : W * (c.g x).inv.mv (-k) 0 ≤ 0 := by
    rw [Mat.mv_neg, Pi.neg_apply, mul_neg]
    price
  have ha : ball (W⁻¹ • k) = 1 := by
    apply ball_one
    rwa [len_smul, abs_of_pos (inv_pos.mpr hw), inv_mul_le_iff₀ hw, mul_one]
  have hb : ball (W • ξ) = 0 := ball_zero (by rwa [len_smul, abs_of_pos hw])
  have hp : sensor c W i j (x, freq • k) = core c x ξ false i j := by
    unfold sensor
    simp only [inv_smul_smul₀ freq_pos.ne', positive, ha,
      Real.smoothTransition.one_of_one_le hv, Real.smoothTransition.zero_of_nonpos hv']
    simp [k, cone_tail, hb]
  cases b
  · exact hp
  · rw [core_even c hg]
    change sensor c W i j (x, freq • -k) = _
    rw [smul_neg, sensor_even, hp]

end

/-! ### Choosing the hard band

A single W will serve the whole family. -/

variable [Run] {c : ℋ Cell} {W : ℋ ℝ}

public structure Setup (c : ℋ Cell) (W : ℋ ℝ) : Prop where
  bg : Roll.Background c
  pos : Ev (0 < W)
  mag : N.Mag 0 W
  coverage : Ev (Coverage c W)

lemma coverage_large (hc : Roll.Background c) {r : ℝ} (hr : 0 < r) :
    Ev (Coverage c (freq ^ r)) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    Ev.forall_iff.mpr fun η => Ev.imp_iff.mpr fun hd => ?_
  have hm := hc.climate.banked hx
  have hy := (spectrum_regular hc).d_hard x hx η hd
  have hk : N.g.Dom (cone (c.g x) η) 1 := hm.cone_bd hy false
  have hv : Ev (0 < Ray.vel (c.g x) 0 η 0) := by
    evt [hm.temporal, nz hy] with t h
    exact vel_pos t h
  simp only [Ev.and_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dominance! only [power_info, hr, hy, sizes η, hk, sizes (cone (c.g x) η), hv,
      hm.adm.lo_vel (p := η)]

public lemma exists_width {c : ℋ (X 4 → Cell)}
    (hc : ∀ u : ℋ (X 4), Ev (u ∈ cube) → Roll.Background (c u)) :
    ∃ W : ℋ ℝ, ∀ u : ℋ (X 4), Ev (u ∈ cube) → Setup (c u) W := by
  obtain ⟨r, hr, h⟩ := Spillover.tiny
    (fun r => ∀ u ∈ cube, Coverage (c u) (freq ^ r)) fun r hr =>
      Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => coverage_large (hc u hu) hr
  refine ⟨freq ^ r, fun u hu => ⟨hc u hu, Ev.all (Real.rpow_pos_of_pos freq_pos _),
    hr.mag_rpow N, ?_⟩⟩
  evt [h, hu]
  exact h u hu

/-- Frequencies outside the hard regime are outside an annulus carrying
spectral support. -/
public lemma Setup.outside (h : Setup c W) {η : ℋ (X 3)} (hy : ¬ N.Mag 0 η) :
    Ev (∀ᶠ y in 𝓝 η, ∀ x, x ≠ 0 → (spectrum c).d x y = 0) := by
  have he : ¬ Ev (len η ≤ W ∧ 2 ≤ W * len η) := by
    intro hbad
    apply hy
    dominance only [h.mag, sizes η, Ev.and_iff.mp hbad]
  evt [Ev.not_iff.mpr he, h.coverage] with hn hc
  have hs : IsClosed {y : X 3 | len y ≤ W ∧ 2 ≤ W * len y} :=
    (isClosed_le continuous_len continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul continuous_len))
  filter_upwards [hs.isOpen_compl.mem_nhds hn] with y hy x hx
  by_contra hd
  exact hy ⟨(hc x hx y hd).1, (hc x hx y hd).2.1⟩

/-! ### Estimates for the polarized integrands -/

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {z : ℋ E} {w : ℋ (ι → ℝ)}
  {ζ y : ℋ (E → X 3)} {x : ℋ (E → X 4)} {g : ℋ (E → Mat 4)}

public lemma Stage.polar_sym (hg : Stage z w g) (hy : S z w 1 y)
    (he : N.Mag 0 (y z)) (t : Polar) :
    S z w 1 (fun v => polar (g v) (y v) t) := by
  have s : Beam.Path.Spot (g z) (y z) := ⟨hg.banked, he⟩
  let := Root.matAxes (d := 4) (e := 4)
  exact (s.pol_sym.comp (f := fun v => (g v, y v)) (hg.metric.prodMk hy).drift.fits_one).apply t

public lemma Stage.probe_sym (hg : Stage z w g)
    (hz : S z w 1 ζ) (hz' : N.Mag 0 (ζ z))
    (hy : S z w 1 y) (hy' : N.Mag 0 (y z))
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) :
    S z (relax w) (freq^θ) (fun v => probe (g v) (ζ v) b i j a t (y v)) :=
  ((hg.crude
    (S.sign (hg.cone_sym hy hy'.2) a) (hg.polar_sym hy hy' t)
    (S.sign (hg.cone_sym hz hz'.2) b) (Gauge.Sym.fixed (unit j))).2.apply i.1).apply i.2

lemma density_sym (hc : Roll.Background c) (hne : Ev (x z ≠ 0))
    (hx : S z w (len (x z)) x) (hy : S z w 1 y) :
    S z w 1 (fun v => (spectrum c).d (x v) (y v)) :=
  ((spectrum_regular hc).d_sym _ hne (y z)).comp
    (f := fun v => (x v, y v))
    ((hx.drift.fits (fun _ => by dominance)).prodMk hy.drift.fits_one)

omit [NormedSpace ℝ E] in
lemma vanishes (h : Setup c W) (hne : Ev (x z ≠ 0))
    (hx : Ev (ContinuousAt x z)) (hy : Ev (ContinuousAt y z))
    (he : ¬ N.Mag 0 (y z)) :
    Ev (∀ᶠ v in 𝓝 z, (spectrum c).d (x v) (y v) = 0) := by
  evt [hne, hx, hy, h.outside he] with hn hx hy ho
  filter_upwards [hx.eventually_ne hn, hy.eventually ho] with v hv h
  exact h _ hv

lemma integrand_uc (h : Setup c W) (hne : Ev (x z ≠ 0))
    (hx : S z w (len (x z)) x) (hz : S z w 1 ζ) (hz' : N.Mag 0 (ζ z))
    (hy : Ev (ContinuousAt y z)) (hy' : N.Mag 0 (y z) → S z w 1 y)
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) :
    UCAt ⊤ (fun v => integrand c (x v) (ζ v) b i j a t (y v)) z := by
  by_cases he : N.Mag 0 (y z)
  · have hp := (stage h.bg hne hx).probe_sym hz hz' (hy' he) he b i j a t
    exact (density_sym h.bg hne hx (hy' he)).uc.bilinear hp.uc (ContinuousLinearMap.mul ℝ ℝ)
  · apply (UCAt.const 0).congr
    evt [vanishes h hne hx.uc.continuous hy he] with h
    exact h.mono fun _ hv => by simp [integrand, hv]

/-! ### Aligned integral

A fixed output ξ will move to ζ. Align the integration variable,
η ↦ align ξ ζ η. The estimate at fixed η now has an integrable
majorant (up to subpower). Differentiation is justified separately
by joint smoothness and compact support.
-/

section
variable {ξ η : ℋ (X 3)}

def tracking [Trial] (ξ : X 3) (c : Cell) (x : X 4) (ζ : X 3)
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) (η : X 3) : ℝ :=
  jac ξ ζ * integrand c x ζ b i j a t (align ξ ζ η)

lemma tracking_sym (h : Setup c W) (hne : Ev (x z ≠ 0))
    (hx : S z w (len (x z)) x) (hz : S z w 1 ζ) (hz' : N.Mag 0 (ζ z))
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) (η : ℋ (X 3)) :
    S z w (weight (ζ z) η) (fun v => tracking (ζ z) c (x v) (ζ v) b i j a t η) := by
  have hy := Align.map_sym hz' hz
    (Gauge.Sym.const (show N.g.Dom η ‖η‖ by dominance))
  by_cases he : N.Mag 0 η
  · have hy' := hy.mono (show N.g.Dom ‖η‖ 1 by dominance only [he])
    have hg := stage h.bg hne hx
    have hp := hg.coil_sharp (near h.bg hne hx) hz hz' he a b
      (hg.polar_sym hy' (by simpa [align_self]) t) (Gauge.Sym.fixed (unit j))
    have hd := density_sym h.bg hne hx hy'
    exact ((Align.jac_bounded hz' hz).mul (hd.mul ((hp.apply i.1).apply i.2))).mono
      (by simpa using tariff_dom hz' he)
  · have hv := vanishes h hne hx.uc.continuous hy.uc.continuous (by simpa [align_self])
    apply Gauge.Sym.zero.congr
    evt [hv] with h
    exact h.mono fun _ he => by simp [tracking, integrand, he]

lemma tracking_uc [Fintype ι] (h : Setup c W) (hne : Ev (x z ≠ 0))
    (hx : S z w (len (x z)) x) (hz : S z w 1 ζ) (hz' : N.Mag 0 (ζ z))
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) (η : ℋ (X 3)) :
    UCAt ⊤ (fun p => tracking (ζ z) c (x p.1) (ζ p.1) b i j a t p.2) (z, η) := by
  let u : ℋ (ι ⊕ Fin 3 → ℝ) := Sum.elim w (fun _ => 1)
  have hf : N.g.Fits ⊤ Prod.fst (z, η) u w := .fst_proj
  have hs : S (z, η) u (1+‖η‖) Prod.snd :=
    (Gauge.Drift.id.comp (f := Prod.snd) Gauge.Fits.snd_proj).mono (by dominance)
      |>.sym (show N.g.Dom η _ by dominance)
  have hz₂ := hz.comp (f := Prod.fst) hf
  have hy := Align.map_sym hz' hz₂ hs
  refine (Align.jac_bounded hz' hz₂).uc.bilinear
    (integrand_uc h (x := fun p : E × X 3 => x p.1) (z := (z, η)) hne
      (hx.comp (f := Prod.fst) hf) hz₂ hz' hy.uc.continuous ?_ b i j a t)
    (ContinuousLinearMap.mul ℝ ℝ)
  intro he
  change N.Mag 0 (align (ζ z) (ζ z) η) at he
  simp only [align_self] at he
  exact hy.mono (by dominance only [he])

omit [NormedSpace ℝ E] [Axes E ι] in
lemma tracking_support (h : Setup c W) (hne : Ev (x z ≠ 0))
    (hx : Ev (ContinuousAt x z)) (hz : Ev (ContinuousAt ζ z))
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) :
    Ev (∀ᶠ v in 𝓝 z, Function.support (tracking (ζ z) c (x v) (ζ v) b i j a t)
      ⊆ Metric.closedBall 0 (2 * W)) := by
  evt [h.coverage, hne, hx, hz] with hc hn hx hz
  filter_upwards [hx.eventually_ne hn, hz.eventually (aligned (E := ℝ) _)]
    with v hv ha y hy
  have hd : (spectrum c).d (x v) (align (ζ z) (ζ v) y) ≠ 0 := by
    intro he
    exact hy (by simp [tracking, integrand, he])
  exact mem_closedBall_zero_iff.mpr ((norm_le_len y).trans
    ((ha.2 y).trans (by price only [(hc _ hv _ hd).1])))

lemma core_sym [Fintype ι] (h : Setup c W) (hne : Ev (x z ≠ 0))
    (hx : S z w (len (x z)) x) (hz : S z w 1 ζ) (hz' : N.Mag 0 (ζ z))
    (b : Bool) (i j : Index) :
    S z w 1 (fun v => core c (x v) (ζ v) b i j) := by
  unfold core
  refine Gauge.Sym.sum _ fun a _ => Gauge.Sym.sum _ fun t _ => ?_
  let f : ℋ (E → X 3 → ℝ) := fun v => tracking (ζ z) c (x v) (ζ v) b i j a t
  have hj (n : ℕ) (_ : (n : ℕ∞) ≤ ⊤) : Ev (IntJet n volume f z) := by
    have hc : Ev (∀ η, CAt n (Function.uncurry f) (z, η)) :=
      Ev.forall_iff.mpr fun η => tracking_uc h hne hx hz hz' b i j a t η n le_top
    evt [hc, tracking_support h hne hx.uc.continuous hz.uc.continuous b i j a t] with hc hs
    exact intJet_compact_support (isCompact_closedBall ..) (fun y _ => hc y) hs
  apply (Gauge.sym_integral_of_jet hj (weight_mass (nz hz'))
    (tracking_sym h hne hx hz hz' b i j a t)).congr
  evt [hz.uc.continuous] with hz
  exact (hz.eventually (aligned (E := ℝ) _)).mono fun _ ha => ha.1 _

end

/-! ### Extension to the full symbol -/

def Region (W : ℝ) (k : X 4) : Prop :=
  len (W⁻¹ • k) ≤ 2 ∧ 1 ≤ len (W • k.tail)

omit [Run] in
lemma region_closed (W : ℝ) : IsClosed {k | Region W k} := by
  have h₁ : Continuous (fun k : X 4 => len (W⁻¹ • k)) := by fun_prop
  have h₂ : Continuous (fun k : X 4 => len (W • k.tail)) := by fun_prop
  exact (isClosed_le h₁ continuous_const).inter (isClosed_le continuous_const h₂)

omit [Run] in
lemma positive_out [Trial] (c : Cell) {W : ℝ} (i j : Index) (x : X 4) {k : X 4}
    (h : ¬ Region W k) :
    positive c W i j x k = 0 := by
  rcases not_and_or.mp h with hu|hl
  · simp [positive, ball_zero (not_le.mp hu).le]
  · simp [positive, ball_one (not_le.mp hl).le]

lemma region_hard {k : ℋ (X 4)} (hw : N.Mag 0 W) (h : Ev (Region W k)) :
    N.Bd 0 k ∧ N.Mag 0 k.tail := by
  have ht : Ev (‖k.tail‖ ≤ ‖k‖) := by evt []; exact X.norm_tail_le k
  constructor <;> dominance! only [hw, Ev.and_iff.mp h, sizes (W⁻¹ • k),
    sizes (W • k.tail), ht]

lemma positive_sym [Fintype ι] {k : ℋ (E → X 4)}
    (h : Setup c W) (hne : Ev (x z ≠ 0)) (hx : S z w (len (x z)) x)
    (hk : S z w (1+‖k z‖) k) (i j : Index) :
    S z w 1 (fun v => positive c W i j (x v) (k v)) := by
  by_cases hr : Ev (Region W (k z))
  · obtain ⟨hk₀, ht⟩ := region_hard h.mag hr
    have hk' : S z w 1 k := hk.mono (by dominance only [hk₀])
    have hy : S z w 1 (fun v => (k v).tail) := hk'.clm (X.tailL 3)
    have hc := core_sym h hne hx hy ht false i j
    have hd := ((stage h.bg hne hx).inv.mv hk').apply 0
    have hw : S z w 1 (fun _ => W) := Gauge.Sym.const (by dominance only [h.mag])
    have hi : S z w 1 (fun _ => W⁻¹) := Gauge.Sym.const (by dominance only [h.mag])
    have hu := ball_sym ((hi.smul hk').mono (by dominance only))
    have hl := ball_sym ((hw.smul hy).mono (by dominance only))
    have hp := transition_sym ((hw.mul hd).mono (by dominance only))
    simpa [positive] using ((hu.mul ((Gauge.Sym.fixed (1 : ℝ)).sub hl)).mul hp).mul hc
  · apply Gauge.Sym.zero.congr
    evt [Ev.not_iff.mpr hr, hk.uc.continuous] with hr hk
    exact (hk.eventually ((region_closed W).isOpen_compl.mem_nhds hr)).mono
      fun _ hy => positive_out _ _ _ _ hy

public lemma Setup.good (h : Setup c W) : Good (sensor c W) where
  real i j := Ev.all (sensor_real c W i j)
  echo i j := by
    evt [h.bg.inputs.per_g, spectrum_per h.bg] with hg hd
    exact sensor_echo c hg hd.1 W i j
  symm := Ev.all (sensor_symm c W)
  bounds i j z hz := by
    let r := DSS.standard N.g
    have hb : Ev (Torus.br z.2 ≤ 1 + len z.2) := Ev.all (Torus.br_le _)
    have hk : S z (r.cap z) (1+‖freq⁻¹ • z.2‖) (fun p => freq⁻¹ • p.2) :=
      ((Gauge.Sym.const .refl).smul (r.sym_k z)).mono
        (by
          change N.g.Dom (freq⁻¹ * Torus.br z.2) (1+‖freq⁻¹ • z.2‖)
          dominance only [power_info, hb, DSS.Regime.br_facts z, sizes z.2])
    have hn : S z (r.cap z) (1+‖-(freq⁻¹ • z.2)‖) (fun p => -(freq⁻¹ • p.2)) :=
      hk.neg.mono (by dominance only)
    have hp := positive_sym h (x := Prod.fst) (k := fun p => freq⁻¹ • p.2)
      hz (r.sym_x hz) hk i j
    have hm := positive_sym h (x := Prod.fst) (k := fun p => -(freq⁻¹ • p.2))
      hz (r.sym_x hz) hn i j
    simp only [Real.rpow_zero, mul_one]
    exact (hp.add hm).clm Complex.ofRealCLM

/-! ### Continuity in the family parameter

Only pointwise parameter continuity of d (from Roll and Spectrum)
is needed: use dominated convergence for the integral. -/

public lemma identity_sym (hz : N.g.Dom z 1) : S z 1 1 (fun v => v) :=
  Gauge.Drift.id.sym hz

lemma probe_regular {m : ℋ (Mat 4)} {ξ η : ℋ (X 3)} (hm : InBank m)
    (hx : N.Mag 0 ξ) (hy : N.Mag 0 η)
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) :
    Ev (ContinuousAt (fun g => probe g ξ b i j a t η) m) ∧
      N.Bd θ (probe m ξ b i j a t η) := by
  let := Root.matAxes (d := 4) (e := 4)
  have hs : Stage m 1 (fun v => v) := ⟨hm, identity_sym hm.adm.bd⟩
  have hp := hs.probe_sym (Gauge.Sym.const (by dominance only [hx])) hx
    (Gauge.Sym.const (by dominance only [hy])) hy b i j a t
  exact ⟨hp.uc.continuous, by dominance! only [hp.val, power_info]⟩

abbrev majorant [Trial] (W : ℝ) := (Metric.closedBall (0 : X 3) W).indicator (fun _ => freq)

lemma domination {x : ℋ (X 4)} {ξ : ℋ (X 3)}
    (h : Setup c W) (hx : Ev (x ≠ 0)) (hz : N.Mag 0 ξ)
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) :
    Ev (Continuous (integrand c x ξ b i j a t) ∧
      ∀ η, ‖integrand c x ξ b i j a t η‖ ≤ majorant W η) := by
  apply Ev.and_iff.mpr
  constructor
  · simp only [continuous_iff_continuousAt]
    refine Ev.forall_iff.mpr fun η =>
      (integrand_uc (z := η) (x := fun _ => x) (y := fun v => v) (w := 1)
        h hx (Gauge.Sym.const (sizes x).2.1) (Gauge.Sym.const (by dominance only [hz]))
        hz (by evt []; exact continuousAt_id) (fun he => identity_sym (by dominance only [he]))
        b i j a t).continuous
  · refine Ev.forall_iff.mpr fun η => ?_
    by_cases hd : Ev ((spectrum c).d x η ≠ 0)
    · have hy := (spectrum_regular h.bg).d_hard x hx η hd
      have he : N.g.Dom ((spectrum c).d x η) 1 := ((spectrum_regular h.bg).d_sym x hx η).val
      have hp := (probe_regular (h.bg.climate.banked hx) hz hy b i j a t).2
      have hs : Ev (‖integrand c x ξ b i j a t η‖ ≤ freq) := by
        unfold integrand
        dominance! only [hp, he, constants, power_info]
      evt [h.coverage, hx, hd, hs] with hc hx hd hs
      have hm := mem_closedBall_zero_iff.mpr ((norm_le_len η).trans (hc x hx η hd).1)
      simpa [majorant, hm]
    · evt [Ev.not_iff.mpr hd] with hd
      simp only [integrand, not_not.mp hd, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => freq_pos.le) _

local instance : Inhabited cube := ⟨⟨0, by simp [cube]⟩⟩

section
variable {c : ℋ (cube → Cell)}
  (h : ∀ u : ℋ cube, Setup (c u) W)
  (hc : Ev (Continuous c)) {x : ℋ (X 4)}

omit [Run] in
include hc in
lemma continuous_metric : Ev (Continuous (fun u => (c u).g x)) := by
  evt [hc] with hc
  exact (continuous_apply x).comp hc.fst

include h hc

lemma continuous_density (η : ℋ (X 3)) :
    Ev (Continuous (fun u => (spectrum (c u)).d x η)) := by
  have hj : Roll.JCell c := by
    refine Roll.jcell (fun u => (h u).bg.inputs) ?_ ?_
    · evt [hc] with hc
      exact fun x _ => (continuous_apply x).comp hc.fst
    · evt [hc] with hc
      exact fun x η _ _ => (continuous_apply η).comp ((continuous_apply x).comp hc.snd.fst)
  evt [continuous_spectrum_d hj (fun u => (h u).bg)] with hd
  exact (continuous_apply η).comp (hd x)

variable (hx : Ev (x ≠ 0))
include hx

lemma continuous_integrand {ξ : ℋ (X 3)} (hz : N.Mag 0 ξ)
    (b : Bool) (i j : Index) (a : Bool) (t : Polar) (η : ℋ (X 3)) :
    Ev (Continuous (fun u => integrand (c u) x ξ b i j a t η)) := by
  by_cases hy : N.Mag 0 η
  · simp only [continuous_iff_continuousAt]
    refine Ev.forall_iff.mpr fun u => ?_
    have hp := (probe_regular ((h u).bg.climate.banked hx) hz hy b i j a t).1
    evt [hp, continuous_metric (x := x) hc, continuous_density (x := x) h hc η]
      with hp hg hd
    exact hd.continuousAt.mul (hp.comp (f := fun u => (c u).g x) hg.continuousAt)
  · have he : Ev (∀ u, (spectrum (c u)).d x η = 0) := by
      refine Ev.forall_iff.mpr fun u => ?_
      evt [hx, (h u).outside hy] with hx ho
      exact ho.self_of_nhds x hx
    evt [he] with he
    simp [integrand, he, continuous_const]

lemma continuous_core {ξ : ℋ (X 3)} (hz : N.Mag 0 ξ) (b : Bool) (i j : Index) :
    Ev (Continuous (fun u => core (c u) x ξ b i j)) := by
  have he : Ev (∀ a t, Continuous (fun u => ∫ η, integrand (c u) x ξ b i j a t η)) := by
    refine Ev.forall_finite.mpr fun a => Ev.forall_finite.mpr fun t => ?_
    let f : ℋ (cube → X 3 → ℝ) := fun u => integrand (c u) x ξ b i j a t
    have hi : Ev (∀ η, Continuous (fun u => f u η)) :=
      Ev.forall_iff.mpr (continuous_integrand h hc hx hz b i j a t)
    have hd : Ev (∀ u, Continuous (f u) ∧ ∀ η, ‖f u η‖ ≤ majorant W η) :=
      Ev.forall_iff.mpr (fun u => domination (h u) hx hz b i j a t)
    evt [hi, hd] with hi hd
    refine continuous_of_dominated (fun u => (hd u).1.aestronglyMeasurable)
      (fun u => .of_forall (hd u).2) ?_ (.of_forall hi)
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall ..))
  evt [he] with he
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun t _ => he a t

lemma continuous_velocity (k : ℋ (X 4)) :
    Ev (Continuous (fun u => ((c u).g x).inv.mv k 0)) := by
  simp only [continuous_iff_continuousAt]
  refine Ev.forall_iff.mpr fun u => ?_
  let := Root.matAxes (d := 4) (e := 4)
  have hm := (h u).bg.climate.banked hx
  have hs : Stage ((c u).g x) 1 (fun v => v) := ⟨hm, identity_sym hm.adm.bd⟩
  have hk : N.g.Dom k ‖k‖ := by dominance
  have hv := ((hs.inv.mv (Gauge.Sym.const hk)).apply 0).uc.continuous
  evt [hv, continuous_metric (x := x) hc] with hv hg
  exact hv.comp (f := fun u => (c u).g x) hg.continuousAt

lemma continuous_positive (k : ℋ (X 4)) (i j : Index) :
    Ev (Continuous (fun u => positive (c u) W i j x k)) := by
  by_cases hr : Ev (Region W k)
  · have hz := (region_hard (h default).mag hr).2
    evt [continuous_velocity h hc hx k, continuous_core h hc hx hz false i j]
      with hv hs
    exact (continuous_const.mul (Real.smoothTransition.continuous.comp
      (continuous_const.mul hv))).mul hs
  · evt [Ev.not_iff.mpr hr] with hr
    simp_rw [fun u => positive_out (c u) i j x hr]
    exact continuous_const

end

public lemma sensor_family {c : ℋ (X 4 → Cell)} (hc : Ev (ContinuousOn c cube))
    (h : ∀ u : ℋ (X 4), Ev (u ∈ cube) → Setup (c u) W) :
    ∃ M : ℋ (X 4 → MOp), Family (fun u => sensor (c u) W) M := by
  refine family_exists _ ?_ (fun u hu => (h u hu).good)
  refine Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j =>
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
      Ev.forall_iff.mpr fun k => ?_
  have h' (u : ℋ cube) : Setup (cube.domRestrict c u) W := h u (Ev.all u.property)
  have hc' : Ev (Continuous (cube.domRestrict c)) := by
    evt [hc] with hc
    exact continuousOn_iff_continuous_domRestrict.mp hc
  evt [continuous_positive h' hc' hx (freq⁻¹ • k) i j,
    continuous_positive h' hc' hx (-(freq⁻¹ • k)) i j] with hp hn
  exact continuousOn_iff_continuous_domRestrict.mpr (hp.add hn)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Freeze.Angle
