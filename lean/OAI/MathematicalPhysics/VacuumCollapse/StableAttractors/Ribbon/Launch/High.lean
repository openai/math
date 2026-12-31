module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Bounds

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODERhythm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Low

-- end internal

/-!
# High trajectory estimates

ERibbon.1. Main results at the end.

Costs: the output takes y-label cost ℓ⁻¹ (even in macro estimates).
See `Meter`. For low orders with unit costs just run the test also with
ℓ = R = 1 and finite k. The plot cost used in the test is passed through.

* Symbol calculus with a factor R gained on positive derivatives (`Gain`).
  General estimate `gain_solution` via ODE with moving boxes.
* Cost inequalities to pay for transverse position derivatives; mask routing.
* Deep leg: integrate displacement with varying, anisotropic widths.
* Master leg: seam at mid, integrate state and parallel transport.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch

set_option autoImplicit false
open scoped Accelerate

open Filter Topology Set Function
open Ray (Phase)

variable {n : ℕ}

/-- Smooth dependence and high estimates through the comoving leg. -/
public structure DeepHigh (K : Scale) (M : ℋ (X n → Launch)) (p : ℋ (X n)) (D : Meter n)
    (s : ℋ ℝ) (w : ℋ (Phase 3)) : Prop where
  deep : Ev (∀ᶠ q in 𝓝 (p, s, w), (M q.1).Deep q.2.1 q.2.2)
  reg : UCAt ⊤ (fun q => (M q.1).Z q.2.1 q.2.2) (p, s, w)
  reg_state : UCAt ⊤ (fun q => (M q.1).state q.2.1 q.2.2) (p, s, w)
  z : D.TailBound K p (fun q x => (M q).Z x.1 x.2 - x.2) (s, w) D.finalCap s

/-- And through the leg in master, including parallel transport. -/
public structure ArcHigh (K : Scale) (M : ℋ (X n → Launch)) (p : ℋ (X n)) (D : Meter n)
    (s : ℋ ℝ) (w : ℋ (Phase 3)) : Prop where
  runs : Ev (∀ᶠ q in 𝓝 (p, s, w), (M q.1).Runs q.2.1 q.2.2)
  reg : UCAt ⊤ (fun q => (M q.1).state q.2.1 q.2.2) (p, s, w)
  reg_B : UCAt ⊤ (fun q => (M q.1).B q.2.1 q.2.2) (p, s, w)
  state : D.Bound K p (fun q => uncurry (M q).state) (s, w) D.finalCap 1
  B : D.Bound K p (fun q => uncurry (M q).B) (s, w) D.finalCap 1

-- begin internal

section
open Gauge Ode MeasureTheory

variable {D : Meter n} {K : Scale} {s t r ε : ℋ ℝ}

/-! ## Discounted symbols -/

lemma Meter.Valid.one (h : D.Valid) : Ev (1 ≤ D.R) := h.bounds.mono fun e => e.1

lemma Meter.Valid.ne (h : D.Valid) : Ev (D.R ≠ 0) :=
  h.one.mono fun e => (zero_lt_one.trans_le e).ne'

lemma Meter.Valid.discount (h : D.Valid) (s : ℋ ℝ) : K.g.Dom (s / D.R) s :=
  .of_le (by
    evt [h.one] with e
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le e)]
    exact div_le_self (abs_nonneg _) e)

lemma dom_div (h : K.g.Dom s t) (r : ℋ ℝ) : K.g.Dom (s / r) (t / r) := by
  simp only [div_eq_mul_inv]
  exact h.mul_right _

lemma dom_between (h : Ev (0 ≤ s ∧ s ≤ t)) : K.g.Dom s t :=
  .of_le (h.mono fun h => by
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2.trans (le_abs_self _))

section
variable {P E F ι J : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℋ P} {c : ℋ (ι → ℝ)} {m : Mask ι} {f g : ℋ (P → E)}

/-- Like `Meter.Bound`, with flexible input layout. -/
def Gain (K : Scale) (D : Meter n) (f : ℋ (P → E)) (p : ℋ P)
    (c : ℋ (ι → ℝ)) (s : ℋ ℝ) (m : Mask ι) : Prop :=
  K.g.Sym D.k f p c s m ∧ K.g.Drift D.k f p c (s / D.R) m

namespace Gain

lemma mono (h : Gain K D f p c s m) (hle : K.g.Dom s t) : Gain K D f p c t m :=
  ⟨h.1.mono hle, h.2.mono (dom_div hle _)⟩

lemma congr (h : Gain K D f p c s m) (he : Ev (g =ᶠ[𝓝 p] f)) : Gain K D g p c s m :=
  ⟨h.1.congr he, h.2.congr he⟩

lemma shift {q : ℋ P} (h : Gain K D f p c s m) (he : Ev (q = p)) : Gain K D f q c s m :=
  ⟨h.1.repoint he, h.2.repoint he⟩

lemma mk (hD : D.Valid) (hv : K.g.Dom (f p) s)
    (hd : K.g.Drift D.k f p c (s / D.R) m) : Gain K D f p c s m :=
  ⟨(hd.mono (hD.discount s)).sym hv, hd⟩

lemma const {x : ℋ E} (hx : K.g.Dom x s) : Gain K D (fun _ => x) p c s m :=
  ⟨.const hx, .const _⟩

lemma add (hf : Gain K D f p c s m) (hg : Gain K D g p c s m) :
    Gain K D (fun y => f y + g y) p c s m :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma prod {g : ℋ (P → F)} (hf : Gain K D f p c s m) (hg : Gain K D g p c s m) :
    Gain K D (fun y => (f y, g y)) p c s m :=
  ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩

lemma fst {f : ℋ (P → E × F)} (h : Gain K D f p c s m) :
    Gain K D (fun y => (f y).1) p c s m :=
  ⟨h.1.fst, h.2.fst⟩

lemma snd {f : ℋ (P → E × F)} (h : Gain K D f p c s m) :
    Gain K D (fun y => (f y).2) p c s m :=
  ⟨h.1.snd, h.2.snd⟩

lemma apply [Fintype J] {f : ℋ (P → J → E)} (h : Gain K D f p c s m) (j : J) :
    Gain K D (fun y => f y j) p c s m :=
  ⟨h.1.apply j, h.2.apply j⟩

lemma pi [Fintype J] {f : ℋ (P → J → E)}
    (h : ∀ j, Gain K D (fun y => f y j) p c s m) : Gain K D f p c s m :=
  ⟨.pi fun j => (h j).1, .pi fun j => (h j).2⟩

lemma coord [Axes E J] (h : Gain K D f p c s m) (i : J) :
    Gain K D (fun y => Axes.coord i (f y)) p c s m :=
  ⟨h.1.coord i, h.2.coord i⟩

lemma of_coord [Axes E J] [Fintype J]
    (h : ∀ i : J, Gain K D (fun y => Axes.coord i (f y)) p c s m) : Gain K D f p c s m :=
  ⟨.of_coord fun j => (h j).1, .of_coord fun j => (h j).2⟩

lemma fits [Axes E J] (h : Gain K D f p c 1 m) (hD : D.Valid) :
    K.g.Fits D.k f p c (fun _ => D.R) m := by
  refine h.2.fits fun _ => Dom.of_le ?_
  evt [hD.ne] with e
  rw [one_div, mul_inv_cancel₀ e]
  exact le_rfl

/-- Smooth postcomposition (at the standard part) preserves the discount on
positive derivatives: apply a difference estimate with the constant jet. -/
lemma smooth [Fintype ι] [FiniteDimensional ℝ E] (h : Gain K D f p c 1 m)
    (hD : D.Valid) {a : E → F} {z : E} (hz : Cv (f p) z) (ha : CAt ⊤ a z) :
    Gain K D (fun y => a (f y)) p c 1 m := by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  refine mk hD (hz.post ha.continuousAt).dom.of_ordinary ?_
  have he := h.2.center.comp_sub_one (g := a) h.1.drift (.const _) (fun y hy => by
    have he : Ev (f p = y) := by
      evt [hy]
      symm
      simpa only [segment_same, mem_singleton_iff] using hy
    exact ((CvJet.fixed ha (hz.congr_ev he)).sym.lower le_top).drift.of_ordinary)
  exact (he.drift.add (Drift.const (a (f p)))).congr
    (Ev.all <| Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

end Gain

lemma gain_fits [Axes E J] [Fintype J] (hD : D.Valid)
    (hf : K.g.Fits D.k f p c (fun _ => D.R) m)
    (hv : K.g.Dom (f p) 1) : Gain K D f p c 1 m :=
  .mk hD hv (by simpa only [one_div] using hf.drift hD.ne)

end

/-! ## High ODE estimate -/

/-- Box estimate in phase space. The output width is σ/R at positive
derivatives, σ for value. In the deep leg, y is the correction to initial
data; in the master leg it is the state itself. -/
lemma gain_solution
    {P E ι J : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E J] [Fintype J]
    {p : ℋ P} {c : ℋ (ι → ℝ)} {m : Mask ι}
    {v : ℋ (P → ℝ → E → E)} {y : ℋ (P × ℝ → E)} {σ : ℋ (ℝ → J → ℝ)}
    (hD : D.Valid) (ht : K.g.Dom (t - s) 1)
    (hσ : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
      ∀ i, K.g.Dom (σ u i) (σ r i))
    (hy : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → UCAt D.k y (p, r) ∧
      Tracks y (fun q => v q.1 q.2 (y q)) p r)
    -- Field cost on each evolving state component j reciprocal to its output width.
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ i : J,
      Gain K D (fun q => Axes.coord i (v q.1 q.2.1 q.2.2)) (p, r, y (p, r))
        (Sum.elim c (Sum.elim (fun _ => D.R) (fun i => D.R / σ r i))) (σ r i) m.left)
    -- Unweighted Gronwall cost (obtained from low estimates).
    (hg : K.g.Dom (Real.exp (∫ r in uIcc s t, ‖fderiv ℝ (v p r) (y (p, r))‖)) 1)
    (hx : ∀ i : J, Gain K D (fun q => Axes.coord i (y (q, s))) p c (σ s i) m)
    (i : J) :
    Gain K D (fun q => Axes.coord i (y q)) (p, t)
      (Sum.elim c (fun _ => D.R)) (σ t i) m.left := by
  -- With nonshrinking boxes up to losses, these joint field bounds and even
  -- the unweighted Gronwall bound suffice (no separate propagator test).
  have box : BoxField K.g D.k v p (fun r => y (p, r)) s t c
      (fun r i => D.R / σ r i) (fun _ => D.R) m := by
    refine BoxField.of_gronwall hD.order (Mass.one ht) ?_ ?_ ?_ hg
    · intro r hr
      refine ⟨dom_between (hD.one.mono fun e => ⟨zero_le_one, e⟩), fun j => ?_⟩
      simp only [one_div, inv_div]
      refine ⟨(hv r hr j).1.val.congr_right ?_, (hv r hr j).2⟩
      evt [hD.ne] with e
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ e]
    · intro r hr u hu j
      simp only [inv_div]
      exact dom_div (hσ r hr u hu j) _
    · unfold COn
      refine Ev.forall_imp.mpr fun r hr => ?_
      evt [(hy r hr).1 0 (by simp)] with hc
      exact hc.comp r (contDiffAt_const.prodMk contDiffAt_id)
  apply Gain.mk hD
  -- Value: by mean value along the trajectory component.
  · let x : ℋ (ℝ → ℝ) := fun r => Axes.coord i (y (p, r))
    have hσ' := hσ t (Ev.all right_mem_uIcc)
    have hx₀ : K.g.Dom (x s) (σ t i) :=
      (hx i).1.val.trans (hσ' s (Ev.all left_mem_uIcc) i)
    suffices hb : K.g.Dom (x t - x s) (σ t i) from
      (hb.add hx₀).congr (Ev.all <| sub_add_cancel ..)
    refine dom_segment' fun r hr => ?_
    simp only [segment_eq_uIcc] at hr
    have hv := (hv r hr i).1.val.trans (hσ' r hr i)
    have hd : Ev (HasDerivAt x (Axes.coord i (v p r (y (p, r)))) r) :=
      Ev.mono (hy r hr).2 fun h => (Axes.coord i).hasFDerivAt.comp_hasDerivAt _ h.self_of_nhds
    refine ⟨hd.mono fun h => h.differentiableAt, ?_⟩
    refine ((ht.smul hv).congr_right (Ev.all <| one_mul _)).congr ?_
    evt [hd]
    rw [fderiv_eq_smul_deriv, hd.deriv]
  -- Positive derivatives: exactly propagation of the moving box.
  · have hg := box.drift_sol (a := fun _ => s) hy (.const _)
      (fun j => by simp only [inv_div]; exact (hx j).2) i
    simpa only [inv_div] using hg

/-! ## The transverse widths -/

namespace Meter

abbrev Slot := Fin 3 ⊕ Fin 3

def split (c a : ℝ) : Slot → ℝ :=
  Sum.elim (X.cons c (fun _ => a)) (fun _ => c)

variable (D)

-- Derivative costs: static for labels, dynamic for the field. Larger on
-- transverse position.

abbrev labels [Cur] : Slot → ℝ := split D.R D.ℓ⁻¹
abbrev localCap [Cur] (s : ℝ) : Slot → ℝ := split D.R (D.ν s)

abbrev Key (n : ℕ) := X n × Phase 3
abbrev keyCap [Cur] := Sum.elim D.pc D.labels
abbrev trackCap [Cur] := Sum.elim D.keyCap (fun _ : Unit => D.R)

-- Decay of the displacement (and velocity) in comoving phase space.

def exponent [Cur] : Slot → ℝ := split D.c 0.8
def weight [Cur] (s : ℝ) (i : Slot) : ℝ := D.d s ^ D.exponent i

lemma split_cases {P : ℝ → Prop} {c a : ℝ} (hc : P c) (ha : P a) (i : Slot) :
    P (split c a i) := by
  rcases i with i | i
  · refine Fin.cases hc (fun _ => ?_) i
    simpa only [split, Sum.elim_inl, X.cons_succ] using ha
  · exact hc

namespace Valid

variable {D} (h : D.Valid)
include h

lemma exponent (i : Slot) : Ev (D.c ≤ D.exponent i ∧ D.exponent i ≤ 1) := by
  evt [h.bounds] with e
  have h08 : D.c ≤ 0.8 := e.2.2.2.1.trans (by norm_num)
  have h1 : (0.8 : ℝ) ≤ 1 := by norm_num
  exact split_cases (P := fun a => D.c ≤ a ∧ a ≤ 1)
    ⟨le_rfl, h08.trans h1⟩ ⟨h08, h1⟩ i

lemma mono_weight (hst : Ev (s ≤ t + 1)) (i : Slot) :
    K.g.Dom (D.weight s i) (D.weight t i) := by
  obtain ⟨a, ha⟩ := h.rate.exists_cv
  have hc : K.g.Dom (Real.exp D.κ) 1 :=
    (Cv.dom (ha.post Real.continuous_exp.continuousAt)).of_ordinary
  apply hc.apply
  evt [hst, h.bounds, h.exponent i] with hst e hi
  have hk : 0 ≤ D.κ := e.2.2.2.2.le
  have hi0 : 0 ≤ D.exponent i := e.2.2.1.le.trans hi.1
  unfold weight d
  rw [← Real.exp_mul, ← Real.exp_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ D.κ * (t + 1) * D.exponent i := by gcongr
    _ = D.κ * D.exponent i + D.κ * t * D.exponent i := by ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_right hk hi.2) le_rfl

lemma labels_floor (i : Slot) : K.g.Dom D.R (D.labels i) := by
  apply dom_between
  evt [h.bounds] with e
  exact ⟨zero_le_one.trans e.1, split_cases (P := fun a => D.R ≤ a) le_rfl e.2.1 i⟩

variable (hs : Ev (s ≤ 0))
include hs

lemma factor : Ev (0 < D.d s ∧ D.d s ≤ 1) := by
  evt [hs, h.bounds] with hs e
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos e.2.2.2.2.le hs)⟩

lemma common_unit : K.g.Dom (D.d s ^ D.c) 1 := by
  apply dom_between
  evt [h.factor hs, h.bounds] with hd e
  exact ⟨Real.rpow_nonneg hd.1.le _, Real.rpow_le_one hd.1.le hd.2 e.2.2.1.le⟩

lemma weight_common (i : Slot) : K.g.Dom (D.weight s i) (D.d s ^ D.c) := by
  apply dom_between
  evt [h.factor hs, h.exponent i] with hd hi
  exact ⟨Real.rpow_nonneg hd.1.le _, Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hi.1⟩

/-- The two ways to pay for the transverse position cost: transverse label
cost, and reciprocal box width. -/
lemma local_cost (i : Slot) :
    K.g.Dom (D.localCap s i) (D.labels i) ∧
    K.g.Dom (D.localCap s i) (D.R / D.weight s i) := by
  suffices hh : Ev (0 ≤ D.localCap s i ∧ D.localCap s i ≤ D.labels i ∧
      D.localCap s i ≤ D.R / D.weight s i) by
    exact ⟨dom_between (hh.mono fun h => ⟨h.1, h.2.1⟩), dom_between (hh.mono fun h => ⟨h.1, h.2.2⟩)⟩
  evt [h.factor hs, h.bounds] with hd e
  obtain ⟨h1, hℓ, hc, _⟩ := e
  have hR := zero_le_one.trans h1
  have pos (a : ℝ) := Real.rpow_pos_of_pos hd.1 a
  have gen := le_div_self hR (pos D.c) (Real.rpow_le_one hd.1.le hd.2 hc.le)
  rcases i with i | i
  · refine Fin.cases ⟨hR, le_rfl, gen⟩ (fun j => ?_) i
    simp only [localCap, labels, split, Sum.elim_inl, X.cons_succ, weight, Meter.exponent]
    refine ⟨le_min (div_nonneg hR (pos _).le) (hR.trans hℓ), min_le_right .., ?_⟩
    exact (min_le_left ..).trans (div_le_div_of_nonneg_left hR (pos _)
      (Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (by norm_num)))
  · exact ⟨hR, le_rfl, gen⟩

end Valid

variable {D} {p : ℋ (X n)}

lemma split_tail {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y ι]
    (h : D.Valid) (hs : Ev (s ≤ 0))
    {f : ℋ (X n → Y → Phase 3)} {y : ℋ Y} {c : ℋ (ι → ℝ)} :
    D.TailBound K p f y c s ↔
    ∀ i : Slot, Gain K D (fun q => Axes.coord i (f q.1 q.2)) (p, y)
      (Sum.elim D.pc c) (D.weight s i) Mask.simple.left := by
  constructor
  · rintro ⟨h1, h2⟩ (i | i)
    · refine Fin.cases (Gain.coord (f := uncurry f) h1 (.inl 0)) (fun j => ?_) i
      simp only [weight, exponent, split, Sum.elim_inl, X.cons_succ]
      exact Gain.apply (f := fun q : X n × Y => X.tail (f q.1 q.2).1) h2 j
    · exact Gain.coord (f := uncurry f) h1 (.inr i)
  · intro hf
    refine ⟨Gain.of_coord (f := uncurry f) (fun i => (hf i).mono (h.weight_common hs i)),
      Gain.pi (f := fun q : X n × Y => X.tail (f q.1 q.2).1) (fun j => ?_)⟩
    have hj := hf (.inl j.succ)
    simp only [weight, exponent, split, Sum.elim_inl, X.cons_succ] at hj
    exact hj

end Meter

open Meter

/-! ## Layout

In the integrations, we package parameter with label (the "key") and put
time last. Fiber composition with the plot parameter held in place
respects our masks; we need only check `Fits` on the new variables.
Use also `fiber2` for pulling back with the key layout.
-/

variable {L : ℋ Launch} {M : ℋ (X n → Launch)} {p : ℋ (X n)} {w w' : ℋ (Phase 3)}

abbrev KeyGain (K : Scale) (D : Meter n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (Key n → E)) (p : ℋ (X n)) (w : ℋ (Phase 3)) (σ : ℋ ℝ) :=
  Gain K D f (p, w) D.keyCap σ Mask.simple.left

abbrev TrackGain (K : Scale) (D : Meter n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (Key n × ℝ → E)) (p : ℋ (X n)) (s : ℋ ℝ) (w : ℋ (Phase 3)) (σ : ℋ ℝ) :=
  Gain K D f ((p, w), s) D.trackCap σ Mask.simple.left.left

lemma unkey (k : ℕ∞) (p : X n) (s : ℝ) (w : Phase 3) :
    CAt k (fun q => (q.1.1, q.2, q.1.2)) ((p, w), s) :=
  contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd)

section
variable {Y E F ι J : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E J] [Fintype J]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {y : ℋ Y} {c : ℋ (ι → ℝ)} {d : ℋ (J → ℝ)}
  {a : ℋ (X n × E → F)}

-- Don't try to synthesize the factorization from the expected type.

@[elab_without_expected_type]
lemma fiber {f : ℋ (X n × Y → E)}
    (hf : K.g.Fits D.k f (p, y) (Sum.elim D.pc c) d Mask.simple.left)
    (h : Gain K D a (p, f (p, y)) (Sum.elim D.pc d) s Mask.simple.left) :
    Gain K D (fun q => a (q.1, f q)) (p, y) (Sum.elim D.pc c) s Mask.simple.left :=
  ⟨h.1.fiber hf, h.2.fiber hf⟩

@[elab_without_expected_type]
lemma fiber2 {f : ℋ (Key n × Y → E)}
    (hf : K.g.Fits D.k f ((p, w), y) (Sum.elim D.keyCap c) d Mask.simple.left.left)
    (h : Gain K D a (p, f ((p, w), y)) (Sum.elim D.pc d) s Mask.simple.left) :
    Gain K D (fun q => a (q.1.1, f q)) ((p, w), y)
      (Sum.elim D.keyCap c) s Mask.simple.left.left :=
  ⟨(h.1.insert w D.labels).fiber hf, (h.2.insert w D.labels).fiber hf⟩

end

namespace TrackGain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Key n × ℝ → E)} {σ : ℋ ℝ}
  (h : TrackGain K D f p s w σ)

include h

lemma turn : Gain K D (fun q => f ((q.1, q.2.2), q.2.1)) (p, s, w)
    (Sum.elim D.pc D.finalCap) σ Mask.simple.left := by
  unfold TrackGain at h
  rw [Mask.via_left] at h
  have i := fly K.g D.k (p, s, w) (Sum.elim D.pc D.finalCap) Mask.simple.left
  have sub := (i.fst.prodMk i.snd.snd).prodMk i.snd.fst
  let g (y : X n × ℝ × Phase 3) := ((y.1, y.2.2), y.2.1)
  have tie : Tied Mask.base (Sum.elim Mask.base (fun _ => none)) g (p, s, w) :=
    (Tied.fst.prodMk Tied.untagged).prodMk Tied.untagged
  exact ⟨h.1.comp_mask (f := g) sub tie, h.2.comp_mask (f := g) sub tie⟩

lemma fixed_time : KeyGain K D (fun q => f (q, s)) p w σ :=
  ⟨h.1.graph (Fits.const s), h.2.graph (Fits.const s)⟩

end TrackGain

/-! ## Deep leg

We recenter the test itself at a power-close label, so can work at the
same label throughout. -/

structure DeepCase (K : Scale) (L : ℋ Launch) (s : ℋ ℝ) (w : ℋ (Phase 3))
    (M : ℋ (X n → Launch)) (p : ℋ (X n)) (D : Meter n) (ε : ℋ ℝ) : Prop
    extends DeepJets K L s w M p D where
  near : NearDeep K L s w (M p) ε

namespace DeepCase

variable (h : DeepCase K L s w M p D ε)
include h

lemma relabel (hw : Halo K w' w) : DeepCase K L s w' M p D ε :=
  ⟨⟨h.valid, h.lo, h.shell.relabel h.near.toDeepRef hw, h.reg.relabel h.near.toDeepRef hw⟩,
    h.near.relabel hw⟩

lemma cut (hr : Ev (r ∈ uIcc L.lo s)) : DeepCase K L r w M p D ε :=
  ⟨⟨h.valid, h.lo, fun t ht => h.shell t (mem_of_prefix hr ht),
    fun t ht => h.reg t (mem_of_prefix hr ht)⟩, h.near.cut hr⟩

lemma zoned : Halo K ((M p).Z s w) (L.Z s w) := h.near.halo .c_self

lemma nonpos : Ev (s ≤ 0) := h.near.time.mono fun e => e.2.1

/-! ### Smooth dependence -/

lemma chart (k : ℕ) : Ev (ChartReg k M p (splice (M p) s w)) := by
  obtain ⟨hc, hC, hG, -⟩ := h.reg s (Ev.all right_mem_uIcc) _ h.zoned
  evt [hc, hC (k + 1 + 1) le_top, hG (k + 1) le_top] with hc c g
  exact ⟨hc, c, g⟩

lemma plot (k : ℕ) :
    Ev ((∀ᶠ q in 𝓝 (p, s, w), (M q.1).Deep q.2.1 q.2.2) ∧
      CAt k (fun q => (M q.1).Z q.2.1 q.2.2) (p, s, w)) := by
  have hc : Ev (∀ r ∈ uIcc L.lo s, ChartReg ↑(k + 1) M p (splice (M p) r w)) :=
    Ev.forall_imp.mpr fun _ hr => (h.cut hr).chart _
  evt [hc, h.lo, h.near.low.deep, h.near.same] with hc hl hd e
  rw [← e] at hc
  obtain ⟨h1, h2⟩ := hd.plot (k := ↑k + 1) le_add_self hl hc
  exact ⟨h1, h2.lower le_self_add⟩

lemma germ : Ev (∀ᶠ q in 𝓝 (p, s, w), (M q.1).Deep q.2.1 q.2.2) :=
  (h.plot 0).mono fun h => h.1

lemma reg_z : UCAt ⊤ (fun q => (M q.1).Z q.2.1 q.2.2) (p, s, w) :=
  fun k _ => (h.plot k).mono fun h => h.2

lemma reg_state : UCAt ⊤ (fun q => (M q.1).state q.2.1 q.2.2) (p, s, w) := by
  intro k _
  evt [h.plot k, h.chart k, h.near.low.nz.ne_of_ne (Ev.all one_ne_zero)] with hp hc hn
  have hf := hc.push (norm_ne_zero_iff.mp hn)
  have hx := hf.comp (p, s, w) (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hp.2))
  exact hx.congr_of_eventuallyEq (hp.1.mono fun _ hd => hd.push)

end DeepCase

/-! ### Displacement integration -/

/-- Subtract initial data: vital to keep the transverse gain. -/
def disp (M : X n → Launch) (q : Key n × ℝ) : Phase 3 :=
  (M q.1.1).Z q.2 q.1.2 - q.1.2

def pace (M : X n → Launch) (q : Key n) (s : ℝ) (x : Phase 3) : Phase 3 :=
  (M q.1).shellVF s (x + q.2)

namespace DeepCase

variable (h : DeepCase K L s w M p D ε)
include h

lemma disp_tracks :
    UCAt D.k (disp M) ((p, w), s) ∧
    Tracks (disp M) (fun q => pace M q.1 q.2 (disp M q)) (p, w) s := by
  constructor
  · intro k _
    evt [h.reg_z k le_top] with hz
    exact (hz.comp ((p, w), s) (unkey k p s w)).sub contDiffAt_fst.snd
  · unfold Tracks
    evt [h.germ] with hg
    filter_upwards [(unkey 0 p s w).continuousAt.eventually hg] with q hd
    simp only [pace, disp, sub_add_cancel]
    exact hd.flows.hasDerivAt.sub_const _

lemma disp_init :
    Ev ((fun q => disp M (q, L.lo)) =ᶠ[𝓝 (p, w)] fun _ => 0) := by
  evt [h.lo, h.near.same] with hl e
  filter_upwards [continuous_fst.continuousAt.eventually hl] with q hq
  dsimp only [disp, Z, Ray.flow]
  rw [hq, e, flow_self, sub_self]

/-- The crucial field bound for displacement boxes. Pay for differentiation
through `x + label` using the two inequalities of `local_cost`. -/
lemma pace_bound (i : Slot) :
    Gain K D (fun q => Axes.coord i (pace M q.1 q.2.1 q.2.2))
      ((p, w), s, disp M ((p, w), s))
      (Sum.elim D.keyCap (Sum.elim (fun _ => D.R) (fun j => D.R / D.weight s j)))
      (D.weight s i) Mask.simple.left.left := by
  have hshell := h.shell s (Ev.all right_mem_uIcc) _ h.zoned
  have hb := (split_tail h.valid h.nonpos).mp hshell i
  have fit := fly K.g D.k ((p, w), s, disp M ((p, w), s))
    (Sum.elim D.keyCap (Sum.elim (fun _ => D.R) (fun j => D.R / D.weight s j)))
    Mask.simple.left.left
  have hz := Fits.add
    (fit.snd.snd.cost_right (fun j => (h.valid.local_cost (K := K) h.nonpos j).2))
    (fit.fst.snd.cost_right (fun j => (h.valid.local_cost h.nonpos j).1))
  exact fiber2 (fit.snd.fst.prodMk hz)
    (hb.shift (by evt []; simp only [disp, sub_add_cancel]))

lemma displacement (i : Slot) :
    TrackGain K D (fun q => Axes.coord i (disp M q)) p s w (D.weight s i) := by
  refine gain_solution (p := (p, w)) (y := disp M) (σ := D.weight) (v := pace M)
    h.valid h.near.duration ?_ (fun r hr => (h.cut hr).disp_tracks)
    (fun r hr => (h.cut hr).pace_bound) ?_ ?_ i
  · intro r hr u hu
    apply h.valid.mono_weight
    evt [hu, (h.cut hr).near.time] with hu e
    exact hu.2.trans (sup_le e.1 (le_add_of_nonneg_right zero_le_one))
  · have calm := h.near.parallel.actual (Y := fun r => (M p).Z r w)
      (fun r hr => (h.cut hr).zoned)
    refine calm.exp.of_ordinary.congr ?_
    evt []
    unfold pace
    simp only [fderiv_comp_add_right, disp, sub_add_cancel]
  · intro j
    refine (Gain.const (x := 0) .zero).congr ?_
    evt [h.disp_init] with he
    filter_upwards [he] with q hq
    simp only [hq, map_zero]

lemma tail : D.TailBound K p (fun q x => (M q).Z x.1 x.2 - x.2) (s, w) D.finalCap s :=
  (split_tail h.valid h.nonpos).mpr (fun i => (h.displacement i).turn)

lemma fixed_z : KeyGain K D (fun q => (M q.1).Z s q.2) p w 1 := by
  have idata : KeyGain K D (fun q => q.2) p w 1 :=
    gain_fits h.valid
      ((fly K.g D.k (p, w) D.keyCap Mask.simple.left).snd.cost_right
        h.valid.labels_floor)
      h.near.label.val.of_ordinary
  have corr : KeyGain K D (fun q => disp M (q, s)) p w 1 :=
    Gain.of_coord fun i => (h.displacement i).fixed_time.mono
      ((h.valid.weight_common h.nonpos i).trans (h.valid.common_unit h.nonpos))
  exact (corr.add idata).congr
    (Ev.all <| Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

end DeepCase

/-! ## Master segment -/

structure ArcCase (K : Scale) (L : ℋ Launch) (s : ℋ ℝ) (w : ℋ (Phase 3))
    (M : ℋ (X n → Launch)) (p : ℋ (X n)) (D : Meter n) (ε : ℋ ℝ) : Prop
    extends ArcJets K L s w M p D where
  near : NearArc K L s w (M p) ε

namespace ArcCase

variable (h : ArcCase K L s w M p D ε)
include h

lemma launchCase : DeepCase K L L.mid w M p D ε := ⟨h.deep, h.near.nearDeep⟩

lemma relabel (hw : Halo K w' w) : ArcCase K L s w' M p D ε :=
  ⟨⟨(h.launchCase.relabel hw).toDeepJets, h.mid,
    h.seam.relabel h.near.toArcRef hw, h.field.relabel h.near.toArcRef hw⟩, h.near.relabel hw⟩

lemma valid : D.Valid := h.deep.valid

lemma cut (hr : Ev (r ∈ uIcc L.mid s)) : ArcCase K L r w M p D ε := by
  have hr' := h.near.forward hr
  refine ⟨⟨h.deep, h.mid, h.seam, fun t ht => h.field t ?_⟩, h.near.cut hr'⟩
  evt [ht, hr']
  exact ⟨ht.1, ht.2.trans hr'.2⟩

lemma zoned : Halo K ((M p).state s w) (L.state s w) := h.near.halo .c_self

/-! ### Smooth dependence -/

lemma master (k : ℕ) :
    Ev (MasterReg (k + 2) M p ((M p).state s w)) := by
  obtain ⟨-, -, g, t, es⟩ := h.field s h.near.last _ h.zoned.c_fst
  evt [es, g (k + 2 + 1) le_top, t (k + 2) le_top, (h.near.ready_zone h.zoned).1] with es g t hr
  exact ⟨le_add_self, hr, g, t, es⟩

lemma corridor (k : ℕ) :
    Ev (∀ r ∈ uIcc L.mid s, MasterReg (k + 2) M p ((M p).state r w)) :=
  Ev.forall_imp.mpr fun _ hr => (h.cut hr).master k

lemma slice_deep : Ev (∀ᶠ q in 𝓝 (p, w), (M q.1).Deep L.mid q.2) := by
  evt [h.launchCase.germ] with hg
  have t : Tendsto (fun q => (q.1, L.mid, q.2)) (𝓝 (p, w)) (𝓝 (p, L.mid, w)) :=
    Tendsto.prodMk_nhds continuous_fst.continuousAt
      (tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt)
  exact t.eventually hg

lemma plot (k : ℕ) :
    Ev ((∀ᶠ q in 𝓝 (p, s, w), (M q.1).Runs q.2.1 q.2.2) ∧
      CAt (k + 2) (fun q => (M q.1).state q.2.1 q.2.2) (p, s, w)) := by
  evt [h.near.low.runs, h.slice_deep, h.launchCase.reg_state (k + 2) le_top, h.corridor k]
    with hr hd hs hc
  have hs' : CAt (k + 2) (fun q => (M q.1).state L.mid q.2) (p, w) :=
    hs.comp (p, w) (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  exact hr.plot (hd.mono fun _ e => e.runs) hs' hc

lemma germ : Ev (∀ᶠ q in 𝓝 (p, s, w), (M q.1).Runs q.2.1 q.2.2) :=
  (h.plot 0).mono fun h => h.1

lemma reg : UCAt ⊤ (fun q => (M q.1).state q.2.1 q.2.2) (p, s, w) :=
  fun k _ => (h.plot k).mono fun h => h.2.lower le_self_add

lemma reg_B : UCAt ⊤ (fun q => (M q.1).B q.2.1 q.2.2) (p, s, w) := by
  intro k _
  have hs : Ev (∀ r ∈ uIcc L.mid s,
      CAt (k + 2) (fun q => (M q.1).state q.2.1 q.2.2) (p, r, w)) :=
    Ev.forall_imp.mpr fun _ hr => ((h.cut hr).plot k).mono fun e => e.2
  evt [hs, h.corridor k, h.mid, h.near.same] with hs hc hm e
  rw [← e] at hs hc
  exact (plot_B (contDiffAt_const.congr_of_eventuallyEq hm) hc hs).lower le_self_add

/-! ### Seam and master field estimates by composition -/

lemma splice_bound : KeyGain K D (fun q => splice (M q.1) L.mid q.2) p w 1 := by
  apply Gain.pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [splice, Ray.event, X.cons_zero]
    exact .const h.near.duration.1.of_ordinary
  · simp only [splice, Ray.event, X.cons_succ]
    exact h.launchCase.fixed_z.fst.apply j

lemma seam_matched : KeyGain K D (fun q => (M q.1).state L.mid q.2) p w 1 := by
  let x : ℋ (Key n → X 4) := fun q => splice (M q.1) L.mid q.2
  obtain ⟨hc, hJ⟩ := h.seam _ h.launchCase.zoned
  have arg := h.splice_bound.fits h.valid
  have coord : KeyGain K D (fun q => (M q.1).C (x q)) p w 1 := fiber arg hc
  have matrix : KeyGain K D (fun q => jac (M q.1).C (x q)) p w 1 :=
    Gain.pi fun i => Gain.pi fun j => (fiber arg (hJ j)).apply i
  have zone : Halo K ((M p).C (x (p, w))) (L.E L.mid w) :=
    ((h.near.c_pair h.near.deep.no_shift).fst.halo h.near.thin).c_trans (Halo.c_eq h.near.seam_eq)
  have metric := fiber (coord.fits h.valid)
    (h.field _ h.near.first _ zone).1.1
  have bundle : KeyGain K D
      (fun q => Seam.data (M q.1) L.mid ((M q.1).Z L.mid q.2)) p w 1 :=
    matrix.prod (metric.prod h.launchCase.fixed_z.snd)
  -- Lift the phase using smoothness at the compact limit from low comparison.
  obtain ⟨q, -, hq, hr⟩ := h.near.seam_cv h.near.deep.no_shift
  have push : KeyGain K D (fun q => (M q.1).push L.mid ((M q.1).Z L.mid q.2)) p w 1 :=
    coord.prod (bundle.smooth h.valid hq hr)
  exact push.congr (h.slice_deep.mono fun hd => hd.mono fun _ e => e.push)

lemma fiber_fields :
    D.UnitBound K p (fun q => (M q).vf) ((M p).state s w) ∧
    D.UnitBound K p (fun q => (M q).A) ((M p).state s w) := by
  let x : ℋ (Phase 4) := (M p).state s w
  let c : ℋ (Fin 4 ⊕ Fin 4 → ℝ) := fun _ => D.R
  have idp := fly K.g D.k (p, x) (Sum.elim D.pc c) Mask.simple.left
  have state := gain_fits h.valid idp.snd h.near.low.state3.val.of_ordinary
  have pa := state.fst.fits h.valid
  obtain ⟨⟨gm, gs⟩, tm, -⟩ := h.field s h.near.last _ h.zoned.c_fst
  have bundle : Gain K D (fun q => Fiber.data (M q.1) q.2)
      (p, x) (Sum.elim D.pc c) 1 Mask.simple.left :=
    state.prod (((fiber pa gm).prod (Gain.pi fun i => fiber pa (gs i))).prod (fiber pa tm))
  obtain ⟨q, -, cq, hg, -⟩ := h.near.stable_cv h.zoned
  refine ⟨bundle.smooth h.valid cq (Fiber.field_reg hg),
    (bundle.smooth h.valid cq (Fiber.coeff_reg hg)).congr ?_⟩
  evt [h.master 0] with hm
  exact hm.eventually.mono fun _ e =>
    (Fiber.coeff_data (e.metric.reg.lower (by decide))).symm

/-! ### Integrations -/

lemma state : TrackGain K D (fun q => (M q.1.1).state q.2 q.1.2) p s w 1 := by
  have calm := h.near.parallel.actual (Y := fun r => (M p).state r w)
    (fun r hr => (h.cut hr).zoned)
  apply Gain.of_coord
  refine gain_solution (p := (p, w)) (y := fun q => (M q.1.1).state q.2 q.1.2)
    (σ := fun _ _ => 1) (v := fun q _ => (M q.1).vf)
    h.valid h.near.length.of_ordinary (fun _ _ _ _ _ => .refl)
    ?_ ?_ calm.exp.of_ordinary h.seam_matched.coord
  · intro r hr
    constructor
    · intro k _
      evt [(h.cut hr).reg k le_top] with hz
      exact hz.comp ((p, w), r) (unkey k p r w)
    · unfold Tracks
      evt [(h.cut hr).germ] with hg
      exact ((unkey 0 p r w).continuousAt.eventually hg).mono fun _ hd => hd.deriv
  · intro r hr i
    simp only [div_one]
    have idp := fly K.g D.k ((p, w), r, (M p).state r w)
      (Sum.elim D.keyCap (Sum.elim (fun _ => D.R) (fun _ => D.R)))
      Mask.simple.left.left
    exact (fiber2 idp.snd.snd (h.cut hr).fiber_fields.1).coord i

lemma driver_gain : TrackGain K D (fun q => (M q.1.1).driver q.1.2 q.2) p s w 1 :=
  fiber2 (h.state.fits h.valid) h.fiber_fields.2

lemma transport : TrackGain K D (fun q => (M q.1.1).B q.2 q.1.2) p s w 1 := by
  refine Gain.mk h.valid h.near.low.B3.val.of_ordinary ?_
  refine (moving_prop (p := (p, w)) (a := fun q => (M q.1).mid)
    (A := fun q => (M q.1).driver q.2)
    (τ := fun _ => D.R) (σ := 1 / D.R) (w := fun _ => 1)
    (Mass.one h.near.transport_length.of_ordinary) (Ev.all <| fun _ _ => one_ne_zero)
    (h.valid.discount 1) ?_ ?_ ?_).mono
      (Dom.refl.congr (by evt []; rw [one_div_one, mul_one]))
  · intro r hr u hu
    simp only [one_div_one]
    exact (h.near.prop_bound (mem_of_prefix hr hu) hr).of_ordinary
  · intro r hr
    have hr' : Ev (r ∈ uIcc L.mid s) := by evt [hr, h.near.same] with hr e; rwa [← e]
    have hd := (h.cut hr').driver_gain
    simp only [mul_one]
    refine ⟨hd.1.mono (Dom.of_le ?_), hd.fixed_time.2⟩
    evt [h.valid.ne] with e
    rw [div_mul_cancel₀ _ e]
    exact le_rfl
  · -- Mid is constant on the parameter germ.
    refine (Fits.const (M p).mid).congr ?_
    evt [h.mid] with hm
    have hf : Tendsto Prod.fst (𝓝 (p, w)) (𝓝 p) := continuous_fst.continuousAt
    exact hf.eventually hm

end ArcCase

end

-- end internal

/-! ## Results -/

variable {K : Scale} {L : ℋ Launch} {M : ℋ (X n → Launch)} {p : ℋ (X n)} {D : Meter n}
  {s ε : ℋ ℝ} {w w' : ℋ (Phase 3)}

/-- Deep corridor estimates propagate to actual trajectories, also at nearby labels. -/
public theorem DeepJets.high (h : DeepJets K L s w M p D)
    (hn : NearDeep K L s w (M p) ε) (hw : Halo K w' w) :
    DeepHigh K M p D s w' := /-impl-/ by
  have c := (DeepCase.mk h hn).relabel hw
  exact ⟨c.germ, c.reg_z, c.reg_state, c.tail⟩

/-- Through the second leg. -/
public theorem ArcJets.high (h : ArcJets K L s w M p D)
    (hn : NearArc K L s w (M p) ε) (hw : Halo K w' w) :
    ArcHigh K M p D s w' := /-impl-/ by
  have c := (ArcCase.mk h hn).relabel hw
  exact ⟨c.germ, c.reg, c.reg_B, c.state.turn, c.transport.turn⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch
