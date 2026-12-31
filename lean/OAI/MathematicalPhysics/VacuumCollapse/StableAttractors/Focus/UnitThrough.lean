module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.RealPen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ThroughAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilMaps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Taylor bridges for the wave pencil and symbol estimates

* `UnitThrough` converts a coefficient expansion for the field inputs,
  including slow and oscillatory parts, to a coefficient expansion for
  the unit-scale wave pencil. Hypotheses include joint smoothness
  at the base point for the field plot families; matching through a tick
  on a spacetime germ (including smoothness of two-variable plots).
* `plot_value`, `plot_variation`: Taylor-expand a smooth plot family
  in the frequency parameter A, both the value and the first variation
  (at variation parameter zero). This gives sums of powers of A times
  Tick coefficients at zero. Estimate the remainders with the next
  power of A, in symbols in the other variables; assuming joint symbol
  bounds on the segment. Also `plot_taylor_bound` for joint estimates
  from such expansion with controlled coefficients.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
open scoped Accelerate FastAdditive

open ER Rows Filter Topology

local notation "Pair" => (ℝ × ℝ)
local notation "Base" => (X 4 × ℝ)

/-! ### Pencil inputs and their jets -/

variable {z : Tick} {x : X 4}

@[expose] public section

def unitPlot (d : Pair → Ports ScalF) (g : Pair → TenF)
    (f : Pair → ScalF) (a : Pair → Base → Ten ℝ) (e : Pair) (x : X 4) (θ : ℝ) :
    Pencil ℝ :=
  (unitPen (d e) (e.1 ^ 4) (g e) (f e) (a e)).here (x, θ)

structure UnitThrough (z : Tick) (x : X 4)
    (D : Ports Sheet) (G : Ten Sheet) (F : Sheet) (A : Ten Sheet)
    (d : Pair → Ports ScalF) (g : Pair → TenF)
    (f : Pair → ScalF) (a : Pair → Base → Ten ℝ) : Prop where
  ports (i) : Through z (atPt x (D i)) (fun _ e => d e i x)
  metric (l) : ∀ᶠ y in 𝓝 x, Through z (atPt y (G l)) (fun _ e => g e y l)
  phase : ∀ᶠ y in 𝓝 x, Through z (atPt y F) (fun _ e => f e y)
  amplitude (l) : ∀ᶠ y in 𝓝 x, Through z (atPt y (A l)) (fun θ e => a e (y, θ) l)
  metric_c : CAt ⊤ (Function.uncurry g) (0, x)
  phase_c : CAt ⊤ (Function.uncurry f) (0, x)
  amplitude_c (θ : ℝ) : CAt ⊤ (Function.uncurry a) (0, x, θ)

end

namespace UnitThrough

variable {D : Ports Sheet} {G : Ten Sheet} {F : Sheet} {A : Ten Sheet}
    {d : Pair → Ports ScalF} {g : Pair → TenF}
    {f : Pair → ScalF} {a : Pair → Base → Ten ℝ}
    (h : UnitThrough z x D G F A d g f a)

include h

public theorem slots (i : Slot) :
    Through z (atPt x (outer D G F A i)) (fun θ e => unitPlot d g f a e x θ i) := by
  have bg l : PlotBridge z x (G l) (fun e y => g e y.1 l) :=
    .of_through (fun θ => (contDiffAt_pi.mp h.metric_c l).comp
      (0, x, θ) (contDiffAt_fst.prodMk contDiffAt_snd.fst)) (h.metric l)
  have bf : PlotBridge z x F (fun e y => f e y.1) :=
    .of_through (fun θ => h.phase_c.comp (0, x, θ)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)) h.phase
  have ba l : PlotBridge z x (A l) (fun e y => a e y l) :=
    .of_through (fun θ => contDiffAt_pi.mp (h.amplitude_c θ) l) (h.amplitude l)
  simp only [outer, pencil, unitPlot, Pencil.here, unitPen,
    Pi.zero_apply, zero_mul, sub_zero, mul_zero]
  cases i with
  | p =>
    have he : atPt x (period : Sheet) = period := by
      ext i
      simp [period]
      split <;> rfl
    change Through z (atPt x period) _
    rw [he]
    exact Through.period
  | port i => exact h.ports i
  | G l => exact (bg l).through
  | G1 s l => exact ((bg l).space s).through
  | G2 s t l => exact (((bg l).space t).space s).through
  | q s => exact (bf.slice s).through
  | q1 s t => exact ((bf.slice t).space s).through
  | A l => exact (ba l).through
  | A1 s l => exact ((ba l).space s).through
  | A2 s t l => exact (((ba l).space t).space s).through
  | dot l => exact (ba l).angle.through
  | ddot l => exact (ba l).angle.angle.through
  | dot1 s l => exact ((ba l).space s).angle.through

def point (θ : ℝ) (e : Pair) : (ℝ → Pair → ℝ) →+* ℝ :=
  (Pi.evalRingHom (fun _ => ℝ) e).comp (Pi.evalRingHom _ θ)

public theorem eik :
    Through z (atPt x (outer D G F A).eik) (fun θ e => (unitPlot d g f a e x θ).eik) := by
  let p : Pencil (ℝ → Pair → ℝ) := fun i θ e => unitPlot d g f a e x θ i
  have he : p.eik = fun θ e => (unitPlot d g f a e x θ).eik :=
    funext fun θ => funext fun e => p.map_eik (point θ e)
  rw [← he]
  exact Pencil.eik.polyrel (Through.sheetPoly z x) (fun _ => outer D G F A) p h.slots

public theorem wave (l : IdS) :
    Through z (atPt x ((outer D G F A).wave l))
      (fun θ e => (unitPlot d g f a e x θ).wave l) := by
  let p : Pencil (ℝ → Pair → ℝ) := fun i θ e => unitPlot d g f a e x θ i
  have he : p.wave l = fun θ e => (unitPlot d g f a e x θ).wave l :=
    funext fun θ => funext fun e => p.map_wave (point θ e) l
  rw [← he]
  exact Pencil.wave.polyrel (Through.sheetPoly z x) (fun _ => outer D G F A) p h.slots l

end UnitThrough

/-! ### Taylor evaluation with symbolic bounds -/

open Gauge

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Gauge} {x : ℋ E} {A : ℋ ℝ} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

/-- Slicing a joint symbol and taking a parameter partial. -/
theorem slice {D κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D κ]
    {f : ℋ (D × E → F)} {p : ℋ D} (w : List κ)
    (h : P.Sym ⊤ f (p, x) (Sum.elim 1 c) s) :
    P.Sym ⊤ (fun z => pds w (fun y => f (y, z)) p) x c s := by
  have hs := (h.mask (show (⊤ : Mask κ).left ≤ _ from le_top)).slice_left w trivial
  simp only [Pi.one_def, List.map_const', List.prod_replicate, one_pow, mul_one] at hs
  refine hs.congr ?_
  evt [h.uc w.length le_top] with hc
  exact sliceL_eq hc w le_rfl

theorem tape_eq (g : ℝ → F) (n : ℕ) (a : ℝ) :
    (tape n g 0).evalAt 0 a = ∑ j ∈ Finset.range (n+1),
      a^j • (j.factorial : ℝ)⁻¹ • pds (List.replicate j ()) g 0 := by
  unfold Tape.evalAt Tape.eval
  rw [← Fin.sum_univ_eq_sum_range, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]
  simp [HTape.eval, tape, Tape.part]

theorem line_taylor [Fintype ι] {g : ℋ (ℝ × E → F)}
    (n : ℕ) (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ g (t, x) (Sum.elim 1 c) s) :
    P.Sym ⊤ (fun z => g (A, z) - ∑ j ∈ Finset.range n,
      A^j • (j.factorial : ℝ)⁻¹ • pds (List.replicate j ()) (fun y => g (y, z)) 0)
      x c (A^n*s) := by
  cases n with
  | zero =>
    simpa using! slice [] (h A (Ev.all le_rfl))
  | succ n =>
    have ht (t : ℋ ℝ) (e : Ev (t ∈ Set.Icc 0 1)) :
        Ev (|(0 : ℝ) + t • A| ≤ |A|) := by
      evt [e]
      rw [zero_add, smul_eq_mul, abs_mul, abs_of_nonneg e.1]
      exact mul_le_of_le_one_left (abs_nonneg _) e.2
    have hh := sym_taylor (n := n) (m := ⊤) (f := fun z y => g (y, z)) (x := x)
      (P := P) (k := ⊤) (b := fun _ => 0) (v := fun _ => A) (c := c) (r := A) (s := s)
      (fun t e => ((h _ (ht t e)).uc.comp (f := fun p => (p.2, p.1)) (x := (x, 0 + t • A))
        (.of_ev (Ev.all (contDiffAt_snd.prodMk contDiffAt_fst)))).lower le_top)
      (UCAt.const (k := ⊤) 0) (Sym.const (Dom.refl (a := A)))
      (fun t e w _ => slice w (h _ (ht t e)))
    simpa only [zero_add, tape_eq] using hh

def sliceOp (f : ℝ → F) (δ : Bool) : F :=
  pds (List.replicate δ.toNat ()) f 0

theorem row_coeff (j : ℕ) (δ : Bool) {g : Pair → F} (h : CAt (j+1 : ℕ) g 0) :
    (j.factorial : ℝ)⁻¹ • pds (List.replicate j ())
      (fun t => sliceOp (fun y => g (t, y)) δ) 0 =
      plotCoeff ⟨j, δ⟩ g := by
  unfold plotCoeff sliceOp
  rw [← pds_lr]
  · rewrite [List.map_replicate, List.map_replicate]
    rfl
  · exact h.lower (by cases δ <;> simp)

/-- Partial sum for evaluation through first variation in the second variable.
False gives the primal sum; true gives the variation sum. -/
@[expose] public def plotPart (f : Pair × E → F) (n : ℕ) (δ : Bool)
    (A : ℝ) (x : E) : F :=
  ∑ j ∈ Finset.range n, A^j • plotCoeff ⟨j, δ⟩ (fun e => f (e, x))

variable {f : ℋ (Pair × E → F)}

public theorem plot_est
    (h : P.Sym ⊤ f (0, x) (Sum.elim 1 c) s) (t : Tick) :
    P.Sym ⊤ (fun z => plotCoeff t (fun e => f (e, z))) x c s :=
  (slice t.word h).clm ((t.n.factorial : ℝ)⁻¹ • ContinuousLinearMap.id ℝ F)

variable [Fintype ι]

theorem slices_taylor (n : ℕ) (δ : Bool)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s) :
    P.Sym ⊤ (fun z => sliceOp (fun y => f ((A, y), z)) δ - plotPart f n δ A z)
      x c (A^n*s) := by
  let r : ℋ (ℝ × E → F) := fun p => sliceOp (fun y => f ((p.1, y), p.2)) δ
  have hr (t : ℋ ℝ) (ht : Ev (|t| ≤ |A|)) : P.Sym ⊤ r (t, x) (Sum.elim 1 c) s := by
    have h' : P.Sym ⊤ (fun p => f ((p.2.1, p.1), p.2.2)) ((0 : ℝ), t, x) (Sum.elim 1 (Sum.elim 1 c)) s := by
      refine (h t ht).comp (x := ((0 : ℝ), t, x)) (f := fun p => ((p.2.1, p.1), p.2.2)) ?_
      have hi := Fits.id (P := P) (k := ⊤) (m := ⊤) (x := ((0 : ℝ), t, x)) (c := Sum.elim 1 (Sum.elim 1 c))
      rw [← Sum.elim_one_one (α := Unit) (β := Unit)]
      exact (hi.snd.fst.prodMk hi.fst).prodMk hi.snd.snd
    exact slice (List.replicate δ.toNat ()) h'
  refine (line_taylor n hr).congr ?_
  evt [(h 0 (by evt []; simp)).uc n le_top] with hc
  filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually hc.ev_nat] with z hz
  dsimp only [r, plotPart]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j hj => congrArg (_ • ·) (row_coeff _ _ ?_).symm)
  have hj' := Nat.cast_le (α := ℕ∞) |>.mpr (Finset.mem_range.mp hj)
  exact (hz.lower hj').comp 0 (contDiffAt_id.prodMk contDiffAt_const)

public theorem plot_value (n : ℕ)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s) :
    P.Sym ⊤ (fun z => f ((A, 0), z) - plotPart f n false A z) x c (A^n*s) :=
  slices_taylor n false h

public theorem plot_variation (n : ℕ)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s) :
    P.Sym ⊤ (fun z => deriv (fun y => f ((A, y), z)) 0 - plotPart f n true A z) x c (A^n*s) :=
  slices_taylor n true h

omit [Fintype ι] in
public theorem sym_from_variation {g : ℋ (ℝ × E → F)} (hg : UCAt ⊤ g (0, x))
    (hv : P.Sym ⊤ (fun z => g (0, z)) x c s)
    (hd : P.Sym ⊤ (fun z => deriv (fun y => g (y, z)) 0) x c s) :
    P.Sym ⊤ g (0, x) (Sum.elim 1 c) s (Mask.limit 1).left := by
  refine sym_of_slices hg ?_
  rintro (_ | ⟨⟨⟩, _ | _⟩) hw
  · simpa using! hv
  · simp only [List.map_cons, List.map_nil, List.prod_singleton, Pi.one_apply, mul_one]
    refine hd.congr ?_
    evt [hg 1 le_top] with h
    exact (sliceL_eq h [()] le_rfl).symm
  · simp [Mask.mem_limit] at hw

omit [Fintype ι] in
theorem raw_c (h : P.Sym ⊤ f ((A, 0), x) (Sum.elim 1 c) s) :
    UCAt ⊤ (fun p => f ((A, p.1), p.2)) (0, x) :=
  h.uc.comp (x := (0, x)) (f := fun p => ((A, p.1), p.2))
    (.of_ev (Ev.all ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)))

theorem slices_bound (n : ℕ) (δ : Bool)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s)
    {b} (hb : P.Dom (A^n*s) b)
    (hz : ∀ j : ℕ, j < n →
      P.Sym ⊤ (fun z => A^j • plotCoeff ⟨j, δ⟩ (fun e => f (e, z))) x c b) :
    P.Sym ⊤ (fun z => sliceOp (fun y => f ((A, y), z)) δ) x c b := by
  have hp : P.Sym ⊤ (plotPart f n δ A) x c b :=
    Sym.sum (Finset.range n) (fun j hj => hz j (Finset.mem_range.mp hj))
  simpa using ((slices_taylor n δ h).mono hb).add hp

public theorem plot_taylor_bound (n : ℕ)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s)
    {b} (hb : P.Dom (A^n*s) b)
    (hz : ∀ t : Tick, t.n < n →
      P.Sym ⊤ (fun z => A^t.n • plotCoeff t (fun e => f (e, z))) x c b) :
    P.Sym ⊤ (fun y : ℝ × E => f ((A, y.1), y.2))
      (0, x) (Sum.elim 1 c) b (Mask.limit 1).left :=
  sym_from_variation (raw_c (h A (Ev.all le_rfl)))
    (slices_bound n false h hb (fun j => hz ⟨j, false⟩))
    (slices_bound n true h hb (fun j => hz ⟨j, true⟩))

theorem slices_zero (n : ℕ) (δ : Bool)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s)
    (hz : ∀ j : ℕ, j < n → ∀ w,
      Ev (pds w (fun z => plotCoeff ⟨j, δ⟩ (fun e => f (e, z))) x = 0)) :
    P.Sym ⊤ (fun z => sliceOp (fun y => f ((A, y), z)) δ) x c (A^n*s) := by
  refine slices_bound n δ h Dom.refl fun j hj => ?_
  have hc : P.Sym ⊤ (fun z => plotCoeff ⟨j, δ⟩ (fun e => f (e, z))) x c 0 :=
    ⟨(plot_est (h 0 (by evt []; simp)) ⟨j, δ⟩).uc, fun w _ _ =>
      Dom.zero.congr ((hz j hj w).mono fun he => he.symm)⟩
  exact ((Sym.const (Dom.refl (a := A^j))).smul hc).mono (by simpa using Dom.zero)

public theorem plot_value_zero (n : ℕ)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s)
    (hz : ∀ j : ℕ, j < n → ∀ w,
      Ev (pds w (fun z => plotCoeff ⟨j, false⟩ (fun e => f (e, z))) x = 0)) :
    P.Sym ⊤ (fun z => f ((A, 0), z)) x c (A^n*s) :=
  slices_zero n false h hz

public theorem plot_variation_zero (n : ℕ)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s)
    (hz : ∀ j : ℕ, j < n → ∀ w,
      Ev (pds w (fun z => plotCoeff ⟨j, true⟩ (fun e => f (e, z))) x = 0)) :
    P.Sym ⊤ (fun z => deriv (fun y => f ((A, y), z)) 0) x c (A^n*s) :=
  slices_zero n true h hz

public theorem plot_taylor_zero (n : ℕ)
    (h : ∀ t : ℋ ℝ, Ev (|t| ≤ |A|) → P.Sym ⊤ f ((t, 0), x) (Sum.elim 1 c) s)
    (hz : ∀ t : Tick, t.n < n → ∀ w,
      Ev (pds w (fun z => plotCoeff t (fun e => f (e, z))) x = 0)) :
    P.Sym ⊤ (fun y : ℝ × E => f ((A, y.1), y.2))
      (0, x) (Sum.elim 1 c) (A^n*s) (Mask.limit 1).left :=
  sym_from_variation (raw_c (h A (Ev.all le_rfl)))
    (plot_value_zero n h (fun j => hz ⟨j, false⟩))
    (plot_variation_zero n h (fun j => hz ⟨j, true⟩))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
