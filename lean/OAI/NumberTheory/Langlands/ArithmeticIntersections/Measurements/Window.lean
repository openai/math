module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda

/-!
# Windows and records

Mostly notation for the corresponding state lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter MeasureTheory
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N L M X Y : Type}
  [Finite L] [Finite M] [Finite X] [Finite Y]
variable {ι : Sort*}

namespace Window
variable (w : Window p N)

theorem held_iff {s : w.State L} {v} {x : L → X} :
    w.Held s v x ↔ w.Free s (w.record v x) := free_record_iff.symm

theorem pull_apply (f : L → X) (t : w.State X) (n) :
    w.pull f t n = (t n).pull f := rfl

@[simp] theorem pull_id (s : w.State L) : w.pull id s = s :=
  funext fun _ => State.pull_id _

theorem pull_comp (f : L → M) (g : M → X) (t : w.State X) :
    w.pull (g ∘ f) t = w.pull f (w.pull g t) :=
  funext fun _ => State.pull_comp ..

theorem pull_mono (f : L → X) : Monotone (w.pull f) :=
  fun _ _ h n => State.pull_mono f (h n)

@[simp] theorem pull_bot (f : L → X) : w.pull f ⊥ = ⊥ :=
  funext fun _ => State.pull_bot _

@[simp] theorem pull_sup (f : L → X) (s t : w.State X) :
    w.pull f (s ⊔ t) = w.pull f s ⊔ w.pull f t :=
  funext fun _ => State.pull_sup ..

theorem pull_iSup (f : L → X) (s : ι → w.State X) :
    w.pull f (⨆ i, s i) = ⨆ i, w.pull f (s i) := by
  funext; simp only [pull_apply, iSup_apply, State.pull_iSup]

@[simp] theorem pull_record (f : M → L) (v) (x : L → X) :
    w.pull f (w.record v x) = w.record v (x ∘ f) :=
  funext fun _ => Scene.pull_record ..

theorem gap_pull (f : L → X) (s t : w.State X) :
    w.gap (w.pull f s) (w.pull f t) ≤ w.gap s t :=
  State.gapLim_pull ..

theorem gap_triangle (s t u : w.State L) :
    w.gap s u ≤ w.gap s t + w.gap t u :=
  State.gapLim_triangle ..

theorem gap_sup_increment (s t u : w.State L) :
    w.gap s (t ⊔ u) ≤ w.gap s t + w.gap (s ⊔ t) u :=
  State.gapLim_sup_increment ..

theorem free_iSup [Finite ι] {s : w.State L} {t : ι → w.State L} :
    w.Free s (⨆ i, t i) ↔ ∀ i, w.Free s (t i) :=
  State.free_iSup

theorem free_sup {s t u : w.State L} :
    w.Free s (t ⊔ u) ↔ w.Free s t ∧ w.Free s u :=
  State.free_sup

variable {w} {s t : w.State L}

theorem Held.mono {v} {x : L → X} (h : w.Held t v x) (hh : w.Free s t) :
    w.Held s v x :=
  w.held_iff.mpr (hh.trans (w.held_iff.mp h))

theorem Held.pull {v} {x : L → X} (h : w.Held s v x) (f : M → L) :
    w.Held (w.pull f s) v (x ∘ f) := by
  rw [w.held_iff, ← w.pull_record]
  exact (w.held_iff.mp h).pull f

theorem Held.of {v} {x : L → X} {y : L → Y} (h : w.Held s v x)
    (det : ∀ i j, x i = x j → y i = y j) :
    w.Held s v y := w.held_iff.mpr ((w.held_iff.mp h).mono le_rfl
      (fun _ => Scene.record_le _ _ det))

theorem held_prod {v} {x : L → X} {y : L → Y} :
    w.Held s v (fun l => (x l, y l)) ↔ w.Held s v x ∧ w.Held s v y := by
  have : w.record v (fun l => (x l, y l)) = w.record v x ⊔ w.record v y :=
    funext fun _ => Scene.record_prod ..
  rw [w.held_iff, this, w.free_sup, w.held_iff, w.held_iff]

end Window

namespace LocalScene
variable (c : LocalScene p N)

/-- Regard a state as a constant sequence in the window. -/
abbrev constState (s : State c.D.data L) : c.window.State L := fun _ => s

theorem const_record (v) (x : L → X) :
    c.constState (c.D.record v x) = c.window.record v x := rfl

theorem gap_const (s t : State c.D.data L) :
    c.window.gap (c.constState s) (c.constState t) = s.gap t :=
  State.gapLim_const ..

theorem free_const {s t : State c.D.data L} :
    c.window.Free (c.constState s) (c.constState t) ↔ t ≤ s :=
  State.free_const ..

theorem held_iff {s : State c.D.data L} {v} {x : L → X} :
    c.Held s v x ↔ c.D.record v x ≤ s :=
  (c.window.held_iff (s := c.constState s)).trans (c.free_const (t := c.D.record v x))

variable {c} {s t : State c.D.data L}

theorem Held.mono {v} {x : L → X} (h : c.Held s v x) (hh : s ≤ t) :
    c.Held t v x :=
  c.held_iff.mpr ((c.held_iff.mp h).trans hh)

theorem Held.pull {v} {x : L → X} (h : c.Held s v x) (f : M → L) :
    c.Held (s.pull f) v (x ∘ f) := by
  rw [c.held_iff]
  exact (c.D.pull_record v x f).ge.trans (State.pull_mono f (c.held_iff.mp h))

theorem Held.of {v} {x : L → X} {y : L → Y} (h : c.Held s v x)
    (det : ∀ i j, x i = x j → y i = y j) :
    c.Held s v y := c.held_iff.mpr ((c.D.record_le _ det).trans (c.held_iff.mp h))

theorem held_prod {v} {x : L → X} {y : L → Y} :
    c.Held s v (fun l => (x l, y l)) ↔ c.Held s v x ∧ c.Held s v y := by
  simp only [held_iff, Scene.record_prod, sup_le_iff]

theorem const_test (c : LocalScene p N) [VerticalSystem] [Nontrivial N]
    (a t) (r : Reading p X) (f) :
    c.constState (c.test a t r f) = c.window.test a t r f := rfl

end LocalScene

theorem Λ_ae_ne_zero : ∀ᵐ q ∂Λ Plane, q ≠ 0 := by simp [ae_iff]



theorem depth_ofReal_posPart (x : ℝ) : ENNReal.ofReal x⁺ = ENNReal.ofReal x := by
  simp [posPart, ENNReal.ofReal_max]

theorem depth_ofReal_le {x y : ℝ} :
    ENNReal.ofReal x ≤ ENNReal.ofReal y ↔ x ≤ y⁺ := by
  rw [← depth_ofReal_posPart y, ENNReal.ofReal_le_ofReal_iff (posPart_nonneg y)]

namespace IsDepth
variable {f g : Plane → ℝ}

theorem lsc (h : IsDepth f) : LowerSemicontinuous (fun q => (f q)⁺) := h

theorem of_lsc (h : LowerSemicontinuous f) : IsDepth f :=
  h.sup lowerSemicontinuous_const

theorem of_continuous (h : Continuous f) : IsDepth f := of_lsc h.lowerSemicontinuous

theorem const (r : ℝ) : IsDepth (fun _ => r) := of_continuous continuous_const

theorem zero : IsDepth 0 := const 0

theorem iff_isOpen : IsDepth f ↔ ∀ r, 0 ≤ r → IsOpen {q | r < f q} := by
  have e (r) (hr : 0 ≤ r) :
      (fun q => (f q)⁺) ⁻¹' Set.Ioi r = {q | r < f q} := by ext; simp [posPart,hr]
  refine ⟨fun h r hr => e r hr ▸ h.lsc.isOpen_preimage _, fun h =>
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun r => ?_⟩
  rcases le_or_gt 0 r with hr|hr
  · rw [e r hr]; exact h r hr
  · convert isOpen_univ (X := Plane) using 1
    exact Set.eq_univ_of_forall (fun _ => hr.trans_le (posPart_nonneg _))

theorem posPart (hf : IsDepth f) : IsDepth (fun q => (f q)⁺) :=
  of_lsc hf.lsc

theorem max (hf : IsDepth f) (hg : IsDepth g) :
    IsDepth (fun q => max (f q) (g q)) := by
  simpa only [IsDepth, posPart_max] using hf.lsc.sup hg.lsc

theorem min (hf : IsDepth f) (hg : IsDepth g) :
    IsDepth (fun q => min (f q) (g q)) := by
  simpa only [IsDepth, posPart_min] using hf.lsc.inf hg.lsc

theorem indicator (hf : IsDepth f) {s : Set Plane} (hs : IsOpen s) :
    IsDepth (s.indicator f) := by
  rw [iff_isOpen] at *
  intro r hr
  convert hs.inter (hf r hr) using 1
  ext q; by_cases h : q ∈ s <;> simp [h, hr]

theorem measurable_posPart (hf : IsDepth f) : Measurable (fun q => (f q)⁺) :=
  hf.lsc.measurable

theorem measurable_ofReal (hf : IsDepth f) : Measurable (fun q => ENNReal.ofReal (f q)) := by
  simpa only [depth_ofReal_posPart] using hf.measurable_posPart.ennreal_ofReal

end IsDepth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
