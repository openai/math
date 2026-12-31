module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Docket

/-!
# Stitching the finite horizontal docket
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Y

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {V : Type} {E : Point} {T X : Type}
    [AddCommGroup T] [Module E.R T] [AddCommGroup X] [Module E.R X] {s : Board K V E T X}

namespace Docket

variable {ι : Type} [Fintype ι] (B : Docket s ι)

/-- Finite stitching at a box. -/
def Joins (C : Costs K) : Prop :=
  ∀ f : B.Tooth → X, (∀ i, f i ∈ s.W C) →
    ∃ y ∈ s.W (C + B.fee), ∀ i, y - f i ∈ B.ker i (C + B.fee)

/-- Slightly short of the common comparison rectangle at v:
the cost in the Y bridge conclusion for this tooth. -/
abbrev here (i : B.Tooth) (v : Place ℚ) : Costs K :=
  s.checkAt B.D (B.e i) B.x B.y v B.α B.β

/-- Geometric conditions to stitch. -/
structure Orderly : Prop where
  boxes : Monotone s.W
  kernels (i) : Monotone (B.ker i)
  low {C C' : Costs K} (nn : 0 ≤ C) (le : C ≤ C') {r r' : ℝ}
    (hr : 1 ≤ r) (le' : r ≤ r') ⦃z : X⦄ : s.low C r z → s.low C' r' z
  fee_nn : 0 ≤ B.fee
  grows (v) (hv : v ∈ B.S) : B.D ≤ B.d v
  pin_nn (v) : 0 ≤ B.pin v
  fits (i v) (hv : v ∈ B.S) : 0 ≤ B.here i v ∧ B.here i v ≤ B.d v
  joins : B.Joins B.D
  joins_less (v) (hv : v ∈ B.S) : B.Joins (B.d v - B.pin v)

/-- Result of applying the Y bridge for one tooth. -/
def Heard (i : B.Tooth) (t : T) (r : ℝ) : Prop :=
  ∃ g ∈ s.W B.D, ∀ v ∈ B.S,
    ∃ z ∈ s.W (B.here i v), s.low (B.here i v) r z ∧
      B.signal v i t - g - z ∈
        (B.ker i (B.here i v) ⊔ s.W (B.here i v - B.pin v) : Submodule E.R X)

variable {B}

theorem solvent_of_heard (o : B.Orderly) {t : T} {r : ℝ} (hr : 1 ≤ r) (cap : r ≤ B.cap)
    (h : ∀ i, B.Heard i t r) :
    B.Solvent t := by
  choose f hf h using h
  -- Get g by stitching at D
  obtain ⟨g,hg,ok⟩ := o.joins f hf
  refine ⟨g,hg, fun v hv => ?_⟩
  have step (i) : ∃ w ∈ s.W (B.d v - B.pin v),
      ∃ z, s.low (B.d v) B.cap z ∧
        B.signal v i t - (g+w) - z ∈ B.ker i (B.d v + B.fee) := by
    obtain ⟨z,-,hz,ker⟩ := h i v hv
    obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp ker
    have fits := o.fits i v hv
    refine ⟨w, o.boxes (tsub_le_tsub_right fits.2 _) hw, z, o.low fits.1 fits.2 hr cap hz, ?_⟩
    rw [show B.signal v i t - (g+w) - z = u - (g - f i) by rw [eq_sub_iff_add_eq.mpr eq]; abel]

    exact Submodule.sub_mem _
      (o.kernels i (fits.2.trans (le_add_of_nonneg_right o.fee_nn)) hu)
      (o.kernels i (add_le_add_left (o.grows v hv) _) (ok i))
  choose w hw step using step
  -- Get the raw remainder by stitching at the smaller (signed) box
  obtain ⟨w',hw',ok'⟩ := o.joins_less v hv w hw
  refine ⟨w', (by rwa [add_sub_right_comm]), fun i => ?_⟩
  obtain ⟨z,hz,hker⟩ := step i
  refine ⟨z,hz,?_⟩
  rw [show B.signal v i t - (g+w') - z =
    B.signal v i t - (g + w i) - z - (w' - w i) by abel]
  exact Submodule.sub_mem _ hker
    (o.kernels i (add_le_add_left (sub_le_self _ (o.pin_nn v)) _) (ok' i))

end Docket

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
