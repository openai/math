module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Program
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitKnob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledWire
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Stair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Coordinates for optical tuning

To define the trial wires we need to put all ideal readings into
a single knob space and produce local sections of the ideal reading
maps. The maps here are the layout and the dials; the actual readings
for simultaneous tuning are defined much later in the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology
open scoped Cache

/-! ## Small local sections

Given a map `f` vanishing at x, lift a small ball about zero.
Store a lift chosen to optimize a Lipschitz bound. This will be used
to prescribe the ideal readings cell-by-cell.
-/

namespace Dial
open scoped Price VPrice

open Metric
open scoped Accelerate FastAdditive

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  (f : E → F) (x : E) (r : ℝ)

structure Spec (n : ℕ) (g : F → E) : Prop where
  center : g 0 = x
  solve ⦃u : F⦄ : ‖u‖ ≤ r → f (g u) = u
  lip ⦃u v : F⦄ : ‖u‖ ≤ r → ‖v‖ ≤ r → ‖g u - g v‖ ≤ n * ‖u - v‖

def select : F → E :=
  Classical.epsilon fun g => ∀ n h, Spec f x r n h → Spec f x r n g

variable {f x r} {n : ℕ} {g : F → E}

theorem Spec.mono (h : Spec f x r n g) {m : ℕ} (hle : n ≤ m) :
    Spec f x r m g where
  center := h.center
  solve := h.solve
  lip _ _ hu hv := (h.lip hu hv).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (norm_nonneg _))

theorem Spec.selected (h : Spec f x r n g) : Spec f x r n (select f x r) := by
  classical
  have ex : ∃ n, ∃ g, Spec f x r n g := ⟨_, _, h⟩
  obtain ⟨s, hs⟩ := Nat.find_spec ex
  have opt : ∃ g, ∀ m u, Spec f x r m u → Spec f x r m g :=
    ⟨s, fun _ _ hu => hs.mono (Nat.find_min' ex ⟨_, hu⟩)⟩
  exact Classical.epsilon_spec opt n g h

end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lift through an approximate right inverse on a small ball. -/
private theorem of_section [CompleteSpace F]
    {f : E → F} {x : E} {r : ℝ}
    (h0 : f x = 0) (hr : 0 ≤ r) (L : F →L[ℝ] E)
    (hf : ApproximatesLinearOn (fun u => f (x + L u)) (.id ℝ F)
      (closedBall 0 (2*r)) (1/2))
    {n : ℕ} (hn : 2 * ‖L‖ ≤ n) :
    Spec f x r n (select f x r) := by
  let g := fun u => f (x + L u)
  let s := closedBall (0:F) (2*r)
  have gz : g 0 = 0 := by simp [g, h0]
  have hr' : 0 ≤ 2*r := by positivity
  let q : (ContinuousLinearMap.id ℝ F).NonlinearRightInverse :=
    ⟨id, 1, by simp, fun _ => rfl⟩
  have sur (u : F) (hu : ‖u‖ ≤ r) : u ∈ g '' s := by
    apply hf.surjOn_closedBall_of_nonlinearRightInverse q hr' Set.Subset.rfl
    rw [mem_closedBall, map_zero, add_zero, h0, dist_zero_right, show (q.nnnorm:ℝ) = 1 from rfl]
    change ‖u‖ ≤ (1⁻¹ - 1/2) * (2*r)
    price only [hu]
  have bd {a b : F} (ha : a ∈ s) (hb : b ∈ s) :
      ‖a - b‖ ≤ 2 * ‖g a - g b‖ := by
    have h : ‖g a - g b - (a-b)‖ ≤ (1:ℝ)/2 * ‖a - b‖ := by
      simpa using hf a ha b hb
    vprice only [h]
  choose! p hp hg using sur
  refine Spec.selected (g := fun u => x + L (p u)) ⟨?_, hg, ?_⟩
  · have h : ‖(0:F)‖ ≤ r := by simpa
    have hz := bd (hp _ h) (mem_closedBall_self hr')
    have : p 0 = 0 := by simpa [gz, hg _ h] using hz
    simp [this]
  · intro u v hu hv
    have est := bd (hp u hu) (hp v hv)
    rw [hg u hu, hg v hv] at est
    rw [add_sub_add_left_eq_sub, ← map_sub]
    vprice only [est, hn]

/-- Small-ball right inverses with uniform Lipschitz constants. -/
theorem works [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {x : 𝕊 E} {f : 𝕊 (E → F)} (hx : Close x) (hf : Reg 1 f (tip x))
    (hs : Function.Surjective (fderiv ℝ (tip f) (tip x)))
    (h0 : Ev (row f (row x) = 0))
    {r : ℋ ℝ} (hr : Cv r 0) (hp : Ev (0 ≤ r)) :
    ∃ n : ℕ, Ev (Spec (row f) (row x) r n (select (row f) (row x) r)) := by
  obtain ⟨L, hL⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * ‖L‖)
  let g : 𝕊 (F → F) := fun u => f (x + L u)
  have lift : Reg 1 (fun u => x + L u) 0 :=
    (Reg.const hx).add (Reg.id.clm L)
  have hg : Reg 1 g 0 := lift.chain (by
    change Reg 1 f (tip x + L 0)
    simpa)
  have der : fderiv ℝ (tip g) 0 = .id ℝ F := by
    let D := fderiv ℝ (tip f) (tip x)
    have dm : HasFDerivAt (tip f) D (tip x + L 0) := by
      simpa using hf.cat.diff1.hasFDerivAt
    exact (dm.comp 0 (L.hasFDerivAt.const_add (tip x))).fderiv.trans
      (ContinuousLinearMap.ext hL)
  have bound : Ev (∀ u ∈ closedBall (0:F) (2*r),
      DifferentiableAt ℝ (row g) u ∧
        ‖fderiv ℝ (row g) u - .id ℝ F‖ ≤ ((1/2:NNReal):ℝ)) := by
    refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
    have cv : Cv u 0 := tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Ev.all dist_nonneg) hu (by simpa using (hr.const_mul 2)))
    let := anyAxes F
    have jet := hg.jet cv
    refine (jet.uc.diff le_rfl).and ?_
    rw [← der]
    have ep : (0:ℝ) < ((1/2:NNReal):ℝ) := by positivity
    exact ((jet.fderiv_cv le_rfl).ev (closedBall_mem_nhds _ ep)).mono
      (fun h => by rw [← dist_eq_norm]; exact h)
  refine ⟨n, ?_⟩
  evt [bound, h0, hp]
  exact of_section h0 hp L (fun a ha b hb =>
    (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
      (fun u h => (bound u h).1) (fun u h => (bound u h).2) hb ha) hn

end Dial

open Ep

/-! ## Packing

One tag for each coordinate of each readout in each nominal program.
-/

variable [Epoch]

/-- The nominal program (after avoidance choices and restoration). -/
def nominal [Cur] (p : Port) : Program :=
  (template p).restored (poly p) (seed p)

namespace Pack

/-- Number of readings of one cell. -/
def width (n : ℕ) := Module.finrank ℝ (Readout txJ n)

abbrev Box (n : ℕ) := X (width n)

/-- Fixed-dimensional scalarization. -/
def code (n : ℕ) : Readout txJ n ≃L[ℝ] Box n :=
  coord _

variable [Cur]

abbrev Tag :=
  Σ p : {p // p ∈ outlets}, Σ i : Fin (nominal p).count,
    Fin (width ((nominal p).extent i))

abbrev Index := Fin txRank

def Enough : Prop := Fintype.card Tag ≤ txRank

theorem rank_pos : 0 < txRank :=
  Nat.ceil_pos.mpr K.pos

def initial : Index := ⟨0, rank_pos⟩

def index : Tag → Index :=
  letI : Nonempty Index := ⟨initial⟩
  Classical.epsilon Function.Injective

theorem inj (h : Enough) : Function.Injective index := by
  have : Fintype.card Tag ≤ Fintype.card Index := by
    rw [show Fintype.card Index = txRank from Fintype.card_fin _]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le this
  let : Nonempty Index := ⟨initial⟩
  exact Classical.epsilon_spec (p := fun f : Tag → Index => Function.Injective f)
    ⟨e, e.injective⟩

def Spare (k : Index) : Prop := k ∉ Set.range index

open Classical in
def addr (p : Port) (i j : ℕ) : Index :=
  if h : p ∈ outlets ∧ i < (nominal p).count ∧ j < width ((nominal p).extent i)
    then index ⟨⟨p, h.1⟩, ⟨i, h.2.1⟩, ⟨j, h.2.2⟩⟩
    else initial

theorem addr_tag (t : Tag) : addr t.1 t.2.1 t.2.2 = index t :=
  dite_eq_left ⟨t.1.2, t.2.1.2, t.2.2.2⟩

/-- Pull a knob to a slot. -/
def pull (n : ℕ) (p : Port) (i : ℕ) : TxKnob →ₗ[ℝ] Box n where
  toFun k j := k (addr p i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_pull_le (n : ℕ) (p : Port) (i : ℕ) (k : TxKnob) :
    ‖pull n p i k‖ ≤ ‖k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg k)).mpr fun j => norm_le_pi_norm k (addr p i j)

/-- An array of readings, depending on data at any one slot. -/
abbrev Data :=
  {n : ℕ} → Port → ℕ → Cell txJ n → Box n

def value (f : Data) (t : Tag) : ℝ :=
  f t.1 t.2.1 ((nominal t.1).slot t.2.1).cell t.2.2

/-- Write the readings into a knob, keeping the padding coordinates. -/
def store (k : TxKnob) (f : Data) : TxKnob :=
  Function.extend index (value f) k

theorem store_spare (k : TxKnob) (f : Data) {j} (h : Spare j) :
    store k f j = k j :=
  Function.extend_apply' _ _ _ h

theorem pull_store (h : Enough) (k : TxKnob) (f : Data)
    {p : Port} {i n : ℕ} {c : Cell txJ n}
    (hp : p ∈ outlets) (hc : (nominal p).At i c) :
    pull n p i (store k f) = f p i c := by
  induction hc using Program.At.casesOnAt
  funext j
  let t : Tag := ⟨⟨p, hp⟩, ⟨i, ‹_›⟩, j⟩
  change store k f (addr t.1 t.2.1 t.2.2) = value f t
  rw [addr_tag]
  exact (inj h).extend_apply _ _ _

theorem peak (x : TxKnob) :
    (∃ p ∈ outlets, ∃ i < (nominal p).count, ‖x‖ ≤ ‖pull ((nominal p).extent i) p i x‖) ∨
    ∃ j, Spare j ∧ ‖x‖ ≤ ‖x j‖ := by
  let : Nonempty Index := ⟨initial⟩
  obtain ⟨j, h⟩ : ∃ j, ‖x j‖ = ‖x‖ := (IsGreatest.pi_norm x).1
  by_cases hj : j ∈ Set.range index
  · obtain ⟨t, rfl⟩ := hj
    rw [← addr_tag] at h
    exact .inl ⟨_, t.1.2, _, t.2.1.2, h.ge.trans (norm_le_pi_norm (pull _ _ _ x) t.2.2)⟩
  · exact .inr ⟨_, hj, h.ge⟩

/-- Sufficient capacity. -/
theorem enough_of_sum (h :
    (∑ p ∈ outlets, ∑ i ∈ Finset.range (nominal p).count,
      width ((nominal p).extent i)) ≤ txRank) : Enough := by
  unfold Enough
  rw [← Finset.sum_attach] at h
  simpa only [Tag, Fintype.card_sigma, Finset.univ_eq_attach, Fintype.card_fin, Finset.sum_range]
    using h

end Pack

/-! ## Dials on slots and the trial programs -/

open Pack

namespace Cell

variable [Cur] {n : ℕ} (c : Cell txJ n)

/-- Ideal readings, in packing coordinates. -/
def dialMap (u : Controls txJ n) : Box n :=
  code n (c.readings stationI u)

/-- Controls realizing the desired ideal readings on a small cube. -/
def dial : Box n → Controls txJ n :=
  Dial.select c.dialMap c.ctrl txScale

/-- Local knob action: make the trial cell. -/
def tryAt (p : Port) (i : ℕ) (k : TxKnob) : Cell txJ n :=
  c.set (c.dial (txScale • pull n p i k))

end Cell

/-- Trial program. -/
def trial [Cur] (p : Port) (k : TxKnob) : Program :=
  (nominal p).edit (nominal p).seam fun i c => c.tryAt p i k

/-- Input to a report: a sample (would-be readout) per slot. -/
abbrev Samples [Cur] := {n : ℕ} → Port → ℕ → Cell txJ n → Readout txJ n

/-- Report samples in dialing units, taking them in the trial program. -/
def report [Cur] (k : TxKnob) (f : Samples) : TxKnob :=
  store k fun p i c => txScale⁻¹ • code _ (f p i (c.tryAt p i k))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
