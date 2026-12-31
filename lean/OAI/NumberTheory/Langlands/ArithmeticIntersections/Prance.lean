module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.EnergyBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SlotPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.RefineEstimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.Profile.ZoomBasic
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-! A bandwidth tariff on identity-labelled slots, from
transfer's price formula on full tapes. Also regularity. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands
open Profile Set TimeGroup Multiplicative

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] in
lemma FBand.Partition.join_bar {s : Set G} (hs : MeasurableSet s)
    {a b c} (hc : 0 < c) {u : Finset (FBand L)} (p : FBand.Partition u a b) :
    u.sup (fun I => (Box.mk I c hc).bar hs) = bar a b hs c := by
  unfold Box.bar
  apply le_antisymm
  · refine Finset.sup_le fun I i z => ?_
    by_cases h : z ∈ rect I.lo I.hi s
    · rw [bar_mem _ _ h, bar_mem _ _ ⟨p.subset i h.1,h.2⟩]
    rw [bar_notMem _ _ h]
    exact nonneg _ _

  · intro z
    by_cases h : z ∈ rect a b s
    · obtain ⟨I,i,hz⟩ := mem_iUnion₂.mp (p.union_eq.symm ▸ h.1)
      refine le_trans ?_ (Finset.le_sup (f := fun I => bar I.lo I.hi hs c) i z)
      rw [bar_mem _ _ h, bar_mem _ _ ⟨hz,h.2⟩]
    rw [bar_notMem _ _ h]; exact nonneg _ _

namespace Tape.Label.PrePhase

lemma regular_bar [LengthComplete R.G] (h : l.PrePhase m) {s : Set G} (hs : MeasurableSet s)
    (ho : IsClopen s) (I : Box L) : l.Regular (I.bar hs) := by
  obtain ⟨δ,pos,k⟩ := h.separation s s ho.isClosed.isCompact ho.isOpen subset_rfl
  obtain ⟨u,p,r⟩ := FBand.exists_partition_small I.band.lt.le h.tape.pos pos
  rw [Box.bar,← p.join_bar _ I.pos]
  refine Tape.Label.Regular.finset_sup h.label h.tape _ _ (fun J j => ?_)
  obtain ⟨_,-,d⟩ := k _ (sub_pos.mpr J.lt) (r J j)
  let B := Box.mk J I.age I.pos
  obtain ⟨f,a⟩ := d B rfl
  refine a.regular.congr h.label h.tape ?_
  have e : f.toFun = (B.openBar hs).toFun := le_antisymm a.upper a.le
  rw [e]; exact B.openBar_ae_eq hs

end Tape.Label.PrePhase

variable [Finite G] [T2Space G] [Arith.Ambient R] [HaveTapeTransfer]

private theorem changeEnergy (h : l.Phase m) (f : Profile G) (z : TimeGroup G) (c : NNReal) :
    (l.energy (c • f.right z).signal).toReal =
      (c:ℝ)^2 * (Real.exp z.1.toAdd * (l.energy f.signal).toReal) := by
  have sm (d : NNReal) (x : Profile G) :
      (l.energy (d • x : Profile G)).toReal = (d:ℝ)^2 * (l.energy x).toReal := by
    change (l.energy (d • x.toFun)).toReal = _
    rw [h.isEnergy.smul x.isSignal x.nonneg, ENNReal.toReal_mul]
    simp
  have rt : l.energy (f.signal.right z) = l.energy f.signal :=
    h.isEnergy.mul_right f.signal.isSignal f.signal.nonneg z⁻¹
  rw [signal_smul,sm,signal_right,sm,rt,Real.coe_toNNReal _ (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  ring_nf

lemma Tape.Label.Phase.idTariff (h : l.Phase m) (full : t.Full) :
    ∃ fare : ℝ → ℝ, ∀ (I : Box L) {w : ℝ}, 0 ≤ w →
      l.qdeg I w (I.bar (measurableSet_singleton 1)) ≤
      I.mass / Nat.card G * I.band.upper * (w + fare I.band.len * I.age) := by
  let proof := measurableSet_singleton (1 : G)
  let f (x) := bar (-x) 0 proof 1
  let e (x) := (l.energy (f x).signal).toReal
  refine ⟨fun x => e x * Nat.card G / x, fun I w n => ?_⟩
  let z : TimeGroup G := (ofAdd I.band.hi, 1)
  let c : NNReal := ⟨I.age,I.pos.le⟩
  have eqn : I.bar proof = c • (f I.band.len).right z := by
    classical
    ext x
    change _ = I.age * (bar _ _ proof _ (x*z⁻¹))
    have iff' : x*z⁻¹ ∈ rect (-I.band.len) 0 {1} ↔ x ∈ rect I.band.lo I.band.hi {1} := by
      simp [z,FBand.len,mem_Ioc]
    simp only [Box.bar, coe_bar,max_eq_left I.pos.le,max_eq_left zero_le_one,indicator,iff']
    split <;> simp
  have reg := h.toPrePhase.regular_bar proof ⟨isClosed_singleton,isOpen_discrete _⟩ I
  have fit := Box.bar_le_profile (B := I) proof
  refine (reg.runs_qdeg h.label h.tape I w).le.trans ?_
  dsimp only
  rw [inf_eq_left.mpr fit]

  rw [mul_add, add_comm]
  refine add_le_add ?_ ?_
  · rw [mul_comm w, I.moment_bar, haarProb_real_singleton]
    refine mul_le_mul_of_nonneg_right ?_ n
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left I.band.upper_estimate I.pos.le)
      (show 0 ≤ (Nat.card G : ℝ)⁻¹ by positivity)).trans ?_
    unfold Box.mass
    exact le_of_eq (by ring)
  · refine (le_add_of_nonneg_right
      (mul_nonneg (I.bar proof).mass_nonneg (I.bar proof).moment_nonneg)).trans ?_
    rw [← h.energy_fit full reg fit,eqn,changeEnergy h]
    change I.age ^ 2 * (I.band.upper * e I.band.len) ≤ _
    unfold Box.mass
    have := I.band.len_pos
    have : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    apply le_of_eq
    field_simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections
