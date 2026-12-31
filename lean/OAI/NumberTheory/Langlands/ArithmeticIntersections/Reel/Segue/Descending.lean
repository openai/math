module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Print

/-!
# Finitary compactness for read constraints
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open CategoryTheory.Langlands

open Literal Panel BL BF Filter BLine Theater
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
variable {A B J Y : Row (FB C)}

open scoped Topology

omit [LMS.CompletionTheory.{0}] in
private lemma compact {X I : Type} [Lattice X] [Ranked X] [RankCC X]
    (F H : X) (Z : I → X) (cost : X → ℝ) (b : ℝ)
    (l : F ≤ H) (fz : ∀ i, F ≤ Z i)
    (lip : ∀ x y, cost y ≤ cost x + gap x y)
    (finite : ∀ s : Finset I, ∃ x, x ≤ H ∧ (∀ i ∈ s, x ≤ Z i) ∧ cost x ≤ b) :
    ∃ x, F ≤ x ∧ x ≤ H ∧ (∀ i, x ≤ Z i) ∧ cost x ≤ b := by
  classical
  have fin (s : Finset I) : ∃ y, ∀ x, x ≤ y ↔ x ≤ H ∧ ∀ i ∈ s, x ≤ Z i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨H, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨y, g⟩ := ih
      exact ⟨Z i ⊓ y, by simp [g, and_left_comm]⟩
  choose f hf using fin
  have bot : F ∈ lowerBounds (Set.range f) := by
    rintro _ ⟨s, rfl⟩
    exact (hf ..).mpr ⟨l, fun i _ => fz i⟩
  obtain ⟨x, hx⟩ : ∃ x, IsGLB (Set.range f) x :=
    Ranked.exists_isLUB (α := Xᵒᵈ) (Set.range f) (Set.range_nonempty _) ⟨F, bot⟩
  have ok s := (hf s x).mp (hx.1 (Set.mem_range_self s))
  refine ⟨x, hx.2 bot, (ok ∅).1, fun i => (ok {i}).2 _ (by simp), ?_⟩
  let := Ranked.metricSpace X
  have anti : Antitone f := by
    intro s t st
    obtain ⟨a,u⟩ := (hf t (f t)).mp le_rfl
    exact (hf s _).mpr ⟨a, fun i hi => u i (st hi)⟩
  have := RankMetric.infConvergenceClass X
  have lim : Tendsto (fun s => b + gap (f s) x) atTop (𝓝 (b + gap x x)) :=
    tendsto_const_nhds.add (continuous_gap.continuousAt.tendsto.comp
      ((tendsto_atTop_isGLB anti hx).prodMk_nhds tendsto_const_nhds))
  rw [gap_self, add_zero] at lim
  refine ge_of_tendsto lim (.of_forall fun s => ?_)
  obtain ⟨y, g, h, k⟩ := finite s
  exact (lip y x).trans (add_le_add k (gap_mono_left ((hf s _).mpr ⟨g,h⟩) x))

variable {r : ℝ} {c : Canvas U V} {w : Target A p}
variable (f : Ground p → Wire B J)

/-- Enough for finite read constraints. -/
@[expose] def Achieve (c : Canvas U V) (w : Target A p) (r : ℝ)
    (n : ℕ) (pindots : Fin n → c.T) : Prop :=
  ∃ L : BL (B * A).obj, L ≤ head B w.o ∧
    (∀ j, Sends (pad (f (pindots j)) A) L (shift (head J (w.u (pindots j))) r)) ∧
    gap (head J (w.u c.x)) (push (pad (f c.x) A) L (head J w.bottom)) ≤
      (J * A).dim * (w.bill + r)

variable {i : Wire J B}

omit [LMS.CompletionTheory.{0}] in
lemma achieve_empty (bill : 0 ≤ w.bill + r)
    (ib : Bound i 0) (center : i ≫ₐ f c.x = aid _)
    (a : Fin 0 → c.T) : Achieve f c w r 0 a := by
  refine ⟨_, le_rfl, fun j => Fin.elim0 j, ?_⟩
  have h := pad_sends_head i ib w.o
  rw [move_zero] at h
  have s := h.seq (sends_push (pad (f c.x) A) _ (head J w.bottom))
  rw [pad_seq, center,
    show pad (A := J) (B := J) (aid _) A = aid _ from btensor_aid _ _, sends_aid] at s
  rw [gap_eq_zero.mpr ((head_mono (w.upper _)).trans s)]
  exact mul_nonneg (Row.dim_pos _).le bill

lemma produce [LengthComplete C]
    (bound : ∀ z ∈ c.D ∩ V.spots, Bound (f z) r)
    (bill : 0 ≤ w.bill + r)
    (ib : Bound i 0) (center : i ≫ₐ f c.x = aid _)
    (finite : ∀ n : ℕ, 0 < n → ∀ a : Fin n → c.T, Achieve f c w r n a) :
    Nonempty (Print c w r i f) := by
  classical
  have all (n : ℕ) (a : Fin n → c.T) : Achieve f c w r n a := by
    rcases n with _ | n
    · exact achieve_empty f bill ib center a
    · exact finite _ n.succ_pos a
  let Z (z : c.T) := pull (pad (f z) A) (head B w.o) (shift (head J (w.u z)) r)
  let cost L := gap (head J (w.u c.x)) (push (pad (f c.x) A) L (head J w.bottom))
  have fl : head B w.bottom ≤ head B w.o :=
    head_mono ((w.lower c.x).trans (w.upper _))
  suffices ∃ L, head B w.bottom ≤ L ∧ L ≤ head B w.o ∧ (∀ z, L ≤ Z z) ∧
      cost L ≤ (J * A).dim * (w.bill + r) by
    obtain ⟨L, lo, hi, toll, price⟩ := this
    refine ⟨⟨L, hi, ?_, bound, ?_, ?_⟩⟩
    · apply (pad_sends_head i ib w.bottom).mono le_rfl
      rwa [move_zero]
    · intro z hz
      exact ((le_pull _).mp (toll ⟨z,hz⟩)).2
    · rw [Row.gap_point, inv_mul_le_iff₀ (Row.dim_pos _)]
      exact price
  apply compact _ _ _ _ _ fl
  · intro z
    unfold Z
    rw [le_pull]
    exact ⟨fl, (pad_sends_head _ (bound _ (c.terminals z.prop)) (w.u z)).mono
      (head_mono (w.lower _)) le_rfl⟩
  · intro x y
    unfold cost
    apply (gap_triangle _ _ _).trans
    apply add_le_add le_rfl
    simpa [← gap_eq_bGap] using
      (len C).bGap_push (pad (f c.x) A) x y (head J w.bottom) (head J w.bottom)
  · intro s
    let e := (Fintype.equivFin s).symm
    obtain ⟨L,l,h,d⟩ := all _ (fun j => e j)
    refine ⟨L,l,fun z hz => (le_pull _).mpr ⟨l, ?_⟩,d⟩
    simpa using h (e.symm ⟨z,hz⟩)

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
