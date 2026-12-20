module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Joint
public import OAI.NumberTheory.BSD.RADCOM.HMat.Reduce

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

variable {I J K : Type}

namespace Sweep

variable [Fintype J] [Fintype K]
variable {q : J} {m c : ℝ} {b : QCol K} {C : HMat K}

/-- Equivalent presentation using `HMat.reduce`. -/
lemma peel_iff {D : HMat (J ⊕ K)} :
    Peel D q m c b C ↔
      0 < c ∧ ∃ L : Type, ∃ _ : Fintype L, ∃ f : L ↪ J,
        (∀ j, j ∈ Set.range f ↔ j ≠ q) ∧
        let M := D.select (peelMap f q)
        M.ul.PosDef ∧ m = M.ul.det ∧ M.reduce = C.aug b c := by
  constructor
  · rintro ⟨hc, L, _, f, hf, A, B, C', he, hA, rfl, hr⟩
    exact ⟨hc, L, ‹_›, f, hf, by simp [he, hA, HMat.reduce_block, hr]⟩
  · rintro ⟨hc, L, _, f, hf, h⟩
    exact ⟨hc, L, ‹_›, f, hf, _, _, _, (HMat.block_parts _).symm, h⟩

variable [Fintype I]

lemma peel_reindex {D : HMat (I ⊕ K)} (e : J ≃ I)
    (h : Peel (D.select (Sum.map e id)) q m c b C) : Peel D (e q) m c b C := by
  obtain ⟨hc, L, _, f, hf, h⟩ := peel_iff.mp h
  apply peel_iff.mpr
  refine ⟨hc, L, ‹_›, f.trans e.toEmbedding, ?_, ?_⟩
  · rintro i
    obtain ⟨j, rfl⟩ := e.surjective i
    simpa [Set.mem_range] using hf j
  · have : (Sum.map e (id : K → K)) ∘ peelMap f q =
        peelMap (f.trans e.toEmbedding) (e q) := by
      funext x; rcases x with i|(k|_) <;> rfl
    rwa [HMat.select_select, this] at h

lemma peel_assoc {D : HMat (I ⊕ (J ⊕ K))} (hD : D.ul.PosDef)
    (h : Peel D.reduce q m c b C) :
    Peel (D.select (Equiv.sumAssoc ..)) (.inr q) (D.ul.det * m) c b C := by
  obtain ⟨hc, L, _, f, hf, hL, rfl, hr⟩ := peel_iff.mp h
  let g := (Embedding.refl I).sumMap f
  let W := D.select (Sum.map id (peelMap f q))
  have hWr : W.reduce = D.reduce.select (peelMap f q) := D.reduce_select (.refl I) _
  have hWu : W.ul = D.ul := by unfold W; rw [HMat.ul_select_sum_map, HMat.select_id]
  have he : (D.select (Equiv.sumAssoc ..)).select (peelMap g (.inr q)) =
      W.select (Equiv.sumAssoc ..) := by
    unfold W
    rw [HMat.select_select, HMat.select_select]
    congr 1
    funext x; rcases x with (i|l)|(k|_) <;> rfl
  have hp : (W.select (Equiv.sumAssoc ..)).ul.PosDef := by
    rw [HMat.posDef_ul_select_sumAssoc, hWu, hWr]
    exact ⟨hD, hL⟩
  refine peel_iff.mpr ⟨hc, I ⊕ L, inferInstance, g, ?_, ?_⟩
  · rintro (i|j)
    · simp [g, Set.mem_range]
    · simpa [g, Set.mem_range] using hf j
  · rw [he]
    refine ⟨hp, ?_, ?_⟩
    · rw [← hp.detP_eq, HMat.detP_ul_select_sumAssoc, hWu, hWr, hD.detP_eq, hL.detP_eq]
    · rw [HMat.reduce_select_sumAssoc hp, hWr, hr]

end Sweep

lemma Atom.peel_withPins [Fintype I]
    (A : Atom I) (P : Pins I) (t : P.J ↪ Shade) (hP : P.base.PosDef)
    {a : ℕ} {q m c b C}
    (h : Sweep.Peel (A.res a P.floor) q m c b C) :
    Sweep.Peel ((A.withPins P t).raw a) (.inr (.inr q))
      (P.base.det * m) c b C := by
  apply Sweep.peel_reindex (Atom.frameEquiv I P.J A.spr.J) (q := .inr q)
  rw [← Atom.rawOffset_zero, Atom.rawOffset_withPins]
  have hP' : (P.base + 0).PosDef := by rwa [add_zero]
  have ht := A.frame_res a 0 hP'
  rw [Kit.block_zero, add_zero (A.res ..), add_zero P.base] at ht
  have he : P.base.det =
      ((P.frame 0).block (.vcat 0 A.cols) (.block 1 0 (A.indD a + 0))).ul.det := by
    rw [HMat.ul_block, Pins.frame_det, add_zero]
  rw [he]
  apply Sweep.peel_assoc
  · rw [HMat.ul_block]
    exact Pins.frame_pos hP'
  · rw [HMat.reduce_block, ht]; exact h

lemma Kit.len_ker_combine_exitSpr_le (s : Kit) [s.OfSky] [s.AtomLaw] [s.Calib]
    [Fintype I] {d : Desk} (hd : d.P.base.PosDef) (f : I ↪ d.I)
    (A : Atom I) (hz : A.bg = 0) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    {q m c b C} (h : Sweep.Peel (A.res s.a (d.seen f)) q m c b C) :
    len (s.atom d.shade (d.combine f A) ⊓
      (s.exitSpr d.shade (d.combine f A) (.inr q) r).ker) ≤
      len (d.core s) * m ^ s.a * Sweep.bill s.bareVol s.a r c b C := by
  rw [Desk.seen, ← A.res_map] at h
  rw [s.len_core_of_calib d hd, ← mul_pow]
  exact s.len_ker_exitSpr_le _ _ _ hr hz ((A.map f).peel_withPins d.P _ hd h)

end OAI.NumberTheory.BSD.RADCOM.C10
