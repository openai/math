module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Subobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ShiftDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Filtration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# Slope score (pitch) and slope score of a full lattice (tone)
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open SharedCat _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open scoped Score

variable {A : Arith} {X Y : A.C}

/-- Harder–Narasimhan score. -/
def pitch (X : A.C) : Score (Cut X) :=
  .ofValid (geCut X) (Score.valid_of_limits (antitone_geCut X) (tendsto_geCut_left X)
    (tendsto_geCut_atBot X) (tendsto_geCut_atTop X))

theorem level_pitch (X : A.C) (s : ℝ) : (pitch X).level s = geCut X s := by rfl

theorem strict_pitch (X : A.C) (s : ℝ) : (pitch X).strict s = gtCut X s :=
  tendsto_nhds_unique ((pitch X).tendsto_level_right s) (tendsto_geCut_right X s)

theorem rational_level_pitch (X : A.C) (s : ℝ) : Rational ((pitch X).level s) :=
  rational_geCut X s

theorem law_pitch (X : A.C) : (pitch X).law = sigma X := by
  symm
  exact sigma_eq_of_Ici X (pitch X).law_Ici

theorem l1_pitch (X : A.C) : (pitch X).L1 := by
  rw [Score.L1, law_pitch]
  exact integrable_sigma X

theorem trace_pitch (X : A.C) [Bundle X] : (pitch X).trace = deg X := by
  rw [Score.trace, law_pitch]
  exact (deg_eq_integral X).symm

theorem push_pitch_le (f : X ⟶ Y) (s : ℝ) :
    pushCut f ((pitch X).level s) ≤ (pitch Y).level s :=
  push_geCut_le f s

theorem slide_pitch (e : X ≅ Y) : e ▶ₛ pitch X = pitch Y := by
  apply le_antisymm (push_pitch_le _)
  conv_lhs => rw [← Score.slideIso_slideIso_symm e (pitch Y)]
  exact Score.map_mono _ _ (push_pitch_le _)

theorem slopesGE_pitch (X : A.C) (s : ℝ) :
    SlopesGE X s ↔ Score.const s ≤ pitch X := by
  rw [Score.const_le_iff_ae, slopesGE_iff_ae, law_pitch]

theorem slopesLE_pitch (X : A.C) [Bundle X] (s : ℝ) :
    SlopesLE X s ↔ pitch X ≤ Score.const s := by
  rw [Score.le_const_iff_ae, slopesLE_iff_ae, law_pitch]

theorem Semistable.pitch_eq {s : ℝ} (h : Semistable X s) : pitch X = Score.const s := by
  let := h.le.bundle
  exact le_antisymm ((slopesLE_pitch ..).mp h.le) ((slopesGE_pitch ..).mp h.ge)

theorem pitch_neutral (X : A.C) [Neutral X] : pitch X = 0 :=
  (semistable_zero X).pitch_eq

open MeasureTheory
private theorem laws_transfer
    {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {M : Type*} [CompleteLattice M] [MetricSpace M] [LengthLattice M] [CompleteSpace M]
    {f : Score L} {g : Score M} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, size (g.level s) = c * size (f.level s)) (hf : f.L1) :
    g.L1 ∧ g.trace = c * f.trace := by
  have hh : g.law = Real.toNNReal c • f.law := by
    apply Measure.ext_of_Ici
    intro s
    rw [← ofReal_measureReal (μ := g.law), Measure.smul_apply,
        ← ofReal_measureReal (μ := f.law), Score.law_Ici, Score.law_Ici, h,
        ENNReal.ofReal_mul hc]
    rfl
  rw [Score.L1, Score.trace, hh, integral_smul_nnreal_measure]
  exact ⟨hf.smul_measure_nnreal, by
    change (c.toNNReal:ℝ) * f.trace = _; rw [Real.coe_toNNReal _ hc]⟩

private theorem pitch_inter
    [TensorSlope A] [Bundle X] [Bundle Y] (s t : ℝ) :
    (pitch X).level s ⊗ₖ (pitch Y).level t ≤ (pitch (X ⊗ Y)).level (s+t) := by
  have ht := (slopesGE_pitch ..).mp ((slopesGE_geSub X s).tensor (slopesGE_geSub Y t))
  rw [Score.const_le_iff] at ht
  have h := push_pitch_le ((geSub X s).arrow ⊗ₘ (geSub Y t).arrow) (s+t)
  rw [ht, ← tensorCut_top_top, pushCut_tensor, pushCut_arrow_top, pushCut_arrow_top] at h
  simpa [level_pitch] using h

private theorem eq_box_of_trace {f : Score (Cut X)} {g : Score (Cut Y)}
    {k : Score (Cut (X ⊗ Y))} (hf : f.L1) (hg : g.L1) (hk : k.L1)
    (h : ∀ s t, f.level s ⊗ₖ g.level t ≤ k.level (s+t))
    (ht : k.trace = mass X * g.trace + mass Y * f.trace) :
    k = f ⊠ₛ g := by
  obtain ⟨hf', hf''⟩ := laws_transfer (g := f.leftCy Y) (mass_nonneg Y)
    (fun s => by simp [mul_comm]) hf
  obtain ⟨hg', hg''⟩ := laws_transfer (g := g.rightCy X) (mass_nonneg X)
    (fun s => by simp) hg
  symm
  apply Score.eq_of_le_of_trace (hf'.add hg') hk
  · apply Score.add_le_iff'.mpr
    intro s t
    rw [Score.level_leftCy, Score.level_rightCy, ← tensorCut_eq_inf]
    exact h s t
  · rw [Score.trace_add hf' hg', ht, hf'', hg'', add_comm]

theorem pitch_tensor [TensorSlope A] (X Y : A.C) [Bundle X] [Bundle Y] :
    pitch (X ⊗ Y) = pitch X ⊠ₛ pitch Y :=
  eq_box_of_trace (l1_pitch _) (l1_pitch _) (l1_pitch _) pitch_inter
    (by rw [trace_pitch, trace_pitch, trace_pitch, deg_tensor]; ring)

section Tone
variable {S T : Subobject X}

open Classical in
/-- HN score of a full lattice, transferred to the generic fibre. -/
def tone (S : Subobject X) : Score (Cut X) :=
  if h : liftCut S = ⊤ then
    (pitch (S : A.C)).map (pushCut S.arrow)
      (.of_continuous (pushCut_mono _) (continuous_pushCut _) (pushCut_bot _)
        ((pushCut_arrow_top _).trans h))
  else 0

theorem level_tone (h : liftCut S = ⊤) (s : ℝ) :
    (tone S).level s = pushCut S.arrow ((pitch (S : A.C)).level s) := by
  rw [tone, _root_.dite_eq_left h, Score.level_map]

theorem strict_tone (h : liftCut S = ⊤) (s : ℝ) :
    (tone S).strict s = pushCut S.arrow ((pitch (S : A.C)).strict s) := by
  rw [tone, _root_.dite_eq_left h, Score.strict_map]

theorem rational_level_tone (h : liftCut S = ⊤) (s : ℝ) :
    Rational ((tone S).level s) := by
  rw [level_tone h]
  exact (rational_level_pitch ..).push _

theorem law_tone (h : liftCut S = ⊤) : (tone S).law = sigma (S : A.C) := by
  symm
  apply sigma_eq_of_Ici
  intro s
  rw [Score.law_Ici, level_tone h, size_pushCut, level_pitch, pullCut_bot_of_mono]
  simp

theorem l1_tone (h : liftCut S = ⊤) : (tone S).L1 := by
  rw [Score.L1, law_tone h]
  exact integrable_sigma _

theorem trace_tone [Bundle X] (h : liftCut S = ⊤) : (tone S).trace = subdeg S := by
  rw [Score.trace, law_tone h]
  exact (deg_eq_integral _).symm

theorem pitch_le_tone (h : liftCut S = ⊤) (f : Y ⟶ X) (hf : imageSubobject f ≤ S)
    (s : ℝ) : pushCut f ((pitch Y).level s) ≤ (tone S).level s := by
  rw [level_tone h, ← S.factorThru_arrow _ (Subobject.image_le_iff.mp hf), pushCut_comp]
  exact pushCut_mono _ (push_pitch_le ..)

theorem push_tone_le {T : Subobject Y} (hs : liftCut S = ⊤) (ht : liftCut T = ⊤)
    (f : X ⟶ Y) (hf : S.push f ≤ T)
    (s : ℝ) : pushCut f ((tone S).level s) ≤ (tone T).level s := by
  rw [level_tone hs, ← pushCut_comp]
  exact pitch_le_tone ht _ hf s

theorem tone_mono (hs : liftCut S = ⊤) (h : S ≤ T) : tone S ≤ tone T := by
  intro s
  have ht : liftCut T = ⊤ := top_unique (hs ▸ liftCut_mono h)
  simpa using push_tone_le hs ht (𝟙 X) (by simpa) s

theorem tone_le_pitch (hs : liftCut S = ⊤) : tone S ≤ pitch X := by
  intro s
  rw [level_tone hs]
  exact push_pitch_le ..

@[simp] theorem tone_top (X : A.C) : tone (⊤ : Subobject X) = pitch X := by
  refine le_antisymm (tone_le_pitch (by simp)) fun s => ?_
  simpa using pitch_le_tone (S := ⊤) (by simp) (𝟙 X) le_top s

theorem slide_tone {T : Subobject Y} (hs : liftCut S = ⊤) (ht : liftCut T = ⊤)
    (e : X ≅ Y) (h : S.push e.hom = T) : e ▶ₛ tone S = tone T := by
  apply le_antisymm (push_tone_le hs ht _ h.le)
  conv_lhs => rw [← Score.slideIso_slideIso_symm e (tone T)]
  apply Score.map_mono
  apply push_tone_le ht hs
  rw [← h, ← Subobject.push_comp]; simp

/-- Compare tones of two full lattices by their degree gaps via a meet. -/
theorem d₁_tone [Bundle X] (hs : liftCut S = ⊤) (ht : liftCut T = ⊤) :
    (tone S).d₁ (tone T) ≤ subdeg S + subdeg T - 2 * subdeg (S ⊓ T) := by
  have h : liftCut (S ⊓ T) = ⊤ := by rw [liftCut_inf, hs, ht, inf_idem]
  apply (Score.d₁_triangle (l1_tone hs) (l1_tone h) (l1_tone ht)).trans
  rw [Score.d₁_comm, Score.d₁_of_le (l1_tone h) (l1_tone hs) (tone_mono h inf_le_left),
    Score.d₁_of_le (l1_tone h) (l1_tone ht) (tone_mono h inf_le_right),
    trace_tone hs, trace_tone h, trace_tone ht]
  linarith

private theorem mass_full (hs : liftCut S = ⊤) : mass (S : A.C) = mass X := by
  simpa using congrArg size hs

theorem tone_tensor [TensorSlope A] [Bundle X] [Bundle Y] {T : Subobject Y}
    (hs : liftCut S = ⊤) (ht : liftCut T = ⊤) :
    tone (S.tensor T) = tone S ⊠ₛ tone T := by
  have h : liftCut (S.tensor T) = ⊤ := by rw [liftCut_tensor, hs, ht, tensorCut_top_top]
  apply eq_box_of_trace (l1_tone hs) (l1_tone ht) (l1_tone h)
  · intro s t
    rw [level_tone hs, level_tone ht, ← pushCut_tensor]
    exact le_trans (pushCut_mono _ (pitch_inter s t))
      (pitch_le_tone h _ (by rw [Subobject.tensor_def]) _)
  · rw [trace_tone hs, trace_tone ht, trace_tone h, subdeg_tensor,
      mass_full hs, mass_full ht]
    ring

theorem le_level_tone (hs : liftCut S = ⊤) (ht : T ≤ S)
    {s : ℝ} (h : SlopesGE (T : A.C) s) :
    liftCut T ≤ (tone S).level s := by
  rw [← pushCut_arrow_top, ← ((Score.const_le_iff ..).mp ((slopesGE_pitch ..).mp h))]
  exact pitch_le_tone hs _ (by rwa [← Subobject.push_top, Subobject.push_arrow_top]) _

theorem exists_level_tone (hs : liftCut S = ⊤) (s : ℝ) :
    ∃ T ≤ S, SlopesGE (T : A.C) s ∧ liftCut T = (tone S).level s := by
  refine ⟨(geSub (S : A.C) s).push S.arrow, ?_, ?_, ?_⟩
  · exact le_trans (Subobject.push_mono _ le_top) (Subobject.push_arrow_top S).le
  · change SlopesGE (imageSubobject ((geSub (S : A.C) s).arrow ≫ S.arrow) : A.C) s
    exact (slopesGE_geSub _ s).of_epi (factorThruImageSubobject (_ ≫ _))
  · rw [liftCut_push, liftCut_geSub, level_tone hs, level_pitch]

theorem tone_onSub [Bundle X] (hs : liftCut S = ⊤) (d : Depth A) :
    tone (d.onSub S) = (tone S).shift (-d.cost) := by
  have h : liftCut (d.onSub S) = ⊤ := by rw [d.liftCut_onSub, hs]
  symm
  apply Score.eq_of_le_of_trace ((l1_tone hs).shift _) (l1_tone h)
  · intro s
    obtain ⟨T,hT,hge,he⟩ := exists_level_tone hs (s - -d.cost)
    rw [Score.level_shift, ← he, ← d.liftCut_onSub T]
    apply le_level_tone h (d.onSub_mono hT)
    rw [SlopesGE, d.H1_onSub, show -s - d.cost = -(s - -d.cost) by ring]
    exact hge
  · rw [trace_tone h, d.subdeg_onSub, Score.trace_shift (l1_tone hs), trace_tone hs, mass_full hs]
    simp; ring_nf; exact le_rfl

theorem tone_down (d : Depth A) (X : A.C) [Bundle X] :
    tone (d.down X) = (pitch X).shift (-d.cost) := by
  rw [← d.onSub_top, tone_onSub (by simp), tone_top]

end Tone
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
