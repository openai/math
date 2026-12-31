module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.Gamut

/-!
# A base schedule for concrete frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

/-- One universal pairing sequence to schedule axes and unary labels. -/
def baseWord : ℕ → ℕ × ℕ := (Lens.exists_universal 0 (fun _ => (0,0))).choose

lemma baseWord_universal : Lens.Universal baseWord :=
  (Lens.exists_universal ..).choose_spec.1

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Supply: disjoint bars of width `n`. -/
def baseGamut : Score.Gamut (Pole K) where
  a n := Pole.anchor (Anchor.bar K 0 (0+1) n)
  b n := Pole.anchor (Anchor.bar K 2 (2+1) n)

/-- A recurring schedule for base frames. -/
def baseScore : Score (Paint K) :=
  (baseGamut K).score baseWord

lemma baseGamut_inf (n) : (baseGamut K).a n ⊓ (baseGamut K).b n = 0 := by
  refine Prod.ext (inf_idem 0) ?_
  apply Voice.ext
  intro x
  change Anchor.bar K 0 (0+1) n x ⊓ Anchor.bar K 2 (2+1) n x = 0
  simp only [Anchor.bar_apply]
  split
  next hx =>
    rw [ite_eq_right, inf_of_le_right (by positivity)]
    intro hy; linarith [hx.2, hy.1]
  next => rw [inf_of_le_left]; split <;> simp

@[simp] lemma baseGamut_a_width (n) : Pole.width ((baseGamut K).a n) = n := by simp [baseGamut]
@[simp] lemma baseGamut_b_width (n) : Pole.width ((baseGamut K).b n) = n := by simp [baseGamut]

variable {K}

lemma Packets.baseScore_loud (P : Packets K) (b : ℕ → ℝ) :
    (baseScore K).Loud (P.bed b) := by
  apply Score.Gamut.Full.loud _ baseWord_universal
  refine ⟨baseGamut_inf K, fun x => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact ⟨n,by simp [hn.le]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
