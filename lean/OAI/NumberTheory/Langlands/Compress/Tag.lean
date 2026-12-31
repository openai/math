module

public import OAI.NumberTheory.Langlands.Compress
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Tagged cuts under compression

A simple calibration mechanism: support of any recognized test.
These cuts and partners preserve joints and ranks, useful e.g.
under further projection along tagged kernels.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Compress

section

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {D : Degree L} {E : Degree M} (C : Compress D E)

/-- Cuts matched through a support. -/
def Tag (u : L) (u' : M) : Prop :=
  ∃ f, C.Rec f ∧ f.gt 0 = u ∧ (C.S f).gt 0 = u'

namespace Tag

lemma bot : C.Tag ⊥ ⊥ :=
  ⟨_, C.rec_constant 0, by simp, by simp [C.constant]⟩

lemma top : C.Tag ⊤ ⊤ :=
  ⟨_, C.rec_constant 1, by simp, by simp [C.constant]⟩

variable {C} {u v : L} {u' v' : M}

lemma gt {f} (hf : C.Rec f) (t : ℝ) : C.Tag (f.gt t) ((C.S f).gt t) :=
  ⟨_, C.rec_addConst hf (-t), by simp, by simp [C.addConst (C.rec_bounded hf)]⟩

lemma sup (hu : C.Tag u u') (hv : C.Tag v v') : C.Tag (u ⊔ v) (u' ⊔ v') := by
  obtain ⟨f,hf,rfl,rfl⟩ := hu
  obtain ⟨g,hg,rfl,rfl⟩ := hv
  exact ⟨_, C.rec_sup hf hg, Score.gt_sup .., by rw [C.sup hf hg,Score.gt_sup]⟩

lemma finite_sup {ι : Type*} (s : Finset ι) {f : ι → L} {g : ι → M}
    (h : ∀ i, C.Tag (f i) (g i)) : C.Tag (s.sup f) (s.sup g) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using bot C
  | insert i s _ ih => simpa using (h i).sup ih

lemma rank (hu : C.Tag u u') : rk u' = rk u := by
  obtain ⟨f,hf,rfl,rfl⟩ := hu
  rw [← Score.law_real_Ioi, ← Score.law_real_Ioi, C.law hf]

lemma rank_inf (hu : C.Tag u u') (hv : C.Tag v v') : rk (u' ⊓ v') = rk (u ⊓ v) := by
  have e := rk_sup_add_rk_inf u' v'
  rw [hu.rank,hv.rank,(hu.sup hv).rank,← rk_sup_add_rk_inf] at e
  exact add_left_cancel e

lemma le (hu : C.Tag u u') (hv : C.Tag v v') : u' ≤ v' ↔ u ≤ v := by
  rw [← gap_eq_zero, ← gap_eq_zero, gap, gap, hu.rank, hu.rank_inf hv]

lemma eq (hu : C.Tag u u') (hv : C.Tag v v') : u' = v' ↔ u = v := by
  simp [le_antisymm_iff, hu.le hv,hv.le hu]

end Tag

end

variable {A B : Ac} [Abel A] [Measured A] [LengthComplete A]
  [Abel B] [Measured B] [LengthComplete B]
  {x y : A} {x' y' : B}
  {D : Degree (Sb x)} {E : Degree (Sb x')}
  {C : Compress D E}
  {u v : Sb x} {u' v' : Sb x'}
  {p : Mor x y} {q : Mor x' y'}

lemma Tag.rank_push (hu : C.Tag u u') (ker : C.Tag p.ker q.ker) :
    rk (q.push u') = rk (p.push u) := by
  have e : rk (p.push u) + rk (u ⊓ p.ker) = rk u := (len _).sb_push_add ..
  have e' : rk (q.push u') + rk (u' ⊓ q.ker) = rk u' := (len _).sb_push_add ..
  rw [hu.rank,hu.rank_inf ker,← e] at e'
  exact add_right_cancel e'

lemma Tag.le_push (hu : C.Tag u u') (hv : C.Tag v v') (ker : C.Tag p.ker q.ker) :
    q.push u' ≤ q.push v' ↔ p.push u ≤ p.push v := by
  rw [Mor.push_le_iff,Mor.pull_push,Mor.push_le_iff,Mor.pull_push]
  exact hu.le (hv.sup ker)

lemma Tag.eq_push (hu : C.Tag u u') (hv : C.Tag v v') (ker : C.Tag p.ker q.ker) :
    q.push u' = q.push v' ↔ p.push u = p.push v := by
  rw [le_antisymm_iff,le_antisymm_iff, hu.le_push hv ker,hv.le_push hu ker]

end OAI.NumberTheory.Langlands.Compress
