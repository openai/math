module

public import OAI.NumberTheory.Langlands.BlochKato.StitchModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Support

/-!
# Support of a stitch model
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F]
  {E : Type} [CompleteLattice E] [MulAction Sym E] {s t : Set Wire}

def Stitch.Based (l : Stitch G E) (s : Set Wire) : Prop :=
  ∀ W, Supports s (l.frame W)

def Stitches.Based (l : Stitches G E) (s : Set Wire) : Prop :=
  ∀ i, (l.pin i).Based s

lemma Stitch.Based.mono {l : Stitch G E} (h : l.Based s) (hst : s ⊆ t) : l.Based t :=
  fun W => (h W).mono hst

lemma Stitches.Based.mono {l : Stitches G E} (h : l.Based s) (hst : s ⊆ t) : l.Based t :=
  fun i => (h i).mono hst

variable [Ranked E]
  (X : External F E) (H : External.Standard E)

lemma Stitch.Based.model {l : Stitch G E} (h : l.Based s) : Supports s (l.model X H).val := by
  intro g hg
  rw [val_model, smul_eq_ren, OrderIso.map_iSup]
  refine iSup_congr fun i => ?_
  rw [OrderIso.map_inf, ← smul_eq_ren, smul_scalar, ← smul_eq_ren, ← X.inc_smul]
  have e : g • l.frame.cell i = l.frame.cell i := h _ g hg
  rw [e]


lemma Stitches.Based.model {l : Stitches G E} (h : l.Based s) :
    Supports s (l.model X H).val := by
  intro g hg
  rw [val_model, smul_eq_ren, OrderIso.map_inf, OrderIso.map_iInf, ← smul_eq_ren, smul_scalar]
  exact congrArg _ (iInf_congr fun i => (h i).model X H g hg)

include H

lemma Stitch.exists_based (l : Stitch G E) : ∃ s, Local s ∧ l.Based s := by
  choose t ht het using fun W => H.focused (l.frame W)
  exact ⟨_, Local.iUnion_countable ht, fun W => (het W).mono (Set.subset_iUnion _ W)⟩

lemma Stitches.exists_based (l : Stitches G E) : ∃ s, Local s ∧ l.Based s := by
  choose t ht het using fun i => (l.pin i).exists_based H
  exact ⟨_, Local.iUnion_countable ht, fun i => (het i).mono (Set.subset_iUnion _ i)⟩

end OAI.NumberTheory.Langlands.BlochKato
