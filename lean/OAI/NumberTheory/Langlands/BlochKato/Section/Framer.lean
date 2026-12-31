module

public import OAI.NumberTheory.Langlands.CellFrame.Blend
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ModelTwist

/-!
# Frames for the section lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

variable {D : DivSys}

/-- A coefficient frame for model calculations. -/
structure Framer (F : Fam D) (ι : Type) extends CellFrame F ι where
  cut (p s) : F.cut p (toCellFrame s) = toCellFrame s
  scalar (d) : toCellFrame.Framed (F.scalar d)

namespace Framer

variable {F : Fam D} {ι κ : Type} (A : Framer F ι)
instance : CoeFun (Framer F ι) (fun _ => Set ι → F) := ⟨fun A => A.toCellFrame⟩

@[ext] theorem ext {A B : Framer F ι} (h : A.toCellFrame = B.toCellFrame) :
    A = B := by cases A; cases B; congr

/-- Splitting of a model. -/
def Splits (M : F.Model) : Prop := A.Framed M.val

lemma splits_line (d) : A.Splits (F.line d) := A.scalar _

lemma splits_free : A.Splits F.free := A.splits_line _

lemma cut_blend (p) (g : ι → F) :
    F.cut p (A.blend g) = A.blend (fun i => F.cut p (g i)) := by
  simp only [CellFrame.blend, CellFrame.cell, OrderIso.map_iSup, OrderIso.map_inf, A.cut]

lemma framed_cut {x : F} (h : A.Framed x) (p) :
    A.Framed (F.cut p x) :=
  (A.cut_blend ..).symm.trans (congrArg _ h)

variable [Finite ι]

lemma bd_blend (g : ι → F) : F.bd (A.blend g) = A.blend (fun i => F.bd (g i)) :=
  A.closure_blend _ F.bd_inf F.bd_bot g

lemma framed_bd {x : F} (h : A.Framed x) : A.Framed (F.bd x) :=
  A.framed_closure _ F.bd_inf F.bd_bot h

lemma turn_blend {g : ι → F} (hg : ∀ i, A.Framed (g i)) (d : D) :
    F.turn d (A.blend g) = A.blend (F.turn d ∘ g) := by
  simp only [Function.comp_def, Fam.turn_def, cut_blend]
  rw [← A.bd_blend, CellFrame.blend_iSup]
  · congr 1
    exact iSup_congr fun p => (CellFrame.blend_iSup (fun _ i => A.framed_cut (hg i) (-p))).symm
  · exact fun p i => CellFrame.framed_iSup fun _ => A.framed_cut (hg i) (-p)

lemma framed_turn {x : F} (h : A.Framed x) (d) : A.Framed (F.turn d x) :=
  (A.turn_blend (fun _ => h) d).symm.trans (congrArg _ h)

lemma small_blend {g : ι → F} (h : ∀ i, F.Small (g i)) : F.Small (A.blend g) := by
  choose p hp using h
  obtain ⟨q,hq⟩ := (Set.finite_range p).bddBelow
  exact ⟨q,A.blend_le.mpr fun i => inf_le_left.trans ((hp i).trans (F.scalar_anti (hq ⟨i,rfl⟩)))⟩

lemma large_blend {g : ι → F} (h : ∀ i, F.Large (g i)) : F.Large (A.blend g) := by
  choose p hp using h
  obtain ⟨q,hq⟩ := (Set.finite_range p).bddAbove
  exact ⟨q,(A.scalar _).symm.trans_le (A.blend_mono fun i =>
    (F.scalar_anti (hq ⟨i,rfl⟩)).trans (hp i))⟩

/-- Choose a model at each cell, and take the direct sum. -/
def mix (M : ι → F.Model) : F.Model where
  val := A.blend fun i => (M i).val
  closed := by simp [bd_blend]
  small := A.small_blend fun i => (M i).small
  large := A.large_blend fun i => (M i).large

lemma val_mix (M) : (A.mix M).val = A.blend fun i => (M i).val := rfl

lemma splits_mix (M) : A.Splits (A.mix M) := A.framed_blend _

lemma mix_mono : Monotone A.mix := fun _ _ h => A.blend_mono fun i => h i

lemma mix_inf (M N) : A.mix (M ⊓ N) = A.mix M ⊓ A.mix N :=
  Fam.Model.ext (A.blend_inf _ _)

variable {A} {M N : ι → F.Model} {x y : F.Model}

lemma mix_sup (h : ∀ i, A.Splits (M i)) (k : ∀ i, A.Splits (N i)) :
    A.mix (M ⊔ N) = A.mix M ⊔ A.mix N := by
  apply Fam.Model.ext
  simp only [val_mix, Pi.sup_apply, Fam.Model.val_sup]
  rw [← A.bd_blend, ← CellFrame.blend_sup h k]; rfl

lemma twist_mix (T : F.HasTwists) (h : ∀ i, A.Splits (M i)) (d : D) :
    twist d (A.mix M) = A.mix (fun i => twist d (M i)) := by
  apply Fam.Model.ext
  simp only [val_mix, F.twist_correct T]
  exact A.turn_blend h d

lemma Splits.mix (h : A.Splits x) : A.mix (fun _ => x) = x := Fam.Model.ext h

lemma Splits.inf (h : A.Splits x) (k : A.Splits y) : A.Splits (x ⊓ y) :=
  CellFrame.Framed.inf h k

lemma Splits.sup (h : A.Splits x) (k : A.Splits y) : A.Splits (x ⊔ y) :=
  A.framed_bd (CellFrame.Framed.sup h k)

lemma Splits.tw (h : A.Splits x) (T : F.HasTwists) (d : D) : A.Splits (twist d x) := by
  rw [Splits, F.twist_correct T]
  exact A.framed_turn h d

variable (A)

/-- Scalar twists of the free model prescribed by cell. -/
def panel (d : ι → D) := A.mix (fun i => F.line (d i))

lemma val_panel (d) : (A.panel d).val = ⨆ i, F.scalar (-d i) ⊓ A.cell i := rfl

lemma splits_panel (d) : A.Splits (A.panel d) := A.splits_mix _

lemma panel_mono : Monotone A.panel :=
  fun _ _ h => A.mix_mono (fun i => F.line_mono (h i))

lemma panel_const (d) : A.panel (fun _ => d) = F.line d :=
  (A.splits_line d).mix

lemma panel_zero : A.panel 0 = F.free := A.panel_const 0

lemma twist_panel (T : F.HasTwists) (hl : ∀ e d, twist e (F.line d) = F.line (d + e))
    (d) (e) :
    twist e (A.panel d) = A.panel (fun i => d i + e) := by
  unfold panel
  rw [twist_mix T (fun i => A.splits_line (d i))]
  simp only [hl]

/-- Coarser frame. -/
def push (f : ι → κ) : Framer F κ where
  toCellFrame := A.toCellFrame.push f
  cut p _ := A.cut p _
  scalar d := (A.scalar d).push f

lemma push_frame (f : ι → κ) : (A.push f).toCellFrame = A.toCellFrame.push f := rfl

variable {A} [Finite κ]

lemma mix_push {M : κ → F.Model} (h : ∀ j, A.Splits (M j)) (f : ι → κ) :
    (A.push f).mix M = A.mix (M ∘ f) :=
  Fam.Model.ext (CellFrame.blend_push h f)

lemma panel_push (A : Framer F ι) (f : ι → κ) (d) :
    (A.push f).panel d = A.panel (d ∘ f) :=
  mix_push (fun _ => A.splits_line _) f

end Framer
end OAI.NumberTheory.Langlands.BlochKato.Section
