module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Coords
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-!
# Full bridge after basic laws

In particular, renaming along partial injections among axes.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space

variable {T : Tower} {D : ℕ} {W : HMat ℕ} {I : Finset ℕ} {σ : ℕ → ℕ}
  {Y : Space KB} {f g : Y ⟶ T.X}

private noncomputable def reindex (T : Tower) (I : Finset ℕ) (σ : ℕ → ℕ) : T.X ⟶ T.X :=
  T.E.lin kbI color color (.selectOn I σ)

private lemma axis (T : Tower) {i} (hi : i ∈ I) (σ : ℕ → ℕ) :
    reindex T I σ ≫ T.E.axis KB color i = T.E.axisAt KB (color i) color (σ i) :=
  T.E.lin_axis_selectOn kbI color color σ hi

private lemma reindex_comp
    (h : ∀ i ∈ I, ∀ c, f ≫ T.E.axisAt KB c color i = g ≫ T.E.axisAt KB c color (σ i)) :
    ∀ i ∈ I, (g ≫ reindex T I σ) ≫ T.E.axis KB color i = f ≫ T.E.axis KB color i := by
  intro i hi
  rw [Category.assoc, axis T hi, ← h i hi, Curve.axisAt_self]

private lemma scale_ren (D : ℕ) (W : HMat ℕ) (σ : ℕ → ℕ) :
    D^2 • (W.ren σ) = (D^2 • W).ren σ := by
  simp only [← Nat.cast_smul_eq_nsmul ℝ, HMat.ren_smul]

private lemma line_ren (T : Tower) (D) (hon : W.On I)
    (hc : ∀ i ∈ I, color (σ i) = color i) (hi : Set.InjOn σ I) :
    (T.levelLine D W).pull (reindex T I σ) = T.levelLine D (W.ren σ) := by
  unfold levelLine
  rw [scale_ren]
  exact T.E.pull_width_rename kbI (on_scale hon D) hi hc fun _ h => axis T h σ

private lemma line_comp (D) (hon : W.On I)
    (hc : ∀ i ∈ I, color (σ i) = color i) (hi : Set.InjOn σ I)
    (h : ∀ i ∈ I, ∀ c, f ≫ T.E.axisAt KB c color i = g ≫ T.E.axisAt KB c color (σ i)) :
    (T.levelLine D (W.ren σ)).pull g = (T.levelLine D W).pull f := by
  rw [← line_ren T D hon hc hi, ← Line.pull_comp]
  exact T.E.width_pull_eq kbI color (on_scale hon D) (reindex_comp h)

variable [core : T.CoreBridge] [Seeds T] [T.Levels] [T.BasicLaws]

private lemma sect_ren {a} (hon : W.On I)
    (hc : ∀ i ∈ I, color (σ i) = color i) (hi : Set.InjOn σ I)
    (ha : a ∈ T.level D W) :
    T.ren σ a ∈ T.level D (W.ren σ) ∧
    T.levelSection D (W.ren σ) (T.ren σ a) = (reindex T I σ).comap (T.levelSection D W a) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h := Seeds.valid ha h0
  have hr : Valid D (W.ren σ) :=
    ⟨h.1, by rw [scale_ren]; exact h.2.ren_on (on_scale hon D) hc⟩
  rw [T.ren_eq (T.level_le D W ha) hon hc]
  exact pull_plain h hr (.selectOn hc) (line_ren T D hon hc hi) ha

public lemma full_bridge [CubeLaw] : Nonempty T.Bridge :=
  ⟨{
    toCoreBridge := core
    levelSection_transition hn ha := (transition hn ha).2
    pull_level hd hw hb e ha := (pull_level hd hw hb e ha).1
    levelSection_pull hd hw hb e ha := (pull_level hd hw hb e ha).2
    sx_level hd i := T.level_mono hd (one_dvd _) _ (sx_one T i).1
    levelSection_sx i := (sx_one T i).2
    sy_level hd i := T.level_mono hd (one_dvd _) _ (sy_one T i).1
    levelSection_sy i := (sy_one T i).2
    sz_level hd i := T.level_mono hd (one_dvd _) _ (sz_one T i).1
    levelSection_sz i := (sz_one T i).2
    levelSection_congr hon e _ := congr_level hon e _ _
    levelLine_ren hon _ := line_comp _ hon
    ren_level hon hc hi ha := (sect_ren hon hc hi ha).1
    levelSection_ren hon hc hi h ha := by
      rw [(sect_ren hon hc hi ha).2, ← comp_comap]
      exact congr_level hon (reindex_comp h) _ _
  }⟩

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
