module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Levels
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Substitution from seeds

* The ordinary level compatibility via canonical isomorphism
* Support and identity-on-support
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space Filter

variable {T : Tower} [T.CoreBridge] {D D' : ℕ} {W V : HMat ℕ} {I : Finset ℕ} {a : T.A}
  {P B : QMat ℕ ℕ}

lemma on_scale (h : W.On I) (D : ℕ) : (D^2 • W).On I := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact h.smul _

lemma congr_level (hon : W.On I) {Y : Space KB} {f g : Y ⟶ T.X}
    (he : ∀ i ∈ I, f ≫ T.E.axis KB color i = g ≫ T.E.axis KB color i) (D) (a : T.A) :
    f.comap (T.levelSection D W a) = g.comap (T.levelSection D W a) :=
  T.E.width_sect_comap kbI color (on_scale hon D) (T.levelSection_mem ..) he

lemma pull_plain (hW : Valid D W) (hV : Valid D V)
    (hP : P.Integral True color color)
    (hl : (T.levelLine D W).pull (T.E.lin kbI color color P) = T.levelLine D V)
    (ha : a ∈ T.level D W) :
    T.pull P a ∈ T.level D V ∧
    T.levelSection D V (T.pull P a) =
      (T.E.lin kbI color color P).comap (T.levelSection D W a) := by
  have hs := T.levelSection_mem D W a
  apply realize hV
  · rw [← hl]
    exact Line.comap_mem _ _ hs
  · rw [ofLevel, ← hl, ← T.pull_ofSection hW.1 hW.1 (T.levelLine_strict hW.2) hP rfl hs]
    exact congrArg (T.pull P) (T.ofLevel_levelSection ha)

variable [Seeds T]

lemma pull_diag (hon : W.On I) (ha : a ∈ T.H W) :
    T.pull (.diagId I) a = a := by
  obtain rfl | h0 := eq_or_ne a 0
  · rw [map_zero]
  obtain ⟨D,hl⟩ := (Seeds.mem.mp ha).exists
  have h := Seeds.valid hl h0
  have he : (T.levelLine D W).pull (T.E.lin kbI color color (.diagId I)) = T.levelLine D W := by
    rw [levelLine, Curve.pull_width_diagId, (on_scale hon D).pull_diagId]
  obtain ⟨hh,e⟩ := pull_plain h h (.diagId I) he hl
  exact T.levelSection_inj hh hl (e.trans
    (T.E.width_sect_diagId kbI color (on_scale hon D) (T.levelSection_mem ..)))

variable [CubeLaw]

lemma pull_level (hD' : 0 < D') (hW : (D^2 • W).Doubled True color)
    (hB : B.Integral True color color) (e : D' • P = D • B)
    (ha : a ∈ T.level D W) :
    T.pull P a ∈ T.level D' (W.pull P) ∧
    T.levelSection D' (W.pull P) (T.pull P a) =
      T.E.widthPull kbI color color (D^2 • W) B (T.levelSection D W a) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h := Seeds.valid ha h0
  have hw : (D^2 • W).pull B = D'^2 • W.pull P := by
    rw [width_nsmul_pull, ← width_pull_nsmul, ← width_pull_nsmul, e]
  have hV : Valid D' (W.pull P) :=
    ⟨hD',by rw [← hw]; exact (hW.pull hB).standard⟩
  have ready := T.E.ready_lin kbI hW hB
  rw [hw] at ready
  rw [Curve.widthPull, hw, Line.cpull_def]
  have hl := T.levelLine_strict h.2
  have hs := T.levelSection_mem D W a
  refine realize_canon hV (hl.pull hB) ready (Line.comap_mem _ _ hs) ?_
  rw [← T.pull_ofSection h.1 hD' hl hB e hs]
  exact congrArg (T.pull P) (T.ofLevel_levelSection ha)

lemma pull_mem [T.Levels] (hP : P.Allowed) (ha : a ∈ T.H W) :
    T.pull P a ∈ T.H (W.pull P) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h := allowed ha h0
  obtain ⟨D,hl,hW⟩ := ((Seeds.mem.mp ha).and h.eventually_doubled_sq).exists
  obtain ⟨n,hn,hB⟩ := (divFilter.eventually_pos.and hP.eventually_integral).exists
  exact T.level_le _ _ (pull_level (Nat.mul_pos (Seeds.valid hl h0).1 hn)
    hW hB (mul_smul ..) hl).1

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
