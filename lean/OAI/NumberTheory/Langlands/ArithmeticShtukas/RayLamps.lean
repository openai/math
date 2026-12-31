module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bright
public import OAI.NumberTheory.Langlands.VelocityChip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.GlowGrid
public import OAI.NumberTheory.Langlands.IsSolarOps
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.VelocityPrism
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Chips around a moving score
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands Geometry.Langlands

open scoped Ac
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A : FB C}

/-- Cell point at unit time. -/
def shine (s : Score2 (Sb (gen C A))) : (LForm.base A).Cell :=
  ((LForm.base A).velocity s).ray 0 1

lemma solar_shine :
    IsSolar 0 0 (shine (A := A)) := LForm.solar_velocity _ _

lemma ray_scale (s : Score2 (Sb (gen C A))) (d : ℝ) :
    ((LForm.base A).velocity s).ray 0 d = shine (s.scale d) := by
  apply EBT.Cell.ext
  rw [LForm.velocity_ray_val, shine, LForm.velocity_ray_val]
  congr 1
  ext t; simp

lemma shine_ind (x : Sb (gen C A)) {d : ℝ} (hd : 0 ≤ d) :
    shine ((Score2.ind x).scale d) = glint (genRed d x) := by
  rw [← ray_scale]
  exact LForm.ray_ind_base x hd


namespace Bar

omit [VelocityKit.{0}] [GenericKit.{0}]

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

def seg (x : L) (l a : ℝ) : Score2 L :=
  shift ((Score2.ind x).scale (a-l)) l

lemma seg_rk (x : L) {l a : ℝ} (h : l ≤ a) :
    rk (seg x l a) = rk (shift (0 : Score2 L) l) + (a-l) * rk x := by
  rw [seg,rk_shift,rk_shift,Score2.rk_eq,Score2.rk_eq]
  simp [Score.mean_scale _ (sub_nonneg.mpr h), add_comm]

lemma seg_ge (x : L) {l a : ℝ} (h : l ≤ a) (t : ℝ) :
    (seg x l a).ge t = if t ≤ l then ⊤ else if t ≤ a then x else ⊥ := by
  simp only [seg, Score2.shift_eq, Score2.toScore_addConst, Score2.toScore_scale,
    Score.ge_addConst, Score2.toScore_ind]
  rcases h.eq_or_lt with rfl|h
  · by_cases g : t ≤ l <;> simp [Score.zero_def,g]
  · rw [Score.ge_scale _ (sub_pos.mpr h), Score.ge_ind]
    simp [div_le_iff₀ (sub_pos.mpr h)]


lemma seg_mono {x y : L} {l a} (h : l ≤ a) (hxy : x ≤ y) :
    seg x l a ≤ seg y l a := by
  intro t
  rw [seg_ge _ h, seg_ge _ h]
  split_ifs <;> simp [hxy]

private lemma floor_ge (a t : ℝ) :
    (shift (0 : Score2 L) a).ge t = if t ≤ a then ⊤ else ⊥ := by
  simp [Score2.shift_eq, Score.ge_addConst, Score.zero_def]

lemma seg_clip (x : L) {l a b} (h : l ≤ a) (k : a ≤ b) :
    seg x l b ⊓ shift (0 : Score2 L) a = seg x l a := by
  ext t
  rw [Score2.toScore_inf,Score.ge_inf,seg_ge _ (h.trans k),seg_ge _ h, floor_ge]
  by_cases ht : t ≤ l
  · simp [ht, ht.trans h]
  by_cases hat : t ≤ a
  · simp [ht,hat,hat.trans k]
  · simp [ht,hat]

private lemma shade_ge (s : Score2 L) {l a} (h : l ≤ a) (t : ℝ) :
    (shade 0 s l a).ge t = if t ≤ l then ⊤ else if t ≤ a then s.ge t else ⊥ := by
  rw [shade,Score2.toScore_inf,Score.ge_inf,Score2.toScore_sup,Score.ge_sup,floor_ge,floor_ge]
  by_cases ht : t ≤ l
  · simp [ht,ht.trans h]
  by_cases hat : t ≤ a <;> simp [ht,hat]

lemma seg_below (s : Score2 L) {l a} (h : l ≤ a) :
    seg (s.ge a) l a ≤ shade 0 s l a := by
  intro t
  rw [seg_ge _ h,shade_ge _ h]
  split_ifs with _ h
  any_goals exact le_rfl
  exact s.ge_antitone h

lemma seg_above (s : Score2 L) {l a} (h : l ≤ a) :
    shade 0 s l a ≤ seg (s.ge l) l a := by
  intro t
  rw [seg_ge _ h,shade_ge _ h]
  split_ifs with h
  any_goals exact le_rfl
  exact s.ge_antitone (not_le.mp h).le

end Bar

lemma shine_shade (s : Score2 (Sb (gen C A))) (l a : ℝ) :
    shine (shade 0 s l a) = shade 0 (shine s) l a := by
  unfold shade
  rw [solar_shine.map_inf_base,sup_comm,solar_shine.map_sup_base,sup_comm]

lemma stripe (s : Score2 (Sb (gen C A))) {l a : ℝ} (h : l ≤ a) :
    shift (glint (genRed (a-l) (s.ge a))) l ≤ shade 0 (shine s) l a ∧
      shade 0 (shine s) l a ≤ shift (glint (genRed (a-l) (s.ge l))) l := by
  rw [← shine_shade, ← shine_ind _ (sub_nonneg.mpr h), ← shine_ind _ (sub_nonneg.mpr h),
    ← solar_shine.map_shift, ← solar_shine.map_shift]
  exact ⟨solar_shine.monotone (Bar.seg_below s h), solar_shine.monotone (Bar.seg_above s h)⟩

variable [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
variable {N : Ac.{0}} [Tensor N] {S : WireSys N} {F : TFun N (FB C)} {X : N}
variable {p : ℕ} [Fact p.Prime]

/-- Criterion for brightness of a moving score. -/
lemma Film.bright_shine (f : Film p S F) {Z : Type} (j : Z → Cyc.K p)
    (s : Z → Score2 (Sb (gen C (F X))))
    (h : ∀ t, ∃ x : S.pred X, ∀ z, f.genCut (j z) x = (s z).ge t) :
    f.Bright j (fun z => shine (s z)) := by
  intro P hP hp
  choose Xs hX using h
  have rk' (z t) : rk ((s z).ge t) = rk (Xs t) := by
    rw [← hX]
    exact (f.view (j z)).rk_app (Xs t)
  cases isEmpty_or_nonempty Z with
  | inl e => exact fun _ _ => ⟨_,hP.base,fun z => isEmptyElim z⟩
  | inr ne =>
  obtain ⟨z⟩ := ne
  refine GlowGrid.shines (o := 0) (u := fun t => rk (Xs t))
    (g := fun l a i z => shine (Bar.seg ((s z).ge i) l a)) ?_
  refine ⟨hP,?_,fun i => (rk_nonneg _).trans (rk' z i).le,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t w w' ht
    have d zw : displacement 0 (shine (s zw)) = (s z).law := by
      refine (LForm.velocity_displacement_one _ _ _).trans ?_
      apply Score.law_unique
      exact ⟨inferInstance, fun t => by rw [Score.law_real_Ici,rk',rk']⟩
    apply (sq_eq_sq₀ (tail₂_nonneg ..) (tail₂_nonneg ..)).mp
    rw [← integral_tail_displacement _ _ ht, ← integral_tail_displacement _ _ ht,d,d]
  · intro t u h
    dsimp only
    rw [← rk' z, ← rk' z]
    exact rk_mono ((s z).ge_antitone h)
  · intro l a i hl
    have h' := hP.shift (hp _ (sub_nonneg.mpr hl) (Xs i)) l
    simp only [Bar.seg,solar_shine.map_shift,shine_ind _ (sub_nonneg.mpr hl), ← hX i]
    exact h'
  · intro z l a hl i
    rw [← sub_eq_iff_eq_add', ← solar_shine.map_shift_base,
      solar_shine.rk_sub_rk,Bar.seg_rk _ hl,rk', add_sub_cancel_left]
  · intro z l a hl
    rw [← shine_shade]
    exact solar_shine.monotone (Bar.seg_below _ hl)
  · intro z l a hl
    rw [← shine_shade]
    exact solar_shine.monotone (Bar.seg_above _ hl)
  · intro z l a b hl k i
    rw [← solar_shine.map_inf_base,Bar.seg_clip _ hl k]
  · intro z l a hl i j hij
    exact solar_shine.monotone (Bar.seg_mono hl ((s z).ge_antitone hij))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
