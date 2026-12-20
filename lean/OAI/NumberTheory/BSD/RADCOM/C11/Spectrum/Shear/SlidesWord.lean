module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Slide
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Pic

/-!
# Shear expansion of arbitrary theta words

Leading term by zipping the channels.
-/

public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open CategoryTheory AG C11EC

variable {I : Type}

@[expose] def zipWord (z : BVec) : ThetaWord I →+ MonoWord I :=
  FreeAbelianGroup.map (zipChannel z)

lemma zipWord_of (z : BVec) (c : PairChannel I) :
    zipWord z (FreeAbelianGroup.of c) = FreeAbelianGroup.of (zipChannel z c) := by
  simp [zipWord]

lemma monoScore_zipWord (v : Mass I) (x : QCol I) (z : BVec) (T) :
    monoScore v x (zipWord z T) = v.score x z T := by
  induction T using FreeAbelianGroup.induction_on with
  | zero => simp
  | of => simp [zipWord_of]
  | neg _ ih => simp [ih]
  | add _ _ i j => simp [i, j]

variable (B : BiDir) [Fintype I]

lemma slide_pairMark (n : ℤ) (c : PairChannel I) :
    (B.slide n).subst ≫ pairMark c = (B.subst ≫ pairMark c) +
      n • markG (zipChannel B.w c) (fun i => axis (i,0)) := by
  have col (j) : (fun i : I => (B.slide n).subst ≫ axis (i,j)) =
      (fun i => B.subst ≫ axis (i,j)) + n • B.w j • (fun i => axis (i,0)) := by
    funext i
    simp [BiDir.subst_axis, add_smul, smul_smul]
    abel
  simp only [pairMark_apply, Space.Hom.comp_add, comp_markG, col, zipChannel, map_add,
    map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_add]
  abel

lemma slide_word_pic [CubeLaw] (T : ThetaWord I) :
    ∃ F : Line (mp (I × Fin 2)), ∀ n : ℤ,
      ((wordLine T).pull (B.slide n).subst).pic =
      n • F.pic + n^2 • (axisLine (zipWord B.w T)).pic + ((wordLine T).pull B.subst).pic := by
  induction T using FreeAbelianGroup.induction_on with
  | zero =>
    exact ⟨0, fun _ => by simp [Line.pull_zero]⟩
  | of c =>
    refine ⟨P (B.subst ≫ pairMark c) (markG (zipChannel B.w c) (fun i => axis (i,0))), fun n => ?_⟩
    rw [wordLine_of, ← Line.pull_comp, slide_pairMark, pic_theta_add, pic_theta_zsmul,
      pic_P_zsmul_right, ← Line.pull_comp, zipWord_of, axisLine_of]
    abel
  | neg _ ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨-F, fun n => ?_⟩
    simp only [map_neg, Line.pull_neg, hF, smul_neg, neg_add]
  | add _ _ i j =>
    obtain ⟨F,hF⟩ := i
    obtain ⟨G,hG⟩ := j
    refine ⟨F+G, fun n => ?_⟩
    simp only [map_add, Line.pull_add, hF, hG, smul_add]
    abel

private lemma line_iso {X : Space KB} {L M : Line X} (e : L.pic = M.pic) :
    ∃ f ∈ L.bundle.hom M.bundle, IsUnit f := by
  obtain ⟨s,hs,es⟩ := Line.pic_eq.mp e
  exact ⟨algebraMap X.Fn (Matrix Unit Unit X.Fn) s, by
    rw [Line.mem_bundle_hom]
    simpa [Algebra.algebraMap_eq_smul_one] using hs,
    es.map _⟩

theorem slides_word [CubeLaw] (T : ThetaWord I) :
    Slides (wordLine T).bundle B 1 (zipWord B.w T) := by
  obtain ⟨F,hF⟩ := slide_word_pic B T
  refine ⟨F, fun n => ?_⟩
  rw [mul_one, Line.pull_bundle, Line.pull_bundle, Line.twist_bundle]
  apply line_iso
  simp only [hF, map_add, map_zsmul]

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
