module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Strict

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space CategoryTheory

variable [CubeLaw] {E : Curve} {A : Type} [CommRing A] [E.Smooth A] {I : OptI A}
  {ι : Type} {c : ι → Color}
  {L : Line (E.powX A c)} {W : HMat ι}

theorem StrictWidth.pull_nsmul (h : E.StrictWidth I c L W) (n : ℕ) :
    E.StrictWidth I c (L.pull (n • 𝟙 _)) ((n ^ 2) • W) where
  integral := h.integral.nsmul _
  rigidified := by rw [← Line.pull_comp]; simpa using h.rigidified
  double := by
    have hd := (Line.ready_sub.mp
      (E.ready_width_nsmul I h.integral.doubled_four.standard n)).2
    rw [smul_comm, Line.pic_pull, ← h.double, Line.pic_pull, ← comp_pic, Hom.comp_nsmul,
      Category.comp_id] at hd
    rwa [← Line.pull_comp, Hom.comp_nsmul, Category.comp_id, Line.pic_pull, smul_comm n]

/-- Pull to the preferred width representative along any even multiple. -/
theorem StrictWidth.ready_nsmul (h : E.StrictWidth I c L W) {n : ℕ} (hn : 2 ∣ n) :
    (E.width I c ((n ^ 2) • W) - L.pull (n • 𝟙 _)).Ready 0 := by
  obtain ⟨m, rfl⟩ := hn
  have r := (h.pull_nsmul m).ready
  rw [← Line.pull_comp, Hom.comp_nsmul, Category.comp_id, smul_comm m,
      ← mul_smul (2:ℕ), ← mul_smul (4:ℕ)] at r
  rw [mul_pow]
  exact r

/-- Comparison when widths match. -/
theorem StrictWidth.ready_of_eq {M : Line (E.powX A c)}
    (h : E.StrictWidth I c L W) (k : E.StrictWidth I c M W) {n : ℕ} (hn : 2 ∣ n) :
    ((M-L).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.pull_sub]
  exact (h.ready_nsmul hn).trans (k.ready_nsmul hn).symm

end OAI.NumberTheory.BSD.RADCOM.Curve
