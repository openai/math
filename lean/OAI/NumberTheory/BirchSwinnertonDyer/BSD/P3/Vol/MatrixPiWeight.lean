module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.MatrixPi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-! Weights on finite powers are joint weights on entries. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory

variable {𝕜 : Type} [RCLike 𝕜] {I : Type*} {u T w : I → ℝ}

namespace ScaledWeight

open Ban

variable {P : I → Probe} [∀ i, (P i).Saturated] {J : I → Type} [∀ i, Fintype (J i)]
  {X : ∀ i, J i → Ban 𝕜 (P i)} {Y : ∀ i, Ban 𝕜 (P i)}

theorem liftPi {f : ∀ i j, Y i ⟶ X i j}
    (hJ : ScaledModerate u T (fun i => Fintype.card (J i)))
    (hf : ScaledWeight (fun k : Σ i, J i => u k.1) (fun k => T k.1) (fun k => w k.1)
      (fun k => f k.1 k.2)) :
    ScaledWeight u T w (fun i => Ban.liftPi (f i)) := by
  simp_rw [liftPi_eq_sum]
  exact sum_scaled hJ (hf.of_ocost_le (by simp))

theorem descPi {f : ∀ i j, X i j ⟶ Y i}
    (hJ : ScaledModerate u T (fun i => Fintype.card (J i)))
    (hf : ScaledWeight (fun k : Σ i, J i => u k.1) (fun k => T k.1) (fun k => w k.1)
      (fun k => f k.1 k.2)) :
    ScaledWeight u T w (fun i => Ban.descPi (f i)) := by
  simp_rw [descPi_eq_sum]
  exact sum_scaled hJ (hf.of_ocost_le (by simp))

theorem mapPi {Z : ∀ i, J i → Ban 𝕜 (P i)} {f : ∀ i j, X i j ⟶ Z i j}
    (hJ : ScaledModerate u T (fun i => Fintype.card (J i)))
    (hf : ScaledWeight (fun k : Σ i, J i => u k.1) (fun k => T k.1) (fun k => w k.1)
      (fun k => f k.1 k.2)) :
    ScaledWeight u T w (fun i => Ban.mapPi (f i)) :=
  liftPi hJ (hf.of_ocost_le (by simp))

theorem comp_π {f : ∀ i, Y i ⟶ pi (X i)} (hf : ScaledWeight u T w f) :
    ScaledWeight (fun k : Σ i, J i => u k.1) (fun k => T k.1) (fun k => w k.1)
      (fun k => f k.1 ≫ π _ k.2) :=
  (hf.reindex _).of_ocost_le fun _ _ => ocost_comp_π_le _ _ _

theorem of_comp_π {f : ∀ i, Y i ⟶ pi (X i)}
    (hJ : ScaledModerate u T (fun i => Fintype.card (J i)))
    (hf : ScaledWeight (fun k : Σ i, J i => u k.1) (fun k => T k.1) (fun k => w k.1)
      (fun k => f k.1 ≫ π _ k.2)) :
    ScaledWeight u T w f :=
  liftPi (f := fun i j => f i ≫ π _ j) hJ hf

theorem ι_comp {f : ∀ i, pi (X i) ⟶ Y i} (hf : ScaledWeight u T w f) :
    ScaledWeight (fun k : Σ i, J i => u k.1) (fun k => T k.1) (fun k => w k.1)
      (fun k => ι _ k.2 ≫ f k.1) :=
  (hf.reindex _).of_ocost_le fun _ _ => ocost_ι_comp_le _ _ _

theorem of_ι_comp {f : ∀ i, pi (X i) ⟶ Y i}
    (hJ : ScaledModerate u T (fun i => Fintype.card (J i)))
    (hf : ScaledWeight (fun k : Σ i, J i => u k.1) (fun k => T k.1) (fun k => w k.1)
      (fun k => ι _ k.2 ≫ f k.1)) :
    ScaledWeight u T w f := by
  simpa using descPi (w := w) (f := fun i j => ι (X i) j ≫ f i) hJ hf

end ScaledWeight

variable {P : Probe} [P.Saturated] {W : Ban 𝕜 P}
  {m n : I → Log.Shape} {a : MF (fun _ => End W) m n}

theorem ScaledMWeight.matrixPi (ha : ScaledMWeight u T w a)
    (hm : ScaledMSize u T m) (hn : ScaledMSize u T n) :
    ScaledWeight u T w (fun i => Ban.matrixPi (a i)) := by
  unfold Ban.matrixPi
  apply ScaledWeight.liftPi hm
  apply ScaledWeight.descPi (hn.comp Sigma.fst)
  exact ha.reindex fun k : Σ j : Σ i, m i, n j.1 => ⟨k.1.1, k.1.2, k.2⟩

theorem ScaledMWeight.of_matrixPi (ha : ScaledWeight u T w (fun i => Ban.matrixPi (a i))) :
    ScaledMWeight u T w a := by
  apply (ha.reindex _).of_ocost_le
  rintro ⟨i,j,k⟩ t
  change ocost (a i j k).coeHom _ ≤ _
  rw [← Ban.ι_matrixPi_π]
  exact (Ban.ocost_ι_comp_le _ _ _).trans (Ban.ocost_comp_π_le _ _ _)

theorem scaledWeight_matrixPi_iff (hm : ScaledMSize u T m) (hn : ScaledMSize u T n) :
    ScaledWeight u T w (fun i => Ban.matrixPi (a i)) ↔ ScaledMWeight u T w a :=
  ⟨.of_matrixPi, fun h => h.matrixPi hm hn⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
