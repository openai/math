module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Defs

/-! Compatibility of grading and renaming. -/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι κ γ δ : Type}
variable {C S : Type} [SetLike S ℍ] [SubringClass S ℍ]
variable {K : C → S} {c : ι → C} {d : κ → C} {c' : γ → C} {d' : δ → C}

namespace QMat.Graded

variable {s : Finset ι} {t : Finset κ} {A : QMat ι κ}

lemma selectOn {f : ι → κ} (hf : ∀ i ∈ s, d (f i) = c i) :
    (selectOn s f).Graded K c d := by
  classical
  constructor
  · intro i j nz
    rw [selectOn_apply] at nz
    split at nz
    · next h => rw [← h.2, hf i h.1]
    · exact (nz rfl).elim
  · intro i j
    rw [selectOn_apply]
    split
    · exact one_mem _
    · exact zero_mem _

variable {f : ι → γ} {g : κ → δ}

lemma renR_on (h : A.Graded K c d)
    (ht : A.Cols t) (hg : ∀ j ∈ t, d' (g j) = d j) :
    (A.renR g).Graded K c d' := by
  rw [ht.renR_eq]
  exact h.mul (selectOn hg)

lemma renR (h : A.Graded K c d)
    (hg : ∀ j, d' (g j) = d j) : (A.renR g).Graded K c d' :=
  let ⟨_,ht⟩ := A.exists_cols; h.renR_on ht (fun j _ => hg j)

variable [StarMemClass S ℍ]

lemma renL_on (h : A.Graded K c d)
    (hs : A.Rows s) (hf : ∀ i ∈ s, c' (f i) = c i) :
    (A.renL f).Graded K c' d := by
  rw [hs.renL_eq]
  exact (selectOn hf).adj.mul h

lemma renL (h : A.Graded K c d)
    (hf : ∀ i, c' (f i) = c i) : (A.renL f).Graded K c' d :=
  let ⟨_,hs⟩ := A.exists_rows; h.renL_on hs (fun i _ => hf i)

lemma ren_on (h : A.Graded K c d) (hs : A.Rows s) (ht : A.Cols t)
    (hf : ∀ i ∈ s, c' (f i) = c i) (hg : ∀ j ∈ t, d' (g j) = d j) :
    (A.ren f g).Graded K c' d' :=
  (h.renL_on hs hf).renR_on (ht.renL f) hg

lemma ren (h : A.Graded K c d)
    (hf : ∀ i, c' (f i) = c i) (hg : ∀ j, d' (g j) = d j) :
    (A.ren f g).Graded K c' d' :=
  (h.renL hf).renR hg

end QMat.Graded

namespace HMat

variable {s : Finset ι} {A : HMat ι} {f : ι → κ}

lemma Graded.ren_on [StarMemClass S ℍ] (h : A.Graded K c)
    (hs : A.On s) (hf : ∀ i ∈ s, d (f i) = c i) : (A.ren f).Graded K d :=
  h.mat.ren_on hs.rows hs.cols hf hf

lemma Graded.ren [StarMemClass S ℍ] (h : A.Graded K c)
    (hf : ∀ i, d (f i) = c i) : (A.ren f).Graded K d :=
  h.mat.ren hf hf

section Standard

variable {a : ι → Color} {b : κ → Color} {g : Prop}

lemma Doubled.ren_on (h : A.Doubled g a)
    (hs : A.On s) (hf : ∀ i ∈ s, b (f i) = a i) : (A.ren f).Doubled g b := by
  rw [hs.ren_eq]
  exact h.pull (.selectOn hf)

lemma Doubled.ren (h : A.Doubled g a)
    (hf : ∀ i, b (f i) = a i) : (A.ren f).Doubled g b :=
  let ⟨_,hs⟩ := A.exists_on; h.ren_on hs (fun i _ => hf i)

lemma Standard.ren_on (h : A.Standard g a)
    (hs : A.On s) (hf : ∀ i ∈ s, b (f i) = a i) : (A.ren f).Standard g b := by
  classical
  rw [hs.ren_eq]
  refine h.pull (.selectOn hf) ?_
  intro i j k hij hik
  simp [QMat.selectOn_apply] at hij hik
  exact hij.2.symm.trans hik.2

lemma Standard.ren (h : A.Standard g a)
    (hf : ∀ i, b (f i) = a i) : (A.ren f).Standard g b :=
  let ⟨_,hs⟩ := A.exists_on; h.ren_on hs (fun i _ => hf i)

end Standard

variable {W : HMat ℕ} {I J : Finset ℕ} {σ : ℕ → ℕ}

lemma Width.ren (h : W.Width I)
    (hf : ∀ i ∈ I, color (σ i) = color i) :
    (W.ren σ).Width (I.image σ) :=
  ⟨h.allowed.ren_on h.on hf, h.on.ren σ⟩

lemma Width.ren_of_mapsTo (h : W.Width I)
    (hf : ∀ i ∈ I, color (σ i) = color i) (hm : Set.MapsTo σ I J) :
    (W.ren σ).Width J :=
  (h.ren hf).mono (Finset.image_subset_iff.mpr fun _ hi => hm hi)

lemma Step.ren_on (h : W.Step) (hI : W.On I)
    (hf : ∀ i ∈ I, color (σ i) = color i) : (W.ren σ).Step := by
  rw [hI.ren_eq]
  exact h.pull (.selectOn hf)

lemma Step.ren (h : W.Step)
    (hf : ∀ i, color (σ i) = color i) : (W.ren σ).Step :=
  let ⟨_,hI⟩ := W.exists_on; h.ren_on hI (fun i _ => hf i)

end HMat
end OAI.NumberTheory.BSD.RADCOM
