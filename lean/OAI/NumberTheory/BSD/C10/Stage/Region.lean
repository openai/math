module
public import OAI.NumberTheory.BSD.C10.Stage.Sample
public import OAI.NumberTheory.BSD.C10.DSL.Config
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

set_option autoImplicit false
noncomputable section
@[expose] public section
open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.C10

structure Region (I : Idx) (Ω : Sample) where
  Index : Type
  site : I → Index
  same : Index → Ω → Ω → Prop

namespace Region

variable {I J : Idx} {Ω Ω' : Sample} (R : Region I Ω)

abbrev pow (I : Idx) (Ω : Sample) : Region I (Ω.pow I) where
  Index := I
  site := id
  same i x y := x i = y i

abbrev whole (I : Idx) (Ω : Sample) : Region I Ω where
  Index := Unit
  site _ := ()
  same _ x y := x = y

variable {A B C D : Type*}

/-- A sample-dependent rectangular matrix splits along labelings
of its row and column indices. -/
structure Mat (r : A → R.Index) (s : B → R.Index)
    (M : Ω → Matrix A B ℍ) : Prop where
  cross : ∀ x i j, r i ≠ s j → M x i j = 0
  locality : ∀ x y i j, R.same (r i) x y → M x i j = M y i j

def Herm (r : A → R.Index) (H : Ω → QHerm A) : Prop :=
  R.Mat r r (fun x => (H x).m)

variable {R} {r : A → R.Index} {s : B → R.Index} {t : C → R.Index}

namespace Mat

variable {M N : Ω → Matrix A B ℍ}

lemma congr (h : R.Mat r s M) (he : ∀ x, M x = N x) :
    R.Mat r s N := funext he ▸ h

lemma locality' (h : R.Mat r s M) (x y : Ω) (i : A) (j : B) (hxy : R.same (s j) x y) :
    M x i j = M y i j := by
  by_cases e : r i = s j
  · exact h.locality x y i j (by rwa [e])
  · rw [h.cross x i j e, h.cross y i j e]

lemma const {M₀ : Matrix A B ℍ} (h : ∀ i j, r i ≠ s j → M₀ i j = 0) :
    R.Mat r s (fun _ => M₀) :=
  ⟨fun _ => h, fun _ _ _ _ _ => rfl⟩

lemma zero : R.Mat r s (fun _ => 0) :=
  .const fun _ _ _ => rfl

lemma diagonal [DecidableEq A] (d : A → ℍ) :
    R.Mat r r (fun _ => Matrix.diagonal d) :=
  .const fun _ _ e => Matrix.diagonal_apply_ne _ (fun h => e (congrArg _ h))

lemma one [DecidableEq A] : R.Mat r r (fun _ => 1) :=
  diagonal _

lemma add (h : R.Mat r s M) (g : R.Mat r s N) :
    R.Mat r s (fun x => M x + N x) where
  cross x i j e := by rw [Matrix.add_apply, h.cross x i j e, g.cross x i j e, add_zero]
  locality x y i j e := congrArg₂ (· + ·) (h.locality x y i j e) (g.locality x y i j e)

lemma map (h : R.Mat r s M) (f : ℍ → ℍ) (hf : f 0 = 0) :
    R.Mat r s (fun x => (M x).map f) where
  cross x i j e := (congrArg f (h.cross x i j e)).trans hf
  locality x y i j e := congrArg f (h.locality x y i j e)

lemma neg (h : R.Mat r s M) : R.Mat r s (fun x => -M x) :=
  h.map _ neg_zero

lemma sub (h : R.Mat r s M) (g : R.Mat r s N) :
    R.Mat r s (fun x => M x - N x) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma smul (c : ℝ) (h : R.Mat r s M) :
    R.Mat r s (fun x => c • M x) :=
  h.map (c • ·) (smul_zero _)

lemma conjTranspose (h : R.Mat r s M) :
    R.Mat s r (fun x => (M x)ᴴ) where
  cross x i j e := by rw [Matrix.conjTranspose_apply, h.cross x j i (Ne.symm e), star_zero]
  locality x y i j e := congrArg star (h.locality' x y j i e)

lemma mul [Fintype B] {P : Ω → Matrix B C ℍ}
    (h : R.Mat r s M) (g : R.Mat s t P) :
    R.Mat r t (fun x => M x * P x) where
  cross x i j e := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro k _
    by_cases f : r i = s k
    · rw [g.cross x k j (fun e' => e (f.trans e')), mul_zero]
    · rw [h.cross x i k f, zero_mul]
  locality x y i j e := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro k _
    by_cases f : r i = s k
    · rw [h.locality x y i k e, g.locality x y k j (f ▸ e)]
    · rw [h.cross x i k f, h.cross y i k f, zero_mul, zero_mul]

lemma submatrix (h : R.Mat r s M) (u : C → A) (v : D → B) :
    R.Mat (r ∘ u) (s ∘ v) (fun x => (M x).submatrix u v) where
  cross x i j e := h.cross x (u i) (v j) e
  locality x y i j e := h.locality x y (u i) (v j) e

lemma whole {M : Ω → Matrix A B ℍ} {r : A → Unit} {s : B → Unit} :
    (Region.whole I Ω).Mat r s M where
  cross _ _ _ e := (e (Subsingleton.elim _ _)).elim
  locality _ _ i j e := congrArg (fun x => M x i j) e

lemma pull (h : R.Mat r s M) {R' : Region J Ω'} (f : Ω' → Ω)
    (l : R.Index → R'.Index)
    (hfl : ∀ i x y, R'.same (l i) x y → R.same i (f x) (f y)) :
    R'.Mat (l ∘ r) (l ∘ s) (fun x => M (f x)) where
  cross _ i j e := h.cross _ i j fun he => e (congrArg l he)
  locality x y i j e := h.locality _ _ i j (hfl _ x y e)

lemma fromRows {P : Ω → Matrix C B ℍ}
    (h : R.Mat r s M) (g : R.Mat t s P) :
    R.Mat (Sum.elim r t) s (fun x => Matrix.fromRows (M x) (P x)) where
  cross x := by
    rintro (i|i)
    · exact h.cross x i
    · exact g.cross x i
  locality x y := by
    rintro (i|i)
    · exact h.locality x y i
    · exact g.locality x y i

lemma fromCols {P : Ω → Matrix A C ℍ}
    (h : R.Mat r s M) (g : R.Mat r t P) :
    R.Mat r (Sum.elim s t) (fun x => Matrix.fromCols (M x) (P x)) where
  cross x i := by
    rintro (j|j)
    · exact h.cross x i j
    · exact g.cross x i j
  locality x y i := by
    rintro (j|j)
    · exact h.locality x y i j
    · exact g.locality x y i j

lemma fromBlocks {u : D → R.Index} {F : Ω → Matrix A D ℍ}
    {G : Ω → Matrix C B ℍ} {H : Ω → Matrix C D ℍ}
    (hM : R.Mat r s M) (hF : R.Mat r u F) (hG : R.Mat t s G) (hH : R.Mat t u H) :
    R.Mat (Sum.elim r t) (Sum.elim s u)
      (fun x => Matrix.fromBlocks (M x) (F x) (G x) (H x)) :=
  ((hM.fromCols hF).fromRows (hG.fromCols hH)).congr (fun x =>
    Matrix.ext <| by rintro (_|_) (_|_) <;> rfl)

/-- Inverse via intertwining the projections to regions. -/
lemma inverse [Fintype A] [DecidableEq A] {M : Ω → Matrix A A ℍ}
    (h : R.Mat r r M) (hu : ∀ x, IsUnit (M x)) :
    R.Mat r r (fun x => Ring.inverse (M x)) := by
  classical
  have eq (x y : Ω) (i j : A) (he : x = y ∨ R.same (r i) x y) :
      Ring.inverse (M x) i j =
      Ring.inverse (M y) i j * if r j = r i then 1 else 0 := by
    let P := Matrix.diagonal fun k => if r k = r i then (1 : ℍ) else 0
    have e : P * M x = M y * P := by
      apply Matrix.ext; intro a b
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hab : r a = r b
      · rw [← hab]
        split
        · rename_i hai
          rw [one_mul, mul_one]
          rcases he with rfl | he
          · rfl
          · exact h.locality _ _ _ _ (by rwa [hai])
        · rw [zero_mul, mul_zero]
      · rw [h.cross _ _ _ hab, h.cross _ _ _ hab, zero_mul, mul_zero]
    have e' : P * Ring.inverse (M x) = Ring.inverse (M y) * P := by
      have em := congrArg (fun L => Ring.inverse (M y) * L * Ring.inverse (M x)) e.symm
      rwa [← mul_assoc, Ring.inverse_mul_cancel _ (hu y), one_mul,
        mul_assoc _ (P * _), mul_assoc P, Ring.mul_inverse_cancel _ (hu x), mul_one] at em
    have ex := Matrix.ext_iff.mpr e' i j
    rwa [Matrix.diagonal_mul, Matrix.mul_diagonal, ite_eq_left rfl, one_mul] at ex
  exact {
    cross := fun x i j e => (eq x x i j (.inl rfl)).trans (by rw [ite_eq_right (Ne.symm e), mul_zero])
    locality := fun x y i j he =>
      (eq x y i j (.inr he)).trans (eq y y i j (.inl rfl)).symm }

end Mat

namespace Herm

variable {H K : Ω → QHerm A}

lemma mat (h : R.Herm r H) : R.Mat r r (fun x => (H x).m) := h

lemma zero : R.Herm r (fun _ => 0) := Mat.zero

lemma one [DecidableEq A] : R.Herm r (fun _ => 1) := Mat.one

lemma diagonal [DecidableEq A] (d : A → ℝ) :
    R.Herm r (fun _ => QHerm.diagonal d) :=
  Mat.diagonal _

lemma add (h : R.Herm r H) (g : R.Herm r K) :
    R.Herm r (fun x => H x + K x) :=
  h.mat.add g.mat

lemma neg (h : R.Herm r H) : R.Herm r (fun x => -H x) :=
  h.mat.neg

lemma sub (h : R.Herm r H) (g : R.Herm r K) :
    R.Herm r (fun x => H x - K x) :=
  h.mat.sub g.mat

lemma smul (c : ℝ) (h : R.Herm r H) :
    R.Herm r (fun x => c • H x) :=
  h.mat.smul c

lemma block {M : Ω → Matrix A B ℍ} {L : Ω → QHerm B}
    (h : R.Herm r H) (g : R.Mat r s M) (l : R.Herm s L) :
    R.Herm (Sum.elim r s) (fun x => (H x).block (M x) (L x)) :=
  h.mat.fromBlocks g g.conjTranspose l.mat

lemma cong [Fintype A] {M : Ω → Matrix B A ℍ}
    (h : R.Herm r H) (g : R.Mat s r M) :
    R.Herm s (fun x => (H x).cong (M x)) :=
  (g.mul h.mat).mul g.conjTranspose

lemma inv [Fintype A] [DecidableEq A]
    (h : R.Herm r H) (hu : ∀ x, IsUnit (H x).m) :
    R.Herm r (fun x => (H x)⁻¹) :=
  h.mat.inverse hu

lemma submatrix (h : R.Herm r H) (u : B → A) :
    R.Herm (r ∘ u) (fun x => (H x).submatrix u) :=
  h.mat.submatrix u u

lemma off (h : R.Herm r H) (u : B → A) (v : C → A) :
    R.Mat (r ∘ u) (r ∘ v) (fun x => (H x).off u v) :=
  h.mat.submatrix u v

lemma whole {r : A → Unit} :
    (Region.whole I Ω).Herm r H :=
  Mat.whole

lemma pull (h : R.Herm r H) {R' : Region J Ω'} (f : Ω' → Ω)
    (l : R.Index → R'.Index)
    (hfl : ∀ i x y, R'.same (l i) x y → R.same i (f x) (f y)) :
    R'.Herm (l ∘ r) (fun x => H (f x)) :=
  h.mat.pull f l hfl

end Herm

end Region
end OAI.NumberTheory.BSD.C10
