module

public import OAI.NumberTheory.Langlands.Calibration.Hinge
public import OAI.NumberTheory.Langlands.Probe.Relabel
public import OAI.NumberTheory.Langlands.DG.TensorShape
import OAI.NumberTheory.Langlands.Probe.Reindex

/-!
# Combining hinge vertices
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration.Hinge

open DG Probe

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat} {ι κ : Type} [Fintype ι] [Fintype κ]
  {d : ι → ℕ} {e : κ → ℕ}

public lemma empty [IsEmpty ι] (P : Price D.triCat) (d : ι → ℕ) : Hinged P d := by
  intro _ _ _ h j _
  obtain rfl : j = 0 := Subsingleton.elim ..
  refine h _ ⟨fun X p g => ?_, fun X p l => ?_, fun _ _ f => f _⟩
  · simpa only [toll_zero, show (-1 : ι → ℤ) = 0 from Subsingleton.elim .., sub_zero] using
      g _ (zero_mem_box_zero d)
  · simpa only [toll_zero, add_zero] using l _ (zero_mem_box_zero d)

variable (r : Relabel d e)

omit [Fintype ι] [Fintype κ] in
private lemma box_r {j} (h : j ∈ box d 0) : r.level j ∈ box e 0 :=
  box_zero.mpr fun k => by rw [← r.dim]; exact box_zero.mp h _

private lemma toll_r (j) : toll (r.level j) = toll j :=
  r.e.sum_comp (fun i => (j i : ℝ))

private lemma map {v} (a : Hinge P d v) : Hinge P e (r.map.obj v) where
  ge X p g := by
    apply a.ge ((r.res D).obj X)
    intro j h
    change P.Ge _ (X.ob (r.map.obj _))
    rw [r.map_corner, ← toll_r r]
    exact g _ (box_r r h)
  low X p g := by
    apply a.low ((r.res D).obj X)
    intro j h
    change P.Low _ (X.ob (r.map.obj _))
    rw [r.map_corner, ← toll_r r]
    exact g _ (box_r r h)
  cheap X w g := by
    apply a.cheap ((r.res D).obj ∘ X)
    intro j
    change Cheap P w (fun i => (X i).ob (r.map.obj (corner d j)))
    rw [r.map_corner]
    exact g _

public lemma relabel (r : Relabel d e) (a : Hinged P d) : Hinged P e := by
  intro I X S h j hj
  rw [show j = r.level (r.symm.level j) by ext; exact congrArg j (r.e.symm_apply_apply _).symm,
    ← r.map_corner]
  exact a ((r.res D).obj ∘ X) S (fun _ u => h _ (map r u)) _ (box_r r.symm hj)

omit [Fintype ι] [Fintype κ] in
private lemma box_s {j k} (a : j ∈ box d 0) (b : k ∈ box e 0) :
    Sum.elim j k ∈ box (Sum.elim d e) 0 :=
  box_zero.mpr (by
    rintro (i|i)
    · exact box_zero.mp a _
    · exact box_zero.mp b _)

private lemma toll_s (j : ι → ℤ) (k : κ → ℤ) :
    toll (Sum.elim j k) = toll j + toll k :=
  Fintype.sum_sum_type (fun i => ((Sum.elim j k i : ℤ) : ℝ))

variable (f : ((shape ℤ d).tensor (shape ℤ e)).Hom (shape ℤ (Sum.elim d e)))
  (h : ∀ j k, f.obj (corner d j, corner e k) = corner (Sum.elim d e) (Sum.elim j k))

private abbrev left (v : (shape ℤ e).Obj) (X : Diag (shape ℤ (Sum.elim d e)) D) :=
  (((shape ℤ d).inl v).pull D).obj ((f.pull D).obj X)

private abbrev right (u : (shape ℤ d).Obj) (X : Diag (shape ℤ (Sum.elim d e)) D) :=
  (((shape ℤ e).inr u).pull D).obj ((f.pull D).obj X)

include h

private lemma pair {u v} (a : Hinge P d u) (b : Hinge P e v) :
    Hinge P (Sum.elim d e) (f.obj (u,v)) where
  ge X p g := by
    apply a.ge (left f v X)
    intro j hj
    apply b.ge (right f (corner d (-1-j)) X)
    intro k hk
    change P.Ge _ (X.ob (f.obj (corner d (-1-j), corner e (-1-k))))
    rw [h, show Sum.elim (-1-j) (-1-k) = -1 - Sum.elim j k by funext i; cases i <;> rfl,
      sub_sub, ← toll_s]
    exact g _ (box_s hj hk)
  low X p g := by
    apply a.low (left f v X)
    intro j hj
    apply b.low (right f (corner d j) X)
    intro k hk
    change P.Low _ (X.ob (f.obj (corner d j, corner e k)))
    rw [h, add_assoc, ← toll_s]
    exact g _ (box_s hj hk)
  cheap X w g := by
    apply a.cheap (left f v ∘ X)
    intro j
    apply b.cheap (right f (corner d j) ∘ X)
    intro k
    change Cheap P w (fun i => (X i).ob (f.obj (corner d j, corner e k)))
    rw [h]
    exact g _

public lemma sum (a : Hinged P d) (b : Hinged P e) : Hinged P (Sum.elim d e) := by
  intro I X S t j hj
  have l : j ∘ Sum.inl ∈ box d 0 := box_zero.mpr fun i => box_zero.mp hj (.inl i)
  have r : j ∘ Sum.inr ∈ box e 0 := box_zero.mpr fun i => box_zero.mp hj (.inr i)
  rw [show j = Sum.elim (j ∘ Sum.inl) (j ∘ Sum.inr) by funext i; cases i <;> rfl, ← h]
  exact a (left f (corner e (j ∘ Sum.inr)) ∘ X) S (fun u x =>
    b (right f u ∘ X) S (fun _ y => t _ (pair f h x y)) _ r) _ l

end OAI.NumberTheory.Langlands.Calibration.Hinge
