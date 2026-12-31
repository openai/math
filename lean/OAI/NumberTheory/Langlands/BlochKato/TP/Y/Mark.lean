module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Widen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tri
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Depth marks and widening of triangles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

abbrev Mark (U L : Type) := U → ℝ → L

namespace Mark

variable {U L : Type} [Preorder U] [CompleteLattice L]

def triM (X Y : Mark U L) : Mark U L := fun d => tri (X d) (Y d)
def far (X : Mark U L) (D : Set U) (s : ℝ) : L := widen D (fun d => X d s)

structure Valid (W : U → L) (X : Mark U L) : Prop where
  zero (d) : X d 0 = W d
  le (d s) : X d s ≤ W d
  mono (s) : Monotone (fun d => X d s)
  anti (d) : Antitone (X d)

variable {W : U → L} {X Y : Mark U L}

namespace Valid

lemma wmono (hx : Valid W X) : Monotone W := by simpa only [hx.zero] using hx.mono 0

lemma far_zero (hx : Valid W X) (D : Set U) : X.far D 0 = widen D W := by
  simp only [far, hx.zero]

lemma far_le (hx : Valid W X) (D : Set U) (s) : X.far D s ≤ widen D W :=
  widen.mono fun d => hx.le d s

lemma far_anti (hx : Valid W X) (D : Set U) : Antitone (X.far D) :=
  fun _ _ h => widen.mono fun d => hx.anti d h

lemma triangle (hx : Valid W X) (hy : Valid W Y) : Valid W (X.triM Y) where
  zero d := by rw [triM, tri_nonpos le_rfl, hx.zero, hy.zero, inf_idem]
  le d _ := tri_le_left.trans (hx.zero d).le
  mono s := fun _ _ h => tri_mono (fun _ _ => hx.mono _ h) (fun _ _ => hy.mono _ h) le_rfl
  anti d := antitone_tri (X d) (Y d)

lemma inl (hx : Valid W X) (hy : Valid W Y) : X ≤ X.triM Y := by
  intro d s
  exact le_tri ((hx.le d s).trans (hx.zero d).ge) ((hx.le d s).trans (hy.zero d).ge)
    fun _ _ _ hj h => (hx.anti d ((le_add_of_nonneg_right hj).trans h.le)).trans le_sup_left

lemma inr (hx : Valid W X) (hy : Valid W Y) : Y ≤ X.triM Y := by
  intro d s
  rw [triM, tri_comm]
  exact hy.inl hx d s

end Valid

omit [Preorder U] in
lemma far_mono (h : X ≤ Y) (D : Set U) : X.far D ≤ Y.far D :=
  fun s => widen.mono fun d => h d s

omit [Preorder U] in
lemma far_split (X Y : Mark U L) (D : Set U) {i j s : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i+j < s) :
    (X.triM Y).far D s ≤ X.far D i ⊔ Y.far D j := by
  rw [far, far, far, ← widen.sup]
  exact widen.mono fun _ => tri_le_split hi hj h

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

lemma Valid.tri_far {D : Set U} (hD : D.Nonempty) (dir : DirectedOn (· ≤ ·) D)
    {W : U → Submodule R V} {X Y : Mark U (Submodule R V)}
    (hx : Valid W X) (hy : Valid W Y) {s t : ℝ} (h : t < s) :
    tri (X.far D) (Y.far D) s ≤ (X.triM Y).far D t :=
  tri_le (hx.far_anti D) (hy.far_anti D) h fun _ _ hi hj he =>
    (widen.meet hD dir (hx.mono _) (hy.mono _)).trans
      (widen.mono fun d => inf_le_tri (hx.anti d) (hy.anti d) hi hj
        ((le_max_left _ _).trans he.ge))

lemma mem_tri {X Y : ℝ → Submodule R V} {z : V} {s : ℝ} :
    z ∈ tri X Y s ↔ z ∈ X 0 ∧ z ∈ Y 0 ∧
      ∀ i j, 0 ≤ i → 0 ≤ j → i+j < s → z ∈ X i ⊔ Y j := by
  simp only [tri, Submodule.mem_inf, Submodule.mem_iInf, and_assoc]

end Mark

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
