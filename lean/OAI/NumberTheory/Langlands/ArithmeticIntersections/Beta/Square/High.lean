module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square.ExactJoin
import OAI.NumberTheory.Langlands.CellCoord

/-! # Passing order tests to restricted inputs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square

open CategoryTheory.Langlands Geometry.Langlands

open scoped Ac
open LForm

variable [GenericKit.{0}] {C : Ac} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R S : FG C} {L : LForm P} {M : LForm Q} {N : LForm R} {D : LForm S}

variable {Ω : Type} (c : Ω) {t : Finset Ω} (ht : t.Nonempty)

/-- Center bounded by the join on t. -/
def High {A : Type*} [SemilatticeSup A] (x : Ω → A) : Prop :=
  x c ≤ t.sup' ht x

section
omit [GenericKit]

lemma high_map_iff {A B : Type*} [SemilatticeSup A] [SemilatticeSup B] {x : Ω → A}
    {y : Ω → B} (f : A → B) (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (le : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (eq : ∀ i, f (x i) = y i) : High c ht x ↔ High c ht y := by
  let F : SupHom A B := ⟨f, sup⟩
  have : y = F ∘ x := funext fun i => (eq i).symm
  rw [this, High, High, ← map_finset_sup']
  exact (le _ _).symm

end

variable {c ht} {x : Ω → Cell L} {y : Ω → Cell M} {z : Ω → Cell N}

section
omit [LocalCore C] [SemTensor C] [TailTensor C]

lemma high_val :
    High c ht x ↔ High c ht (fun i => (x i).val) :=
  high_map_iff _ _ _ EBT.Cell.val_sup (fun _ _ => EBT.Cell.val_le) (fun _ => rfl)

lemma high_reframe (e : IsoA P Q)
    (eq : ∀ i, CForm.reframe e (x i).val = (y i).val) :
    High c ht x ↔ High c ht y := by
  rw [high_val, high_val]
  refine high_map_iff _ _ _ ?_ (fun _ _ => CForm.reframe_le_reframe e) eq
  intro x y
  exact eq_of_forall_ge_iff fun _ => by simp [CForm.reframe_le, CForm.integral_sup]

end

def tensor (x : Ω → Cell L) (y : Ω → Cell M) :=
  fun i => Cell.tensor (x i) (y i)

lemma high_assoc :
    High c ht (tensor (tensor x y) z) ↔ High c ht (tensor x (tensor y z)) :=
  high_reframe _ (fun _ => CForm.tensor_assoc ..)

lemma high_swap : High c ht (tensor x (tensor y z)) ↔ High c ht (tensor y (tensor x z)) := by
  rw [← high_assoc, ← high_assoc]
  exact high_reframe ((tBraid P Q).tensor (IsoA.refl _)) (fun i => by
    simp [tensor, ← CForm.tensor_reframe, CForm.tensor_braid, CForm.reframe_refl])

variable (c ht)

/-- Contextual preorder: in any right tensor context, if y passes, then so does x. -/
def Reads (x : Ω → Cell L) (y : Ω → Cell M) : Prop :=
  ∀ ⦃R : FG C⦄ ⦃N : LForm R⦄ (z : Ω → Cell N),
    High c ht (tensor y z) → High c ht (tensor x z)

variable {c ht}

lemma Reads.refl (x : Ω → Cell L) : Reads c ht x x :=
  fun _ _ _ => id

lemma Reads.trans (h : Reads c ht x y) (j : Reads c ht y z) : Reads c ht x z :=
  fun _ _ u hu => h u (j u hu)

lemma Reads.mul {w : Ω → Cell D} (h : Reads c ht x y) (j : Reads c ht z w) :
    Reads c ht (tensor x z) (tensor y w) := by
  intro _ _ u hu
  rw [high_assoc]; apply h; rw [high_swap]; apply j; rwa [high_swap, ← high_assoc]

lemma Reads.of_reframe (e : IsoA P Q)
    (eq : ∀ i, CForm.reframe e (x i).val = (y i).val) :
    Reads c ht x y := by
  intro R N u hu
  refine (high_reframe (e.tensor (IsoA.refl R)) ?_).mpr hu
  intro i
  simp [tensor, ← CForm.tensor_reframe, eq, CForm.reframe_refl]

lemma Reads.shift (h : Reads c ht x y) (s : Ω → ℝ) :
    High c ht (fun i => BT.shift (y i) (s i)) →
    High c ht (fun i => BT.shift (x i) (s i)) := by
  let L₀ := LForm.base (tUnit (FB C))
  let z (i) := BT.shift (0 : Cell L₀) (s i)
  have hz {R : FG C} {N : LForm R} (u : Ω → Cell N) :
      High c ht (tensor u z) ↔ High c ht (fun i => BT.shift (u i) (s i)) :=
    high_reframe (tRUnit _) (fun i => by
      change CForm.reframe _ (CForm.tensor _ (EBT.eshift (Finish.mk (LForm.base _)) (s i))) = _
      rw [← CForm.eshift_tensor_right, CForm.reframe_eshift, CForm.tensor_unit]
      rfl)
  rw [← hz, ← hz]
  exact h z

lemma Reads.restrict {j : Mor Q P} {p : Mor P R} (s : ShortExactA j p)
    (hx : ∀ i, 0 ≤ x i) (proj : ∀ i, Cell.project s.epic (x i) = 0) :
    Reads c ht (fun i => Cell.restrict s.monic (x i)) x := by
  intro S D u hu
  have h := tRight_exact S s
  let r := Cell.restrict (L := LForm.tensor L D) h.monic
  have a : High c ht (fun i => r (tensor x u i)) := by
    apply (Cell.mono_restrict _ hu).trans
    have both : Low s.epic (t.sup' ht (tensor x u)) ∧
        r (t.sup' ht (tensor x u)) ≤ t.sup' ht (fun i => r (tensor x u i)) := by
      refine Finset.sup'_induction ht (tensor x u)
        (p := fun y => Low s.epic y ∧ r y ≤ t.sup' ht (fun i => r (tensor x u i))) ?_ ?_
      · rintro v ⟨hv,ev⟩ w ⟨hw,ew⟩
        exact ⟨hv.sup hw, (exact_join h _ _ (hv.proj_inf hw)).trans_le (sup_le ev ew)⟩
      · intro i hi
        exact ⟨low_tensor _ _ (hx i) (proj i) _, Finset.le_sup' (fun i => r (tensor x u i)) hi⟩
    exact both.2
  rw [high_val] at a ⊢
  have e (i) : (tensor (fun i => Cell.restrict s.monic (x i)) u i).val =
      (r (tensor x u i)).val := CForm.restrict_tensor ..
  simp_rw [e]
  exact a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square
