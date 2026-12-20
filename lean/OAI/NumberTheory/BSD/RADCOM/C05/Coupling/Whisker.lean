module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Frame
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map

/-! Rescaling a padded system by tensoring on the left. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Padded

open Sheet

variable {T : Tower} {C : Sheet} [C.Tensor]

/-- On the left, to leave trailing data unchanged. -/
def whisker (W : Padded T C) (R : C.Ob) : Padded T C :=
  W.map R.tensorLeft

/-- Typing hypothesis for trailing data. -/
structure Trailing (Y : TensorWalls C) (pool : Set ℕ) (E : Finset ℕ → WallDom) : Prop where
  d {s : Finset ℕ} {A} {p : Wall ℤ} :
    ↑s ⊆ pool → (E s).Valid A → (E s).Step p →
    Y.d s p A :ₒ Y.X s A ⟶ Y.X s (A + p.wt)
  mul {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (E s).Valid A → (E t).Valid B →
    Y.mul s t A B :ₒ Y.X s A * Y.X t B ⟶ Y.X (s ∪ t) (A + B)
  unit : Y.X ∅ 0 = 1

variable {W : Padded T C} {pool : Set ℕ} {D E : Finset ℕ → WallDom}
  {P : Finset ℕ → HMat ℕ → Prop} {Y : TensorWalls C}


variable (R : C.Ob)

private theorem un {s t : Finset ℕ} (a : ↑s ⊆ pool) (b : ↑t ⊆ pool) :
    ↑(s ∪ t : Finset ℕ) ⊆ pool := by
  push_cast
  exact Set.union_subset a b

omit [C.Tensor] in
private theorem ident (x : C.Ob) : x.id :ₒ x ⟶ x := ⟨rfl,rfl⟩

private theorem square {f g f' g' : C.Arr} {x y z x' y' z'}
    (a : g :ₒ x ⟶ y) (b : f :ₒ y ⟶ z) (a' : g' :ₒ x' ⟶ y') (b' : f' :ₒ y' ⟶ z')
    (h : f ⊚ g = f' ⊚ g') :
    R.id * f ⊚ R.id * g = R.id * f' ⊚ R.id * g' := by
  rw [← Arr.id_mul_comp R (a.tgt.trans b.src.symm),
    ← Arr.id_mul_comp R (a'.tgt.trans b'.src.symm), h]

@[simp] theorem whisker_X (s A) : (W.whisker R).X s A = R * W.X s A := rfl
@[simp] theorem whisker_mul (s t A B) :
    (W.whisker R).mul s t A B = R.id * W.mul s t A B := rfl
@[simp] theorem whisker_d (s q A) : (W.whisker R).d s q A = R.id * W.d s q A := rfl
@[simp] theorem whisker_mark (s H A x) :
    (W.whisker R).mark s H A x = R.id * W.mark s H A x := rfl

variable [C.Linear KB]

theorem Laws.whisker_action (h : W.Laws pool D E P Y)
    (fr : Frame D E P) (y : Trailing Y pool E) :
    (W.whisker R).toTensorWalls.RightAction pool D E Y where
  on hs ht st a b := by
    rw [whisker_X, mul_assoc]
    exact R.tensorLeft.arr_on (h.action.on hs ht st a b)
  iso hs ht st a b := R.tensorLeft.iso_arrT (h.action.iso hs ht st a b)
  mul_unit hs a := by rw [whisker_X, whisker_mul, h.action.mul_unit hs a, Ob.id_mul]
  assoc hs ht hu st su tu a b c := by
    simp only [whisker_X, whisker_mul, Ob.id_mul, mul_assoc]
    exact square R ((h.action.on hs ht st a b).mul (ident _))
      (h.action.on (un hs ht) hu (Finset.disjoint_union_left.mpr ⟨su,tu⟩) (fr.add_union a b) c)
      ((ident _).mul (y.mul ht hu tu b c))
      (h.action.on hs (un ht hu) (Finset.disjoint_union_right.mpr ⟨st,su⟩) a (fr.pad.add_union b c))
      (h.action.assoc hs ht hu st su tu a b c)
  d_left hs ht st a b p := by
    simp only [whisker_mul, whisker_d, mul_assoc]
    exact square R (((h.laws hs).on a p).mul (ident _))
      (h.action.on hs ht st (fr.base.step a p) b)
      (h.action.on hs ht st a b) ((h.laws (un hs ht)).on (fr.add_union a b) (fr.step_left p))
      (h.action.d_left hs ht st a b p)
  d_right hs ht st a b p := by
    simp only [whisker_X, whisker_mul, whisker_d, Ob.id_mul, mul_assoc]
    exact square R ((ident _).mul (y.d ht b p))
      (h.action.on hs ht st a (fr.pad.step b p))
      (h.action.on hs ht st a b) ((h.laws (un hs ht)).on (fr.add_union a b) (fr.step_right p))
      (h.action.d_right hs ht st a b p)

variable [C.Compatible KB]

theorem Laws.whisker (h : W.Laws pool D E P Y)
    (fr : Frame D E P) (y : Trailing Y pool E) :
    (W.whisker R).Laws pool D E P Y where
  action := h.whisker_action R fr y
  compat := by
    intro s t A B H u hs ht st a b g x
    simp only [whisker_mul, whisker_mark, mul_assoc]
    exact square R (((h.markLaws hs).on a g x).mul (ident _))
      (h.action.on hs ht st (fr.mark a g) b)
      (h.action.on hs ht st a b)
      ((h.markLaws (un hs ht)).on (fr.add_union a b) (fr.grade_left g) x)
      (h.compat hs ht st a b g x)
  laws hs := (h.laws hs).map R.tensorLeft (fr.base.closed _)
  markLaws hs := (h.markLaws hs).map R.tensorLeft (fr.base.closed _) (fr.markClosed _)
    (h.laws hs).typed
  linear hs := (h.linear hs).map R.tensorLeft

variable [C.Biexact]

theorem LexLaws.whisker (h : W.LexLaws pool D E P Y)
    (fr : Frame D E P) (y : Trailing Y pool E) :
    (W.whisker R).LexLaws pool D E P Y where
  toLaws := h.toLaws.whisker R fr y
  lex hs := (h.lex hs).map R.tensorLeft
  markLex hs := (h.markLex hs).map R.tensorLeft

end OAI.NumberTheory.BSD.RADCOM.C05.Padded
