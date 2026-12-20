module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairData
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic

/-!
# Zoom transform

Reparameterizing a paired system as we zoom in and fold the
partners. Here the parameters are still rational, so laws are
transported using explicit change formulas.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.PairData

variable (a : PairData) (t c : ℚ)
variable {T : Tower} {C : Sheet}

abbrev Laws [C.Tensor] [C.Linear KB] (W : Padded T C) (Y : TensorWalls C) : Prop :=
  W.LexLaws a.pad a.D a.E a.G Y

def ratio (v : QRow ℕ) : ℝ := if a.k.rayKind v then ((t:ℝ)^2)^2 else 1

def narrow (p : Wall ℤ) := a.ratio t p.v • p

def lens : QMat ℕ ℕ := t^2 • QMat.diagId a.R

def focused (W : Padded T C) : Padded T C where
  wall s := {
    X A := W.X s (a.zoom t c A)
    d p A := W.d s (a.narrow t p) (a.zoom t c A)
  }
  mul s u A B := W.mul s u (a.zoom t c A) B
  mark s H A x := W.mark s (H.pull (a.lens t)) (a.zoom t c A) (T.pull (a.lens t) x)

variable {s : Finset ℕ} {A B : HMat ℕ} {p q : Wall ℤ}


theorem valid_zoom (h : (a.D s).Valid A) : (a.D s).Valid (a.zoom t c A) := by
  have r := RatReal.cast t
  have b (j) : a.k.Valid (a.input s) false (a.half A j) :=
    (h.part j).mono (a.k.part_subset ..)
  exact ((b false).add ((b true).smul ((r.pow 2).pow 2))).add
    ((((Kinds.Valid.diagId.mono a.L_sub).smul (rw := false) (r.inv.pow 2)).add
      ((Kinds.Valid.diagId.mono a.R_sub).smul (rw := false) (r.pow 2))).smul (RatReal.cast c))

private theorem zoom_add : a.zoom t c (A + B) =
    a.zoom t c A + (a.half B false + ((t:ℝ)^2)^2 • a.half B true) := by
  simp only [zoom, half, HMat.onSet_add, smul_add]
  abel

private theorem step (h : (a.D s).Step p) : (a.D s).Step (a.narrow t p) := by
  have r : RatReal (a.ratio t p.v) := by unfold ratio; split <;> simp
  have n : 0 ≤ a.ratio t p.v := by unfold ratio; split <;> positivity
  exact ⟨h.ray, r.mul h.scalar, mul_nonneg n h.nonneg⟩

private theorem zoom_wt (h : (a.D s).Step p) :
    a.zoom t c (A + p.wt) = a.zoom t c A + (a.narrow t p).wt := by
  have f := Kinds.wt_onSet_eq h
  have g := Kinds.wt_onSet_eq_zero h (Bool.not_ne_self _)
  rw [a.zoom_add, narrow, Wall.wt_smul]
  unfold half ratio
  revert f g
  cases a.k.rayKind p.v <;> intro f g <;> simp_all

private theorem narrow_add (e : p.Same q) :
    a.narrow t (p+q) = a.narrow t p + a.narrow t q := by
  apply Wall.ext
  · rfl
  · rfl
  · simp [narrow, e.1, mul_add]

private theorem zoom_pad (hs : s ⊆ a.pad) (h : (a.E s).Valid B) :
    a.zoom t c (A+B) = a.zoom t c A + B := by
  rw [a.zoom_add, half, half, (a.mono_pad hs).onSet_eq_self (Kinds.Valid.on h),
    (a.mono_pad hs).onSet_eq_zero (by decide) (Kinds.Valid.on h), smul_zero, add_zero]

private theorem narrow_pad (hs : s ⊆ a.pad) (h : (a.E s).Step p) :
    a.narrow t p = p := by
  apply Wall.ext
  · rfl
  · rfl
  · simp [narrow, ratio, (a.mono_pad hs).rayKind_eq h.ray]

private theorem allowed : (a.lens t).Allowed :=
  (QMat.Graded.diagId _).rat_smul _

private theorem pull_lens (hs : s ⊆ a.pad) (h : a.G s B) :
    B.pull (a.lens t) = ((t:ℝ)^2)^2 • B := by
  have o := h.part.on
  rw [a.part_R hs] at o
  calc B.pull (a.lens t)
    _ = ((t:ℝ)^2)^2 • B.pull (.diagId a.R) := HMat.ext (by
      rw [lens, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_pow]
      simp [pow_two, smul_smul])
    _ = _ := by rw [o.pull_diagId]

private theorem grade_lens (hs : s ⊆ a.pad) (h : a.G s B) :
    a.G s (B.pull (a.lens t)) := by
  rw [a.pull_lens t hs h, ← Rat.cast_pow, ← Rat.cast_pow, Rat.cast_smul_eq_qsmul]
  exact h.rat_smul _

private theorem zoom_mark (hs : s ⊆ a.pad) (h : a.G s B) :
    a.zoom t c (A+B) = a.zoom t c A + B.pull (a.lens t) := by
  rw [a.zoom_add, half, half, h.onSet_false, h.onSet_true, zero_add, a.pull_lens t hs h]

variable {W : Padded T C}

theorem focused_X (s A) :
    (a.focused t c W).X s A = W.X s (a.zoom t c A) := rfl

variable [C.Tensor] [C.Linear KB] {Y : TensorWalls C}

private theorem action (h : a.Laws W Y) :
    (a.focused t c W).toTensorWalls.RightAction a.pad a.D a.E Y where
  on hs hu e v w := by
    rw [focused_X, focused_X, a.zoom_pad t c hu w]
    exact h.action.on hs hu e (a.valid_zoom t c v) w
  iso hs hu e v w := h.action.iso hs hu e (a.valid_zoom t c v) w
  mul_unit hs v := h.action.mul_unit hs (a.valid_zoom t c v)
  assoc hs hu hr e f g v w z := by
    simp only [focused, TensorWalls.X, a.zoom_pad t c hu w]
    exact h.action.assoc hs hu hr e f g (a.valid_zoom t c v) w z
  d_left hs hu e v w p := by
    simp only [focused, TensorWalls.d, a.zoom_pad t c hu w, a.zoom_wt t c p]
    exact h.action.d_left hs hu e (a.valid_zoom t c v) w (a.step t p)
  d_right hs hu e v w p := by
    simp only [focused, TensorWalls.d, TensorWalls.X, a.zoom_pad t c hu w, a.narrow_pad t hu p]
    exact h.action.d_right hs hu e (a.valid_zoom t c v) w p

variable [T.Laws]

theorem focused_laws (h : a.Laws W Y) : a.Laws (a.focused t c W) Y where
  action := a.action t c h
  compat := by
    intro s u A B H x hs hu e v w g i
    simp only [focused, a.zoom_mark t c hs g, a.zoom_pad t c hu w]
    exact h.compat hs hu e (a.valid_zoom t c v) w (a.grade_lens t hs g)
      (T.pull_mem (a.allowed t) i)
  laws hs := {
    on v p := by
      simp only [focused, a.zoom_wt t c p]
      exact (h.laws hs).on (a.valid_zoom t c v) (a.step t p)
    zero v p e := (h.laws hs).zero (a.valid_zoom t c v) (a.step t p) (by simp [narrow, e])
    add v p q e := by
      simp only [focused, a.zoom_wt t c p, a.narrow_add t e]
      exact (h.laws hs).add (a.valid_zoom t c v) (a.step t p) (a.step t q) e
    comm v p q := by
      simp only [focused, a.zoom_wt t c p, a.zoom_wt t c q]
      exact (h.laws hs).comm (a.valid_zoom t c v) (a.step t p) (a.step t q)
  }
  markLaws hs := {
    on v g x := by
      simp only [focused, a.zoom_mark t c hs g]
      exact (h.markLaws hs).on (a.valid_zoom t c v) (a.grade_lens t hs g) (T.pull_mem (a.allowed t) x)
    one v := by
      simp only [focused, HMat.zero_pull, map_one]
      exact (h.markLaws hs).one (a.valid_zoom t c v)
    add v g x y := by
      simp only [focused, map_add]
      exact (h.markLaws hs).add (a.valid_zoom t c v) (a.grade_lens t hs g)
        (T.pull_mem (a.allowed t) x) (T.pull_mem (a.allowed t) y)
    mul v g j x y := by
      simp only [focused, map_mul, HMat.add_pull, a.zoom_mark t c hs g]
      exact (h.markLaws hs).mul (a.valid_zoom t c v) (a.grade_lens t hs g)
        (a.grade_lens t hs j) (T.pull_mem (a.allowed t) x) (T.pull_mem (a.allowed t) y)
    comm v g x p := by
      simp only [focused, a.zoom_mark t c hs g, a.zoom_wt t c p]
      exact (h.markLaws hs).comm (a.valid_zoom t c v) (a.grade_lens t hs g)
        (T.pull_mem (a.allowed t) x) (a.step t p)
  }
  linear hs := by
    intro A v x
    simp only [focused, HMat.zero_pull, AlgHom.commutes]
    exact h.linear hs (a.valid_zoom t c v) x
  lex hs := by
    intro A m n v p q e
    simp only [focused, a.zoom_wt t c p, a.zoom_wt t c q]
    exact h.lex hs (a.valid_zoom t c v) (a.step t p) (a.step t q) e
  markLex hs := by
    intro A H x y v g e j
    simp only [focused, a.zoom_mark t c hs g]
    exact h.markLex hs (a.valid_zoom t c v) (a.grade_lens t hs g)
      (e.pull (a.allowed t)) (j.pull (a.allowed t))

end OAI.NumberTheory.BSD.RADCOM.C05.PairData
