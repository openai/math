module
public import OAI.NumberTheory.BSD.C11.B.RawBound
public import OAI.NumberTheory.BSD.C11.Word

/-!
# Bare criterion by raw single-pair bounds

Sets up the coordinates for proving `Patch.Pin`. For single-pair words
it suffices to prove
* a global one-sided norm bound;
* an arbitrary upper bound as a spectator probe varies (against a fixed
  core probe).
No relation across raw errors on different word lengths is needed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Quaternion Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.C10.Patch

open C11 QHerm

variable {axis idx pos ι : Type} [Fintype axis] [Fintype idx] [DecidableEq idx]
variable [Fintype pos] [DecidableEq pos] [Fintype ι] [DecidableEq ι]
variable (P : Patch) (a : ℝ)

set_option backward.isDefEq.respectTransparency false in
lemma raw_single (c : axis ≃ idx × pos × Bool) (X Y : QHerm axis) :
    P.raw a (Schedule.single pos) c X Y =
      P.bare a (idx × pos)
        (X.submatrix ((Schedule.single pos).matched c (fun _ => ())))
        (Y.submatrix ((Schedule.single pos).matched c (fun _ => ()))) := by
  have cent :
      (Schedule.single pos).wordCenter P.q c =
      (Schedule.single pos).wordMu P.q c (fun _ => ()) := by
    simp [Schedule.wordCenter, Schedule.wordMu, Schedule.center]
  have avg (f : (idx → Unit) → ℝ) :
      ((Schedule.single pos).law idx).avg f = f (fun _ => ()) := by
    nth_rw 1 [show f = fun _ => f (fun _ => ()) from rfl]
    exact StrongArtin.Marked.Law.avg_const _ _
  let e := (Schedule.single pos).matched c (fun _ => ())
  rw [raw_apply, avg, cent, Schedule.wordMu_matched, ← contract_submatrix a e]
  have h :
      (blocks e.symm (fun _ => P.q)).submatrix e =
      blocks (.refl _) (fun _ => P.q) := by
    ext j k : 2
    simp [blocks_apply]
  rw [h]
  rfl

abbrev pot := Unit × Bool
abbrev Single := Schedule.single Unit

section

variable (s : Shape pot) (e : s.idx ≃ ι)

def placed (x : QCol (ι × Bool)) : QCol s.axis :=
  x.submatrix (fun a => (e (s.coord a).1,(s.coord a).2.2)) id

omit [DecidableEq ι] in
lemma norm_placed (x : QCol (ι × Bool)) : ‖placed s e x‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), Matrix.frobenius_norm_sq, s.sum_axis]
  conv => rhs; rw [← Real.sqrt_sq (norm_nonneg _), Matrix.frobenius_norm_sq,
    Fintype.sum_prod_type, ← e.sum_comp]
  simp [placed, pot, Fintype.sum_prod_type]

lemma bare_placed (x y : QCol (ι × Bool)) :
    P.bare a ι (rankOne x) (rankOne y) =
      P.raw a Single s.coord (rankOne (placed s e x)) (rankOne (placed s e y)) := by
  let f : s.idx × Unit ≃ ι := (Equiv.prodPUnit _).trans e
  have eq (z : QCol (ι × Bool)) :
      (placed s e z).submatrix (Single.matched s.coord (fun _ => ())) id =
      z.submatrix (f.prodCongr (.refl _)) id := by
    ext ⟨⟨i,u⟩,b⟩ j : 1
    simp [placed, Single, f]
  rw [raw_single, ← bare_equiv P a f]
  simp only [submatrix_rankOne, eq]

end

theorem pin_of_single {P : Patch} {a ε : ℝ} (he : 0 ≤ ε) (h : P.Close a ε)
    (upper : ∀ (s : Shape pot) (x y : QCol s.axis),
      P.raw a Single s.coord (rankOne x) (rankOne y) ≤ 2 * ε * ‖x‖^2 * ‖y‖^2)
    (away : ∀ (s t : Shape pot) (x y : QCol s.axis), ∃ M, ∀ z : QCol ((s.add t).axis),
      z.submatrix Sum.inl id = x →
      P.raw a Single (s.add t).coord
        (rankOne z) (rankOne (Matrix.fromRows y 0)) ≤ M) :
    P.Pin a ε where
  toClose := h
  nonneg := he
  upper {ι} _ _ x y := by
    cases isEmpty_or_nonempty ι with
    | inl emp =>
      have : y = 0 := Subsingleton.elim ..
      simp [this]
    | inr ne =>
      rw [bare_placed P a (.of pot ι) (.refl ι)]
      apply le_trans (upper ..)
      rw [norm_placed, norm_placed]
  outside {ι} _ _ i x y hy := by
    by_cases hi : ∃ j, j ≠ i
    · obtain ⟨j,hj⟩ := hi
      have : Nonempty {k // k ≠ i} := ⟨⟨j,hj⟩⟩
      have : Nonempty {k // ¬ k ≠ i} := ⟨⟨i, by simp⟩⟩
      let s := Shape.of pot {k // k ≠ i}
      let t := Shape.of pot {k // ¬ k ≠ i}
      let e : (s.add t).idx ≃ ι := Equiv.sumCompl (· ≠ i)
      let cutLeft (x : QCol (ι × Bool)) := (placed (s.add t) e x).submatrix Sum.inl id
      have y0 : placed (s.add t) e y = Matrix.fromRows (cutLeft y) 0 := by
        ext (_|⟨k,b⟩) u : 1
        · rfl
        · change y (k.val,b.2) () = 0
          rw [show k.val = i by exact not_not.mp k.property, hy]
      obtain ⟨M, hm⟩ := away s t (cutLeft x) (cutLeft y)
      refine ⟨M, fun z hz => ?_⟩
      rw [bare_placed P a (s.add t) e, y0]
      apply hm
      ext ⟨k,b⟩ u : 1
      exact hz k.val k.property b.2
    · push Not at hi
      have : y = 0 := by
        ext ⟨j,b⟩ u : 1; rw [hi j]; exact hy b
      exact ⟨0, fun _ _ => by simp [this]⟩

end OAI.NumberTheory.BSD.C10.Patch
