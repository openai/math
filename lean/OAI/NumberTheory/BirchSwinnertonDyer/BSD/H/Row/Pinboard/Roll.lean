module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Edge

/-!
# Straight powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

private theorem recode (y : Sheet r I P)
    (a : P ≃ Q) (e : Reindex y.a A) (f : Reindex y.b B)
    (he : F.Free y.F (e.mat K)) (hf : G.Free y.G (f.mat K))
    (x : Stitch I Q → Mat A B K)
    (h : ∀ s j u v, y (s.via a a) j u v = x s j (e j u) (f j v)) :
    ∃ k : r.Sound F G x, y.cl = (Sheet.mk F G x k).cl := by
  have z (s) : x s = e.mat K ◆ y (s.via a a) ◆ (f.mat K).tr := by
    ext; simp [h]
  have k : r.Sound F G x :=
    ⟨fun s => by rw [z]; exact ((y.sound.at_i _).right hf.tr).left he⟩
  exact ⟨k,Sheet.align _ _ a a he hf (by simp) (by simp) z⟩

abbrev lanes (n : ℕ) : Slot := ⟨Fin n⟩

abbrev words (n : ℕ) (A : Shape J) := Shape.of fun j => Fin n → A j

variable {n : ℕ}

def repeats (x : I → Mat A B K) (n : ℕ) (c : Fin n → I) : Mat (words n A) (words n B) K :=
  fun j => Matrix.of fun a b => ∏ p, x (c p) j (a p) (b p)

def straight (x : I → Mat A B K) (n : ℕ) (s : Stitch I (lanes n)) :=
  if s.wire = Equiv.refl _ then repeats x n s.color else 0

private def prepend (n) : (1 + lanes n : Slot) ≃ lanes (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv := by rintro (_|_); rfl; apply Fin.cases_succ
  right_inv := Fin.cases rfl (fun _ => by simp)

private def cons (n) (A : Shape J) : Reindex (A * words n A) (words (n+1) A) :=
  fun j => Fin.consEquiv (fun _ : Fin (n+1) => A j)

private theorem free_cons (n) (m : Hub J K) (A : Shape J) :
    (m.here (words (n+1) A)).Free ((m.here A).prod (m.here (words n A))) ((cons n A).mat K) := by
  simpa using (m.ok_mat (cons n A)).free.mm (m.free_prod_here ..).tr

private theorem line_succ (c : Fin (n+1) → I) :
    (Stitch.line (P:=lanes (n+1)) c).via (prepend n) (prepend n) =
      (Stitch.line (P:=1) (fun _ => c 0)).cat
        (Stitch.line (P:=lanes n) (fun i : Fin n => c i.succ)) := by
  ext i
  · exact ((prepend n).symm_apply_apply i).trans (by cases i <;> rfl)
  · cases i <;> rfl

variable {x : I → Mat A B K}

private theorem not_line (t : Stitch I 1) (s : Stitch I (lanes n))
    (v : Stitch I (lanes (n+1)))
    (e : t.cat s = v.via (prepend n) (prepend n))
    (h : v.wire ≠ Equiv.refl _) : s.wire ≠ Equiv.refl _ := by
  intro k
  have w (i) : (t.cat s).wire i = i := by
    rcases i with a|b
    · exact congrArg Sum.inl (Subsingleton.elim (t.wire a) a)
    · exact congrArg Sum.inr (by rw [k]; rfl)
  apply h; apply Equiv.ext; intro j
  obtain ⟨i,rfl⟩ := (prepend n).surjective j
  have wi := w i; rw [e] at wi
  exact (prepend n).symm_apply_eq.mp wi

theorem roll_aux (hx : r.Sound (m.here A) (m.here B) x) (n : ℕ) :
    ∃ k : r.Sound (m.here _) (m.here _) (straight x n),
      (edge hx).cl ^ n = (Sheet.mk _ _ _ k).cl := by
  induction n with
  | zero =>
    let e (A : Shape J) : Reindex 1 (words 0 A) := fun _ => Equiv.ofUnique _ _
    rw [pow_zero, ← Sheet.cl_one]
    refine recode (1 : Sheet r I 0) (Equiv.equivOfIsEmpty _ _) (e A) (e B)
      (m.ok_mat (e A)).free (m.ok_mat (e B)).free _ ?_
    intro s j a b
    rw [straight,_root_.ite_eq_left (by ext i; exact Fin.elim0 i)]
    change (1 : Mat (1 : Shape J) 1 K) j a b = _
    cases a; cases b; simp [repeats]
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    let y := Sheet.mk _ _ _ k
    rw [pow_succ',h,← Sheet.cl_join]
    refine recode ((edge hx).join y) (prepend n) (cons n A) (cons n B)
      (free_cons ..) (free_cons ..) _ ?_
    intro s j a b
    by_cases e : s.wire = Equiv.refl _
    · have sc : s = .line s.color := Stitch.ext e rfl
      rw [sc,line_succ,Sheet.join_cat]
      simp [y,straight,repeats,Stitch.line,Fin.prod_univ_succ,cons,Fin.consEquiv]
    · have : (edge hx).join y (s.via (prepend n) (prepend n)) = 0 := by
        by_contra w
        obtain ⟨t,u,z,-,w⟩ := Sheet.support _ _ w
        exact w (_root_.ite_eq_right (not_line t u s z e))
      rw [this,straight,_root_.ite_eq_right e]; rfl

abbrev roll (hx : r.Sound (m.here A) (m.here B) x) (n : ℕ) :=
  Sheet.mk _ _ _ (roll_aux hx n).choose

@[simp] theorem roll_cl (hx : r.Sound (m.here A) (m.here B) x) (n : ℕ) :
    (roll hx n).cl = (edge hx).cl ^ n :=
  (roll_aux hx n).choose_spec.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
