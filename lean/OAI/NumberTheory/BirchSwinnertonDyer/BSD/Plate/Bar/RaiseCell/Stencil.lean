module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Cap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Bits.Bits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeOps

/-!
Reading off Čech coordinates from the iterated cone syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
open CategoryTheory
open Dia
open Hat

variable {n : ℕ}

abbrev Blanks (n : ℕ) := Fin n → Bool

def grade (v : Blanks n) : ℤ :=
  1 - ∑ l, if v l then 1 else 0

def Edge (v w : Blanks n) : Prop :=
  v ≤ w ∧ grade v = grade w + 1

variable {M : Type}

def Mesh (v : Blanks n) (p : Fin (n+1) → M) : Prop :=
  ∀ l, v l = false → p l.castSucc = p l.succ

/-- The string of coordinates presents exactly the quotient by the
edge identifications. -/
structure Thread (v : Blanks n) (p : Hat) where
  seq : Fin (n+1) → A p
  head : seq 0 = tip p
  foot : seq (Fin.last n) = first p
  mesh : Mesh v seq
  surj : Function.Surjective seq
  lift {M : Type} (q : Fin (n+1) → M) : Mesh v q → ∃ f : A p → M, ∀ i, f (seq i) = q i

def cons (x : M) (v : Fin n → M) : Fin (n+1) → M :=
  Fin.cons x v

lemma mesh_cons {b : Bool} {v : Blanks n} {q : Fin (n+2) → M} :
    Mesh (cons b v) q ↔
    (b = false → q 0 = q (Fin.succ 0)) ∧ Mesh v (fun i => q i.succ) :=
  Fin.forall_fin_succ

namespace Thread

variable {p : Hat} {v : Blanks n}

def left (s : Thread v p) : Thread (cons false v) p where
  seq := cons (tip p) s.seq
  head := rfl
  foot := s.foot
  mesh := mesh_cons.mpr ⟨fun _ => s.head.symm, s.mesh⟩
  surj a := by
    obtain ⟨i, hi⟩ := s.surj a
    exact ⟨i.succ, hi⟩
  lift q h := by
    obtain ⟨h0, h1⟩ := mesh_cons.mp h
    obtain ⟨f, hf⟩ := s.lift _ h1
    refine ⟨f, Fin.forall_fin_succ.mpr ⟨?_, hf⟩⟩
    exact (congrArg f s.head.symm).trans ((hf 0).trans (h0 rfl).symm)

def right (s : Thread v p) : Thread (cons true v) (freshen.obj p) where
  seq := cons (tip _) (fun i => carry (s.seq i))
  head := rfl
  foot := (congrArg carry s.foot).trans carry_first
  mesh := mesh_cons.mpr ⟨by simp, fun i h => congrArg carry (s.mesh i h)⟩
  surj a := by
    rcases carry_cases a with rfl|⟨t,rfl⟩
    · exact ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := s.surj t
    exact ⟨i.succ, congrArg carry hi⟩
  lift q h := by
    obtain ⟨f, hf⟩ := s.lift _ (mesh_cons.mp h).2
    exact ⟨stitch f (q 0), Fin.forall_fin_succ.mpr
      ⟨stitch_tip .., fun i => (stitch_carry ..).trans (hf i)⟩⟩

def zero (v : Blanks 0) : Thread v root where
  seq := fun _ => ()
  head := rfl
  foot := rfl
  mesh i := i.elim0
  surj _ := ⟨0, rfl⟩
  lift q _ := ⟨fun _ => q 0, fun i => congrArg q (by omega)⟩

end Thread

def Sign (P : Prop) (n : ℤ) : Prop :=
  (P → n = 1 ∨ n = -1) ∧ (¬ P → n = 0)

/-- Incidence cube with Čech coordinates in syntax. -/
structure Stencil (n : ℕ) (D : Dia Hat) where
  bit : D.I ≃ Blanks n
  degree (i) : D.deg i = grade (bit i)
  sign (i j) : Sign (Edge (bit i) (bit j)) (Bits.inc D i j)
  thread (i) : Thread (bit i) (D.X i)
  compat (i) : (D.δ i).All fun a => ∀ k,
    Hat.sub a.2 ((thread a.1).seq k) = (thread i).seq k

lemma grade_cons (b : Bool) (v : Blanks n) :
    grade (cons b v) = grade v - (if b then 1 else 0) := by
  simp only [grade, cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  omega

lemma le_cons (a b : Bool) (v w : Blanks n) :
    cons a v ≤ cons b w ↔ a ≤ b ∧ v ≤ w :=
  Fin.forall_fin_succ

lemma eq_of_grade {v w : Blanks n} (h : v ≤ w) (e : grade v = grade w) :
    v = w := by
  funext i
  by_contra hi
  have hh : (∑ l, if v l then (1:ℤ) else 0) < (∑ l, if w l then (1:ℤ) else 0) := by
    apply Finset.sum_lt_sum
    · intro l _
      specialize h l
      revert h
      cases v l <;> cases w l <;> simp
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      specialize h i
      revert hi h
      cases v i <;> cases w i <;> simp
  unfold grade at e
  omega

lemma edge_same (b : Bool) (v w : Blanks n) :
    Edge (cons b v) (cons b w) ↔ Edge v w := by
  simp only [Edge, le_cons, le_refl, true_and, grade_cons]
  constructor <;> rintro ⟨h,e⟩ <;> exact ⟨h, by omega⟩

lemma edge_lr (v w : Blanks n) :
    Edge (cons false v) (cons true w) ↔ v = w := by
  simp [Edge, le_cons, grade_cons]
  exact ⟨fun h => eq_of_grade h.1 h.2, fun e => by subst w; simp⟩

lemma not_edge_rl (v w : Blanks n) :
    ¬ Edge (cons true v) (cons false w) := by
  simp [Edge, le_cons]

lemma Sign.neg {P : Prop} {n : ℤ} (h : Sign P n) : Sign P (-n) :=
  ⟨fun p => by have := h.1 p; omega, fun p => by have := h.2 p; omega⟩

def prepend {I : Type} (e : I ≃ Blanks n) :
    I ⊕ I ≃ Blanks (n+1) :=
  let e₀ : I ⊕ I ≃ Bool × I :=
    { toFun := Sum.elim (fun i => (false,i)) (fun i => (true,i))
      invFun := fun (b,i) => bif b then .inr i else .inl i
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro ⟨(_|_),_⟩ <;> rfl }
  ((e₀.trans ((Equiv.refl _).prodCongr e)).trans (Fin.consEquiv (fun _ : Fin (n+1) => Bool)))

section
variable (D : Dia Hat)

lemma row_l (i : D.I) :
    (forkCube D).δ (.inl i) =
      ((D.δ i).map fun a => ⟨.inl a.1, a.2⟩) -
      Word.single ⟨.inr i, feed.app (D.X i)⟩ := by
  unfold forkCube
  erw [δ_raise, Pi.smul_apply, Hom.cone_δ_inl]
  simp
  rw [sub_eq_add_neg]
  rfl

lemma row_r (i : D.I) :
    (forkCube D).δ (.inr i) =
      -((D.δ i).map fun a => ⟨.inr a.1, freshen.map a.2⟩) := by
  unfold forkCube
  erw [δ_raise, Pi.smul_apply, Hom.cone_δ_inr]
  simp
  rfl

variable (i j : D.I)

lemma inc_ll : Bits.inc (forkCube D) (.inl i) (.inl j) = Bits.inc D i j := by
  simp [Bits.inc, row_l]
  apply congrArg
  funext a
  exact @if_congr _ _ _ (_) (_) _ _ _ _ Sum.inl.inj_iff rfl rfl

lemma inc_rr : Bits.inc (forkCube D) (.inr i) (.inr j) = - Bits.inc D i j := by
  simp [Bits.inc, row_r]
  apply congrArg
  funext a
  exact @if_congr _ _ _ (_) (_) _ _ _ _ Sum.inr.inj_iff rfl rfl

open Classical in
lemma inc_lr : Bits.inc (forkCube D) (.inl i) (.inr j) = -(if i = j then 1 else 0) := by
  simp [Bits.inc, row_l]
  exact @if_congr _ _ _ (_) (_) _ _ _ _ Sum.inr.inj_iff rfl rfl

lemma inc_rl : Bits.inc (forkCube D) (.inr i) (.inl j) = 0 := by
  simp [Bits.inc, row_r]

end

lemma prepend_l {I : Type} (e : I ≃ Blanks n) (i) :
    prepend e (.inl i) = cons false (e i) := rfl
lemma prepend_r {I : Type} (e : I ≃ Blanks n) (i) :
    prepend e (.inr i) = cons true (e i) := rfl

def Stencil.next {D : Dia Hat} (s : Stencil n D) :
    Stencil (n+1) (forkCube D) where
  bit := prepend s.bit
  degree := by
    rintro (i|i)
    · change D.deg i + 1 + -1 = grade (cons false (s.bit i))
      simp [grade_cons, s.degree]
    · change D.deg i + -1 = grade (cons true (s.bit i))
      simp [grade_cons, s.degree, sub_eq_add_neg]
  sign := by
    rintro (i|i) (j|j)
    · erw [inc_ll, prepend_l, prepend_l, edge_same]
      exact s.sign i j
    · erw [inc_lr, prepend_l, prepend_r, edge_lr, s.bit.injective.eq_iff]
      split
      · exact ⟨fun _ => .inr rfl, fun h => (h ‹_›).elim⟩
      · exact ⟨fun h => (‹¬_› h).elim, fun _ => rfl⟩
    · erw [inc_rl, prepend_r, prepend_l]
      exact ⟨fun h => (not_edge_rl _ _ h).elim, fun _ => rfl⟩
    · erw [inc_rr, prepend_r, prepend_r, edge_same]
      exact (s.sign i j).neg
  thread := Sum.rec (fun i => (s.thread i).left) (fun i => (s.thread i).right)
  compat := by
    rintro (i|i)
    · rw [row_l]
      apply Word.All.sub
      · exact (s.compat i).map fun a h => Fin.forall_fin_succ.mpr ⟨sub_tip a.2, h⟩
      · exact .single (Fin.forall_fin_succ.mpr
          ⟨sub_tip (feed.app _), fun k => sub_feed ((s.thread i).seq k)⟩)
    · rw [row_r]
      exact .neg ((s.compat i).map fun a h =>
        Fin.forall_fin_succ.mpr ⟨sub_tip (freshen.map a.2), fun k =>
          (sub_carry a.2 _).trans (congrArg carry (h k))⟩)

lemma sheet_root_δ : (sheet 0).δ = 0 := by
  erw [sheet_zero, δ_raise]
  exact smul_zero _

def stencilRoot : Stencil 0 (sheet 0) where
  bit := ⟨fun _ i => i.elim0, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim0⟩
  degree _ := by simp only [grade]; simp; rfl
  sign i j := by
    rw [Bits.inc, sheet_root_δ]
    refine ⟨fun e => False.elim ?_, fun _ => rfl⟩
    have := e.2
    simp [grade] at this
  thread _ := Thread.zero _
  compat i := by rw [sheet_root_δ]; exact .zero

def stencil (n : ℕ) : Stencil n (sheet n) :=
  Nat.rec (motive := fun n => Stencil n (sheet n)) stencilRoot
    (fun _ s => by rw [sheet_succ]; exact s.next)
    n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
