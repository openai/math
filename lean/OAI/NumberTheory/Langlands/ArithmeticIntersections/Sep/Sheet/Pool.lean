module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.CardVol
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Page.CardIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CardSum
import OAI.NumberTheory.Langlands.Charts.Witness

/-!
# Algebra of page classes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type}
  {s : Assay F B} {p : B → ℕ+} {S : Sheet F} {A D E A' D' : Row s.C}


section
variable (S s p)

/-- Isomorphism classes of pages. -/
def Pool :=
  Quot (fun x y : Σ A, s.Page p A => ∃ e, (S.rel s p).Iso x.2 e y.2)
end

def q (S : Sheet F) (x : s.Page p A) : S.Pool s p :=
  Quot.mk _ ⟨A,x⟩

theorem q_eq {x : s.Page p A} {y : s.Page p D} {e}
    (h : (S.rel s p).Iso x e y) : S.q x = S.q y :=
  Quot.sound ⟨_,h⟩

theorem q_match {x : s.Page p A} {y : s.Page p D} {e : A.Iso D} {c}
    (h : x.Match e.hom y c) : S.q x = S.q y := q_eq h.iso

theorem q_match_id {x y : s.Page p A} {c}
    (h : x.Match (aid _) y c) : S.q x = S.q y :=
  q_match (e := .refl A) h

namespace Pool

@[elab_as_elim]
lemma ind {motive : S.Pool s p → Prop} (h : ∀ (A) (x : s.Page p A), motive (S.q x))
    (x : S.Pool s p) : motive x :=
  Quot.ind (fun x => h _ x.2) x

universe u

def lift {Z : Sort u} (f : ∀ {A}, s.Page p A → Z)
    (eq : ∀ {A D} {x : s.Page p A} {y : s.Page p D} {e}, (S.rel s p).Iso x e y → f x = f y) :
    S.Pool s p → Z :=
  Quot.lift (fun x => f x.2) (by rintro _ _ ⟨_,h⟩; exact eq h)

lemma iso_refl (x : s.Page p A) : (S.rel s p).Iso x (.refl A) x :=
  ⟨Witness.aid,Witness.aid⟩

def lift₂ {Z : Sort u} (f : ∀ {A D}, s.Page p A → s.Page p D → Z)
    (eq : ∀ {A D A' D'} {x : s.Page p A} {y : s.Page p D} {x' : s.Page p A'}
      {y' : s.Page p D'} {e g}, (S.rel s p).Iso x e x' → (S.rel s p).Iso y g y' →
      f x y = f x' y') :
    S.Pool s p → S.Pool s p → Z :=
  Quot.lift₂ (fun x y => f x.2 y.2)
    (by rintro _ _ _ ⟨_,h⟩; exact eq (iso_refl _) h)
    (by rintro _ _ _ ⟨_,h⟩; exact eq h (iso_refl _))

instance : CommMonoid (S.Pool s p) where
  one := S.q (.base s p 1)
  mul := lift₂ (fun x y => S.q (x.mul y)) (fun {_ _ _ _ _ _ _ _ e g} h k =>
    q_eq (e := e.mul g) ⟨Witness.mul h.1 k.1,Witness.mul h.2 k.2⟩)
  one_mul := ind (fun _ x => q_match x.leftMatch)
  mul_one := ind (fun _ x => q_match x.rightMatch)
  mul_assoc := ind (fun _ x => ind (fun _ y => ind (fun _ z => q_match (x.assocMatch y z))))
  mul_comm := ind (fun _ x => ind (fun _ y => q_match (x.swapMatch y)))

instance : Add (S.Pool s p) where
  add := lift₂ (fun {A D} x y => if a : A.Same D then S.q (x.pair a y) else S.q x) (by
    intro A D A' D' x y x' y' e g h k
    split
    next a =>
      rw [dite_eq_left (a.via e g)]
      exact q_eq (e := e.sum g a) ⟨Witness.pair h.1 k.1,Witness.pair h.2 k.2⟩
    next a =>
      rw [dite_eq_right (fun b => a (b.via e.symm g.symm))]
      exact q_eq h)

def dim : S.Pool s p → ℝ :=
  lift (fun {A} _ => A.dim) (fun {_ _ _ _ e} _ => e.dim_eq)

def grade : S.Pool s p → Rows.Grade s.C :=
  lift (fun {A} _ => A.grade) (fun {_ _ _ _ e} _ => e.same)

section
variable (x : s.Page p A) (y : s.Page p D)

lemma one_eq : (1 : S.Pool s p) = S.q (.base s p 1) := rfl

lemma mul_eq : S.q x * S.q y = S.q (x.mul y) := rfl

lemma add_def : S.q x + S.q y = if a : A.Same D then S.q (x.pair a y) else S.q x := rfl

lemma add_eq (a : A.Same D) : S.q x + S.q y = S.q (x.pair a y) := by
  rw [add_def,dite_eq_left a]

@[simp] lemma dim_q : (S.q x).dim = A.dim := rfl
@[simp] lemma grade_q : (S.q x).grade = A.grade := rfl
end

variable {x y z w : S.Pool s p}

lemma dim_pos : 0 < x.dim := by
  induction x using ind
  exact Row.dim_pos _

lemma exists_nat (x : S.Pool s p) : ∃ n : ℕ+, x.dim = (n.val : ℝ) := by
  induction x using ind with | _ A x =>
  obtain ⟨n,h⟩ := s.dim_nat A
  have hp := A.dim_pos
  rw [h] at hp
  exact ⟨⟨n,by exact_mod_cast hp⟩,h⟩

@[simp] lemma dim_one : (1 : S.Pool s p).dim = 1 := Row.dim_one
@[simp] lemma grade_one : (1 : S.Pool s p).grade = 1 := rfl

@[simp] lemma dim_mul (x y : S.Pool s p) : (x * y).dim = x.dim * y.dim := by
  induction x using ind; induction y using ind
  simp [mul_eq]

@[simp] lemma grade_mul (x y : S.Pool s p) : (x * y).grade = x.grade * y.grade := by
  induction x using ind; induction y using ind; rfl

@[simp] lemma grade_add (x y : S.Pool s p) : (x + y).grade = x.grade := by
  induction x using ind; induction y using ind
  rw [add_def]; split <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma dim_add (a : x.grade = y.grade) : (x + y).dim = x.dim + y.dim := by
  induction x using ind; induction y using ind
  rw [add_eq _ _ a]
  simp

end Pool

variable [CharZero F]

namespace Witness

variable {x : s.Page p A} {y : s.Page p D} {z : s.Page p E}

lemma desc {a : A.Same D} {f g} (h : S.Witness x f z) (k : S.Witness y g z) :
    S.Witness (x.pair a y) (bip.desc f g) z :=
  S.theory.desc a h.same h k

lemma lift {a : A.Same D} {f g} (h : S.Witness z f x) (k : S.Witness z g y) :
    S.Witness z (bip.lift f g) (x.pair a y) :=
  S.theory.lift a h.same h k

end Witness

namespace Pool

variable {x y z w : S.Pool s p}

lemma flip (a : x.grade = y.grade) : x + y = y + x := by
  induction x using ind with | _ A x =>
  induction y using ind with | _ D y =>
  rw [add_eq _ _ a,add_eq _ _ a.symm]
  exact q_eq (e := .sumComm a)
    ⟨Witness.lift (.pair_snd _) (.pair_fst _),Witness.lift (.pair_snd _) (.pair_fst _)⟩

lemma assoc (a : x.grade = y.grade) (b : y.grade = z.grade) :
    (x + y) + z = x + (y + z) := by
  induction x using ind with | _ A x =>
  induction y using ind with | _ D y =>
  induction z using ind with | _ E z =>
  change A.Same D at a
  change D.Same E at b
  rw [add_eq _ _ a,add_eq _ _ b,add_eq _ _ (a.sumLeft b),add_eq _ _ (a.sumRight b)]
  apply q_eq (e := .sumAssoc a b)
  constructor
  · exact Witness.lift (.seq (.pair_fst _) (.pair_fst _))
      (.lift (.seq (.pair_fst _) (.pair_snd _)) (.pair_snd _))
  · exact Witness.lift (.lift (.pair_fst _) (.seq (.pair_snd _) (.pair_fst _)))
      (.seq (.pair_snd _) (.pair_snd _))

lemma plus_mul (a : x.grade = y.grade) (z : S.Pool s p) :
    (x+y)*z = x*z + y*z := by
  induction x using ind with | _ A x =>
  induction y using ind with | _ D y =>
  induction z using ind with | _ E z =>
  change A.Same D at a
  rw [add_eq _ _ a,mul_eq,mul_eq,mul_eq,add_eq _ _ (a.mul .rfl)]
  exact q_eq (e := .sumMul a E)
    ⟨Witness.lift (.mul (.pair_fst _) .aid) (.mul (.pair_snd _) .aid),
     Witness.desc (.mul (.pair_inl _) .aid) (.mul (.pair_inr _) .aid)⟩

lemma mul_plus (x : S.Pool s p) (a : y.grade = z.grade) :
    x*(y+z) = x*y+x*z := by rw [mul_comm,plus_mul a,mul_comm y,mul_comm z]

lemma four (a : x.grade = y.grade) (b : x.grade = z.grade) (c : x.grade = w.grade) :
    (x + y) + (z + w) = (x + z) + (y + w) := by
  have yz := a.symm.trans b
  rw [assoc a ((grade_add _ _).trans yz.symm).symm,
    assoc b ((grade_add _ _).trans yz).symm, ← assoc yz (b.symm.trans c),
    flip yz, assoc yz.symm (a.symm.trans c)]

variable (P : S.Palette p)

def u : S.Pool s p → ℝ :=
  lift (fun x => P.vol x) (fun {_ _ _ _ e} h =>
    (Witness.vol_le_of_iso P h.1).antisymm (Witness.vol_le_of_iso P (e := e.symm) h.2))

lemma u_q (x : s.Page p A) : u P (S.q x) = P.vol x := rfl

lemma u_one : u P (1 : S.Pool s p) = 0 := P.vol_base_bare s.bare_one

lemma u_mul_le (x y : S.Pool s p) : u P x + u P y ≤ u P (x*y) := by
  induction x using ind; induction y using ind; exact P.vol_mul_le ..

lemma u_mul (h : s.Bare x.grade ∨ s.Bare y.grade) : u P (x*y) = u P x + u P y := by
  induction x using ind; induction y using ind; exact P.vol_mul _ _ h

lemma u_add (a : x.grade = y.grade) (b : x.dim = y.dim) :
    |u P (x+y) - (u P x + u P y)/2| ≤ P.k := by
  induction x using ind; induction y using ind
  rw [add_eq _ _ a]
  exact P.vol_pair _ _ a b

end Pool
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
