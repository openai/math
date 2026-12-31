module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Pool.Midpoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CardFace

/-!
# A calibrated log-character gives exact projection volumes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type}
  {s : Assay F B} {p : B → ℕ+} {S : Sheet F} {A D E A' D' : Row s.C}


namespace Pool

lemma q_proj_mul (x : s.Page p A) (y : s.Page p D) (π : A.Proj A') (τ : D.Proj D') :
    S.q ((x.mul y).proj (π.mul τ)) = S.q (x.proj π) * S.q (y.proj τ) :=
  (Assay.Page.proj_mul π τ).elim (fun _ h => q_match_id h)

lemma q_post (x : s.Page p A) (π : A.Proj D) (e : D.Iso E) :
    S.q (x.proj π) = S.q (x.proj (π.seq e.proj)) := by
  apply q_eq (e := e)
  constructor
  · exact (Witness.proj_iff π e.hom).mpr (.proj (π.seq e.proj))
  · apply (Witness.proj_iff ..).mpr
    change S.Witness x ((π.hom ≫ₐ e.hom) ≫ₐ e.inv) _
    rw [Mor.seq_assoc,e.hom_inv,Mor.seq_aid]
    exact .proj π

lemma q_pile (x : s.Page p A) (z : s.Page p D) (n) :
    S.q (x.pile z n).2 = S.q x ^ n * S.q z := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih => rw [pow_succ',mul_assoc,← ih]; rfl

variable [CharZero F]
variable {P : S.Palette p} (H : Calibrator (u P : S.Pool s p → ℝ))

lemma h_O (a : A.Same D) : H.h (O A) = H.h (O D) :=
  H.eq (u_O P a)

def v (x : s.Page p A) (π : A.Proj D) :=
  D.dim * (H.h (S.q (x.proj π)) - H.h (O D))

lemma v_pair (x : s.Page p A) (y : s.Page p D)
    (π : A.Proj A') (τ : D.Proj D') (a : A.Same D) (b : A'.Same D') :
    v H (x.pair a y) (π.sum τ a b) = v H x π + v H y τ := by
  have bal := balanced H (x := S.q (x.proj π)) (y := S.q (y.proj τ)) b
  rw [add_eq _ _ b,dim_q,dim_q,dim_q,Row.dim_sum] at bal
  unfold v
  rw [q_match_id (x.proj_pair a y π τ b), Row.dim_sum,h_O H b.left.symm,
    h_O H b]
  linarith

lemma v_diag (x : s.Page p A) (y : s.Page p D)
    (π : A.Proj A') (τ : D.Proj D') (a : A.Same D) (b : A'.Same D')
    (r : a.sum.Proj b.sum)
    (hp : bip.inl ≫ₐ r.hom ≫ₐ bip.fst = π.hom)
    (hq : bip.inr ≫ₐ r.hom ≫ₐ bip.snd = τ.hom)
    (hz : bip.inl ≫ₐ r.hom ≫ₐ bip.snd = 0) :
    v H x π + v H y τ ≤ v H (x.pair a y) r := by
  rw [← v_pair H x y π τ a b]
  apply mul_le_mul_of_nonneg_left _ b.sum.dim_pos.le
  apply sub_le_sub_right
  apply H.mono
  exact ind (fun _ z => x.diagonal_le y π τ r hp hq hz P z)

def volume : (s.charts p).Volume where
  W := S.rel s p
  theory := S.theory
  val := v H
  origin A := by
    rw [v,Assay.Page.proj_refl]
    change _ * (H.h (O A) - _) = _
    rw [sub_self,mul_zero]
  shift x π t := by
    change _ * (H.h (S.q ((Assay.Page.proj x π).shift t)) - _) = _
    rw [H.delta (u_shift P _ t),v]
    ring
  pre := by
    intro A D E x y f w π τ h
    have w' : S.Witness (Assay.Page.proj x π) (aid _) (Assay.Page.proj y τ) :=
      (Witness.proj_iff ..).mpr (by rw [Mor.seq_aid,h]; exact Witness.seq w (.proj _))
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (H.mono (u_mono P (e := .refl E) w')) _) E.dim_pos.le
  post x π e := by rw [v,v,← q_post,e.dim_eq,h_O H e.same]
  mul x y π τ := by
    change v H (Assay.Page.mul x y) _ = _
    rw [v,v,v,q_proj_mul,← O_mul,H.mul,H.mul,Row.dim_mul]
    ring
  sum := v_pair H
  tri := v_diag H

def sym : S.Sym s p where
  val x := H.h (S.q x)
  mul x y := H.mul (S.q x) (S.q y)
  same := h_O H
  regular ht w reg := H.mono (ind (fun _ _ =>
    (Witness.mul w Witness.aid).vol_le_of_regular P ht (reg.tensor .aid)))
  laws := ⟨volume H,rfl,fun _ _ => rfl⟩

lemma taut : (sym H).Taut P.vol where
  dominates x := H.dominant (S.q x)
  optimal x ε he := by
    obtain ⟨n,pos,z,w⟩ := H.optimal (S.q x) ε he
    induction z using ind with | _ D z =>
    rw [← q_pile] at w
    exact ⟨n,pos,D,z,w⟩

variable {R : S.Pool s p → ℝ → Prop}

def CoversGrade (R : S.Pool s p → ℝ → Prop) : Prop :=
  ∀ A : Row s.C, ∃ x a, R x a ∧ x.grade = A.grade

lemma covers (P : S.Palette p) (cov : CoversGrade R) : Calibrator.Covers (u P) R := by
  intro x
  induction x using ind with | _ A x =>
  obtain ⟨y,b,m,g⟩ := cov A
  obtain ⟨d,_,w⟩ := substitution P (x := S.q x) (y := y) g.symm
  exact ⟨y,b,d,m,fun z => by linarith [(abs_le.mp (w z)).2]⟩

lemma extend (m : Calibrator.Marks (u P) R) (cov : CoversGrade R) :
    ∃ K : S.Sym s p, K.Taut P.vol ∧ ∀ {A} (x : s.Page p A) a, R (S.q x) a → K.val x ≤ a := by
  obtain ⟨C,h⟩ := Calibrator.extend (u_one P) (u_mul_le P) m (covers P cov)
  exact ⟨sym C,taut C,fun x a => h (S.q x) a⟩

def Little (x : S.Pool s p) : Prop := ∃ A, ∃ y : s.Page p A, y.Small ∧ S.q y = x

lemma extend_sticky (m : Calibrator.Marks (u P) R) (cov : CoversGrade R)
    (little : ∀ x a, R x a → x.Little) :
    ∃ K : S.Sym s p, K.Against P.vol ∧
      ∀ {A} (x : s.Page p A) a, R (S.q x) a → K.val x ≤ a := by
  obtain ⟨C,h,t⟩ := Calibrator.extend_small (u_one P) (u_mul_le P) m (covers P cov) Little little (by
    rintro _ _ ⟨A,x,h,rfl⟩ ⟨D,y,k,rfl⟩
    exact ⟨_,x.mul y,h.mul k,rfl⟩)
  refine ⟨sym C, ⟨taut C,?_⟩, fun x a => h (S.q x) a⟩
  intro A x hx ε he
  obtain ⟨n,pos,_,⟨D,z,hz,rfl⟩,w⟩ := t (S.q x) ⟨A,x,hx,rfl⟩ ε he
  rw [← q_pile] at w
  exact ⟨n,pos,D,z,hz,w⟩

end Pool
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
