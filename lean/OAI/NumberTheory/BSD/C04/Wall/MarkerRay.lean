module

public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.C04.Wall.Ray
import OAI.NumberTheory.BSD.C04.ColRat
import OAI.NumberTheory.BSD.C04.Herm.Basic

/-!
# Applying the one-ray lemma for markers
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage

variable {κ : Type} [Finite κ] {ι : Type*} [Finite ι]

namespace Herm.RankOne

variable {A : Herm κ ℚ}

theorem exists_eq_smul_sq (h : A.RankOne) :
    ∃ (t : ℚ) (v : Col κ), 0 < t ∧ A = t • v.sq ℚ := by
  obtain ⟨s,x,hs,hx,e⟩ := h
  obtain ⟨v,hv⟩ := Col.exists_col x hx
  refine ⟨s * Col.content x ^ 2, v, mul_pos hs (pow_pos (Col.content_pos hx) 2), ?_⟩
  refine e.trans ?_
  nth_rw 1 [← hv]
  rw [outer_smul, mul_smul, v.sq_eq ℚ]

theorem exists_cast_eq_smul_sq (h : A.RankOne)
    (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] :
    ∃ (t : R) (v : Col κ), 0 < t ∧ A.cast R = t • v.sq R := by
  obtain ⟨q,v,hq,e⟩ := h.exists_eq_smul_sq
  rw [e, cast_smul_algebraMap, Col.cast_sq]
  exact ⟨_, v, by simpa, rfl⟩

end Herm.RankOne

variable {C : Stage} [C.Strict] {M : MarkAlg} {x y : M.Lbl κ}
variable {R : Type*} [Field R] [LinearOrder R] [StarRing R] [TrivialStar R]
  [StarOrderedRing R] [Algebra R ℝ]
variable {inc : Herm κ ℚ →+ Herm ι R}

theorem MarkerAct.Cover.pencil {X : Herm ι R → C.Obj}
    {m : MarkerAct M inc X} (h : m.Cover)
    {D : WallAct WallPos.weight X} (hc : m.Commutes D) (hp : x.Pencil y)
    {a : Wall ι} {t : R}
    (ht : 0 < t) (he : inc x.wt = t • a.sq R)
    (hv : GOp.DeltaLine X a.col)
    (hd : ∀ b, a.Alt b → ∀ A, D.CoverAt a b A) :
    (m x).Mono ∧ (m y).Mono ∧ (m x).Lex (m y) := by
  obtain ⟨b, hab⟩ := a.exists_alt
  refine (D.ray_of_deltaLine hv hab (hd b hab)).pencil ht ?_ ?_
    (fun _ => hc _ _) (fun _ => hc _ _) (m.commute x y) ?_
  · exact (m.deg _).trans he
  · rw [m.deg, ← hp.1.1]
    exact he
  · intro A hA
    rw [m.deg, m.deg] at hA
    exact h hp A (hv.pd hA)

namespace WallSys

variable {c : ℝ}

theorem pencil (W : WallSys ι R C c) {m : MarkerAct M inc W.obj}
    (hc : m.Commutes W.D) (hv : m.Cover) (hp : x.Pencil y)
    (he : ∃ (t : R) (v : Col ι), 0 < t ∧ inc x.wt = t • v.sq R) :
    (m x).Mono ∧ (m y).Mono ∧ (m x).Lex (m y) := by
  obtain ⟨t,v,ht,e⟩ := he
  exact hv.pencil (a := v.wall 0) hc hp ht e (W.deltaLine _) (fun _ h => W.cover h)

theorem pencil_cast (W : WallSys κ R C c)
    {m : MarkerAct M (Herm.castAdd R) W.obj}
    (hc : m.Commutes W.D) (hv : m.Cover) (hp : x.Pencil y) :
    (m x).Mono ∧ (m y).Mono ∧ (m x).Lex (m y) :=
  W.pencil hc hv hp (hp.2.exists_cast_eq_smul_sq R)

end WallSys
end OAI.NumberTheory.BSD
