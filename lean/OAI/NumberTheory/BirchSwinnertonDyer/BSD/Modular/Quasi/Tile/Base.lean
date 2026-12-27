module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Paint

/-!
Tile formula at n=1. For the base edge just four matrices
contribute; then use the triangle law and Euclidean descent for the
Γ(2)-graph.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

open Auto

variable {s : Spec} {q r : Nat.Primes} {A : Type*} [AddCommGroup A]
variable {X : Raw A} {k k' : Khat} {M N B : Mat} {x y : Vec}

private theorem turn_term (hx : Tuned s X) (k : Khat) (b : Turns) :
    crossing (turn b) • paint s X k (turn b) = eval X left right k := by
  let γ := rat (turn b) (by rw [turn_det]; decide)
  have hl : γ • point left = (if b.1=b.2 then (↑(1:ℚ)) else ↑(-1:ℚ) : OnePoint ℚ) := by
    rw [point_left,GQ.smul_infty]
    obtain ⟨u,v⟩ := b
    cases u <;> cases v <;> norm_num [γ,rat,turn,pm,GL2.cuspOf]
  have hr : γ • point right = (if b.1=b.2 then (↑(-1:ℚ)) else ↑(1:ℚ) : OnePoint ℚ) := by
    rw [point_right,GQ.smul_zero]
    obtain ⟨u,v⟩ := b
    cases u <;> cases v <;> norm_num [γ,rat,turn,pm,GL2.cuspOf]
  rw [(turn_candidate k (turn_det b)).paint_eq hx, crossing_turn, eval,
      ← X.covariant γ (includeG k), hl, hr]
  split
  · rw [one_smul]
  · rw [neg_one_smul, ← X.swap]


private structure Good (s : Spec) (X : Raw A) (x y : Vec) : Prop where
  start : Mixed x
  stop : Mixed y
  eq (k : Khat) : P s X 1 x y k = 4 • eval X x y k

namespace Good

private theorem base (hx : Tuned s X) : Good s X left right := by
  refine ⟨left_mix, right_mix, fun k => ?_⟩
  rw [P, Nat.cast_one,mul_one,ink_base]
  simp [turn_term hx,Turns]

private theorem scale (hx : Mixed x) (hy : Mixed y) {a : ℤ} (h : x = a • y) :
    Good s X x y := by
  subst x
  have ha : a ≠ 0 := by
    rintro rfl; simp [Mixed] at hx
  have e : point (a • y) = point y := by
    rw [point, point, ← GL2.cuspOf_scale (y 0 : ℚ) _ (a:ℚ) (by exact_mod_cast ha)]
    simp [mul_comm]
  refine ⟨hx, hy, fun k => ?_⟩
  rw [eval,e,X.self,smul_zero]
  apply finsum_eq_zero_of_forall_eq_zero
  intro M
  simp only [dot,label,mul_edge,crossing_edge,mulVec_smul,side_scale _ ha,sub_self,ite_self,zero_smul]


private theorem fork {z} (a : Good s X x z) (b : Good s X y z) :
    Good s X x y := by
  refine ⟨a.start,b.start,fun k => ?_⟩
  have t : P s X 1 x y k + P s X 1 y z k = P s X 1 x z k :=
    ink_triangle _ a.start b.start a.stop _
  rw [b.eq,a.eq] at t
  apply add_right_cancel
  refine t.trans ?_
  rw [← smul_add, eval,eval,eval,X.cocycle]

private theorem symm (a : Good s X x y) : Good s X y x :=
  fork (scale a.stop a.stop (one_smul ℤ _).symm) a

private theorem trans {z} (a : Good s X x y) (b : Good s X y z) : Good s X x z :=
  a.fork b.symm

private theorem pull (hx : Mixed x) (hy : Mixed y)
    (hb : EvenStep B) (hd : B.det = 1)
    (h : Good s X (B *ᵥ x) (B *ᵥ y)) : Good s X x y := by
  refine ⟨hx,hy,fun k => ?_⟩
  have hp : 0 < B.det := by omega
  let k' : Khat := fun q => GL2.mk _ (isUnit_frame k (B:=B) (by simp [hd]))
  have e : includeG k' = ratG (rat B hp) * includeG k := by
    refine Auto.G.ext fun q => GL2.mat_injective ?_
    rw [target_rat]
    exact inc_frame ..
  have t := h.eq k'
  rw [eval,e,point_mul hp hx,point_mul hp hy,X.covariant] at t
  refine Eq.trans (Eq.symm ?_) t
  refine reindex _ (mul_right_inj hp.ne') (fun M _ => ?_) (fun M => ?_)
  · refine ⟨M * B.adjugate, ?_⟩
    rw [mul_assoc,adjugate_mul,hd,one_smul,mul_one]
  · have g := dot_move (s:=s) (k:=k) (k':=k') hb hp.ne' (fun _ _ => rfl) (fun _ _ => rfl)
      X x y (2*(1:ℕ)) M
    rw [hd,mul_one] at g; exact g

private def size (x : Vec) := (x 0).natAbs + (x 1).natAbs

private theorem shear (a b : ℤ) (h : b.natAbs < a.natAbs) (hb : b ≠ 0) :
    ∃ t : ℤ, (a + 2*t*b).natAbs < a.natAbs := by
  by_cases h' : (a + 2*1*b).natAbs < a.natAbs
  · exact ⟨_, h'⟩
  · exact ⟨-1, by omega⟩

private theorem reach (hX : Tuned s X) (x : Vec) (hx : Mixed x) :
    Good s X x left := by
  have a := base hX
  induction x using (measure size).wf.induction with
  | h x ih =>
    by_cases h : x 1 = 0
    · refine scale hx left_mix (a:=x 0) ?_
      ext i; fin_cases i <;> simp [left,h]
    by_cases g : x 0 = 0
    · refine trans (scale hx right_mix (a:=x 1) ?_) a.symm
      ext i; fin_cases i <;> simp [right,g]
    have ne : (x 1).natAbs ≠ (x 0).natAbs := by rw [Mixed, Int.odd_iff] at hx; omega
    rcases lt_or_gt_of_ne ne with e|e
    · obtain ⟨t,ht⟩ := shear _ _ e h
      let B : Mat := !![1,2*t; 0,1]
      have hb : EvenStep B := by
        unfold EvenStep
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, show (2 : ZMod 2) = 0 by decide]
      refine pull hx left_mix hb (by simp [B]) ?_
      rw [show B *ᵥ left = left by ext i; fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,B,left]]
      refine ih _ ?_ (hx.mul hb)
      change size _ < size _
      simpa [size,B,mulVec,dotProduct,Fin.sum_univ_two] using ht
    · obtain ⟨t,ht⟩ := shear _ _ e g
      let B : Mat := !![1,0;2*t,1]
      have hb : EvenStep B := by
        unfold EvenStep
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, show (2 : ZMod 2) = 0 by decide]
      refine trans (pull hx right_mix hb (by simp [B]) ?_) a.symm
      rw [show B *ᵥ right = right by ext i; fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,B,right]]
      refine trans (ih _ ?_ (hx.mul hb)) a
      change size _ < size _
      rw [add_comm] at ht
      simpa [size,B,mulVec,dotProduct,Fin.sum_univ_two] using ht

end Good

theorem base_tile (hX : Tuned s X) (hx : Mixed x) (hy : Mixed y) (k : Khat) :
    P s X 1 x y k = 4 • eval X x y k :=
  ((Good.reach hX x hx).fork (Good.reach hX y hy)).eq k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
