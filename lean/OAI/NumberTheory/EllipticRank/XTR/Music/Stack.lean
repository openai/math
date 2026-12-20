module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Audition
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Pack

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

open Tally
variable {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
variable (h : Legal A) (e : (Πₕ i, A i) ≃ₕ V)

omit [Big G] in
theorem hear_move {W : C.Obj} (j : V ≃ₕ W) (b a) (X Y) :
    hear b a (j.move X) (j.move Y) = hear b a X Y := by
  unfold hear
  split
  · simp only [Flag.tail_eq_val,← Iso.move_shift,← Iso.move_sup]
    simp only [Flag.d_sq_pair,Iso.pair_move]
  simp [Flag.d_sq_pair]

omit [Big G] in
theorem hear_sum {X Y : ∀ i, (A i).Flag} {lx : Legal X} {ly : Legal Y} (b a) :
    hear b a (Flag.pi X h lx) (Flag.pi Y h ly) = Scale.sum (fun i => hear b a (X i) (Y i)) := by
  unfold hear
  by_cases z : b = off <;> simp [z,Flag.d_sq_pi,Flag.tail_sq_pi]

omit [Big G] in
include h in
theorem pi_join {J : NSA.Obj.{0}} [G.Small J] (U : ∀ i, J → (A i).Sub)
    (l : Legal U := by legal) :
    Sub.pi (fun i => ⋁ₕ j, U i j) = ⋁ₕ j, Sub.pi (fun i => U i j) := by
  apply eq_of_forall_ge_iff
  simp (disch := licit) [Sub.pi_eq_join,Hom.image_join,Sub.join_le_iff]
  intro; exact forall_comm

variable {u : ∀ i, Note p → (A i).Sub}

/-- Stack tables. -/
def put (u : ∀ i, Note p → (A i).Sub) (j) :=
  e.hom.image (Sub.pi fun i => u i j)

variable (lu : Legal u)
include h lu

omit [Big G] in
theorem legal_put : Legal (put e u) := by unfold put; legal

theorem write_put (v l) :
    decode (put e u) v l = e.move (Flag.pi (fun i => decode (u i) v l) h) := by
  ext1 t
  have lm (i) : Legal (u i) := by legal
  rw [decode_cut (legal_put h e lu),Iso.cut_move,Flag.cut_pi]
  simp only [decode_cut (lm _),ink]
  split
  · simp only [Flag.cut_zero]
    split <;> simp (disch := licit)
  split
  · simp (disch := licit)
  change _ = e.hom.image _
  simp (disch := licit) only [pi_join,Hom.image_join]
  congr 1
  funext i; split
  · rfl
  · simp (disch := licit)

/-- Emit commutes with stacking. -/
theorem emit_put (j) :
    emit (put e u) j = e.hom.image (Sub.pi (fun i => emit (u i) j)) := by
  unfold emit encode
  rw [write_put h e lu,Iso.cut_move,Flag.cut_pi]

theorem report_put (b a g v w) :
    report (decode (put e u)) b a g v w =
      Scale.sum (fun i => report (decode (u i)) b a g v w) := by
  simp only [report,write_put h e lu, hear_move, hear_sum]
  exact reval_comm _ _ (by legal)

theorem defect_put (b a g v w) :
    defect (decode (put e u)) b a g v w =
      Scale.sum (fun i => defect (decode (u i)) b a g v w) := by
  unfold defect
  rw [report_put h e lu, ← e.dim_eq, dim_pi (A:=A)]
  focus_sum
  intro; rfl

theorem charge_put (b a g v w) :
    charge (decode (put e u)) b a g v w ≤
      Scale.sum (fun i => charge (decode (u i)) b a g v w) := by
  simp only [charge,defect_put h e lu]
  rw [← e.dim_eq, dim_pi (A:=A)]
  split
  · rcases abs_cases (Scale.sum (fun i => defect (decode (u i)) b a g v w)) with q | q <;>
      rw [q.1] <;> focus_sum <;> intro i <;>
      exact sub_le_sub (mul_le_mul_of_nonneg_left (by cash) (by rtrop)) le_rfl
  · simp only [mul_zero,zero_sub]; focus_sum; intro; exact le_rfl

/-- Penalty subadditive. -/
theorem fine_put :
    fine (decode (put e u)) ≤ Scale.sum (fun i => fine (decode (u i))) := by
  have l := legal_put h e lu
  refine fine_le (by legal) (fun t => le_trans ?_ (show
    Scale.sum (fun i => test (decode (u i)) t) ≤ _ from ?_))
  · exact charge_put h e lu ..
  · focus_sum; intro; exact test_le (by legal) _
