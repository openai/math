module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fork.Kit
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
import OAI.NumberTheory.Langlands.LMS.Rel
import OAI.NumberTheory.Langlands.LMS.Subsystem

/-!
# Fork calculus from grading
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Fork

open scoped Ac
set_option autoImplicit false
variable {C : Ac.{0}} [Tensor C] [Rows C] {A B : Row C} (S : LMS C)

theorem pr_le (p : A.Fork) (x : S A) (y : S p.L) :
    pr S p x ≤ y ↔ S.Stable p.left x p.proj.hom y := by
  rw [pr, S.proj_le, S.stable_act_left_iff]; rfl

theorem calculus : Calculus S where
  split p x := by rw [toll, val, rs, S.rk_grading, S.rk_act, val, p.iso.dim_eq]
  pushed p x := ⟨(pr_le ..).mp le_rfl, fun _ => (pr_le ..).mpr⟩
  continuous_pr _ := (S.continuous_proj _).comp (S.continuous_act _)
  graft p q x := by
    simp only [pr, Row.Fork.graft, S.act_trans, ← S.proj_proj, S.proj_act_sum]
  attach p q x := by
    simp only [rs, Row.Fork.attach, S.act_trans, ← S.rest_rest, S.rest_act_sum]
  pr_left p x y := by
    simp only [pr, Row.Fork.mulLeft, S.act_trans, S.act_mul, S.act_refl, S.proj_act_mulSum]
  rs_left p x y := by
    simp only [rs, Row.Fork.mulLeft, S.act_trans, S.act_mul, S.act_refl, S.rest_act_mulSum]
  pr_right p x y := by
    simp only [pr, Row.Fork.mulRight, S.act_trans, S.act_mul, S.act_refl, S.proj_act_sumMul]

theorem natural (T : LMS C) (f : S.Hom T) : Natural S T f where
  map_pr p x := by
    rw [pr, pr, ← f.map_act]
    exact (S.proj_naturality T p.same p.same _ _ _ f.map_sup (f.map_sum _) _).symm
  map_rs p x := by
    rw [rs, rs, ← f.map_act]
    exact (S.rest_naturality T p.same p.same _ _ _ f.map_inf (f.map_sum _) _).symm

theorem cut (P : ∀ {A}, S A → Prop) : Cut S P :=
  ⟨_, (S.span P).incl, fun x h => ⟨⟨x, LMS.span_has h⟩, rfl⟩, LMS.span_generates _⟩

theorem byGrading : ByGrading S := by
  intro P Q s g t inc A x
  refine g.of_grading s.zero (fun h e => s.act e h) (fun h r => s.shift r h)
    (fun a b h => s.sum h a b) s.mul Q t.closed ?_ x
  intro R B D h k z hz
  have w := t.rs (axis h) (t.pr (axis k) (inc hz))
  simpa only [rs, pr, axis, S.act_refl] using w

theorem determines : Determines S := by
  intro T R hr g
  have h : R.Isometric := by
    intro A x x' y y' h h'
    have hg {x x' : S A} {y y'} (h : R.has x y) (h' : R.has x' y') :
        gap x x' = gap y y' := by
      rw [gap_eq, gap_eq]
      congr 1
      · apply mul_left_cancel₀ A.dim_ne_zero
        have hs := R.act (R.act (R.sum h h' .rfl) (.shear .rfl (aid _))) (.sumComm .rfl)
        simpa only [toll_eq_val, pr, axis, val, LMS.act_refl, LMS.proj_swap_shear_sum] using
          (hr hs).2 (axis .rfl)
      · exact mul_left_cancel₀ A.dim_ne_zero (hr h').1
    have gshift {x x' : S A} {y y'} (h : R.has x y) (h' : R.has x' y') :
        (fun t => gap x (shift x' t)) = fun t => gap y (shift y' t) :=
      funext fun _ => hg h (R.shift h' _)
    rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂, gshift h h', gshift h' h]
  exact (h.embedding g).exists

theorem pureCriterion [LMS.DichotomyAPI.{0}] : PureCriterion S := by
  intro ext
  obtain h|⟨⟨e⟩⟩ := LMS.DichotomyAPI.dichotomy S
  · exact h
  · obtain ⟨A, x, hx⟩ := e.nontrivial
    exact False.elim (hx (ext _ _ e.continuous_f e.continuous_g
      (fun x => by linarith only [e.rk_eq x]) x))

public theorem kit [LMS.DichotomyAPI.{0}] : Kit where
  laws := calculus
  natural f _ := Fork.natural _ _ f
  pure S := pureCriterion S
  cut P := Fork.cut _ P
  determines := Fork.determines
  byGrading := Fork.byGrading

end Fork
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
