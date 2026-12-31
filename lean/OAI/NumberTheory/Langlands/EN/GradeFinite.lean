module

public import OAI.NumberTheory.Langlands.EN.EmitterHeat
public import OAI.NumberTheory.Langlands.EN.SortAt
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# Finite grading time on a product
-/

namespace OAI.NumberTheory.Langlands.EN

open ALab

variable [EmHeatTheorem] {K : LabelKit} {G : Geo K} [Control G] [Split G]

public theorem Em.gradeAt_eq {Q A : ALab K} {a b s : ℝ} (x : Em G (Q.prod A))
    (h : Caps (Q.prod A) x.state a b) (hs : b - a ≤ s) :
    gradeAt x.state s = grade x.state := by
  unfold gradeAt
  rw [heat_fst_split h hs, split_tens]
  dsimp only
  rw [warm_neg, state_quot, state_ker,
    Flag.quot, Flag.ker, Flag.split_coord, push_refl]

omit [EmHeatTheorem] in
private theorem diff_add (A : ALab K) (u v : A.prod A) :
    (Flag.diff A).coord (u+v) =
      HAdd.hAdd (α := A.prod A) (β := A.prod A) ((Flag.diff A).coord u) ((Flag.diff A).coord v) := by
  rw [Flag.diff_coord_apply, Flag.diff_coord_apply, Flag.diff_coord_apply]
  exact Prod.ext (add_sub_add_comm u.2 v.2 u.1 v.1) rfl

private theorem sort_eq {A : ALab K} {a b : ℝ} (h : a ≤ b) (x y : Em G A)
    (hx : x ∈ Set.Icc (Em.c G A a) (Em.c G A b))
    (hy : y ∈ Set.Icc (Em.c G A a) (Em.c G A b)) :
    sortAt A x.state y.state (b-a) = ((x ⊓ y).state, (x ⊔ y).state) := by
  let D := A.prod A
  let e : D.lab.Gate D.lab := (Flag.diff A).coord
  let z := x.pair y
  have hz : Caps D z.state a b :=
    ((x.caps_iff ..).mpr ⟨h, hx⟩).prod ((y.caps_iff ..).mpr ⟨h, hy⟩)
  have hp := hz.push_add D e (diff_add A)
  let w : Em G D := ⟨_, hp.capped, z.emits.transport D (.id _) e e (fun u v => diff_add A v u)⟩
  exact Em.gradeAt_eq (Q := A) (A := A) w hp le_rfl

public theorem sortTheorem : SortTheorem where
  sortAt_eq h x y hx hy := sort_eq h x y hx hy

end OAI.NumberTheory.Langlands.EN
