module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Cue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Strip
public import OAI.NumberTheory.Langlands.InkLaw

/-! The gate debt yields near-solutions of inks. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

namespace Strip

variable (s : (Map.id R).Spec)

private theorem letter (X : N) {z : Ash R} (f : Mor z z) :
    (s.ratAct.right (c.rat X)).map f ≫ₐ (s.move z (c.coh X)).hom =
      (s.move z (c.coh X)).hom ≫ₐ (padBy (c.coh X)).map f := by
  change s.act.map f (R.ratClass.gen.map (aid (c.rat X))) ≫ₐ _ = _
  rw [AF.map_aid]
  exact (Ash.byIso s (c.coh X)).natural f

variable {ι : Type} [Fintype ι] {r : Strip i U V ι} {z : Ash R}

@[expose] def Lit (r : Strip i U V ι) (q : Cue c i U V)
    (g : Mor (pad z (c.coh U)) (pad z (c.coh V))) (x : ι → Mor z z) : Prop :=
  r.OK (q.run z g) (fun j => (padBy (c.coh r.Y)).map (x j))


theorem Lit.near {g : Mor (pad z (c.coh U)) (pad z (c.coh V))} {x : ι → Mor z z}
    (h : r.Lit q g x) {ε : ℝ}
    (he : dist (Ash.read s z (c.code q.g)) g ≤ ε)
    {ink : Ink ι (c.rat r.Y)} (hr : r.Reads q.prog ink) :
    ink.Near s.ratAct.toBiAF x (r.cost * ε) := by
  have cheap : Cheap (q.exactRun s z) (q.run z g) ε := ⟨fun _ => rfl,he⟩
  let y := fun j => (padBy (c.coh r.Y)).map (x j)
  have d := row_dist (s := r) cheap y
  unfold Lit OK at h
  refine near_beside (S := s.ratAct.toBiAF) (z := x) (k := ink) h (s.move z (c.coh r.Y)) ?_ ?_ d
  · rw [Ink.E,hr.e]
    exact Ash.move_integral s z (q.coh r.e)
  · rw [hr.total]
    exact intertwine (a := q.prog.post (s.ratAct.left z)) (b := q.exactRun s z) (fun X => (s.move z (c.coh X)).hom)
      (fun f => Ash.move_integral s z (q.coh f)) (q.move s z .gate)
      (fun j => letter (c := c) s r.Y (x j))

end Strip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
