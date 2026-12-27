module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber

/-!
# Endpoint differences

Evaluation of a relative class by two points in one fiber,
via a degree −1 morphism of diagrams. This reads the evaluation on a loop
when it lifts with given endpoints.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Plate
noncomputable section
public section

namespace Dia
variable {C : Type*} [Category C] {X E T : C} {u : E ⟶ X} {s t : T ⟶ E}

@[expose] def difference (h : s ≫ u = t ≫ u) : (of T).Hom (pair u) (-1) where
  mat _ := Word.single ⟨.inl (), t⟩ - Word.single ⟨.inl (), s⟩
  deg := by
    rintro ⟨⟩
    apply Word.All.sub <;> apply Word.All.single <;> rfl
  closed := by
    rw [show (of T).δ = 0 from rfl, DMat.zero_seq]
    symm; apply smul_eq_zero_of_right
    funext i
    simp [DMat.seq, pair_δ_left, h]

lemma eval_difference (h : s ≫ u = t ≫ u) (D : Theory C) (x : (D.pull u).Fiber) :
    (difference h).eval D x = (D.pull t x.2 - D.pull s x.2 : D.obj T) := rfl

open Sing

variable (F : C ⥤ TopCat.{0}) {M : Type} [AddCommGroup M]

lemma evalLoop_difference (h : s ≫ u = t ≫ u)
    (b : F.obj T) (y z : F.obj E) (hy : F.map s b = y) (hz : F.map t b = z)
    (x : F.obj X) (hs : F.map u y = x) (ht : F.map u z = x)
    (p : PathQ y z)
    (a : (pair u).ev ((Sing M).pre F)) :
    evalLoop ((p.push (F.map u).hom.continuous).cast hs.symm ht.symm)
      ((Sing.pull (F.map u).hom.continuous M).fiberFst.H a) =
    bAtPt b ((difference h).ev ((Sing M).pre F) a) := by
  obtain ⟨w, hw, rfl⟩ := DG.exists_cl _ a
  rw [Hom.ev_cl]
  erw [DG.Hom.H_cl]
  obtain ⟨hw₁, hw₂⟩ := (DG.Hom.Fiber.cycle_iff (Sing.pull (F.map u).hom.continuous M)).mp hw
  refine (evalLoop_cl _ _ hw₁).trans (Eq.trans ?_ (bAtPt_cl b (M := M) _ _).symm)
  rw [evalPath_cast, ← evalPath_pull]
  refine (evalPath_congr _ hw₂).trans ((evalPath_d ..).trans ?_)
  change _ = atPt _ (Sing.pull (F.map t).hom.continuous M w.2 - Sing.pull (F.map s).hom.continuous M w.2)
  rw [map_sub, atPt_pull, atPt_pull, hy, hz]

lemma evalLoop_difference_mk (h : s ≫ u = t ≫ u)
    (b : F.obj T) {x : F.obj X}
    (p : Path x x)
    (hp : ∃ q : Path (F.map s b) (F.map t b), ∀ i, F.map u (q i) = p i)
    (a : (pair u).ev ((Sing M).pre F)) :
    evalLoop (.mk p)
      ((Sing.pull (F.map u).hom.continuous M).fiberFst.H a) =
    bAtPt b ((difference h).ev ((Sing M).pre F) a) := by
  obtain ⟨q, hq⟩ := hp
  have hs : F.map u (F.map s b) = x := by rw [← q.source, hq, p.source]
  have ht : F.map u (F.map t b) = x := by rw [← q.target, hq, p.target]
  rw [← evalLoop_difference F h b _ _ rfl rfl x hs ht (.mk q)]
  congr 2
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hq)).symm

end Dia

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
