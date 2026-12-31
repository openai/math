module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Gen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.InSub
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
import OAI.NumberTheory.Langlands.WireSys.FlagLift
import OAI.ArithmeticGeometry.Langlands.FoamSpray.Map

/-! Horizontal unary records live in the common spray. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open ArithmeticGeometry.Langlands
open FundamentalCurve Arith EN Selection

variable {K : LabelKit} {B : Base} [HaveSys] [Coherent B.R] [NeutralTensor B.R]
    {T : Tower B} [T.ProductLaws]
    {N : Sky K B.R} (G : GLift N) [G.Sound] (L : T.Lock)

@[expose]
def Archive {A : Lab K} (x : State N.gen A) (t : Time)
    (a : L.unary.Flag ((G.regs t).onNeutral A)) : Prop :=
  L.ambient.flag a = G.flag t x

variable {G L} {A : Lab K} {x : State N.gen A}

omit [G.Sound] in
lemma has_archive (h : G.InSub L.ambient.range A x) (t : Time) :
    ∃ a, G.Archive L x t a :=
  L.ambient.exists_flag_eq _ fun r _ => h t r

lemma Archive.square {t : Time} {a : ∀ n, L.unary.Flag ((G.regs (t.dyadic n)).onNeutral A)}
    (h : ∀ n : ℕ, G.Archive L x (t.dyadic n) (a n)) :
    (G.spray t).Square L.unary (A := A) a := by
  suffices hs : (G.spray t).Square B.R.wires (A := A) (fun n => L.ambient.flag (a n)) by
    intro n
    apply L.ambient.isometry_flag.injective
    change L.ambient.flag (L.unary.trans (((G.spray t).square n).app A) (L.unary.tensor _ _)) = _
    rw [L.ambient.flag_trans, L.ambient.flag_tensor]
    exact hs n
  simp only [Archive] at h
  simp_rw [h]
  exact G.square_flag t x


lemma Archive.foam (hx : G.InSub L.ambient.range A x) {t : Time} {a}
    (h : G.Archive L x t a) : (G.spray t).Foam L.unary (A := A) a := by
  choose y hy using fun n => has_archive hx (t.dyadic n)
  unfold Archive at *
  have : y 0 = a := L.ambient.isometry_flag.injective ((hy 0).trans h.symm)
  subst a
  refine FoamSpray.foam_back (F := G.spray t) (A := A) (x := y) L.ambient ?_ ?_
  · simp_rw [hy]
    exact G.square_flag t x
  · erw [h]
    exact G.foam_flag t x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
