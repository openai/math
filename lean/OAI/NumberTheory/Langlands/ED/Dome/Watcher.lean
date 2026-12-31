module

public import OAI.NumberTheory.Langlands.ED.ExactKernel
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# A finite test for equality of heights

We prove a finite test (cf. P2, fc:ht:restriction). We compare two unary families.
If their behavior on a certain finite list of arrows from width zero to width
four agrees, they have identical pairing (real part) at row one with every
other family. Thus they give equal height vectors.

Here we use both mixed kernel tests (one for each sign), and take as arrows
the required left factors of their matrices. To make the degree comparison
literal, we replace one family by an isomorphic diagram agreeing on the nose
with the other at those data.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Dome

open scoped Ac
open Mix ArithmeticIntersections Arith

variable [Division] {R : Arith}

/-- Mixed kernel degree where we only supply the relevant data of the first family. -/
private def fee {b} (t : Test b) (C : RelDiagram Unit R)
    (X Y : R.Bundle) (f : t.N → Bool → Mor X.inB Y.inB) : EReal :=
  let r := relMatrix (X.tensor (C 0)) (Y.tensor (C 0))
    (fun k j => (tRight (C 0).gen).relMap (R.gen.map (f k j)).asRel)
  let q := relMatrix (Y.tensor (C 0)) (Y.tensor (C four))
    (fun i k => (tLeft Y.gen).relMap (C.rel (t.g i k)))
  (copies t.N (Y.tensor (C 0))).d (r.range ⊓ q.ker)

private abbrev Seat (A : Diagram Unit R.B) := ∀ W, Σ X, IsoA (A W) X

private def move (A : Diagram Unit R.B) (p : Seat A) : Diagram Unit R.B where
  obj W := (p W).1
  map f := (p _).2.inv ≫ₐ A.map f ≫ₐ (p _).2.hom

variable {A B C : Diagram Unit R.B}
variable (u : IsoA (A 0) (B 0)) (v : IsoA (A four) (B four))

private lemma same_fee {b} (t : Test b)
    (h : ∀ k j, A.map (t.f k j) ≫ₐ v.hom = u.hom ≫ₐ B.map (t.f k j))
    (p : Seat A) (hp : p 0 = ⟨_, u⟩) (hq : p four = ⟨_, v⟩) :
    t.degree (move A p).graph C.graph = t.degree B.graph C.graph := by
  change fee t C.graph (p 0).1 (p four).1
      (fun k j => (p 0).2.inv ≫ₐ A.map (t.f k j) ≫ₐ (p four).2.hom) =
    fee t C.graph (B 0) (B four) (fun k j => B.map (t.f k j))
  rw [hp, hq]
  simp [h]

private lemma seat :
    ∃ p : Seat A, p 0 = ⟨_, u⟩ ∧ p four = ⟨_, v⟩ := by
  classical
  have hn : four ≠ 0 := by
    intro e
    rw [four_diag] at e
    have := congrArg (fun W => W.val () ()) e
    norm_num [Width.diag_val] at this
  let p : Seat A := fun _ => ⟨_, IsoA.refl _⟩
  refine ⟨Function.update (Function.update p four ⟨_, v⟩) 0 ⟨_, u⟩, ?_⟩
  simp [hn]

variable {s : Scalar R}

private lemma difference :
    bill s true A C - bill s false A C =
    (8 * brank (A 0) * brank (C 0)) * (s.pair A C 1 1).re := by
  simp [bill]; ring

variable [Division.Laws] [PencilExtension.{0}] [ExactKernelAPI]

/-- If the left data of both mixed kernel tests agree (up to compatible isomorphisms)
on two unary families, then so do their real pairings at one with every unary family. -/
public theorem watched (hs : s.Valid) (ha : s.Horizontal A)
    (hb : s.Horizontal B) (hc : s.Horizontal C)
    (t : ∀ b, Test b)
    (h : ∀ b k j, A.map ((t b).f k j) ≫ₐ v.hom = u.hom ≫ₐ B.map ((t b).f k j)) :
    (s.pair A C 1 1).re = (s.pair B C 1 1).re := by
  obtain ⟨p, hp, hq⟩ := seat u v
  let D := move A p
  have e : A.IsoOn D Set.univ := .mk (fun W _ => (p W).2)
    (by intros; simp [D, move])
  have r := brank_iso (e.app (Set.mem_univ 0)).some
  have hd : s.Horizontal D :=
    ⟨ha.pencil.iso hs.effective e, r ▸ ha.pos⟩
  have q (b) : bill s b D C = bill s b B C := by
    apply EReal.coe_eq_coe_iff.mp
    rw [← (ExactKernelAPI.formula hs hd hc (t b)).2,
      ← (ExactKernelAPI.formula hs hb hc (t b)).2]
    exact same_fee u v (t b) (h b) p hp hq
  rw [ha.pair_compare hs hc hd e.compare, rowAct_id]
  have nz : 0 < 8 * brank (B 0) * brank (C 0) :=
    mul_pos (mul_pos (by norm_num) hb.pos) hc.pos
  apply mul_left_cancel₀ nz.ne'
  rw [← difference, ← q, ← q, difference, ← r, brank_iso u]

end OAI.NumberTheory.Langlands.ED.Dome
