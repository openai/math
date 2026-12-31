module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Found
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FSeed
public import OAI.NumberTheory.Langlands.SeqRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.STFun.SubFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
import OAI.NumberTheory.Langlands.BipSeq

/-!
# Generic cuts at UI symbols
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


@[instance_reducible]
def Found.F (D : Found U R) (c : UIClosed U R) : TFun (UISeq c) D.gen.G :=
  c.genT.seq D.q

namespace FSeed.Tag

variable {D : Found U R} {c : UIClosed U R} {P Q : D.gen.G}
  (x : Tag (D.F c) P) (y : Tag (D.F c) Q)

/-- The family of component bundles. -/
abbrev bd (i) := UISeq.bd x.src i

/-- The family of component generics. -/
abbrev fam : GSeq U R := c.genT x.src

theorem ui : UI U x.bd := UISeq.ui _

set_option backward.isDefEq.respectTransparency.types false in
def atCut : RankLimit U (fun i => (x.bd i).Cut) 1 (Sb P) :=
  (UFrame.seqRankLimit D.q.toAF D.exact D.rank x.fam).isoPush x.iso

theorem atCut_eq (X) : x.atCut X = D.q.atSub x.iso (U.seqCut x.fam X) := rfl

theorem onto : Function.Surjective x.atCut := by
  intro p
  obtain ⟨X,e⟩ := D.cuts x.fam (x.iso.hom.pull p)
  exact ⟨X,(congrArg x.iso.hom.push e).trans (x.iso.hom_epic.push_pull _)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem iso_add : (x.add y).iso = D.q.bipFrame x.iso y.iso := by
  have e : c.genT.bipIso x.src y.src = .refl _ := by
    rw [← AF.bipFrame_refl, UIClosed.gen_bipFrame]
  apply IsoA.ext
  simp [add, Found.F, AF.bipFrame, AF.seq_bipIso, e]
  erw [AF.map_aid, Mor.aid_seq]

set_option backward.isDefEq.respectTransparency.types false in
theorem iso_mul : (x.mul y).iso = D.q.mulFrame x.iso y.iso := by
  have e : c.genT.mul x.src y.src = .refl _ := rfl
  apply IsoA.ext
  simp [mul, Found.F, STFun.mulFrame, e]
  erw [AF.map_aid, Mor.aid_seq]

variable (X : ∀ i, (x.bd i).Cut) (Y : ∀ i, (y.bd i).Cut)
  (f : ∀ i, Mor (x.bd i).gen (y.bd i).gen)

theorem atCut_add :
    (x.add y).atCut (fun i => (X i).prod (Y i)) = (x.atCut X).prod (y.atCut Y) := by
  erw [atCut_eq, iso_add,
    U.seqCut_prod x.fam y.fam X Y, D.exact.atSub_prod]; rfl

theorem atCut_mul :
    (x.mul y).atCut (fun i => (X i).tensor (Y i)) = (x.atCut X).tensor (y.atCut Y) := by
  erw [atCut_eq, iso_mul, U.seqCut_tensor x.fam y.fam X Y,
    D.q.atSub_tensor D.exact.rightExact]; rfl

def atGen : Mor P Q := D.q.atMor x.iso y.iso (U.seqMor x.fam y.fam f)

theorem atCut_push :
    y.atCut (fun i => (f i).push (X i)) = (x.atGen y f).push (x.atCut X) := by
  erw [atCut_eq, U.seqCut_push x.fam y.fam f, D.exact.atSub_push x.iso]; rfl

theorem atCut_pull :
    x.atCut (fun i => (f i).pull (Y i)) = (x.atGen y f).pull (y.atCut Y) := by
  erw [atCut_eq, U.seqCut_pull x.fam y.fam f, D.exact.atSub_pull x.iso y.iso]; rfl

theorem atCut_graph :
    (x.add y).atCut (fun i => (f i).graph) = (x.atGen y f).graph := by
  erw [atCut_eq, iso_add, U.seqCut_graph x.fam y.fam f, D.exact.atSub_graph]; rfl

def part (a : Mor x.src y.src) (i) : Mor (x.bd i).obj (y.bd i).obj :=
  (c.sub.incl.map a).coord i

def gen (a : Mor x.src y.src) (i) : Mor (x.bd i).gen (y.bd i).gen :=
  (x.bd i).map (y.bd i) (x.part y a i)

variable (a : Mor x.src y.src)

theorem atGen_gen : x.atGen y (x.gen y a) = x.arrow y a := rfl

theorem range : y.atCut (fun i => (x.gen y a i).range) = (x.arrow y a).range := by
  have h := x.atCut_push y ⊤ (x.gen y a)
  rw [map_top, atGen_gen] at h
  simpa using h

theorem ker : x.atCut (fun i => (x.gen y a i).ker) = (x.arrow y a).ker := by
  have h := x.atCut_pull y ⊥ (x.gen y a)
  rw [map_bot, atGen_gen] at h
  simpa using h
variable {S T : D.gen.G} (z : Tag (D.F c) S)

structure Chain where
  l : Mor x.src y.src
  r : Mor y.src z.src
  component (i) : ShortExactA (x.part y l i) (y.part z r i)

namespace Chain

variable {x y z} (p : Chain x y z)

def left := x.arrow y p.l
def right := y.arrow z p.r

theorem ses (i) : Bundle.SES (x.bd i) (y.bd i) (z.bd i) (x.gen y p.l i) (y.gen z p.r i) :=
  ⟨_,_,rfl,rfl,p.component i⟩

theorem short : ShortExactA p.left p.right := by
  refine ⟨Mor.monic_iff_ker.mpr ?_,ExactA.iff_range.mpr ?_,Mor.epic_iff_range.mpr ?_⟩
  · rw [left, ← ker, ← map_bot x.atCut]
    exact congrArg x.atCut (funext fun i => (p.ses i).short.monic.ker)
  · rw [left, right, ← range, ← ker]
    exact congrArg y.atCut (funext fun i => (p.ses i).short.exact.range)
  · rw [right, ← range, ← map_top z.atCut]
    exact congrArg z.atCut (funext fun i => (p.ses i).short.epic.range)

variable (t : Tag (D.F c) T)

def before : Chain (t.mul x) (t.mul y) (t.mul z) where
  l := aid t.src ⊗ₐ p.l
  r := aid t.src ⊗ₐ p.r
  component i := (R i).exact_left (t.bd i).obj (p.component i)

def after : Chain (x.mul t) (y.mul t) (z.mul t) where
  l := p.l ⊗ₐ aid t.src
  r := p.r ⊗ₐ aid t.src
  component i := (R i).exact_right (t.bd i).obj (p.component i)

theorem left_before : (p.before t).left = aid T ⊗ₐ p.left := by
  simpa only [AF.atMor_aid] using!
    (D.F c).atMor_tMap t.iso x.iso t.iso y.iso (aid _) p.l

theorem left_after : (p.after t).left = p.left ⊗ₐ aid T := by
  simpa only [AF.atMor_aid] using!
    (D.F c).atMor_tMap x.iso t.iso y.iso t.iso p.l (aid _)

theorem right_after : (p.after t).right = p.right ⊗ₐ aid T := by
  simpa only [AF.atMor_aid] using!
    (D.F c).atMor_tMap y.iso t.iso z.iso t.iso p.r (aid _)

end Chain
end FSeed.Tag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
