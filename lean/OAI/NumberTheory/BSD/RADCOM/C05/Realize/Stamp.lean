module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Canvas
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Shape

/-!
# Trials as triples

'Stamp' = trial forgetting the arrows, retaining only numerical
shape (where to sample the Euler characteristic).
For any valid trial on a canvas we construct a family of triples
indexed by shifts, with matching defect, and Euler characteristic
given by the stamp.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

open scoped Classical

/-- Locations of the slots of a trial at face F. -/
inductive Stamp
  | cut (A : HMat ℕ) (p : Wall ℤ)
  | fork (A B B' X : HMat ℕ)

namespace Stamp

def Balanced (D : GridDom) (F : Face) : Stamp → Prop
  | cut A p => D.Valid A ∧ D.Step p ∧ p ∉ F ∧ D.Node (insert p F)
  | fork a b c d => D.Valid a ∧ D.Valid b ∧ D.Valid c ∧ D.Valid d ∧ a + d = b + c

def chi (f : Face → HMat ℕ → ℝ) (F : Face) : Stamp → ℝ
  | cut A p => f F (A - p.wt) - f F A + f (insert p F) A
  | fork a b c d => f F a - (f F b + f F c) + f F d

end Stamp

namespace Lab

variable (L : Lab W G) {F H : Face} {S : HMat ℕ} {z : Sat.Trial T}

/-- Weight sampled at base face and width, with given shift. -/
def sample (i : G.Tree W) (P : Patch W) (S : HMat ℕ) (F : Face) (A : HMat ℕ) : ℝ :=
  P.wt (.single (L.loc i F (S + A)))

variable [C.Ab]

/-- Goal: a single balanced stamp controls this trial at every shift. -/
def Stamped (i : G.Tree W) (P : Patch W) (F : Face) (z : Sat.Trial T) : Prop :=
  ∃ t : Stamp, t.Balanced L.D F ∧
    ∀ ⦃S⦄, L.D.Valid S → ∃ r : Triple W,
      r.Valid i.axes ∧
      (z.line ((L.canvas i P).shift S) F).defect = r.defect P ∧
      ∀ ⦃Q : Patch W⦄, Q.Valid i.axes → r.chi Q = t.chi (L.sample i Q S) F

variable [C.Linear KB] [hW : W.Good] [C.Biexact] [C.Compatible KB] [T.BasicLaws]
include hW

private lemma beam_shift {e} (p : P.Valid i.axes) (s : L.D.Valid S)
    (h : Sat.OnEdge L.D e F A H B) :
    Beam i.axes P (L.loc i F (S + A))
      (fun c => ((L.carrier i c).shift S).arrow e)
      (L.loc i H (S + B)) (((L.canvas i P).shift S).arrow e) := by
  rcases h with ⟨d,rfl,rfl,rfl,rfl⟩
  simp only [Grid.shift_arrow]
  exact L.beam p ⟨d.shift (Shape.Valid.dom_shift s), Grid.Edge.shift_srcF ..,
    Grid.Edge.shift_srcA .., Grid.Edge.shift_tgtF .., Grid.Edge.shift_tgtA ..⟩

omit [C.Ab] in
private lemma trial_good {c : Carrier C} (h : z.Valid L.D F) (s : L.D.Valid S)
    (hc : c.Valid W i.axes) :
    (z.line ((L.carrier i c).shift S) F).Lex := by
  have t := Shape.Valid.dom_shift s
  exact h.lex ((L.regular hc).shift t) ((L.cuts hc).shift t)

private lemma fork_stamp (p : P.Valid i.axes) (h : z.Valid L.D F)
    {B' X : HMat ℕ} {a b c d}
    (bal : (Stamp.fork A B B' X).Balanced L.D F)
    (ha : Sat.OnEdge L.D a F A F B) (hb : Sat.OnEdge L.D b F A F B')
    (hc : Sat.OnEdge L.D c F B F X) (hd : Sat.OnEdge L.D d F B' F X)
    (shape : ∀ R : Grid T C, z.line R F =
      .fork (R.arrow a) (R.arrow b) (R.arrow c) (R.arrow d)) :
    L.Stamped i P F z := by
  refine ⟨_,bal,?_⟩
  intro S s
  have m := Triple.Mirror.fork
    (L.beam_shift p s ha) (L.beam_shift p s hb) (L.beam_shift p s hc) (L.beam_shift p s hd)
  rw [shape]
  refine ⟨_,m.valid ?_,m.defect p,?_⟩
  · intro k hk
    have t := L.trial_good h s hk
    rw [shape] at t
    exact t
  · intro Q q
    dsimp only [Triple.chi,Triple.fork]
    rw [q.wt_pair (L.observe i h.1 (Shape.Valid.add s bal.2.1))
      (L.observe i h.1 (Shape.Valid.add s bal.2.2.1))]
    rfl

lemma stamped (p : P.Valid i.axes) (h : z.Valid L.D F) :
    L.Stamped i P F z := by
  have f := h.1
  cases z with
  | wall A a b =>
    obtain ⟨u,c,d,-⟩ := h.2
    have v := L.closed.wall.step u c
    have y := L.closed.wall.step u d
    exact L.fork_stamp p h ⟨u,v,y,L.closed.wall.step v d,by abel⟩
      { active := .wall f u c }
      { active := .wall f u d }
      { active := .wall f v d }
      { active := .wall f y c, tgtA := add_right_comm A b.wt a.wt }
      (fun _ => rfl)
  | mark A H a b =>
    obtain ⟨u,k,-,j⟩ := h.2
    have y := L.closed.valid_add u k
    exact L.fork_stamp p h ⟨u,y,y,L.closed.valid_add y k,by abel⟩
      { active := .mark f u k j.left }
      { active := .mark f u k j.right }
      { active := .mark f y k j.right }
      { active := .mark f y k j.left }
      (fun _ => rfl)
  | cut A a =>
    refine ⟨.cut A a,h.2,?_⟩
    obtain ⟨u,k,-,g⟩ := h.2
    intro S s
    have t := L.closed.wall.back u k
    let z : Sat.Trial T := .cut A a
    let trial (c) := z.line ((L.carrier i c).shift S) F
    let r : Triple W :=
      ⟨.single (L.loc i F (S + (A - a.wt))), .single (L.loc i F (S + A)),
        .single (L.loc i (insert a F) (S + A)),
        fun c => (trial c).f, fun c => (trial c).g⟩
    have m : r.Mirror i.axes P (z.line ((L.canvas i P).shift S) F) :=
      ⟨L.beam_shift p s { active := .wall f t k, tgtA := sub_add_cancel A a.wt },
        L.beam_shift p s { active := .res f g (Face.refines_insert a F) u }⟩
    exact ⟨r,m.valid (fun _ hc => L.trial_good h s hc),m.defect p,fun _ _ => rfl⟩

end Lab
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
