module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Spool

/-!
# Tinting the two sides and the whole rectangle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

private lemma heq_exists {A : Type*} (X : A → Type*) {a b : A} (h : a = b) (x : X a) :
    ∃ y : X b, x ≍ y := by subst b; exact ⟨_,.refl x⟩

open PIT Cuisine Emission Projector Filter
open scoped Ac
variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}
variable (s : Strip u p p') (t : Strip u q q')

lemma exists_tints (X : Sides x.v.lamp p) :
    ∃ X' : Sides y.v.lamp p', s.Tints X X' := by
  have row (i) (hi : u.atRow i) :
      ∃ X' : Sides y.v.lamp p', ∃ a d, (s.clasp i hi).Tints a d ∧ a ≍ X i ∧
        ∀ᶠ j in (b.over i).f, d j ≍ X' j := by
    obtain ⟨a,ha⟩ := heq_exists (Side x.M i (x.v.lamp i)) (s.left i hi).symm (X i)
    let c := s.clasp i hi
    have k : ∃ d, c.Tints a d := by
      unfold Heart.Clasp.Tints
      exact (ULPlan.sub_surjective _ c.obj _).imp fun _ => Eq.symm
    obtain ⟨d,td⟩ := k
    have kd (j) (e : (s.pkt i hi).right j = p' j) :
        ∃ z : Sb (y.v.obj p' j), d j ≍ z :=
      heq_exists (Side y.M j (y.v.lamp j)) e (d j)
    choose! X' heq using kd
    exact ⟨X',a,d,td,ha.symm,(s.right i hi).mono fun j hj => heq j hj⟩
  choose! X' h using row
  refine ⟨(fun j => X' (b.base j) j), Eventually.of_forall fun i hi => ?_⟩
  obtain ⟨a,d,td,ha,hd⟩ := h i hi
  refine ⟨a,d,td,ha,?_⟩
  filter_upwards [hd,b.back i] with j hj e
  change d j ≍ X' (b.base j) j
  rw [e]
  exact hj

def Gilt (P : Projector x y b) :=
  (∀ᶠ i in x.U.f, (x.v.lamp i).Good) ∧
  (∀ᶠ j in y.U.f, (y.v.lamp j).Good) ∧
  (∀ᶠ i in x.U.f, ∀ hi, (P.scope.foot i hi).lens.Closed)

lemma tints_rect (g : Gilt P)
    {X : Sides x.v.lamp p} {Y : Sides x.v.lamp q}
    {X' : Sides y.v.lamp p'} {Y' : Sides y.v.lamp q'}
    (k : s.Tints X X') (l : t.Tints Y Y') :
    (s.mul t).Tints (rect _ p q X Y) (rect _ p' q' X' Y') := by
  filter_upwards [k,l,g.1,b.eventually_iff.mp g.2.1,g.2.2] with i k l a d c
  intro hi
  obtain ⟨_,_,tk,X0,X1⟩ := k hi
  obtain ⟨_,_,tl,Y0,Y1⟩ := l hi
  refine ⟨_,_,rowBox_tints (u.foot i hi).grade (s.pkt i hi) (t.pkt i hi)
    (c _) a d tk tl, rowBox_congr (s.left i hi) (t.left i hi) X0 Y0, ?_⟩
  filter_upwards [X1,Y1,s.right i hi,t.right i hi] with j Xj Yj e f
  exact rowBox_congr e f Xj Yj

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
