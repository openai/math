module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.CoreCrop
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-! # Gaussian restriction as arrival for opposite order -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith Filter

lemma Settles.loc [HaveSys] {I : Type} {U : UFrame I} {R S : Arith} [R.Full] [S.Full]
    {p : Passage U (fun _ => R) S} {v : R.Place} {w : S.Place}
    {br : PlaceBridge p (fun _ => v) w}
    {A : I → Row R.B} {B : Row S.B} {q : RowBridge p A B}
    {a b : ℝ} {x y} (h : Settles br q a b x y) (hab : a ≤ b) :
    br.Loc q x y.pt := by
  obtain ⟨z,hz,rfl⟩ := h.win
  intro ε hε
  refine ⟨_,_,z,hab,?_,by simpa⟩
  simp_rw [hz]
  exact h.dry.eventually (gt_mem_nhds hε)

/-- Spectators: second-moment tight, admissible bundle
and asymptotically positive rank. -/
lemma Cue.whole [HaveSys] [GoodModelAPI] {I Ω : Type} {U : UFrame I} {R S : Arith}
    {p : Passage U (fun _ => R) S} {v : R.Place} {w : S.Place}
    (br : PlaceBridge p (fun _ => v) w) (x : I → Cue.Act v.system Ω)
    (h : UI U (fun i => (x i).A.bdl)) {r : ℝ} (hr : 0 < r)
    (hx : ∀ᶠ i in U.f, r ≤ (x i).A.bdl.rank)
    (ht : ∀ u, Cue.Tight U (fun i => (x i).x u)) :
    ∃ y, Cue.End br x y := by
  let q : RowBridge p (fun i => (x i).A) ((p.lim h).row
      (hr.trans_le (ge_of_tendsto (p.bridge h).tendsto_rank hx))) :=
    p.bridge h
  choose y hy using fun u => (ht u).loc br q
  exact ⟨⟨_,y⟩,q,hy⟩

namespace Register

open Geometry.Langlands
open Cue

variable [HaveSun] [Fire]
    {o : OrdFrame} {T : PlaceTower} {B : Base} [B.Valid]
    {C : GField → ℝ} {N : Sky o.kit B.R} [N.Good]
    {P : Plate N T C} {G : GLift N}
    {D : Base} [Full D.R]
    {r : Base.Relay dockU (fun _ => B) D}
    {k : ℕ} {m : o.Axes} {W : o.Width}
    (A : Register P G r k m W)

lemma rank_eq : A.Y.rank = A.pair.ratio * (m.r (T.K k) * W.w) := by
  have h := A.pair.top.rk
  rw [P.machine.mass, Sb.rk_top] at h
  exact h

lemma rank_pos (hm : 0 < m.ρ) (hw : 0 < W.w) : 0 < A.Y.rank := by
  rw [rank_eq]
  exact mul_pos A.pair.pos (mul_pos (m.r_pos hm _) hw)

variable {Ω : Type} {n : ℕ} (v : FinPlace (T.K n))

variable [RecognitionAPI.{0}]

def raw (x : Ω → Score2 (P.machine.Slab (T.K k) m W)) (i : DockIndex) :
    Act (B.place _ v.toPlace).system Ω :=
  ⟨_,fun u => G.loc (A.t i) _ (N.sun _ (face P (x u)))⟩

def final (hr : 0 < A.Y.rank) (y : Ω → Score A.Y.Cut) :
    Act (D.place _ v.toPlace).system Ω :=
  ⟨A.Y.row hr, fun u => (((D.place _ v.toPlace).canSpec.prism A.Y).send (y u)).pt⟩

variable {A}

lemma Valid.arrives [Finite Ω] {ratio} (ha : A.Valid ratio) (hr : 0 < A.Y.rank)
    {x : Ω → Score2 (P.machine.Slab (T.K k) m W)} {y}
    (h : ∀ u, A.pair.rel (x u).toScore (y u)) :
    Arrives (r.place _ v.toPlace) (A.raw v x) (A.final v hr y) := by
  choose H hH hY using fun u => (h u).bounded.2.exists_inRange
  obtain ⟨b,hb⟩ := (Set.finite_range H).bddAbove
  refine .inr ⟨A.c,b,A.q,fun u => ?_⟩
  have le : H u ≤ b := hb (Set.mem_range_self _)
  have m : -H u ≤ b := by linarith [hH u]
  have k := ha.spec n v (h u) m
    (show (y u).InRange _ _ from ⟨(hY u).1,(hY u).2.trans (Score.constant_mono le)⟩)
  exact Settles.loc (B := A.Y.row hr) k m

end Register
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
