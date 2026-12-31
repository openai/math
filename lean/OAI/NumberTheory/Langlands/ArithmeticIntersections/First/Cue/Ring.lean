module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue.Play
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps

/-! # Passing to the limit

In the local system use second-moment tightness in its uniform
approximation form: along the filter, up to arbitrarily small error
in the normalized L² metric, points come from a fixed bounded window.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue
open Arith Filter _root_.Topology

variable [HaveSys] [GoodModelAPI]
    {I : Type} {U : UFrame I} {R S : Arith}
    {p : Passage U (fun _ => R) S} {v : R.Place} {w : S.Place}
    (br : PlaceBridge p (fun _ => v) w)

section

variable {A : I → Row R.B} {B : Row S.B}
    (q : RowBridge p A B)

def Tight (U : UFrame I) (x : ∀ i, v.system (A i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, ∃ X : ∀ i, Sb (v.reduce a b (A i).bdl.obj),
    a ≤ b ∧ ∀ᶠ i in U.f, dist (x i) (v.grow a b (A i).bdl (X i)).pt < ε

lemma Tight.loc {x} (h : Tight U x) : ∃ y, br.Loc q x y := by
  obtain ⟨δ,_,hp,hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a b X m e using fun n => h _ (hp n)
  let y (n) := (w.grow (a n) (b n) B.bdl (br.win q _ _ (X n))).pt
  have hc : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun i hi j hj => ?_⟩
    have d : dist (y i) (y j) ≤ δ i + δ j := by
      refine le_of_tendsto ((br.loc_grow q (m i) (X i)).tendsto_dist (br.loc_grow q (m j) (X j))) ?_
      filter_upwards [e i,e j] with k h1 h2
      rw [dist_comm] at h1
      exact (dist_triangle _ (x k) _).trans (add_le_add h1.le h2.le)
    exact d.trans_lt ((add_lt_add (hN i hi) (hN j hj)).trans_eq (add_halves ε))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun ε hε => ?_⟩
  obtain ⟨n,hn,hzn⟩ := ((hd.eventually (gt_mem_nhds hε)).and
    (hz.eventually (Metric.ball_mem_nhds _ hε))).exists
  exact ⟨_,_,_,m n,(e n).mono (fun _ h => h.trans hn), Metric.mem_ball'.mp hzn⟩

end

variable {Ω J : Type} {x z : I → Act v.system Ω} {y h : Act w.system Ω}

def End (x : I → Act v.system Ω) (y : Act w.system Ω) : Prop :=
  ∃ q : RowBridge p (fun i => (x i).A) y.A, ∀ u, br.Loc q (fun i => (x i).x u) (y.x u)

variable {br} {t : Cue Ω}

lemma End.mul (hx : End br x y) (hz : End br z h) :
    End br (fun i => (x i).mul (z i)) (y.mul h) := by
  obtain ⟨q,hx⟩ := hx
  obtain ⟨r,hz⟩ := hz
  exact ⟨q.prod r,fun u => (hx u).mul (hz u)⟩

lemma End.pass (hx : End br x y) (e : ∀ᶠ i in U.f, t.Pass (x i).x) : t.Pass y.x := by
  classical
  obtain ⟨q,hq⟩ := hx
  have h : br.Loc q (fun i => t.bar (x i).x) (t.bar y.x) := by
    unfold bar
    generalize t.nonempty = E
    generalize t.term = s at *
    induction s using Finset.induction_on with
    | empty => simp at E
    | @insert i s _ ih =>
      rcases s.eq_empty_or_nonempty with h0 | he
      · subst s
        simp
        exact (hq i).shift _
      simp_rw [Finset.inf'_insert he]
      exact ((hq i).shift _).inf (ih he)
  exact h.mono ((hq _).shift _) e

variable (br)

theorem OftenJoint.end_joint {f : I → J → Act v.system Ω} {g : J → Act w.system Ω}
    (hf : t.OftenJoint U.f f) (hg : ∀ j, End br (fun i => f i j) (g j)) :
    t.Joint g := by
  intro a
  refine End.pass (br := br) ?_ (hf a)
  induction a with
  | leaf j => exact hg j
  | mul _ _ ha hb => exact ha.mul hb

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue
