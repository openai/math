module

public import OAI.NumberTheory.EllipticRank.LEX.Join

/-! Neutrality under adding sound splits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Chart
variable {c d : E.Chart} {v : E.Mode} {u w z : ℝ} {A : Type}

lemma Sound.lead (g : c.Sound) (w z) : Scoped c (c.lead w z) := by
  refine Scoped.sum_iff.mpr ?_
  rintro (r|a) m
  · exact Scoped.exact_iff.mpr (.root m)
  · exact Scoped.exact_iff.mpr ((g _ m).2.res m)

lemma union_inc [DecidableEq E.Spot] (g : Disjoint c d)
    (l : c.Sound) (r : d.Sound) (v : E.Mode) (w z)
    {X Y : Test (E.port v) E.Ω} (h : Scoped c X) (j : Scoped d Y) :
    inc (c ∪ d) v w z (X + Y) = c.inc v w z X + d.inc v w z Y := by
  unfold inc lead tax
  rw [Finset.sum_union g, Finset.sum_union g, map_add, add_add_add_comm,
    ← lead, ← lead,
    union_q g _ _ ((Scoped.widen_iff.mpr (l.lead w z)).add h)
      ((Scoped.widen_iff.mpr (r.lead w z)).add j), add_sub_add_comm]

lemma part {p} (m : p ∈ c) (w z) : p.lead w z ≤ c.lead w z :=
  Test.le_sum m

/-- Free tap atop base bill, with other reads present. -/
def Gift (c : E.Chart) (v : E.Mode) (u : ℝ) (B X : Test (E.port v) E.Ω) :=
  ∀ T, B ≤ T → c.q v u (T + X) ≤ c.q v u T

namespace Gift
variable {B X Y : Test (E.port v) E.Ω}

lemma le (h : X ≤ B) : c.Gift v u B X :=
  fun _ t => c.mono _ _ (Test.add_le.mpr ⟨le_rfl,h.trans t⟩)

lemma up (h : c.Gift v u B X) (l : B ≤ Y) : c.Gift v u Y X :=
  fun _ t => h _ (l.trans t)

lemma down (h : c.Gift v u B X) (l : Y ≤ X) : c.Gift v u B Y :=
  fun _ t => (c.mono _ _ (add_le_add le_rfl l)).trans (h _ t)

lemma bind (h : c.Gift v u B X) (j : c.Gift v u (B+X) Y) : c.Gift v u B Y :=
  fun _ t => (c.mono _ _ (add_le_add Test.fst_le le_rfl)).trans
    ((j _ (add_le_add t le_rfl)).trans (h _ t))

lemma add (h : c.Gift v u B X) (j : c.Gift v u B Y) : c.Gift v u B (X+Y) := by
  intro T t
  rw [← add_assoc]
  exact (j _ (t.trans Test.fst_le)).trans (h _ t)

lemma sum {ι : Type*} {s : Finset ι} {X : ι → Test (E.port v) E.Ω}
    (h : ∀ i ∈ s, c.Gift v u B (X i)) :
    c.Gift v u B (∑ i ∈ s, X i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (le Test.nonneg) h

lemma uses {f : E.Ω → A} {b} (h : Uses d f)
    (k : ∀ p ∈ d, c.Gift v u B (.exact b p.sym)) :
    c.Gift v u B (.exact b f) :=
  (sum k).down (Test.exact_le.mpr fun _ _ j => h fun _ m => j.eq (Test.le_sum (T := fun p => Test.exact b p.sym) m))

lemma pad (g : c.Sound) {a} (m : Spot.key a ∈ c) {b}
    (arg : c.Gift v u B (.exact b a.arg))
    (res : c.Gift v u B (.exact b a.res)) : c.Gift v u B (.exact b a.pad) := by
  intro T t
  have h : c.q v u (T + .exact b a.arg + .exact b a.res + .exact b a.pad) ≤
      c.q v u (T + .exact b a.arg + .exact b a.res) := by
    unfold q
    simp only [Test.add_dil, Test.exact_dil, Test.add_pull, Test.exact_pull]
    exact div_le_div_of_nonneg_right
      ((g _ m).1.recover c (g _ m).2 m v _ _ _) E.Z_pos.le
  exact (c.mono _ _ (add_le_add (Test.fst_le.trans Test.fst_le) le_rfl)).trans
    (h.trans ((res _ (t.trans Test.fst_le)).trans (arg _ t)))

/-- At floor level, symbols of subchart readable from its leads. -/
lemma floorSpot (g : c.Sound) (gd : d.Sound) (sub : d ⊆ c) (hz : -w ≤ z)
    (v : E.Mode) (u) (p) (m : p ∈ d) :
    c.Gift v u (widen (d.lead w z)) (.exact (-w) p.sym) := by

  induction p using (measure (Spot.level (E := E))).wf.induction with
  | h p ih =>
    cases p with
    | root r => exact le (Test.widen_mono (part m w z))
    | key a =>
      change Gift _ _ _ _ (.exact _ a.pad)
      apply pad g (sub m) _ (le ((Test.exact_mono hz).trans (Test.widen_mono (part m w z))))
      let d' := d.filter fun p => p.level ≤ a.n
      have arg : Uses d' a.arg :=
        (gd _ m).2.level fun _ t l => Finset.mem_filter.mpr ⟨t,l⟩
      refine uses arg fun p m' => ?_
      obtain ⟨t,l⟩ := Finset.mem_filter.mp m'
      exact ih p (Nat.lt_succ_of_le l) t

end Gift

section
variable [DecidableEq E.Spot]

lemma insert_q_lead {p} (m : p ∉ c)
    (g : c.Sound) (g' : Sound (insert p c))
    (hw : 0 < w) (hz : -w ≤ z) (v : E.Mode)
    {T : Test (E.port v) E.Ω} (h : Scoped c T)
    (l : widen (c.lead w z) ≤ T) :
    q (insert p c) v (-(2*w)) (T + widen (p.lead w z)) =
      c.q v (-(2*w)) T + p.tax w z := by
  have lo : -(2*w) < -w := by linarith only [hw]
  have j := insert_q v m h lo.le
  cases p with
  | root r =>
    rw [show -w - -(2*w) = w by ring] at j
    exact j
  | key a =>
    let d : E.Chart := insert (.key a) c
    have m' : Spot.key a ∈ d := Finset.mem_insert_self ..
    have sub : c ⊆ d := Finset.subset_insert ..
    simp only [Spot.lead, Spot.tax, ← q_sub v (-(2*w)) sub h]
    change d.q v (-(2*w)) (T + .exact z a.res) = d.q v (-(2*w)) T + (z + 2*w)*a.e
    rw [← sub_neg_eq_add z]
    obtain ⟨leg,arg⟩ := g' a m'
    have cap : d.e a.res ≤ a.e :=
      mul_le_mul_of_nonneg_right (leg.capacity d arg m') (div_pos E.D_pos E.Z_pos).le
    apply d.saturated _ _ _ _ lo hz cap

    have u : Uses c a.arg := by
      refine arg.level fun p mp lp => ?_
      rcases Finset.mem_insert.mp mp with rfl | t
      · exact False.elim ((Nat.not_succ_le_self _) lp)
      · exact t
    have free : d.Gift v (-(2*w)) (T + .exact (-w) a.res) (.exact (-w) a.pad) :=
      Gift.pad g' m'
        ((Gift.uses u (Gift.floorSpot g' g sub hz v _)).up (l.trans Test.fst_le))
        (Gift.le Test.snd_le)
    rw [q_sub _ _ sub h]
    exact j.symm.le.trans ((d.mono _ _ (add_le_add Test.fst_le le_rfl)).trans (free _ le_rfl))

lemma insert_inc {p} (m : p ∉ c)
    (g : c.Sound) (g' : Sound (insert p c))
    (hw : 0 < w) (hz : -w ≤ z) (v : E.Mode)
    {T : Test (E.port v) E.Ω} (h : Scoped c T) :
    inc (insert p c) v w z T = c.inc v w z T := by
  unfold inc
  rw [show lead (insert p c) w z = p.lead w z + c.lead w z from Finset.sum_insert m,
    map_add, add_assoc, add_comm, insert_q_lead m g g' hw hz v
      ((Scoped.widen_iff.mpr (g.lead w z)).add h) Test.fst_le,
    tax, Finset.sum_insert m, tax]
  ring

end

lemma inc_sub (sub : c ⊆ d) (g : c.Sound) (k : d.Sound)
    (hw : 0 < w) (hz : -w ≤ z) (v : E.Mode)
    {T : Test (E.port v) E.Ω} (h : Scoped c T) :
    d.inc v w z T = c.inc v w z T := by
  classical
  induction c using (measure (fun c : E.Chart => d.card - c.card)).wf.induction with
  | h c ih =>
    by_cases l : d ⊆ c
    · rw [Finset.Subset.antisymm sub l]
    obtain ⟨p,m,min⟩ := (d \ c).exists_min_image Spot.level (Finset.sdiff_nonempty.mpr l)
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp m
    have s : c ⊆ insert p c := Finset.subset_insert ..
    have t := Finset.insert_subset m sub
    have ok : Sound (insert p c) := by
      intro a ma
      rcases Finset.mem_insert.mp ma with e | b
      · obtain rfl := e.symm
        refine ⟨(k _ m).1, (k _ m).2.level fun q mq lq => s ?_⟩
        by_contra n
        exact (Nat.not_succ_le_self _) ((min q (Finset.mem_sdiff.mpr ⟨mq,n⟩)).trans lq)
      · exact ⟨(g _ b).1, (g _ b).2.mono s⟩
    refine (ih _ ?_ t ok (h.mono s)).trans (insert_inc n g ok hw hz v h)
    have := Finset.card_le_card t
    show d.card - _ < d.card - _
    rw [Finset.card_insert_of_notMem n] at this ⊢
    omega

end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
