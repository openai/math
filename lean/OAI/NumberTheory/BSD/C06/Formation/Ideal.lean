module

public import OAI.NumberTheory.BSD.C06.Forge.TestDef
public import OAI.NumberTheory.BSD.C06.Frame.Good
public import OAI.NumberTheory.BSD.C06.Frame.Slots
import OAI.NumberTheory.BSD.C06.Frame.Widths
import OAI.NumberTheory.BSD.C06.Poly.Change
import OAI.NumberTheory.BSD.AG.Widths.Rename

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06

open EP

variable {s : Scope} {f : Axis → Axis} {a b : Edge}

lemma testPair_rename (r : Renames s f) (ha : a.scope ⊆ s) (hb : b.scope ⊆ s) (P : EP.Poly) :
    testPair a b (EP.pre (graphW s f) P) = testPair (a.rename f) (b.rename f) P := by
  rw [testPair_apply, ← Op.subst_apply_zero r.realSubst, testPair_apply, map_mul,
    Op.subst_e_star r.realSubst r.star_realSubst, Op.subst_e_star r.realSubst r.star_realSubst,
    Edge.rename_a (r.mono ha), Edge.rename_b (r.mono ha),
    Edge.rename_a (r.mono hb), Edge.rename_b (r.mono hb),
    Axis.row_vecMul_graph _ (ha a.a_mem), Axis.row_vecMul_graph _ (ha a.b_mem),
    Axis.row_vecMul_graph _ (hb b.a_mem), Axis.row_vecMul_graph _ (hb b.b_mem)]

lemma testPair_congr (ha : a.scope ⊆ s) (hb : b.scope ⊆ s) {P Q : EP.Poly}
    (h : ∀ W : Width, W.In s → P W = Q W) :
    testPair a b P = testPair a b Q := by
  have r := Renames.id s
  have hc : pre (graphW s id) P = pre (graphW s id) Q := by
    ext W
    rw [pre_star r.realSubst r.star_realSubst, pre_star r.realSubst r.star_realSubst]
    apply h
    simpa only [Finset.image_id] using (graphW_cols s id).pullW (W := W)
  have he := congrArg (testPair a b) hc
  rwa [testPair_rename r ha hb, testPair_rename r ha hb, Edge.rename_id, Edge.rename_id] at he

lemma testPhase_rename (r : Renames s f) (ha : a.scope ⊆ s) (hb : b.scope ⊆ s) (P : EP.Poly) :
    testPhase a b (EP.pre (graphW s f) P) = testPhase (a.rename f) (b.rename f) P := by
  rw [testPhase_apply, ← Op.subst_apply_zero r.realSubst, testPhase_apply, map_mul,
    Op.subst_e_star r.realSubst r.star_realSubst, Op.subst_e_star r.realSubst r.star_realSubst,
    Edge.rename_a (r.mono ha), Edge.rename_b (r.mono ha),
    Edge.rename_a (r.mono hb), Edge.rename_b (r.mono hb),
    FMat.smul_vecMul, FMat.smul_vecMul,
    Axis.row_vecMul_graph _ (ha a.a_mem), Axis.row_vecMul_graph _ (ha a.b_mem),
    Axis.row_vecMul_graph _ (hb b.a_mem), Axis.row_vecMul_graph _ (hb b.b_mem)]

lemma testPhase_congr (ha : a.scope ⊆ s) (hb : b.scope ⊆ s) {P Q : EP.Poly}
    (h : ∀ W : Width, W.In s → P W = Q W) :
    testPhase a b P = testPhase a b Q := by
  have r := Renames.id s
  have hc : pre (graphW s id) P = pre (graphW s id) Q := by
    ext W
    rw [pre_star r.realSubst r.star_realSubst, pre_star r.realSubst r.star_realSubst]
    apply h
    simpa only [Finset.image_id] using (graphW_cols s id).pullW (W := W)
  have he := congrArg (testPhase a b) hc
  rwa [testPhase_rename r ha hb, testPhase_rename r ha hb, Edge.rename_id, Edge.rename_id] at he

namespace Frame.FormationProof

open Pattern

structure Score (r m : ℝ) (a b : Edge) (P : EP.Poly) : Prop where
  pair : testPair a b P = m
  phase : a.a.color = .M → testPhase a b P ≤ m * r

lemma Score.congr {r m : ℝ} {P Q : EP.Poly} (hp : Score r m a b P)
    (ha : a.scope ⊆ s) (hb : b.scope ⊆ s)
    (h : ∀ W : Width, W.In s → Q W = P W) : Score r m a b Q where
  pair := (testPair_congr ha hb h).trans hp.pair
  phase c := (testPhase_congr ha hb h).le.trans (hp.phase c)

abbrev atDefault (u : Pattern Unit) (P : EP.Poly) : EP.Poly := shift (dflt u.scope) • P

structure Ideal (r : ℝ) (u : Pattern Unit) (m : ℝ) (P : EP.Poly) : Prop where
  diag (x : Axis → ℝ) : P (diagW u.scope x) = m * diagVal u x
  score {a b : Edge} : a ∈ u.bare → b ∈ u.bare → a ≠ b → a.a.color = b.a.color →
    Score r m a b (atDefault u P)

variable {r m n : ℝ} {u v : Pattern Unit} {P Q : EP.Poly}

lemma Ideal.dflt_val (h : Ideal r u m P) : P (dflt u.scope) = m :=
  (h.diag (fun _ => 1/2)).trans (by rw [diagVal_half, mul_one])

/-- Extend a diagonal through a placement by setting outside edges to default. -/
private lemma diagonal_place (hf : Renames u.scope f) (hle : u.rename f ≤ v)
    (x : Axis → ℝ) :
    ∃ y : Axis → ℝ,
      dflt v.scope + pullW (graphW u.scope f) (diagW u.scope x - dflt u.scope) =
        diagW v.scope y ∧
      diagVal u x = diagVal v y := by
  classical
  let p := u.rename f
  let q := v \ p
  have pq : p ∪ q = v := union_sdiff hle
  have d : Disjoint p.scope q.scope := disjoint_sdiff hle
  have scope : p.scope = u.scope.image f := scope_rename hf
  let y (j : Axis) : ℝ := if j ∈ p.scope then x (Function.invFunOn f u.scope j) else 1/2
  have ey : Set.EqOn x (y ∘ f) ↑u.scope := by
    intro i hi
    have : f i ∈ p.scope := scope ▸ Finset.mem_image_of_mem f hi
    simp only [Function.comp_apply, y, ite_eq_left this, hf.inj.leftInvOn_invFunOn hi]
  have cy : Set.EqOn y (fun _ => 1/2) ↑q.scope :=
    fun _ hj => ite_eq_right (Finset.disjoint_right.mp d hj)
  refine ⟨y, ?_, ?_⟩
  · change _ + renameW u.scope f _ = _
    rw [← pq, scope_union d, dflt_union d, diagW_union d,
        diagW_congr cy, diagW_congr ey, renameW_sub, renameW_diag hf,
        renameW_dflt hf, ← scope]
    change _ = _ + dflt q.scope
    abel
  · rw [← pq, diagVal_union d, diagVal_congr q cy, diagVal_half,
        mul_one, diagVal_congr u ey]
    exact (diagVal_rename hf y).symm

lemma Ideal.place (h : Ideal r v m P) (hf : Renames u.scope f)
    (hle : u.rename f ≤ v)
    (eq : ∀ W : Width, W.In u.scope →
      Q (dflt u.scope + W) = P (dflt v.scope + pullW (graphW u.scope f) W)) :
    Ideal r u m Q where
  diag x := by
    obtain ⟨y, hy, val⟩ := diagonal_place hf hle x
    have he := eq _ ((diagW_in _ x).sub (dflt_in _))
    rw [add_sub_cancel, hy, h.diag] at he
    rwa [val]
  score {a b} ha hb ne e := by
    have ha' := bare_mono hle (renamed_mem hf ha)
    have hb' := bare_mono hle (renamed_mem hf hb)
    have sa := bare_scope ha
    have sb := bare_scope hb
    have ca := Edge.rename_color (hf.mono sa)
    have cb := Edge.rename_color (hf.mono sb)
    have sc := h.score ha' hb' (fun hh => ne (injOn_bare hf ha hb hh)) (by rw [ca, cb, e])
    have sp : Score r m a b (pre (graphW u.scope f) (atDefault v P)) := by
      constructor
      · rw [testPair_rename hf sa sb]
        exact sc.pair
      · intro c
        rw [testPhase_rename hf sa sb]
        exact sc.phase (ca.trans c)
    refine sp.congr sa sb ?_
    intro W hw
    rw [pre_star hf.realSubst hf.star_realSubst, atDefault, atDefault,
      shift_apply, shift_apply, eq W hw]

private lemma split_score {R : EP.Poly} (h : Ideal r u 1 P) (k : Ideal r v 1 Q)
    (d : Disjoint u.scope v.scope)
    (sp : EP.Split u.scope v.scope R P Q)
    (ha : a ∈ u.bare) (hb : b ∈ u.bare) (ne : a ≠ b) (e : a.a.color = b.a.color) :
    Score r 1 a b (atDefault (u ∪ v) R) := by
  refine (h.score ha hb ne e).congr (bare_scope ha) (bare_scope hb) ?_
  intro W hw
  rw [atDefault, atDefault, shift_apply, shift_apply, scope_union d,
      dflt_union d, add_right_comm,
      sp ((dflt_in _).add hw) (dflt_in _), k.dflt_val, mul_one]

lemma Ideal.union {R : EP.Poly} (h : Ideal r u 1 P) (k : Ideal r v 1 Q)
    (d : Disjoint u.scope v.scope)
    (apart : ∀ a ∈ u.bare, ∀ b ∈ v.bare, a.a.color ≠ b.a.color)
    (sp : EP.Split u.scope v.scope R P Q) :
    Ideal r (u ∪ v) 1 R where
  diag x := by
    rw [scope_union d, diagW_union d, diagVal_union d,
      sp (diagW_in ..) (diagW_in ..), h.diag, k.diag, one_mul, one_mul, one_mul]
  score {a b} ha hb ne e := by
    rw [bare_union d, Finset.mem_union] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact split_score h k d sp ha hb ne e
    · exact (apart _ ha _ hb e).elim
    · exact (apart _ hb _ ha e.symm).elim
    rw [Pattern.union_comm]
    exact split_score k h d.symm sp.symm ha hb ne e

lemma Ideal.add (h : Ideal r u m P) (k : Ideal r u n Q) :
    Ideal r u (m + n) (P + Q) where
  diag x := by rw [Poly.add_apply, h.diag, k.diag, add_mul]
  score {a b} ha hb ne e := by
    have hp := h.score ha hb ne e
    have hq := k.score ha hb ne e
    rw [show atDefault u (P + Q) = atDefault u P + atDefault u Q from smul_add ..]
    constructor
    · rw [map_add, hp.pair, hq.pair]
    · intro c
      rw [map_add, add_mul]
      exact add_le_add (hp.phase c) (hq.phase c)

lemma Ideal.scale (h : Ideal r u m P) {t : ℝ} (ht : 0 ≤ t) :
    Ideal r u (t * m) (t • P) where
  diag x := by rw [Poly.smul_apply, h.diag, mul_assoc]
  score {a b} ha hb ne e := by
    have hp := h.score ha hb ne e
    rw [show atDefault u (t • P) = t • atDefault u P from smul_comm ..]
    constructor
    · rw [map_smul, smul_eq_mul, hp.pair]
    · intro c
      rw [map_smul, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp.phase c) ht

lemma Ideal.zero : Ideal r u 0 0 where
  diag x := by rw [zero_mul, Poly.zero_apply]
  score _ _ _ _ := by constructor <;> simp [atDefault]

lemma Ideal.sum {ι : Type*} {s : Finset ι} {p : ι → EP.Poly} {mass : ι → ℝ}
    (h : ∀ i ∈ s, Ideal r u (mass i) (p i)) :
    Ideal r u (∑ i ∈ s, mass i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun j hj => h j (by simp [hj])))

open Filter Topology

lemma Ideal.limit {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → EP.Poly}
    (h : ∀ᶠ i in l, Ideal r u m (p i))
    (hp : Tendsto p l (𝓝 P)) :
    Ideal r u m P where
  diag x :=
    tendsto_nhds_unique_of_eventuallyEq
      ((Poly.continuous_eval _).continuousAt.tendsto.comp hp)
      tendsto_const_nhds (h.mono fun _ k => k.diag x)
  score {a b} ha hb ne e := by
    have ct : Continuous (atDefault u) := (shift _).act.continuous
    have hf := ct.continuousAt.tendsto.comp hp
    constructor
    · exact tendsto_nhds_unique_of_eventuallyEq
        ((testPair _ _).continuous.continuousAt.tendsto.comp hf)
        tendsto_const_nhds (h.mono fun _ k => (k.score ha hb ne e).pair)
    · intro c
      exact le_of_tendsto ((testPhase _ _).continuous.continuousAt.tendsto.comp hf)
        (h.mono fun _ k => (k.score ha hb ne e).phase c)

end Frame.FormationProof
end OAI.NumberTheory.BSD.C06
