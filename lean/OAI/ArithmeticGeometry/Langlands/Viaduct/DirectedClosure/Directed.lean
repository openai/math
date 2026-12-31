module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Directed union of stages

Subsystems given as invariants under closed normal subgroups, inside
a complete system with compact action. Suppose they are directed by
inclusion; we don't need that chosen groups are themselves directed by
reverse inclusion. Then the closure of their union is again such a
subsystem. We'll apply this to levels.

We isolate the only averaging input as a hypothesis: if a cut moves
little under a closed normal subgroup then it is close to an invariant cut.
-/

public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.DirectedClosure

open NumberTheory.Langlands

open Set

variable {W : Ac} [Tensor W] {H : WireSys W} {K : Type*} [Group K]
  (a : H.SubRightAct K)

-- Pointwise stabilizer of all translates
private def canon (U : H.Sub) : Subgroup K where
  carrier := {k | ∀ ⦃X⦄ (x : a.sub.sys.pred X), U.mem (a.sub.incl x) → ∀ g,
    a.action.act k (a.action.act g x) = a.action.act g x}
  one_mem' _ _ _ _ := a.action.act_one_app _
  mul_mem' hp hq _ x hx g := by rw [a.action.act_mul_app, hp x hx g, hq x hx g]
  inv_mem' hp _ x hx g := by
    nth_rw 1 [← hp x hx g]
    rw [a.action.act_inv_act]

private theorem canon_anti : Antitone (canon a) :=
  fun _ _ h _ hk _ x hx => hk x (h hx)

private theorem normal (U : H.Sub) : (canon a U).Normal := by
  constructor
  intro k hk h X x hx g
  rw [a.action.act_mul_app, a.action.act_mul_app, ← a.action.act_mul_app g h, hk x hx,
    a.action.act_mul_app, a.action.act_inv_act]

private theorem le_canon (N : Subgroup K) (hN : N.Normal) :
    N ≤ canon a (a.fix N) := by
  intro k hk X x hx g
  have e := (a.mem_fix.mp hx).2 _ (hN.conj_mem _ hk g)
  rw [a.eval_incl, a.action.act_mul_app, a.action.act_mul_app] at e
  simpa only [a.action.act_act_inv] using congrArg (a.action.act g).app (a.sub.incl.injective e)

private theorem fix_canon (U : H.Sub) (h : U ≤ a.sub) : U ≤ a.fix (canon a U) := by
  intro X x hx
  refine a.mem_fix.mpr ⟨h hx, fun k hk => ?_⟩
  have e := hk (X := X) ⟨x, h hx⟩ hx 1
  erw [a.action.act_one_app] at e
  rw [a.eval_of_mem k (h hx), e]
  rfl

variable [TopologicalSpace K] {a}

private theorem closed (ha : a.IsContinuous) (U : H.Sub) :
    IsClosed (canon a U : Set K) := by
  change IsClosed {k | ∀ _ _ _ _, _}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (ha _) continuous_const

omit [TopologicalSpace K] in
private theorem in_fix (N : Set K) {X} (x : a.sub.sys.pred X) :
    (a.fix N).mem (a.sub.incl x) ↔ ∀ k ∈ N, a.action.act k x = x := by
  simp only [WireSys.SubRightAct.mem_fix, a.eval_incl, a.sub.incl_mem, true_and,
    a.sub.incl.injective.eq_iff]

omit [TopologicalSpace K] in
private theorem closed_fix [a.sub.sys.Complete] (N : Set K) {X} :
    IsClosed {x : H.pred X | (a.fix N).mem x} := by
  let s := {x : a.sub.sys.pred X | ∀ k ∈ N, a.action.act k x = x}
  have hs : IsClosed s := by
    simp only [s, ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (isometry_iff_dist_eq.mpr (a.action.act k).dist_app).continuous continuous_id
  have e : {x : H.pred X | (a.fix N).mem x} = a.sub.incl.app '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, a.fix_le _ hx⟩, (in_fix _ _).mp hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (in_fix _ _).mpr hx
  rw [e]
  exact (isometry_iff_dist_eq.mpr a.sub.incl.dist_app).isClosedEmbedding.isClosedMap _ hs

/-- Closure theorem; the given modulus of averaging may depend on the cut. -/
theorem stage [CompactSpace K] [a.sub.sys.Complete] (ha : a.IsContinuous)
    (hav : ∀ {X} (x : a.sub.sys.pred X) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ N : Subgroup K, N.Normal → IsClosed (N : Set K) →
      (∀ k ∈ N, dist x (a.action.act k x) ≤ δ) →
      ∃ y, dist x y < ε ∧ ∀ k ∈ N, a.action.act k y = y)
    (s : Set H.Sub) (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s)
    (hst : ∀ U ∈ s, ∃ N : Subgroup K, N.Normal ∧ IsClosed (N : Set K) ∧ U = a.fix N) :
    ∃ N : Subgroup K, N.Normal ∧ IsClosed (N : Set K) ∧
      ∀ {X} (x : H.pred X), (a.fix N).mem x ↔ x ∈ closure {y | ∃ U ∈ s, U.mem y} := by
  let N := ⨅ i : s, canon a i.val
  have norm : N.Normal := by
    constructor
    intro n hn g
    refine Subgroup.mem_iInf.mpr fun i => ?_
    exact (normal a _).conj_mem n (Subgroup.mem_iInf.mp hn i) g
  have hcl : IsClosed (N : Set K) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i => closed ha _
  refine ⟨N, norm, hcl, ?_⟩
  have := hs.to_subtype
  intro X x
  constructor
  · intro hx
    obtain ⟨x, rfl⟩ : ∃ x' : a.sub.sys.pred X, a.sub.incl x' = x := ⟨⟨_, a.fix_le _ hx⟩, rfl⟩
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hav'⟩ := hav x ε hε
    let t := {k | δ ≤ dist x (a.action.act k x)}
    have ht : IsCompact t :=
      (isClosed_le continuous_const (continuous_const.dist (ha x))).isCompact
    have hd' : Directed (· ⊇ ·) (fun i : s => (canon a i.val : Set K)) := by
      intro i j
      obtain ⟨U, hU, hi, hj⟩ := hd _ i.property _ j.property
      exact ⟨⟨U, hU⟩, canon_anti a hi, canon_anti a hj⟩
    have he : Disjoint t (⋂ i : s, (canon a i.val : Set K)) := by
      rw [← Subgroup.coe_iInf]
      refine Set.disjoint_left.mpr fun k hkt hk => ?_
      have h : δ ≤ dist x (a.action.act k x) := hkt
      rw [(in_fix _ x).mp hx _ hk, dist_self] at h
      exact hδ.not_ge h
    obtain ⟨⟨U, hU⟩, he⟩ :=
      ht.elim_directed_family_closed _ (fun _ => closed ha _) he hd'
    have small (k) (hk : k ∈ canon a U) : dist x (a.action.act k x) ≤ δ :=
      le_of_not_ge fun hk' => Set.disjoint_left.mp he hk' hk
    obtain ⟨y, h, hy⟩ := hav' _ (normal a U) (closed ha U) small
    refine ⟨a.sub.incl y, ⟨U, hU, ?_⟩, by rwa [a.sub.incl.dist_app]⟩
    obtain ⟨M, hM, _, rfl⟩ := hst U hU
    exact (in_fix _ y).mpr fun k hk => hy k (le_canon a M hM hk)
  · have sub : {y : H.pred X | ∃ U ∈ s, U.mem y} ⊆ {y | (a.fix N).mem y} := by
      rintro y ⟨U, hU, hy⟩
      have h : U ≤ a.sub := by
        obtain ⟨M, _, _, rfl⟩ := hst U hU
        apply a.fix_le
      have e := a.mem_fix.mp (fix_canon a U h hy)
      have hn : N ≤ canon a U := iInf_le (fun i : s => canon a i.val) ⟨U, hU⟩
      exact a.mem_fix.mpr ⟨e.1, fun g hg => e.2 g (hn hg)⟩
    exact fun hx => closure_minimal sub (closed_fix _) hx

end OAI.ArithmeticGeometry.Langlands.Viaduct.DirectedClosure
