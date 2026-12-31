module

public import OAI.NumberTheory.Langlands.BLine.Avg
public import OAI.NumberTheory.Langlands.Study
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Interior amplification

The mean bill can only increase slightly on a sufficiently small
enlargement of the box. Conversely, a second cost dominated by
the bill plus epsilon on an interior collar enjoys the same bound
by the mean. We allow the cost to be defined by local continuous
expressions glued along a dense set.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine Set Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {S : Study K}
  {b : Box K} {V : Set (BLine K)} {m : K → ℝ} {ε : ℝ}

private lemma inner_star (e : S.Expandable b) {A : S.Star} (h : A.Covers b) :
    ∃ c : Box K, b.set ⊆ interior c.set ∧ A.Covers c := by
  let P (x : BLine K) := (A.proj x) A.base.outer.c < A.base.outer.r ∧
    ∀ d ∈ A.base.holes, d.r < (A.proj x) d.c
  have sub : b.set ⊆ interior {x | P x} := by
    intro x hx
    have k := A.continuous_proj.continuousAt (mem_interior_iff_mem_nhds.mp (h.1 hx))
    obtain ⟨l, r⟩ := h.2 x hx
    apply mem_interior_iff_mem_nhds.mpr
    exact (k.tendsto.eventually ((continuous_eval _).continuousAt.eventually
      (eventually_lt_nhds l))).and ((eventually_all_finset _).mpr fun d hd =>
        k.tendsto.eventually ((continuous_eval _).continuousAt.eventually
          (eventually_gt_nhds (r d hd))))
  obtain ⟨_, i, j⟩ := e _ (isOpen_interior.inter isOpen_interior) (subset_inter h.1 sub)
  exact ⟨_, j.1, i.trans inter_subset_left, fun _ hx => interior_subset (s := {x | P x}) (i hx).2⟩

variable [IsAlgClosed K]

lemma hall (e : S.Expandable b) (o : IsOpen V) (s : b.set ⊆ V)
    (p : WPSHOn V m) (he : 0 < ε) :
    ∃ (A : S.Star) (c : Box K), A.dom.set ⊆ V ∧ A.Covers c ∧
      b.set ⊆ interior c.set ∧
      ∀ x ∈ b.set, A.dom.avg (extend m) x ≤ b.avg (extend m) x + ε := by
  let f := b.interp (extend m)
  let U := interior {y | HarmAt y f ∧ extend m y ≤ extend f y + ε}
  have bu : b.set ⊆ U := by
    intro x hx
    have h : HarmAt x f := b.harmOn_interp _ x hx
    have t : extend m x < extend f x + ε :=
      ((p.mono s).extend_le_sum hx).trans_lt (by
        unfold f
        rw [b.extend_interp _ hx]
        exact lt_add_of_pos_right _ he)
    obtain ⟨c, ct, ct'⟩ := exists_between t
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h.eventually, (p x (s hx)).upper _ ct,
      (h.continuousAt.add continuousAt_const).tendsto.eventually (eventually_gt_nhds ct')]
      with y hy l u using ⟨hy, le_of_lt (lt_trans l u)⟩
  obtain ⟨A, sub, cov⟩ := e _ (o.inter isOpen_interior) (subset_inter s bu)
  obtain ⟨c, bc, covers⟩ := inner_star e cov
  refine ⟨A, c, sub.trans inter_subset_left, covers, bc, fun x hx => ?_⟩
  have ax := interior_subset (cov.1 hx)
  have k : HarmOn A.dom.set f := fun _ hy => (interior_subset (sub hy).2).1
  calc
    _ ≤ A.dom.avg (fun y => extend f y + ε) x := A.dom.avg_le ax
      fun _ hy => (interior_subset (sub (A.dom.bd_subset hy)).2).2
    _ = _ := by
      rw [A.dom.avg_add, A.dom.avg_const ax]
      exact congrArg (· + ε) ((k.extend_eq_sum ax).symm.trans (b.extend_interp _ hx))

variable [CompleteSpace K]

/-- The extra cost need only be glued on a dense set of spots,
and bounded on spots in the collar. -/
lemma collar (bill : WPSHOn b.set m)
    {spots : Set K} (dense : pt ⁻¹' (interior b.set) ⊆ closure spots)
    (q : K → ℝ)
    (localize : ∀ y ∈ interior b.set, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ interior b.set ∧
      ∃ g, (∀ z, pt z ∈ V → ContinuousAt g z) ∧
        WPSHOn V (fun z => m z + g z) ∧
        ∀ z ∈ spots, pt z ∈ V → q z = g z)
    (o : IsOpen V) (bd : (↑b.bd : Set _) ⊆ V)
    (edge : ∀ z ∈ spots, pt z ∈ V → q z ≤ ε)
    (x : K) (xs : x ∈ spots) (hx : pt x ∈ interior b.set) :
    m x + q x ≤ b.avg (extend m) (pt x) + ε := by
  classical
  let r z := limUnder (𝓝[spots] z) q
  have nb z (hz : pt z ∈ interior b.set) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense hz)
  have chart {U : Set (BLine K)} {g : K → ℝ}
      (u : IsOpen U) (ct : ∀ z, pt z ∈ U → ContinuousAt g z)
      (k : ∀ z ∈ spots, pt z ∈ U → q z = g z)
      (z) (hz : pt z ∈ U) :
      Tendsto q (𝓝[spots] z) (𝓝 (g z)) := by
    refine ((ct z hz).continuousWithinAt (s := spots)).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin, continuous_pt.continuousWithinAt
      (u.mem_nhds hz)] with w ws hw using (k w ws hw).symm
  let f z := if pt z ∈ interior b.set then max (m z + ε) (m z + r z) else m z + ε
  have md {y} (hy : y ∈ V) : (fun z => m z + ε) =ᶠ[y.cn] f := by
    filter_upwards [(tendsto_pt_cn y).eventually (o.eventually_mem hy)] with z hzv
    unfold f
    split
    next hz =>
      have := nb z hz
      obtain ⟨_, u, zu, _, _, ct, _, k⟩ := localize _ hz
      have h := chart u ct k z zu
      rw [show r z = _ from h.limUnder_eq]
      symm
      refine max_eq_left (add_le_add le_rfl (le_of_tendsto h ?_))
      filter_upwards [self_mem_nhdsWithin, continuous_pt.continuousWithinAt
        (o.mem_nhds hzv)] with w ws wv using edge w ws wv
    · rfl
  have wp : WPSHOn b.set f := by
    intro y hy
    have h := bill.add (wpshOn_const ε) y hy
    by_cases yb : y ∈ b.bd
    · exact h.congr (md (bd yb))
    have yi : y ∈ interior b.set := by rw [b.interior_set]; exact ⟨hy, yb⟩
    obtain ⟨_, u, yu, sub, _, ct, pos, k⟩ := localize _ yi
    refine (h.max (pos y yu)).congr ?_
    filter_upwards [(tendsto_pt_cn y).eventually (u.eventually_mem yu)] with z zu
    have := nb z (sub zu)
    unfold f
    rw [ite_eq_left (sub zu), show r z = _ from (chart u ct k z zu).limUnder_eq]
  calc
    _ ≤ extend f (pt x) := by
      have := nb x hx
      obtain ⟨_, u, xu, _, _, ct, _, k⟩ := localize _ hx
      rw [(wp _ (interior_subset hx)).extend_pt, k x xs xu]
      unfold f
      rw [ite_eq_left hx, show r x = _ from (chart u ct k x xu).limUnder_eq]
      exact le_max_right ..
    _ ≤ b.avg (extend f) (pt x) := wp.extend_le_sum (interior_subset hx)
    _ = b.avg (fun y => extend m y + ε) (pt x) := by
      refine b.avg_congr (fun y hy => ?_)
      rw [extend_congr (md (bd hy)).symm,
        (bill y (b.bd_subset hy)).extend_add (wpshAt_const ε), extend_const]
    _ = _ := by rw [b.avg_add, b.avg_const (interior_subset hx)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
