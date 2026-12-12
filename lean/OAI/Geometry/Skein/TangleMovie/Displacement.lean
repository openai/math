import OAI.Geometry.Skein.ArityExtension.ProductCompatibility

/-!
A local translation moves a sufficiently small input ball into a prescribed half-space while fixing
a disjoint compact set.
-/

namespace OAI.Geometry.Skein.TangleMovie

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
open Skein SeparatingCut

namespace Displacement

open ArityExtension DiskReading

def FixesNear (d : DiskIsotopy) (C : Set AmbientSpace) : Prop :=
  ∀ x ∈ C, d.diffeo =ᶠ[𝓝 x] (id : AmbientSpace → AmbientSpace)

def comp (c d : DiskIsotopy) : DiskIsotopy where
  diffeo := c.diffeo.trans d.diffeo
  oriented := preservesOrientation_trans _ _ c.oriented d.oriented
  isotopy := c.isotopy.comp d.isotopy
  supported x hx := by
    filter_upwards [c.supported x hx, d.supported x hx] with y hy hy'
    intro t
    exact (congrArg (d.isotopy.step t) (hy t)).trans (hy' t)

lemma FixesNear.comp {c d : DiskIsotopy} {C : Set AmbientSpace} (p : FixesNear c C)
    (r : FixesNear d C) :
    FixesNear (comp c d) C := by
  intro x hx; filter_upwards [p x hx, r x hx] with _ hy hy'
  exact (congrArg _ hy).trans hy'

open CompactIsotopy

private abbrev halfBall := Metric.closedBall (0 : AmbientSpace) (1/2)

private lemma exists_local_translation (u : AmbientSpace) {E C : Set AmbientSpace} (hc : IsClosed C)
    (he : IsClosed E)
    (hi : E ⊆ halfBall) (g : Disjoint E C) :
    ∃ s : ℝ, 0 < s ∧ ∃ d : DiskIsotopy, FixesNear d C ∧
      (∀ x ∈ E, d.diffeo x = x + s • u) ∧
      ∀ x, ∃ a : ℝ, 0 ≤ a ∧ d.diffeo x = x + a • u := by
  let U := Metric.ball (0 : AmbientSpace) (2/3)
  obtain ⟨ρ, l, o, f, z⟩ := Manifold.exists_smooth_cutoff (𝓡 4) (s := Uᶜ ∪ C)
    (Metric.isOpen_ball.isClosed_compl.union hc) he
    (disjoint_union_left.2 ⟨disjoint_compl_left_iff.2 (hi.trans
      (show halfBall ⊆ U from Metric.closedBall_subset_ball (by norm_num))),g.symm⟩)
  let a := fun x : ℝ × AmbientSpace => x.2 + (x.1*ρ x.2) • u
  have m : ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ a :=
    contMDiff_snd.add
      ((contMDiff_fst.mul (l.comp contMDiff_snd)).smul contMDiff_const)
  obtain ⟨s, hs, t, p, q, r⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s
      from self_mem_nhdsWithin).and
    ((SmallDeformation.realize (t := 0) (isCompact_closedBall (0 : AmbientSpace) (2/3))
      (fun _ => Eventually.of_forall m) (by simp [a])
      (fun s x hx => show x + (s*ρ x) • u = x by
        rw [(f _ (Or.inl (mt (fun i => Metric.ball_subset_closedBall i) hx))).self_of_nhds]
        simp)).filter_mono nhdsWithin_le_nhds)).exists
  let d : DiskIsotopy := {
    diffeo := t, oriented := p.oriented ℬ
    isotopy := p
    supported x w := Eventually.mono
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (mt (fun i => Metric.closedBall_subset_ball
          (by norm_num : (2:ℝ)/3 < 1) i) w)) fun _ i _ => q _ _ i }
  have k (x) : d.diffeo x = x + (s*ρ x) • u := by
    show t x = _
    rw [← p.ends, r]
    simp [a]
  refine ⟨s,hs,d,fun x w => ?_,fun x w => by rw [k,(z x w).self_of_nhds,mul_one],
    fun x => ⟨_, mul_nonneg hs.le (o x).1, k x⟩⟩
  filter_upwards [f x (Or.inr w)] with y i
  simp [k, i]

lemma eventually_on_ball {P : AmbientSpace → Prop} (hp : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ t in atBot, ∀ x ∈ (roundPort t).body, P x := by
  obtain ⟨ε, e, f⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [Real.tendsto_exp_atBot.eventually (gt_mem_nhds e)] with t p
  rw [body_roundPort]
  exact fun _ i => f (Metric.closedBall_subset_ball p i)

private lemma eventually_translation_bounds {q : Normal} (u : AmbientSpace) :
    ∀ᶠ t in atBot, (∀ x ∈ (roundPort t).body, q x ≤ 1) ∧
      ∀ x ∈ (roundPort t).body, ∀ a : ℝ, 0 ≤ a → a ≤ q x →
        x + a • u ∈ halfBall := by
  have h := eventually_on_ball (Eventually.mono
    ((q.continuous.continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simp : q 0 < 1)))
    fun _ i => (show q _ < 1 from i).le)
  refine h.and (eventually_on_ball ?_)
  let r : AmbientSpace → ℝ := fun x => ‖x‖ + q x * ‖u‖
  have m : Continuous r := continuous_norm.add (q.continuous.mul continuous_const)
  filter_upwards [m.continuousAt.eventually (gt_mem_nhds
    (by simp [r] : r 0 < 1/2))] with x g
  intro a d l
  apply mem_closedBall_zero_iff.mpr
  refine (norm_add_le x _).trans ((add_le_add le_rfl ?_).trans (show r x ≤ _ from g.le))
  rw [norm_smul, Real.norm_of_nonneg d]
  exact mul_le_mul_of_nonneg_right l (norm_nonneg _)

theorem exists_halfSpace_displacement {q : Normal} (n : q ≠ 0) :
    ∀ᶠ t in atBot, ∀ C : Set AmbientSpace, IsCompact C → (∀ x ∈ C, q x < 0) →
      ∃ d : DiskIsotopy, (∀ x, q (d.diffeo x) ≤ q x) ∧ FixesNear d C ∧
        ∀ x ∈ (roundPort t).body, q (d.diffeo x) < 0 := by
  obtain ⟨u, m⟩ : ∃ u, q u = -1 := by
    obtain ⟨v, _, h⟩ := halfDisk_nonempty q n
    use (-1 / q v) • v
    rw [map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ (ne_of_lt (show q v < 0 from h))]
  filter_upwards [eventually_translation_bounds (q := q) u] with t hz
  intro C hc w
  let E := halfBall ∩ {x | 0 ≤ q x}
  obtain ⟨s, l, d, r, b, p⟩ := exists_local_translation u hc.isClosed (E := E)
    (Metric.isClosed_closedBall.inter (isClosed_le continuous_const q.continuous))
    inter_subset_left
    (Set.disjoint_left.mpr fun _ m i => not_lt_of_ge m.2 (w _ i))
  have ld (x) : q (d.diffeo x) ≤ q x := by
    obtain ⟨a, h, k⟩ := p x
    rw [k, map_add, map_smul, m, smul_eq_mul]
    linarith
  have replay (k : ℕ) : ∃ c : DiskIsotopy, (∀ x, q (c.diffeo x) ≤ q x) ∧ FixesNear c C ∧
      ∀ x ∈ (roundPort t).body, 0 ≤ q (c.diffeo x) → c.diffeo x = x + (k*s) • u := by
    induction k with
    | zero =>
      exact ⟨.refl, fun _ => le_rfl, fun _ _ => EventuallyEq.rfl, fun x _ _ =>
        show x = _ by simp⟩
    | succ k ih =>
      obtain ⟨c, e, f, a⟩ := ih
      refine ⟨comp c d, fun x => (ld (c.diffeo x)).trans (e x), FixesNear.comp f r, fun x h i => ?_⟩
      change d.diffeo (c.diffeo x) = _
      have j : 0 ≤ q (c.diffeo x) := le_trans i (ld _)
      have lim : (k : ℝ)*s ≤ q x := by
        rw [a x h j, map_add, map_smul, m, smul_eq_mul] at j
        linarith
      have near : c.diffeo x ∈ halfBall :=
        (congrArg _ (a x h j)).symm.mp (hz.2 x h _ (by positivity) lim)
      rw [b _ ⟨near, j⟩, a x h j, Nat.cast_succ, add_mul, one_mul, add_smul, add_assoc]
  obtain ⟨N, i⟩ := exists_nat_gt (1/s)
  obtain ⟨c, e, f, a⟩ := replay N
  refine ⟨c, e, f, fun x h => not_le.mp (fun j => ?_)⟩
  rw [a x h j, map_add, map_smul, m, smul_eq_mul] at j
  linarith [(div_lt_iff₀ l).mp i, hz.1 x h]

theorem exists_sector_displacement {q r : Normal} {u : AmbientSpace} (n : q u < 0) (m : r u < 0) :
    ∃ d : DiskIsotopy, (∀ x, q (d.diffeo x) ≤ q x) ∧ (∀ x, r (d.diffeo x) ≤ r x) ∧
      ∀ᶠ t in atBot, ∀ x ∈ (roundPort t).body, q (d.diffeo x) < 0 ∧ r (d.diffeo x) < 0 := by
  obtain ⟨s, h, d, _, b, p⟩ := exists_local_translation u isClosed_empty (E := {0})
    isClosed_singleton (by simp [halfBall]) (disjoint_bot_right)
  have l (k : Normal) (i : k u < 0) (x : AmbientSpace) : k (d.diffeo x) ≤ k x := by
    obtain ⟨a, a_nonneg, w⟩ := p x
    rw [w, map_add, map_smul, smul_eq_mul]
    exact add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos a_nonneg i.le)
  have e (k : Normal) (i : k u < 0) : ∀ᶠ x in 𝓝 0, k (d.diffeo x) < 0 :=
    (k.continuous.comp d.diffeo.continuous).continuousAt.eventually
      (gt_mem_nhds (by
        rw [b _ rfl, zero_add, map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg h i
        : k (d.diffeo 0) < 0))
  exact ⟨d, l _ n, l _ m, eventually_on_ball ((e _ n).and (e _ m))⟩

end Displacement

end

end OAI.Geometry.Skein.TangleMovie
