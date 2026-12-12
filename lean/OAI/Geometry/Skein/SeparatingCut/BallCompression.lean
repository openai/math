import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy

/-!
A radial contraction compresses an input ball by an isotopy supported away from a prescribed closed
obstacle.
-/

/-! ## Compress a port, supported away from any closed obstacle -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

namespace Radial

variable (P : EmbeddedBall S.orientation) (χ : S.X → ℝ)

def scaled (z : ℝ × S.X) : AmbientSpace := (1 - z.1 * χ z.2) • P.chart.symm z.2

open Classical in
def shrink (z : ℝ × S.X) : S.X :=
  if z.2 ∈ P.chart.target then P.chart (scaled P χ z) else z.2

lemma shrink_eq (t : ℝ) {x : S.X} (h : χ x = 0) : shrink P χ (t, x) = x := by
  by_cases e : x ∈ P.chart.target
  · simp [shrink, e, scaled, h]
  simp [shrink, e]

lemma shrink_thru (x : S.X) : shrink P χ (0, x) = x := by
  by_cases e : x ∈ P.chart.target
  · simp [shrink, e, scaled]
  simp [shrink, e]

variable {χ}

lemma shrink_sm (h : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (e : ∀ x ∉ P.chart.target, ∀ᶠ y in 𝓝 x, χ y = 0)
    (x : S.X) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), x), ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ (shrink P χ) z := by
  by_cases k : x ∈ P.chart.target
  · have l {z : ℝ × S.X} (g : z.2 ∈ P.chart.target) :
        ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ (scaled P χ) z :=
      let a :
          ContMDiff (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × S.X => 1-z.1*χ z.2) :=
        contMDiff_const.sub (contMDiff_fst.smul (h.comp contMDiff_snd))
      a.contMDiffAt.smul ((P.chart.symm.contMDiffAt g).comp _ contMDiff_snd.contMDiffAt)
    have m : scaled P χ (0,x) ∈ P.chart.source := by simpa [scaled] using P.chart.mem_source k
    filter_upwards [(continuousAt_snd (p := ((0 : ℝ), x))).eventually
        (P.chart.open_target.mem_nhds k),
      (l (z := (0, x)) k).continuousAt.eventually (P.chart.open_source.mem_nhds m)]
      with z hz v
    apply ((P.chart.contMDiffAt v).comp z (l (z := z) hz)).congr_of_eventuallyEq
    filter_upwards [(continuousAt_snd (p := z)).eventually
      (P.chart.open_target.mem_nhds hz)] with w hw
    exact ite_eq_left hw
  filter_upwards [((continuousAt_snd (p := ((0 : ℝ), x))).eventually (e x k)).eventually_nhds]
    with z hz
  apply contMDiff_snd.contMDiffAt.congr_of_eventuallyEq
  exact hz.mono fun w hw => shrink_eq P χ w.1 hw

/-- Properties in ambient chart. -/
def Contracts (A : Set S.X) (k : ℝ → ℝ) : Prop :=
  ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
    (∀ x ∈ A, ∀ᶠ y in 𝓝 x, ∀ s, (γ.step s).f y = y) ∧
    (∀ s, k s ∈ Icc (0 : ℝ) 1) ∧
    ∀ s v, v ∈ closedDisk 4 → (γ.step s).f (P.chart v) = P.chart (k s • v)

lemma one_step (A) (ho : IsClosed A) (ha : Disjoint A P.body) :
    ∃ k, k 1 < 1 ∧ Contracts P A k := by
  have u : Disjoint (A ∪ P.chart.targetᶜ) P.body :=
    Set.disjoint_union_left.mpr ⟨ha, Set.disjoint_left.mpr fun _ j v => j (P.body_sub_target v)⟩
  obtain ⟨χ, h, _, e, f⟩ :=
    Manifold.exists_smooth_cutoff (𝓡 4) (ho.union P.chart.open_target.isClosed_compl)
    P.body_closed u
  have q := FamilyInverse.exists_local_route (shrink_sm P h (fun x hx => e x (Or.inr hx)))
    (shrink_thru P χ)
  obtain ⟨z, ⟨a, b⟩, γ, c, r⟩ :=
    ((show ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
    (q.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨fun s => 1-smoothInterpolate 0 z s, ?_, γ, c, ?_, ?_, ?_⟩
  · simp only [smoothInterpolate_one]; exact sub_lt_self _ a
  · intro x hx
    filter_upwards [e x (Or.inl hx)] with y g s
    exact (r s y).trans (shrink_eq P χ _ g)
  · intro s
    obtain ⟨v, w⟩ := transition_mem s
    simp only [smoothInterpolate, towards, sub_zero, zero_add, mem_Icc]
    constructor <;> nlinarith
  · intro s v j
    have l := (f _ (mem_image_of_mem _ j)).self_of_nhds
    rw [r]
    simp [shrink, P.chart.mem_target (P.disk_subset_source j), P.disk_subset_source j, scaled, l]

lemma norm_scale {v : AmbientSpace} {r : ℝ} (hr : 0 ≤ r) (hv : v ∈ closedDisk 4) :
    ‖r • v‖ ≤ r :=
  calc
    _ = r * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg hr]
    _ ≤ r := mul_le_of_le_one_right hr (by simpa [closedDisk] using hv)

lemma scale_mem {v : AmbientSpace} {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1) (hv : v ∈ closedDisk 4) :
    r • v ∈ closedDisk 4 := by
  simp only [closedDisk, Metric.mem_closedBall, dist_zero_right]
  exact (norm_scale h.1 hv).trans h.2

variable {P} {k : ℝ → ℝ} {A}

lemma Contracts.pow (h : Contracts P A k) (n : ℕ) :
    Contracts P A (fun s => k s ^ n) := by
  induction n with
  | zero =>
    refine ⟨SmoothFamily.still (PositiveDiffeomorph.refl S), rfl,
        fun _ _ => Eventually.of_forall fun _ _ => rfl,
      by simp, fun s v _ => by simp only [pow_zero,one_smul]; rfl⟩
  | succ n ih =>
    obtain ⟨γ, g, e, u, r⟩ := h
    obtain ⟨β, b, e', u', r'⟩ := ih
    refine ⟨γ.trans β, by simp [SmoothFamily.trans, g, b], ?_, ?_, ?_⟩
    · intro x j
      filter_upwards [e x j, e' x j] with y v w s
      show (β.step s).f ((γ.step s).f y) = y
      rw [v, w]
    · intro s
      exact ⟨pow_nonneg (u s).1 _, pow_le_one₀ (u s).1 (u s).2⟩
    · intro s v j
      show (β.step s).f ((γ.step s).f (P.chart v)) = P.chart (k s ^ n.succ • v)
      rw [r s v j, r' s _ (scale_mem (u s) j), smul_smul, pow_succ]

/-- Route supported away from A, compressing a port. -/
lemma compress {U} (hA : IsClosed A) (ha : Disjoint A P.body)
    (hu : U ∈ 𝓝 (P.chart 0)) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
      (∀ x ∈ A, ∀ᶠ y in 𝓝 x, ∀ s, (γ.step s).f y = y) ∧
      (∀ s, MapsTo (γ.step s).f P.body P.body) ∧ MapsTo (γ.step 1).f P.body U := by
  obtain ⟨k, l, h⟩ := one_step P A hA ha
  obtain ⟨δ, d, v⟩ := Metric.mem_nhds_iff.mp
    ((P.chart.continuousAt (P.disk_subset_source (by simp [closedDisk]))).preimage_mem_nhds hu)
  obtain ⟨n, f⟩ := exists_pow_lt_of_lt_one d l
  obtain ⟨γ, c, u, r, q⟩ := h.pow n
  refine ⟨γ, c, u, ?_, ?_⟩
  · rintro s _ ⟨x, j, rfl⟩
    rw [q s x j]
    exact mem_image_of_mem _ (scale_mem (r s) j)
  · rintro _ ⟨x, j, rfl⟩
    rw [q _ x j]
    exact v (by simpa using (norm_scale (r 1).1 j).trans_lt f)

end Radial

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient}

theorem compress_slots (l : List (Slot S)) {A U : Set S.X}
    (e : IsClosed A) (d : Disjoint A (bodies l))
    (a : l.Pairwise Slot.Apart) (h : ∀ s ∈ l, U ∈ 𝓝 (s.port.center S.orientation)) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
      (∀ x ∈ A, ∀ᶠ y in 𝓝 x, ∀ t, (γ.step t).f y = y) ∧
      (∀ s ∈ l, ∀ t, MapsTo (γ.step t).f s.port.body s.port.body) ∧
      ∀ s ∈ l, MapsTo (γ.step 1).f s.port.body U := by
  induction l generalizing A with
  | nil =>
    exact ⟨SmoothFamily.still (PositiveDiffeomorph.refl S), rfl,
        fun _ _ => Eventually.of_forall fun _ _ => rfl,
      by simp,by simp⟩
  | cons s l ih =>
    rw [bodies_cons, Set.disjoint_union_right] at d
    have j : Disjoint s.port.body (bodies l) := by
      rw [Set.disjoint_left]; intro x g hx
      obtain ⟨k, v, m⟩ := (mem_bodies l).mp hx
      exact Set.disjoint_left.mp ((List.pairwise_cons.mp a).1 _ v) g m
    obtain ⟨γ, g, u, r, q⟩ := Radial.compress
      (e.union (bodies_closed l)) (Set.disjoint_union_left.mpr ⟨d.1, j.symm⟩)
      (h s List.mem_cons_self)
    obtain ⟨β, b, p, v, z⟩ := ih (e.union s.port.body_closed)
      (Set.disjoint_union_left.mpr ⟨d.2, j⟩)
      (List.pairwise_cons.mp a).2 (fun k w => h _ (List.mem_cons_of_mem _ w))
    have onS (t) {x} (hx : x ∈ s.port.body) :
        ((γ.trans β).step t).f x = (γ.step t).f x :=
      (p _ (Or.inr (r t hx))).self_of_nhds t
    have onL (w t) (i : w ∈ l) {x} (hx : x ∈ w.port.body) :
        ((γ.trans β).step t).f x = (β.step t).f x :=
      congrArg (β.step t).f (u _ (Or.inr ((mem_bodies l).mpr ⟨_, i, hx⟩)) |>.self_of_nhds t)
    refine ⟨γ.trans β, by simp [SmoothFamily.trans, g, b], ?_, ?_, ?_⟩
    · intro x hx
      filter_upwards [u x (Or.inl hx), p x (Or.inl hx)] with y k w t
      change (β.step t).f ((γ.step t).f _) = _
      rw [k, w]
    · intro k w t x hx
      rcases List.mem_cons.mp w with rfl|i
      · rw [onS _ hx]; exact r t hx
      rw [onL k _ i hx]; exact v _ i t hx
    · intro k w x hx
      rcases List.mem_cons.mp w with rfl|i
      · rw [onS _ hx]; exact q hx
      rw [onL k _ i hx]; exact z _ i hx

theorem compress (F : ClosedFilling S) (U : Set S.X)
    (ho : IsOpen U) (h : poles F ⊆ U) :
    ∃ γ : SmoothFamily S, γ.step 0 = PositiveDiffeomorph.refl S ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ.step t).f '' bodies F.slots ⊆ bodies F.slots) ∧
      (γ.step 1).f '' bodies F.slots ⊆ U := by
  obtain ⟨γ, z, _, u, v⟩ := compress_slots _ isClosed_empty (Set.empty_disjoint _)
    F.valid.apart (fun _ i => ho.mem_nhds (h ⟨_, i, rfl⟩))
  refine ⟨γ, z, ?_, ?_⟩
  · rintro t _ _ ⟨_, e, rfl⟩
    obtain ⟨s, d, k⟩ := (mem_bodies _).mp e
    exact (mem_bodies _).mpr ⟨s, d, u s d t k⟩
  rintro _ ⟨_, e, rfl⟩
  obtain ⟨s, d, k⟩ := (mem_bodies _).mp e
  exact v s d k

end

end OAI.Geometry.Skein.SeparatingCut
