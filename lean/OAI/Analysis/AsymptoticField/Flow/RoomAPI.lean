module

public import OAI.Analysis.AsymptoticField.Flow.Room
public import OAI.Analysis.AsymptoticField.Flow.Chart
public import OAI.Analysis.AsymptoticField.Flow.Linear

/-!
# Assembling ambient stability certificates

Concatenation across a knot does not require joint regularity.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Flow

open Set Function Filter
open scoped FastCol

variable [Scale]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {v : 𝓡 → X → X} {y : 𝓡 → X} {a b c : 𝓡}
variable [ModelVectorSpace X X₀]

theorem LinStable.trans {M N : ℝ} (h : LinStable v a b M) (g : LinStable v b c N)
    (hb : b ∈ uIcc a c) :
    LinStable v a c (M * N) where
  nonneg := mul_nonneg h.nonneg g.nonneg
  ni := NearlyInternalOn.Icc_family (s := fun _ => univ) h.ni g.ni uIcc_subset_uIcc_union_uIcc
  linear t ht := (uIcc_subset_uIcc_union_uIcc ht).elim (h.linear t) (g.linear t)
  bound s hs t ht y hy := by
    rw [mul_comm M N, mul_assoc]
    rcases uIcc_subset_uIcc_union_uIcc (b := b) hs with hl | hr
    · rcases uIcc_subset_uIcc_union_uIcc (b := b) ht with htl | htr
      · have h' : ‖y t‖ ≤ N * ‖y t‖ :=
          g.bound b left_mem_uIcc b left_mem_uIcc (fun _ => y t) cTraj_self
        exact h'.trans (mul_le_mul_of_nonneg_left (h.bound s hl t htl y hy) g.nonneg)
      · have mid := seam_between hb hl htr
        exact (g.bound b left_mem_uIcc t htr y (hy.mono (uIcc_subset_uIcc_right mid))).trans
          (mul_le_mul_of_nonneg_left
            (h.bound s hl b right_mem_uIcc y (hy.mono (uIcc_subset_uIcc_left mid))) g.nonneg)
    · have h' : ‖y s‖ ≤ M * ‖y s‖ :=
        h.bound a left_mem_uIcc a left_mem_uIcc (fun _ => y s) cTraj_self
      exact (g.bound s hr t ht y hy).trans (mul_le_mul_of_nonneg_left h' g.nonneg)

/-- Glue multiplicative price bounds across a fixed cut. -/
theorem price_split {P : ℝ → 𝓡 → 𝓡 → Prop} (m : 𝓡)
    {M N : ℝ} (hm : 1 ≤ M) (hn : 1 ≤ N)
    (weaken : ∀ {M N s t}, P M s t → M ≤ N → P N s t)
    (trans : ∀ {M N s t}, P M s m → P N m t → m ∈ uIcc s t → 0 ≤ N → P (M * N) s t)
    (before : ∀ {s t}, uIcc s t ⊆ uIcc a b → uIcc s t ⊆ Iic m → P M s t)
    (after : ∀ {s t}, uIcc s t ⊆ uIcc a b → uIcc s t ⊆ Ici m → P N s t) :
    P (M * N) a b := by
  have lo := @OrdConnected.uIcc_subset _ _ (Iic m) ordConnected_Iic
  have hi := @OrdConnected.uIcc_subset _ _ (Ici m) ordConnected_Ici
  rcases le_total a m with l | l <;> rcases le_total b m with r | r
  · exact weaken (before .rfl (lo l r)) (le_mul_of_one_le_right (zero_le_one.trans hm) hn)
  · have e := mem_uIcc_of_le l r
    exact trans (before (uIcc_subset_uIcc_left e) (lo l le_rfl))
      (after (uIcc_subset_uIcc_right e) (hi le_rfl r)) e (zero_le_one.trans hn)
  · have e := mem_uIcc_of_ge r l
    rw [mul_comm]
    exact trans (after (uIcc_subset_uIcc_left e) (hi l le_rfl))
      (before (uIcc_subset_uIcc_right e) (lo le_rfl r)) e (zero_le_one.trans hm)
  · exact weaken (after .rfl (hi l r)) (le_mul_of_one_le_left (zero_le_one.trans hn) hm)

/-- To certify an interval, it suffices to pay separately on either
side of a cut `m` (not necessarily inside that interval). -/
theorem LinStable.split (m : 𝓡) {M N : ℝ} (hm : 1 ≤ M) (hn : 1 ≤ N)
    (before : ∀ {s t}, uIcc s t ⊆ uIcc a b → uIcc s t ⊆ Iic m → LinStable v s t M)
    (after : ∀ {s t}, uIcc s t ⊆ uIcc a b → uIcc s t ⊆ Ici m → LinStable v s t N) :
    LinStable v a b (M * N) := by
  exact price_split (P := fun M s t => LinStable v s t M)
    m hm hn LinStable.weaken (fun h g e _ => h.trans g e) before after

end

variable {v H : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {I J : Set 𝓡} {a b c : 𝓡}
  {W L M N : ℝ} {y : 𝓡 → AsymptoticVector3}

namespace Room

private def span (v H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (W L M : ℝ) (a b : 𝓡) : Prop :=
  (∀ x : AsymptoticVector3, ‖x‖ ≤ W → ∃ y, CTraj v y (uIcc a b) ∧ y a = x) ∧
  ∀ y, CTraj v y (uIcc a b) → ‖y a‖ ≤ W →
    max L ‖y b‖ = max L ‖y a‖ ∧
    LinStable (clin v y) a b M ∧ LinStable (clin H y) a b M

private theorem by_span (h : ∀ a b, uIcc a b ⊆ I → span v H W L M a b) :
    Room v H I W L M where
  exists_traj i := (h _ _ i).1 _
  norm i hy x := ((h _ _ i).2 _ hy x).1
  stable i hy x := ((h _ _ i).2 _ hy x).2.1
  program i hy x := ((h _ _ i).2 _ hy x).2.2

private theorem to_span (r : Room v H I W L M) (i : uIcc a b ⊆ I) :
    span v H W L M a b :=
  ⟨fun _ => r.exists_traj i, fun _ hy e =>
    ⟨r.norm i hy e, r.stable i hy e, r.program i hy e⟩⟩

theorem mono (r : Room v H I W L M) (s : J ⊆ I) :
    Room v H J W L M :=
  by_span fun _ _ i => r.to_span (i.trans s)

private theorem span.weaken (h : span v H W L M a b) (le : M ≤ N) :
    span v H W L N a b :=
  ⟨h.1, fun _ hy hx => let ⟨n, s, p⟩ := h.2 _ hy hx; ⟨n, s.weaken le, p.weaken le⟩⟩

theorem weaken (r : Room v H I W L M) (le : M ≤ N) : Room v H I W L N :=
  by_span fun _ _ i => (r.to_span i).weaken le

theorem shrink (r : Room v H I W L M) {W'} (hw : W' ≤ W) : Room v H I W' L M :=
  by_span fun _ _ i =>
    ⟨fun _ hx => r.exists_traj i (hx.trans hw),
      fun _ hy hx => (r.to_span i).2 _ hy (hx.trans hw)⟩

theorem loosen (r : Room v H I W L M) {L'} (hl : L ≤ L') : Room v H I W L' M :=
  { r with
    norm := fun i hy hx => by
      simpa only [← max_assoc, max_eq_left hl] using
        congrArg (max L') (r.norm i hy hx) }

omit [Scale] in
private theorem small {x y : ℝ} (h : max L y = max L x) (hw : L ≤ W) (hx : x ≤ W) :
    y ≤ W :=
  (le_max_right _ _).trans (h.trans_le (max_le hw hx))

theorem stays (r : Room v H I W L M) (hw : L ≤ W)
    (i : uIcc a b ⊆ I) (hy : CTraj v y (uIcc a b)) (hx : ‖y a‖ ≤ W) :
    ‖y b‖ ≤ W :=
  small (r.norm i hy hx) hw hx

theorem stableFlow (r : Room v H I W L M) {x} (i : uIcc a b ⊆ I)
    (hx : ‖x‖ ≤ W) : StableFlow v a b x :=
  let ⟨_, hy, e⟩ := r.exists_traj i hx
  ⟨_, hy, e, _, r.stable i hy (e.symm ▸ hx)⟩

private theorem span.trans (hw : L ≤ W) (r : span v H W L M a b)
    (s : span v H W L N b c) (hb : b ∈ uIcc a c) :
    span v H W L (M * N) a c := by
  constructor
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := r.1 x hx
    obtain ⟨z, hz, e⟩ := s.1 _ (small (r.2 y hy hx).1 hw hx)
    obtain ⟨path, hp, ep, -⟩ := hy.splice hz hb e.symm
    exact ⟨path, hp, ep left_mem_uIcc⟩
  · intro y hy hx
    have hy₁ := hy.mono (uIcc_subset_uIcc_left hb)
    obtain ⟨p, f, g⟩ := r.2 y hy₁ hx
    obtain ⟨q, f', g'⟩ := s.2 y
      (hy.mono (uIcc_subset_uIcc_right hb)) (small p hw hx)
    exact ⟨q.trans p, f.trans f' hb, g.trans g' hb⟩

/-- Glue at a cut. -/
theorem cut {K : Set 𝓡} (r : Room v H I W L M) (s : Room v H J W L N)
    (hw : L ≤ W) (hm : 1 ≤ M) (hn : 1 ≤ N)
    (i : K ∩ Iic b ⊆ I) (j : K ∩ Ici b ⊆ J) :
    Room v H K W L (M * N) :=
  by_span fun _ _ sub => price_split b hm hn span.weaken (fun h g e _ => span.trans hw h g e)
    (fun g h => r.to_span (Subset.trans (subset_inter (g.trans sub) h) i))
    (fun g h => s.to_span (Subset.trans (subset_inter (g.trans sub) h) j))

theorem congr (r : Room v H I W L M) {v' H'} (e : EqOn v' v I) (p : EqOn H' H I) :
    Room v' H' I W L M := by
  refine by_span fun a b i => ⟨fun x hx => ?_, fun y hy hx => ?_⟩
  · obtain ⟨y, hy, eq⟩ := r.exists_traj i hx
    exact ⟨y, hy.congr_field (fun _ t => congrFun (e (i t)) _), eq⟩
  · obtain ⟨n, f, g⟩ := (r.to_span i).2 y
      (hy.congr_field fun _ t => congrFun (e (i t)).symm _) hx
    unfold clin at *
    exact ⟨n, f.congr (fun _ t => by rw [e (i t)]), g.congr (fun _ t => by rw [p (i t)])⟩

/-- Invertible affine change of time. -/
theorem affine (r : Room v H I W L M) {d : 𝓡} (hd : d ≠ 0)
    (m : MapsTo (fun t => c + t * d) J I) :
    Room (fun t x => d • v (c + t * d) x) (fun t x => d • H (c + t * d) x)
      J W L M := by
  change Room (timeChange v c d) (timeChange H c d) J W L M
  refine by_span fun a b i => ?_
  have j : uIcc (c + a * d) (c + b * d) ⊆ I := by
    rw [← image_const_add_uIcc, ← image_mul_const_uIcc, image_image]
    exact (m.mono_left i).image_subset
  constructor
  · intro x hx
    obtain ⟨y, hy, e⟩ := r.exists_traj j hx
    exact ⟨_, hy.time_change, e⟩
  intro y hy hx
  obtain ⟨z, hz, rfl⟩ := hy.of_time_change hd
  obtain ⟨n, hv, hp⟩ := (r.to_span j).2 _ hz hx
  rw [clin_timeChange, clin_timeChange]
  exact ⟨n, hv.time_change, hp.time_change⟩

/-- To establish stability in a workspace it suffices to test endpoint
estimates on trajectories already known to exist, on arbitrary
subintervals. -/
theorem of_bound (hw : L ≤ W) (hm : 0 ≤ M)
    (hv : CNIDiff v I univ) (hp : CNIDiff H I univ)
    (stays : ∀ ⦃a b y⦄, uIcc a b ⊆ I → CTraj v y (uIcc a b) → ‖y a‖ ≤ W →
      max L ‖y b‖ = max L ‖y a‖)
    (bound : ∀ ⦃a b y⦄, uIcc a b ⊆ I → CTraj v y (uIcc a b) → ‖y a‖ ≤ W →
      ∀ ⦃K d⦄, (K = v ∨ K = H) → CTraj (clin K y) d (uIcc a b) →
        ‖d b‖ ≤ M * ‖d a‖) :
    Room v H I W L M := by
  have width {a b y} (i : uIcc a b ⊆ I) (hy : CTraj v y (uIcc a b)) (hx : ‖y a‖ ≤ W) :
      ‖y b‖ ≤ W := small (stays i hy hx) hw hx
  refine by_span fun a b i => ⟨fun x hx => ?_, fun y hy hx => ?_⟩
  · refine NearlyInternalOn.exists_traj_of_bound
      (hv.ni.mono (prod_mono i (Subset.refl _))) (B := W) ?_
    rintro t ht y hy rfl
    exact width ((uIcc_subset_uIcc_left ht).trans i) hy hx
  · suffices ∀ K, CNIDiff K I univ → (K = v ∨ K = H) → LinStable (clin K y) a b M from
      ⟨stays i hy hx, this v hv (.inl rfl), this H hp (.inr rfl)⟩
    intro K hk ke
    refine ⟨hm, (hk.mono i).clin_ni hy.ni, fun t _ => ⟨_, rfl⟩, ?_⟩
    intro s hs t ht d hd
    have sub := (uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs)
    exact bound (sub.trans i) (hy.mono sub) (width ((uIcc_subset_uIcc_left hs).trans i)
      (hy.mono (uIcc_subset_uIcc_left hs)) hx) ke hd

end Room

end Flow

end

end OAI.Analysis.AsymptoticField
