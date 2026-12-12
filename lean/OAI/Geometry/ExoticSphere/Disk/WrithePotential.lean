import OAI.Geometry.Skein.FramedCurve.Arcs

/-!
We describe the jump of a potential across an oriented closed curve in terms of its one-sided
limits.
-/

/-!
## Winding on closed oriented one-manifolds, via jumps

The one-manifold is a compact set, locally parametrized and composed of loops.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve

variable {X : Type} [TopologicalSpace X]

def sideFilter (t : ℝ) : Bool → Filter ℝ
  | false => 𝓝[<] t
  | true => 𝓝[>] t

instance (t : ℝ) (b) : (sideFilter t b).NeBot := by cases b <;> unfold sideFilter <;> infer_instance

lemma sideFilter_le (t b) : sideFilter t b ≤ 𝓝 t := by cases b <;> exact nhdsWithin_le_nhds

lemma sideFilter_stable (t b) {U} (m : U ∈ sideFilter t b) :
    ∀ᶠ r in sideFilter t b, U ∈ 𝓝 r := by
  have aux {s : Set ℝ} (o : IsOpen s) (m : U ∈ 𝓝[s] t) :
      ∀ᶠ r in 𝓝[s] t, U ∈ 𝓝 r := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr m, self_mem_nhdsWithin] with r h e
    rwa [o.nhdsWithin_eq e] at h
  cases b
  · exact aux isOpen_Iio m
  · exact aux isOpen_Ioi m

lemma sideFilter_join (t : ℝ) : sideFilter t false ⊔ sideFilter t true ⊔ pure t = 𝓝 t := by
  rw [sideFilter, sideFilter, nhdsLT_sup_nhdsGT, nhdsNE_sup_pure]

structure PeriodicChart (s : Set X) (side : X → Bool → Filter X) (f : ℝ → X) : Prop where
  spin_eq (r t) : f r = f t ↔ spin r = spin t
  mem (r) : f r ∈ s
  full (r) : map f (𝓝 r) = 𝓝[s] (f r)
  toward (r b) : map f (sideFilter r b) = side (f r) b

structure OrientedCurve (X : Type) [TopologicalSpace X] where
  s : Set X
  side : X → Bool → Filter X

structure IsClosedCurve (a : OrientedCurve X) : Prop where
  compact : IsCompact a.s
  param (x) : x ∈ a.s → ∃ f, PeriodicChart a.s a.side f ∧ x ∈ range f

variable {a : OrientedCurve X} {u v : X → Circle} {L K : X → ℝ} {x : X}

def HasSideLimits (a : OrientedCurve X) (u : X → Circle) (L : X → ℝ) (x : X) :=
  ∀ b, ∃ t, Tendsto L (a.side x b) (𝓝 t) ∧ spin t = u x

def Potential (a : OrientedCurve X) (u : X → Circle) (L : X → ℝ) :=
  ∀ x ∈ a.s, HasSideLimits a u L x

def sideLimit (a : OrientedCurve X) (L : X → ℝ) (x : X) (b : Bool) :=
  limUnder (a.side x b) L

def jump (a : OrientedCurve X) (L : X → ℝ) (x : X) : ℤ :=
  ⌊sideLimit a L x false - sideLimit a L x true⌋

lemma IsClosedCurve.ne (g : IsClosedCurve a) (m : x ∈ a.s) (b) : (a.side x b).NeBot := by
  obtain ⟨f, h, r, rfl⟩ := g.param _ m
  rw [← h.toward]
  infer_instance

lemma IsClosedCurve.le (g : IsClosedCurve a) (m : x ∈ a.s) (b) : a.side x b ≤ 𝓝[a.s] x := by
  obtain ⟨f, h, r, rfl⟩ := g.param _ m
  rw [← h.toward, ← h.full]
  exact map_mono (sideFilter_le ..)

lemma IsClosedCurve.stable (g : IsClosedCurve a) (m : x ∈ a.s) {b U} (mem : U ∈ a.side x b) :
    ∀ᶠ y in a.side x b, U ∈ 𝓝[a.s] y := by
  obtain ⟨f, h, r, rfl⟩ := g.param _ m
  rw [← h.toward] at mem ⊢
  exact (sideFilter_stable r b mem).mono fun t ht => show U ∈ 𝓝[a.s] (f t) from h.full t ▸ ht

lemma IsClosedCurve.join (g : IsClosedCurve a) (m : x ∈ a.s) :
    a.side x false ⊔ a.side x true ⊔ pure x = 𝓝[a.s] x := by
  obtain ⟨f, h, r, rfl⟩ := g.param _ m
  rw [← h.full, ← sideFilter_join, map_sup, map_sup, h.toward, h.toward, map_pure]

lemma IsClosedCurve.sideLimit_eq (g : IsClosedCurve a) (m : x ∈ a.s) {b t}
    (h : Tendsto L (a.side x b) (𝓝 t)) :
    sideLimit a L x b = t :=
  have := g.ne m b; h.limUnder_eq

lemma HasSideLimits.sideLimit_tends (p : HasSideLimits a u L x) (g : IsClosedCurve a) (m : x ∈ a.s)
    (b) :
    Tendsto L (a.side x b) (𝓝 (sideLimit a L x b)) := by
  obtain ⟨t, h, _⟩ := p b
  rwa [g.sideLimit_eq m h]

lemma HasSideLimits.sideLimit_spin (p : HasSideLimits a u L x) (g : IsClosedCurve a) (m : x ∈ a.s)
    (b) :
    spin (sideLimit a L x b) = u x := by
  obtain ⟨t, h, e⟩ := p b
  rwa [g.sideLimit_eq m h]

lemma HasSideLimits.val (p : HasSideLimits a u L x) (g : IsClosedCurve a) (m : x ∈ a.s) :
    (jump a L x : ℝ) = sideLimit a L x false - sideLimit a L x true := by
  obtain ⟨k, e⟩ := spin_eq.mp ((p.sideLimit_spin g m false).trans (p.sideLimit_spin g m true).symm)
  simp [jump, e]

lemma Potential.side (p : Potential a u L) (g : IsClosedCurve a) (m : x ∈ a.s) (b c) :
    Tendsto (fun y => sideLimit a L y c) (a.side x b) (𝓝 (sideLimit a L x b)) := by
  intro V hV
  obtain ⟨K, hK, k, sub⟩ := exists_mem_nhds_isClosed_subset hV
  have w := g.stable m ((p x m).sideLimit_tends g m b hK)
  change ∀ᶠ y in a.side x b, sideLimit a L y c ∈ V
  filter_upwards [w, g.le m b self_mem_nhdsWithin] with y wy my
  have := g.ne my c
  exact sub (k.mem_of_tendsto ((p y my).sideLimit_tends g my c) (g.le my c wy))

lemma IsClosedCurve.mem (g : IsClosedCurve a) (m : x ∈ a.s) (b) : a.s ∈ a.side x b :=
  g.le m b self_mem_nhdsWithin

lemma Potential.loc (p : Potential a u L) (g : IsClosedCurve a) (m : x ∈ a.s) (b) :
    ∀ᶠ y in a.side x b, jump a L y = 0 := by
  have h : Tendsto (jump a L) (a.side x b) (𝓝 0) := by
    apply Int.isClosedEmbedding_coe_real.isEmbedding.tendsto_nhds_iff.mpr
    rw [Int.cast_zero, ← sub_self (sideLimit a L x b)]
    exact ((p.side g m b false).sub (p.side g m b true)).congr'
      (mem_of_superset (g.mem m b) fun y my => ((p y my).val g my).symm)
  exact h (isOpen_discrete ({0} : Set ℤ) |>.mem_nhds rfl)

lemma Potential.finite (p : Potential a u L) (g : IsClosedCurve a) :
    (a.s ∩ support (jump a L)).Finite := by
  obtain ⟨t, _, cov⟩ := g.compact.elim_nhdsWithin_subcover
    (fun x => {y | jump a L y ≠ 0 → y = x}) (by
      intro x m
      rw [← g.join m]
      have q b := (p.loc g m b).mono (show ∀ y, _ → jump a L y ≠ 0 → y = x from
        fun _ h n => (n h).elim)
      exact ⟨⟨q false, q true⟩, fun _ => rfl⟩)
  apply t.finite_toSet.subset
  rintro x ⟨m, n⟩
  obtain ⟨y, my, e⟩ := mem_iUnion₂.mp (cov m)
  exact (e n).symm ▸ my

namespace PeriodicChart
variable {s : Set X} {e : X → Bool → Filter X} {f : ℝ → X}
variable (r : PeriodicChart s e f)
include r

lemma continuousOn : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (r.full t).le.trans nhdsWithin_le_nhds

lemma inj : InjOn f (Ioc 0 1) :=
  fun _ m _ n h => spin_bij.injOn m n ((r.spin_eq ..).mp h)

lemma image : f '' Ioc 0 1 = range f := by
  refine Subset.antisymm (image_subset_range ..) ?_
  rintro x ⟨t, rfl⟩
  obtain ⟨u, m, e⟩ := spin_bij.surjOn (mem_univ (spin t))
  exact ⟨u, m, (r.spin_eq ..).mpr e⟩

lemma ends : f 1 = f 0 :=
  (r.spin_eq ..).mpr (by simpa using spin_period 0)

end PeriodicChart

lemma Potential.exists_lift_sum_jumps (p : Potential a u L) (g : IsClosedCurve a)
    {f} (r : PeriodicChart a.s a.side f) :
    ∃ h : ℝ → ℝ, ContinuousOn h seg ∧ (∀ t, spin (h t) = u (f t)) ∧
      h 1 - h 0 = ((∑ᶠ x ∈ range f, jump a L x : ℤ) : ℝ) := by
  let k := jump a L ∘ f
  have finite : (seg ∩ support k).Finite := by
    have q : (Ioc 0 1 ∩ support k).Finite := by
      refine Set.Finite.of_finite_image ?_ (r.inj.mono inter_subset_left)
      exact ((p.finite g).subset (image_subset_iff.mpr fun t m => ⟨r.mem t, m.2⟩))

    apply (q.insert 0).subset
    rintro t ⟨m, s⟩
    rcases m.1.eq_or_lt with e | h
    · exact .inl e.symm
    exact .inr ⟨⟨h, m.2⟩, s⟩
  let F := finite.toFinset
  let pre (t : ℝ) := ∑ z ∈ F, if z < t then k z else 0
  let post (t : ℝ) := ∑ z ∈ F, if z ≤ t then k z else 0
  refine ⟨fun t => sideLimit a L (f t) true + post t, fun t m => ?_, ?_, ?_⟩
  · have left : ∀ᶠ y in sideFilter t false, post y = pre t := by
      have h (z : ℝ) : ∀ᶠ y in 𝓝[<] t, z ≤ y ↔ z < t := by
        by_cases l : z < t
        · exact mem_of_superset (Ioo_mem_nhdsLT l) fun y hy => iff_of_true hy.1.le l
        exact eventually_mem_nhdsWithin.mono fun y hy =>
          iff_of_false (fun le => l (lt_of_le_of_lt le hy)) l
      filter_upwards [eventually_all_finset F |>.mpr (fun z _ => h z)] with y e
      exact Finset.sum_congr rfl fun z m => if_congr (e z m) rfl rfl

    have right : ∀ᶠ y in sideFilter t true, post y = post t := by
      have h (z : ℝ) : ∀ᶠ y in 𝓝[>] t, z ≤ y ↔ z ≤ t := by
        rcases lt_or_ge t z with l | e
        · exact mem_of_superset (Ioo_mem_nhdsGT l) fun y hy =>
            iff_of_false hy.2.not_ge l.not_ge
        exact eventually_mem_nhdsWithin.mono fun y hy =>
          iff_of_true (le_of_lt (lt_of_le_of_lt e hy)) e
      filter_upwards [eventually_all_finset F |>.mpr (fun z _ => h z)] with y e
      exact Finset.sum_congr rfl fun z m => if_congr (e z m) rfl rfl
    have fee : post t - pre t = k t := by
      unfold post pre
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single t]
      · simp
      · intro z _ n; simp [le_iff_lt_or_eq, n]
      · intro h
        have z : k t = 0 := by
          by_contra nz; exact h (finite.mem_toFinset.mpr ⟨m, nz⟩)
        simp [z]
    have side (b) := ((p.side g (r.mem t) b true).comp (r.toward t b).le)
    apply ContinuousAt.continuousWithinAt
    unfold ContinuousAt
    rw [← sideFilter_join t, tendsto_sup, tendsto_sup]
    dsimp only
    refine ⟨⟨?_, ?_⟩, tendsto_pure_nhds _ _⟩

    · have h : (post t : ℝ) - pre t = sideLimit a L (f t) false - sideLimit a L (f t) true := by
        rw [← Int.cast_sub, fee, ← (p _ (r.mem t)).val g (r.mem t)]
        rfl
      rw [show sideLimit a L (f t) true + post t = sideLimit a L (f t) false + pre t by linarith]
      exact (side false).add (tendsto_const_nhds.congr'
        (left.mono (fun _ e => congrArg _ e.symm)))
    · exact (side true).add (tendsto_const_nhds.congr'
        (right.mono (fun _ e => congrArg _ e.symm)))
  · intro t
    exact (spin_eq.mpr ⟨_, rfl⟩).trans ((p _ (r.mem t)).sideLimit_spin g (r.mem t) true)
  · have fee : post 1 - post 0 = ∑ᶠ t ∈ Ioc 0 1, k t := by
      have h := finite.subset (inter_subset_inter_left (support k) Ioc_subset_Icc_self)
      have e : h.toFinset = F.filter (0 < ·) := by
        ext z
        simp [F, seg]
        constructor <;> grind
      rw [finsum_mem_eq_sum k h, e, Finset.sum_filter]
      unfold post
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z m => ?_
      rw [ite_eq_left (finite.mem_toFinset.mp m).1.2]
      rcases le_or_gt z 0 with e | e <;> grind
    dsimp only
    rw [r.ends, add_sub_add_left_eq_sub, ← Int.cast_sub, fee, ← r.image, finsum_mem_image r.inj]
    rfl

lemma spin_increment_unique {h k : ℝ → ℝ} (c : ContinuousOn h seg)
    (d : ContinuousOn k seg) (e : ∀ t ∈ seg, spin (h t) = spin (k t)) :
    h 1 - h 0 = k 1 - k 0 := by
  let p t := ⌊h t - k t⌋
  have pe (t) (m : t ∈ seg) : (p t : ℝ) = h t - k t := by
    obtain ⟨i, hi⟩ := spin_eq.mp (e t m)
    simp [p, hi]
  have pc : ContinuousOn p seg := by
    intro t m
    apply Int.isClosedEmbedding_coe_real.isEmbedding.tendsto_nhds_iff.mpr
    exact (c.sub d t m).congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun x => pe x) (pe t m)
  have e0 := pe 0 seg_zero
  rw [isPreconnected_Icc.constant pc seg_zero seg_one, pe 1 seg_one] at e0
  linarith

def jumpSum (a : OrientedCurve X) (L : X → ℝ) :=
  ∑ᶠ x ∈ a.s, jump a L x

lemma Potential.part (p : Potential a u L) (g : IsClosedCurve a) {s} (sub : s ⊆ a.s) :
    (s ∩ support (jump a L)).Finite :=
  (p.finite g).subset (inter_subset_inter_left _ sub)

namespace PeriodicChart
variable {s : Set X} {e : X → Bool → Filter X} {f : ℝ → X}

lemma sub (r : PeriodicChart s e f) : range f ⊆ s := range_subset_iff.mpr r.mem

lemma range_mem_nhdsWithin (r : PeriodicChart s e f) (hx : x ∈ range f) : range f ∈ 𝓝[s] x := by
  obtain ⟨t, rfl⟩ := hx
  rw [← r.full]
  simp

lemma compact (r : PeriodicChart s e f) : IsCompact (range f) :=
  have eq : f '' seg = range f :=
    (image_subset_range ..).antisymm (r.image ▸ image_mono Ioc_subset_Icc_self)
  eq ▸ isCompact_Icc.image r.continuousOn

lemma subset_range [T2Space X] (r : PeriodicChart s e f)
    {v} (h : IsPreconnected v) (m : x ∈ v) (sub : v ⊆ s) (n : x ∈ range f) :
    v ⊆ range f := by
  have loc (y) (_ : y ∈ v) : ∀ᶠ z in 𝓝[v] y, y ∈ range f ↔ z ∈ range f := by
    by_cases q : y ∈ range f
    · filter_upwards [nhdsWithin_mono _ sub (r.range_mem_nhdsWithin q)] with z hz using iff_of_true
        q hz
    · filter_upwards [nhdsWithin_le_nhds (r.compact.isClosed.isOpen_compl.mem_nhds q)]
        with z hz using iff_of_false q hz

  exact fun y my => (h.induction₂ (fun y z => y ∈ range f ↔ z ∈ range f) loc
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) m my).mp n

end PeriodicChart

lemma Potential.unique [T2Space X] (p : Potential a u L) (q : Potential a u K)
    (g : IsClosedCurve a) : jumpSum a L = jumpSum a K := by
  classical
  have pick x : ∃ f : ℝ → X, x ∈ a.s → PeriodicChart a.s a.side f ∧ x ∈ range f := by
    by_cases m : x ∈ a.s
    · obtain ⟨f, h⟩ := g.param x m
      exact ⟨f, fun _ => h⟩
    · exact ⟨fun _ => x, fun h => (m h).elim⟩
  choose f cf using pick
  obtain ⟨t, ms, cov⟩ := g.compact.elim_nhdsWithin_subcover (fun x => range (f x))
    fun x m => (cf x m).1.range_mem_nhdsWithin (cf x m).2
  have sub (s : Finset X) (m : ∀ x ∈ s, x ∈ a.s) :
      (⋃ x ∈ s, range (f x)) ⊆ a.s :=
    iUnion₂_subset fun x mx => (cf x (m x mx)).1.sub
  unfold jumpSum
  rw [cov.antisymm (sub t ms)]
  clear cov
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t _ ih =>
    rw [Finset.set_biUnion_insert]
    have m : ∀ y ∈ t, y ∈ a.s := fun y my => ms _ (Finset.mem_insert_of_mem my)
    have r := (cf x (ms _ (Finset.mem_insert_self ..))).1
    by_cases d : Disjoint (range (f x)) (⋃ y ∈ t, range (f y))

    · rw [finsum_mem_union' d (p.part g r.sub) (p.part g (sub _ m)),
        finsum_mem_union' d (q.part g r.sub) (q.part g (sub _ m)),
        ih m, add_left_inj]
      obtain ⟨l, c, e, k⟩ := p.exists_lift_sum_jumps g r
      obtain ⟨l', c', e', k'⟩ := q.exists_lift_sum_jumps g r
      exact_mod_cast (k.symm.trans (spin_increment_unique c c'
        (fun t _ => (e t).trans (e' t).symm))).trans k'
    · obtain ⟨z, mz, u⟩ := Set.not_disjoint_iff.mp d
      obtain ⟨y, my, z'⟩ := mem_iUnion₂.mp u
      have w := (cf y (m y my)).1.subset_range (isPreconnected_range r.continuousOn) mz r.sub z'
      have s : range (f x) ⊆ (⋃ z ∈ t, range (f z)) :=
        fun _ h => mem_iUnion₂.mpr ⟨y, my, w h⟩
      rw [union_eq_self_of_subset_left s]
      exact ih m

def total (a : OrientedCurve X) (u : X → Circle) : ℤ :=
  open Classical in
    if h : ∃ L, Potential a u L then jumpSum a h.choose else 0

lemma Potential.total_eq [T2Space X] (p : Potential a u L) (g : IsClosedCurve a) :
    total a u = ∑ᶠ x ∈ a.s, jump a L x := by
  have h : ∃ K, Potential a u K := ⟨_, p⟩
  exact (dite_eq_left h).trans (h.choose_spec.unique p g)

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere

/-! ## Patching potentials for winding -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve

variable {X : Type} [TopologicalSpace X]
variable {a c : OrientedCurve X} {u v : X → Circle} {L K : X → ℝ} {x : X} {U : Set X}

lemma IsClosedCurve.hasSideLimits_continuousOn (g : IsClosedCurve a) (m : x ∈ a.s)
    (h : ContinuousWithinAt L a.s x)
    (e : spin (L x) = u x) : HasSideLimits a u L x := fun b =>
  ⟨_, Tendsto.mono_left h (g.le m b), e⟩

lemma IsClosedCurve.jump_eq_zero_of_continuousAt (g : IsClosedCurve a) (m : x ∈ a.s)
    (h : ContinuousWithinAt L a.s x) :
    jump a L x = 0 := by
  have eq b : sideLimit a L x b = L x := g.sideLimit_eq m (Tendsto.mono_left h (g.le m b))
  simp [jump, eq]

lemma HasSideLimits.congr (p : HasSideLimits a u L x)
    (eq : ∀ b, L =ᶠ[a.side x b] K) (eu : u x = v x) (side : a.side x = c.side x) :
    HasSideLimits c v K x := by
  intro b
  obtain ⟨t, h, e⟩ := p b
  rw [← side]
  exact ⟨_, h.congr' (eq b), e.trans eu⟩

lemma jump_congr (eq : ∀ b, L =ᶠ[a.side x b] K) (side : a.side x = c.side x) :
    jump a L x = jump c K x := by
  have e b : sideLimit a L x b = sideLimit c K x b := by
    rw [sideLimit, sideLimit, ← side]
    exact congrArg lim (map_congr (eq b))
  rw [jump, jump, e, e]

def OneSided (a : OrientedCurve X) (V : Set X) :=
  ∀ x ∈ a.s, ∀ b, V ∈ a.side x b ∨ Vᶜ ∈ a.side x b

lemma OneSided.edit [DecidablePred (· ∈ U)] (t : OneSided a U) (m : x ∈ a.s)
    (p : HasSideLimits a u L x) (q : HasSideLimits a u K x) : HasSideLimits a u
      (U.piecewise L K) x := by
  intro b
  rcases t x m b with l | r
  · obtain ⟨s, h, e⟩ := p b
    exact ⟨_, h.congr' (mem_of_superset l fun y m => (piecewise_eq_of_mem _ _ _ m).symm), e⟩
  obtain ⟨s, h, e⟩ := q b
  exact ⟨_, h.congr' (mem_of_superset r fun y m => (piecewise_eq_of_notMem _ _ _ m).symm), e⟩

private lemma sideFilter_decides {l r t : ℝ} (m : t ∈ Icc l r) (b) :
    Icc l r ∈ sideFilter t b ∨ (Icc l r)ᶜ ∈ sideFilter t b := by
  cases b
  · rcases m.1.eq_or_lt with rfl | h
    · exact .inr (eventually_mem_nhdsWithin.mono fun y hy hm => hy.not_ge hm.1)
    · exact .inl (mem_of_superset (Ioo_mem_nhdsLT h) fun y hy =>
        ⟨hy.1.le, hy.2.le.trans m.2⟩)
  rcases m.2.eq_or_lt with rfl | h
  · exact .inr (eventually_mem_nhdsWithin.mono fun y hy hm => hy.not_ge hm.2)
  · exact .inl (mem_of_superset (Ioo_mem_nhdsGT h) fun y hy =>
      ⟨m.1.trans hy.1.le, hy.2.le⟩)

lemma IsClosedCurve.oneSided [T2Space X] (g : IsClosedCurve a) (m : x ∈ a.s) (q : U ∈ 𝓝[a.s] x) :
    ∃ V ∈ 𝓝[a.s] x, V ⊆ U ∧ IsClosed V ∧ OneSided a V := by
  obtain ⟨f, h, t, rfl⟩ := g.param _ m
  rw [← h.full] at q ⊢
  obtain ⟨S, hS, i⟩ := (spin_here t).inj
  obtain ⟨l, r, _, k, sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (a := t) (inter_mem (interior_mem_nhds.mpr hS) (show f ⁻¹' U ∈ 𝓝 t from q))
  have c := (isCompact_Icc (a := l) (b := r) |>.image h.continuousOn).isClosed

  refine ⟨_, image_mem_map k, image_subset_iff.mpr (sub.trans inter_subset_right), c,
    fun x m b => ?_⟩
  by_cases n : x ∈ f '' Icc l r
  · obtain ⟨y, my, rfl⟩ := n
    rw [← h.toward]
    rcases sideFilter_decides my b with e | e
    · exact .inl (image_mem_map e)
    right
    apply mem_map.mpr
    filter_upwards [e, (sideFilter_le y b) (mem_interior_iff_mem_nhds.mp (sub my).1)] with z nz sz
    rintro ⟨w, mw, eq⟩
    obtain rfl := i (interior_subset (sub mw).1) sz ((h.spin_eq ..).mp eq)
    exact nz mw
  · exact .inr (((g.le m b).trans nhdsWithin_le_nhds) (c.isOpen_compl.mem_nhds n))

lemma IsClosedCurve.hasSideLimits_local (g : IsClosedCurve a) (ct : ContinuousOn u a.s)
    (m : x ∈ a.s) :
    ∃ L, ∀ᶠ y in 𝓝[a.s] x, HasSideLimits a u L y := by
  obtain ⟨t, _, e⟩ := spin_bij.surjOn (mem_univ (u x))
  have h := spin_here t
  have j := h.right
  have k := h.localDiffeoAt_inv.near
  rw [e] at j k
  refine ⟨h.inv ∘ u, ?_⟩
  filter_upwards [(ct x m).eventually j, (ct x m).eventually k, self_mem_nhdsWithin]
    with y jy ky my
  exact g.hasSideLimits_continuousOn my (ky.continuous.comp_continuousWithinAt (ct y my)) jy

variable [T2Space X]

/-- Extend any potential prescribed near a closed piece. -/
lemma IsClosedCurve.extend (g : IsClosedCurve a) (ct : ContinuousOn u a.s) (closed : IsClosed U)
    (loc : ∀ x ∈ U, x ∈ a.s → ∀ᶠ y in 𝓝[a.s] x, HasSideLimits a u L y) :
    ∃ K, Potential a u K ∧ L =ᶠ[𝓝ˢ U] K := by
  classical
  have fix (x : X) : ∃ B : Set X, x ∈ a.s → B ∈ 𝓝[a.s] x ∧
      ∀ K, (∀ y ∈ a.s, HasSideLimits a u L y → HasSideLimits a u K y) →
        ∃ K', K =ᶠ[𝓝ˢ U] K' ∧
          ∀ y ∈ a.s, y ∈ B ∨ HasSideLimits a u K y → HasSideLimits a u K' y := by
    by_cases m : x ∈ a.s
    swap; · exact ⟨∅, fun z => (m z).elim⟩
    by_cases n : x ∈ U
    · exact ⟨_, fun _ => ⟨loc x n m, fun K e => ⟨K, .rfl, fun y my => Or.rec (e y my) id⟩⟩⟩
    obtain ⟨f, p⟩ := g.hasSideLimits_local ct m
    obtain ⟨V, hV, s, c, t⟩ := g.oneSided m
      (inter_mem p (nhdsWithin_le_nhds (closed.isOpen_compl.mem_nhds n)))
    refine ⟨{y | V ∈ 𝓝[a.s] y}, fun _ => ⟨eventually_eventually_nhdsWithin.mpr hV,
      fun K _ => ⟨V.piecewise f K, ?_, fun y my q => ?_⟩⟩⟩

    · have h : Vᶜ ∈ 𝓝ˢ U := c.isOpen_compl.mem_nhdsSet.mpr fun y hy vy => (s vy).2 hy
      exact mem_of_superset h fun _ h => (piecewise_eq_of_notMem _ _ _ h).symm
    rcases q with h | k
    · exact (s (mem_of_mem_nhdsWithin my h)).1.congr
        (fun b => mem_of_superset (g.le my b h) fun _ h =>
          (piecewise_eq_of_mem _ _ _ h).symm) rfl rfl
    by_cases vy : y ∈ V
    · exact t.edit my (s vy).1 k
    exact k.congr (fun b => mem_of_superset (g.le my b (nhdsWithin_le_nhds
      (c.isOpen_compl.mem_nhds vy))) fun _ h => (piecewise_eq_of_notMem _ _ _ h).symm)
      rfl rfl
  choose B h using fix
  have step (t : Finset X) (m : ∀ x ∈ t, x ∈ a.s) :
      ∃ K, L =ᶠ[𝓝ˢ U] K ∧
        ∀ y ∈ a.s, y ∈ (⋃ x ∈ t, B x) ∨ HasSideLimits a u L y → HasSideLimits a u K y := by
    induction t using Finset.induction_on with
    | empty => exact ⟨L, .rfl, by simp⟩
    | @insert x t _ ih =>
      obtain ⟨K, e, p⟩ := ih (fun y my => m y (Finset.mem_insert_of_mem my))
      obtain ⟨K', e', p'⟩ := (h x (m x (Finset.mem_insert_self ..))).2 K
        (fun y my l => p y my (.inr l))

      rw [Finset.set_biUnion_insert]
      refine ⟨K', e.trans e', fun y my q => p' y my ?_⟩
      exact (or_assoc.mp q).imp_right (p y my)
  obtain ⟨t, m, cov⟩ := g.compact.elim_nhdsWithin_subcover B fun x mx => (h x mx).1
  obtain ⟨K, e, p⟩ := step t m
  exact ⟨K, fun y my => p y my (.inl (cov my)), e⟩

lemma IsClosedCurve.potential (g : IsClosedCurve a) (ct : ContinuousOn u a.s) :
    ∃ L, Potential a u L :=
  let ⟨L, p, _⟩ := g.extend ct (L := 0) isClosed_empty (by simp)
  ⟨L, p⟩

lemma Potential.split (p : Potential a u L) (g : IsClosedCurve a) (U : Set X) :
    total a u = (∑ᶠ x ∈ a.s ∩ U, jump a L x) + ∑ᶠ x ∈ a.s \ U, jump a L x := by
  rw [p.total_eq g, ← finsum_mem_union' (Set.disjoint_left.mpr (fun _ h k => k.2 h.2))
    (p.part g inter_subset_left) (p.part g sdiff_subset), inter_union_sdiff]

lemma excise (ga : IsClosedCurve a) (gc : IsClosedCurve c) (closed : IsClosed U)
    (ct : ContinuousOn u a.s)
    (same : a.s \ U = c.s \ U)
    (out : ∀ x ∈ a.s \ U, u x = v x ∧ a.side x = c.side x)
    (la : ∀ᶠ x in 𝓝ˢ U, x ∈ a.s → HasSideLimits a u L x)
    (lc : ∀ x ∈ c.s ∩ U, HasSideLimits c v K x)
    (seam : ∀ᶠ x in 𝓝ˢ U, x ∈ c.s \ U → L x = K x) :
    total a u - total c v =
      (∑ᶠ x ∈ a.s ∩ U, jump a L x) - ∑ᶠ x ∈ c.s ∩ U, jump c K x := by
  classical
  obtain ⟨P, p, e⟩ := ga.extend ct closed (L := L) (by
    intro x h _
    exact eventually_nhdsWithin_iff.mpr (la.filter_mono (nhds_le_nhdsSet h)))
  let Q := U.piecewise K P

  have off (x) (m : x ∈ a.s \ U) (b) : P =ᶠ[a.side x b] Q :=
    mem_of_superset (ga.le m.1 b (nhdsWithin_le_nhds
      (closed.isOpen_compl.mem_nhds m.2)))
      fun _ h => (piecewise_eq_of_notMem _ _ _ h).symm
  have on_ (x) (m : x ∈ c.s ∩ U) (b) : K =ᶠ[c.side x b] Q := by
    have le := ((gc.le m.1 b).trans nhdsWithin_le_nhds).trans (nhds_le_nhdsSet m.2)
    filter_upwards [gc.mem m.1 b, le seam, le e] with y my sy ey
    by_cases h : y ∈ U
    · exact (piecewise_eq_of_mem _ _ _ h).symm
    rw [← sy ⟨my, h⟩, ey]
    exact (piecewise_eq_of_notMem _ _ _ h).symm
  have q : Potential c v Q := by
    intro x m
    by_cases h : x ∈ U
    · exact (lc x ⟨m, h⟩).congr (on_ x ⟨m, h⟩) rfl rfl
    have n : x ∈ a.s \ U := by rw [same]; exact ⟨m,h⟩
    exact (p x n.1).congr (off x n) (out x n).1 (out x n).2
  have out_eq : (∑ᶠ x ∈ a.s \ U, jump a P x) = ∑ᶠ x ∈ c.s \ U, jump c Q x := by
    rw [←same]
    exact finsum_mem_congr rfl fun x m => jump_congr (off x m) (out x m).2
  rw [p.split ga U, q.split gc U, out_eq, add_sub_add_right_eq_sub]

  refine congrArg₂ (· - ·) (finsum_mem_congr rfl fun x m => ?_)
    (finsum_mem_congr rfl fun x m => (jump_congr (on_ x m) rfl).symm)
  exact jump_congr (fun b => (ga.le m.1 b) (nhdsWithin_le_nhds
    (nhds_le_nhdsSet m.2 e.symm))) rfl

lemma total_zero (g : IsClosedCurve a) (ct : ContinuousOn L a.s)
    (e : EqOn (spin ∘ L) u a.s) : total a u = 0 := by
  have p : Potential a u L := fun _ m => g.hasSideLimits_continuousOn m (ct _ m) (e m)
  rw [p.total_eq g]
  exact (finsum_mem_congr rfl fun x m => g.jump_eq_zero_of_continuousAt m (ct x m)).trans (by simp)

omit [T2Space X] in
lemma HasSideLimits.add (p : HasSideLimits a u L x) (q : HasSideLimits a v K x) :
    HasSideLimits a (u * v) (L + K) x := by
  intro b
  obtain ⟨s, h, e⟩ := p b
  obtain ⟨t, k, f⟩ := q b
  exact ⟨_, h.add k, by rw [Pi.mul_apply, ←e, ←f]; simp [spin, mul_add, Circle.exp_add]⟩

omit [T2Space X] in
lemma HasSideLimits.jump_add (p : HasSideLimits a u L x) (q : HasSideLimits a v K x)
    (g : IsClosedCurve a)
    (m : x ∈ a.s) :
    jump a (L + K) x = jump a L x + jump a K x := by
  have e b : sideLimit a (L + K) x b = sideLimit a L x b + sideLimit a K x b :=
    g.sideLimit_eq m ((p.sideLimit_tends g m b).add (q.sideLimit_tends g m b))
  apply_fun ((↑) : ℤ → ℝ)
  · rw [Int.cast_add, (p.add q).val g m, p.val g m, q.val g m, e, e]
    ring
  · exact Int.cast_injective

lemma total_mul (g : IsClosedCurve a) (h : ContinuousOn u a.s) (k : ContinuousOn v a.s) :
    total a (u * v) = total a u + total a v := by
  obtain ⟨L, p⟩ := g.potential h
  obtain ⟨K, q⟩ := g.potential k
  have r : Potential _ _ _ := fun x m => (p x m).add (q x m)
  rw [p.total_eq g, q.total_eq g, r.total_eq g,
    ← finsum_mem_add_distrib' (p.finite g) (q.finite g)]
  exact finsum_mem_congr rfl fun x m => (p x m).jump_add (q x m) g m

variable {Y : Type} [TopologicalSpace Y] {d : OrientedCurve Y} {w : Y → Circle} {P : Y → ℝ}

lemma Potential.partial_total (p : Potential d w P)
    (g : IsClosedCurve a) (gd : IsClosedCurve d) {f : X → Y} (i : InjOn f a.s)
      (sub : MapsTo f a.s d.s)
    (side : ∀ x ∈ a.s, ∀ b, Tendsto f (a.side x b) (d.side (f x) b))
    (e : EqOn (w ∘ f) u a.s) :
    total a u = ∑ᶠ y ∈ f '' a.s, jump d P y := by
  have q : Potential a u (P ∘ f) := by
    intro x m b
    obtain ⟨t, h, z⟩ := p _ (sub m) b
    exact ⟨t, h.comp (side x m b), z.trans (e m)⟩
  rw [q.total_eq g, finsum_mem_image i]
  refine finsum_mem_congr rfl fun x m => ?_

  have k b : sideLimit a (P ∘ f) x b = sideLimit d P (f x) b :=
    g.sideLimit_eq m (((p _ (sub m)).sideLimit_tends gd (sub m) b).comp (side x m b))
  simp only [jump, k]

lemma total_map [T2Space Y] (g : IsClosedCurve a) (gd : IsClosedCurve d) (ct : ContinuousOn w d.s)
    {f : X → Y} (i : InjOn f a.s) (im : f '' a.s = d.s)
    (side : ∀ x ∈ a.s, ∀ b, Tendsto f (a.side x b) (d.side (f x) b))
    (e : EqOn (w ∘ f) u a.s) :
    total a u = total d w := by
  obtain ⟨P, p⟩ := gd.potential ct
  rw [p.partial_total g gd i (mapsTo_iff_image_subset.mpr im.le) side e, im, p.total_eq gd]

lemma total_congr (g : IsClosedCurve a) (gc : IsClosedCurve c) (ct : ContinuousOn u a.s)
    (same : a.s = c.s)
    (side : ∀ x ∈ a.s, a.side x = c.side x)
    (e : EqOn u v a.s) :
    total a u = total c v :=
  (total_map gc g ct (injOn_id _) (by rw [image_id, same])
    (fun x m b => by rw [← side x (same.symm ▸ m)]; exact tendsto_id)
    (fun _ m => e (same.symm ▸ m))).symm

lemma total_union {d : OrientedCurve X} {w : X → Circle} (g : IsClosedCurve a)
    (gc : IsClosedCurve c)
    (gd : IsClosedCurve d) (ct : ContinuousOn u a.s)
    (same : a.s = c.s ∪ d.s) (sep : Disjoint c.s d.s)

    (sc : ∀ x ∈ c.s, a.side x = c.side x)
    (sd : ∀ x ∈ d.s, a.side x = d.side x) (ec : EqOn u v c.s) (ed : EqOn u w d.s) :
    total a u = total c v + total d w := by
  obtain ⟨L, p⟩ := g.potential ct
  have cs : c.s ⊆ a.s := by rw [same]; exact subset_union_left
  have ds : d.s ⊆ a.s := by rw [same]; exact subset_union_right
  rw [p.partial_total gc g (injOn_id _) cs
      (fun x m b => by rw [← sc x m]; exact tendsto_id) ec,
    p.partial_total gd g (injOn_id _) ds
      (fun x m b => by rw [← sd x m]; exact tendsto_id) ed,
    p.total_eq g, image_id, image_id, same,
    finsum_mem_union' sep (p.part g cs) (p.part g ds)]

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere
