module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Spectrum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Interval spectrum: consequences and change of units
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Profile

set_option autoImplicit false

open scoped StableAttractors.Price

open Filter Set
open scoped Topology ENNReal

local notation "Y" => Fin 2 → ℝ

variable {P Q : Profile} {c a : ℝ} {D : Set Y} {K K' : Y → Set ℝ}

public lemma Good.lt (h : P.Good c) : P.lo < P.hi :=
  h.center_mem.1.trans h.center_mem.2

public lemma allowed_singleton {z : ℝ} (hz : z ∈ P.band) : P.allowed {z} :=
  ⟨singleton_nonempty _, isCompact_singleton, isPreconnected_singleton,
    singleton_subset_iff.mpr hz⟩

public lemma Spectrum.realize (h : P.Spectrum D K) (op : IsOpen D) (ne : D.Nonempty)
    {V : Set ℝ} (hv : P.allowed V) : ∃ y ∈ D, K y = V := by
  obtain ⟨y, hy, e⟩ := (h.sizes D subset_rfl op ne {V} (singleton_nonempty _)
    (fun _ e => (mem_singleton_iff.mp e).symm ▸ hv)).1
  exact ⟨y, hy, e⟩

lemma nt {s : Set ℝ} {x : ℝ} (hs : s ∈ 𝓝 x) : s.Nontrivial := by
  obtain ⟨y, h, hy⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin ({x}ᶜ) hs)
  exact ⟨y, hy, x, mem_of_mem_nhds hs, h⟩

/-- Nontrivial cluster sets, residually and on a set of full dimension. -/
public lemma Spectrum.exceptional (h : P.Spectrum D K) (g : P.Good c)
    (op : IsOpen D) (ne : D.Nonempty)
    {p : Y → Prop} (imp : ∀ y ∈ D, (K y).Nontrivial → p y) :
    (∀ᶠ y in residual Y, y ∈ D → p y) ∧ 2 ≤ dimH {y ∈ D | p y} := by
  have nh : P.band ∈ 𝓝 c := Icc_mem_nhds g.center_mem.1 g.center_mem.2
  refine ⟨h.full.mono ?_, le_of_forall_lt_imp_le_of_dense ?_⟩
  · intro y eq hy
    apply imp y hy
    rw [eq hy]
    exact nt nh
  intro d hd
  have t := (ENNReal.continuous_ofReal.tendsto _).comp
    (g.continuous.continuousAt nh |>.const_add 1)
  simp only [Function.comp_def, g.peak, one_add_one_eq_two, ENNReal.ofReal_ofNat] at t
  obtain ⟨l, u, mem, nh', sub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem nh (t.eventually_const_lt hd))
  have hv : P.allowed (Icc l u) :=
    ⟨⟨_,mem⟩, isCompact_Icc, isPreconnected_Icc, sub.trans inter_subset_left⟩
  have eq := (h.sizes D subset_rfl op ne {Icc l u} (singleton_nonempty _)
    (fun _ e => (mem_singleton_iff.mp e).symm ▸ hv)).2.1
  have le : d ≤ P.haus 1 {Icc l u} := by
    apply le_iSup₂_of_le (Icc l u) (mem_singleton _)
    exact le_iInf₂ fun x hx => le_of_lt (sub hx).2
  rw [← eq] at le
  refine le.trans (dimH_mono ?_)
  intro y hy
  refine ⟨hy.1, imp y hy.1 ?_⟩
  rw [mem_singleton_iff.mp hy.2]
  exact nt nh'

/-! ### Transporting the spectrum -/

structure Change (P Q : Profile) (f g : ℝ → ℝ) : Prop where
  maps : MapsTo f P.band Q.band
  back : MapsTo g Q.band P.band
  continuous : ContinuousOn f P.band
  continuous_back : ContinuousOn g Q.band
  left : LeftInvOn g f P.band
  right : LeftInvOn f g Q.band
  value : ∀ x ∈ Q.band, P.curve (g x) = Q.curve x

lemma image_allowed {f : ℝ → ℝ} (maps : MapsTo f P.band Q.band)
    (cont : ContinuousOn f P.band) {V : Set ℝ} (hv : P.allowed V) :
    Q.allowed (f '' V) :=
  let ⟨ne, cp, iv, sub⟩ := hv
  ⟨ne.image _, cp.image_of_continuousOn (cont.mono sub), iv.image _ (cont.mono sub),
    (maps.mono_left sub).image_subset⟩

variable {f g : ℝ → ℝ}

lemma Spectrum.transport (h : P.Spectrum D K) (change : Change P Q f g)
    (tr : ∀ y ∈ D, K' y = f '' K y) : Q.Spectrum D K' := by
  have sizes {s U} (sub : U ⊆ D) (hs : P.Sizes s U K) : Q.Sizes s U K' := by
    intro A ne allowed
    let B := (g '' ·) '' A
    have ok : ∀ V ∈ B, P.allowed V := by
      rintro _ ⟨V, hv, rfl⟩
      exact image_allowed change.back change.continuous_back (allowed V hv)
    have eq : {y ∈ U | K' y ∈ A} = {y ∈ U | K y ∈ B} := by
      ext y
      apply and_congr_right
      intro hy
      rw [tr y (sub hy)]
      constructor
      · exact fun hA =>
          ⟨_, hA, (change.left.mono (h.within y (sub hy)).2.2.2).image_image⟩
      · rintro ⟨V, hv, e⟩
        rw [← show g '' V = K y from e, (change.right.mono (allowed V hv).2.2.2).image_image]
        exact hv
    obtain ⟨hne, hH, hP⟩ := hs B (ne.image _) ok
    rw [eq, hH, hP]
    unfold haus pack B
    simp only [iSup_image, iInf_image]
    refine ⟨hne, ?_, ?_⟩
    · exact iSup_congr fun V => iSup_congr fun hv =>
        iInf_congr fun x => iInf_congr fun hx => by rw [change.value x ((allowed V hv).2.2.2 hx)]
    · exact iSup_congr fun V => iSup_congr fun hv =>
        iSup_congr fun x => iSup_congr fun hx => by rw [change.value x ((allowed V hv).2.2.2 hx)]
  refine ⟨?_, h.full.mono ?_, fun _ sub op ne => sizes sub (h.sizes _ sub op ne), ?_, ?_⟩
  · intro y hy
    rw [tr y hy]
    exact image_allowed change.maps change.continuous (h.within y hy)
  · intro y e hy
    rw [tr y hy, e hy]
    exact change.maps.image_subset.antisymm
      (fun x hx => ⟨g x, change.back hx, change.right hx⟩)
  · intro y hy
    obtain ⟨U, sub, uy, F, ⟨op, lip, eq⟩, cone⟩ := h.cone y hy
    refine ⟨U, sub, uy, F, ⟨op, lip, ?_⟩, cone⟩
    intro z hz w hw e
    rw [tr z (sub hz), tr w (sub hw), eq z hz w hw e]
  · rintro U F sub ⟨op, lip, eq⟩ γ I o n m cont inj anti
    refine sizes (m.image_subset.trans sub)
      (h.arcs U F sub ⟨op, lip, ?_⟩ γ I o n m cont inj anti)
    have back y (hy : y ∈ D) : g '' (K' y) = K y := by
      rw [tr y hy]
      exact (change.left.mono (h.within y hy).2.2.2).image_image
    intro z hz w hw e
    rw [← back z (sub hz), ← back w (sub hw), eq z hz w hw e]

/-! ### Scaling -/

lemma change_scale (P : Profile) (ha : 0 < a) : Change P (P.scale a) (a * ·) (· / a) where
  maps := by
    intro x hx
    exact ⟨mul_le_mul_of_nonneg_left hx.1 ha.le, mul_le_mul_of_nonneg_left hx.2 ha.le⟩
  back := fun _ hx => ⟨(le_div_iff₀' ha).mpr hx.1, (div_le_iff₀' ha).mpr hx.2⟩
  continuous := (continuous_const.mul continuous_id').continuousOn
  continuous_back := (continuous_id'.div_const _).continuousOn
  left := fun _ _ => mul_div_cancel_left₀ _ ha.ne'
  right := fun _ _ => mul_div_cancel₀ _ ha.ne'
  value := fun _ _ => rfl

public lemma Spectrum.scale (h : P.Spectrum D K) (ha : 0 < a)
    (tr : ∀ y ∈ D, K' y = (a * ·) '' K y) : (P.scale a).Spectrum D K' :=
  h.transport (P.change_scale ha) tr

public lemma Good.scale (g : P.Good c) (ha : 0 < a) :
    (P.scale a).Good (a * c) := by
  have maps {l u : ℝ} : MapsTo (· / a) (Icc (a*l) (a*u)) (Icc l u) :=
    fun _ hx => ⟨(le_div_iff₀' ha).mpr hx.1, (div_le_iff₀' ha).mpr hx.2⟩
  have ht (x) : a*x/a = x := mul_div_cancel_left₀ _ ha.ne'
  have mono : StrictMono (· / a) := fun _ _ h => (div_lt_div_iff_of_pos_right ha).mpr h
  unfold Profile.scale
  refine ⟨⟨mul_lt_mul_of_pos_left g.center_mem.1 ha, mul_lt_mul_of_pos_left g.center_mem.2 ha⟩,
    g.range.comp maps, g.continuous.comp (continuous_id'.div_const _).continuousOn maps, ?_, ?_,
    fun _ hx _ hy h => g.rises (maps hx) (maps hy) (mono h),
    fun _ hx _ hy h => g.falls (maps hx) (maps hy) (mono h), ?_⟩
  · intro x hx
    exact (g.analytic _ ⟨(lt_div_iff₀' ha).mpr hx.1, (div_lt_iff₀' ha).mpr hx.2⟩).comp (f := (· / a))
      (analyticAt_id.div analyticAt_const ha.ne')
  · exact (congrArg _ (ht c)).trans g.peak
  · obtain ⟨k, hk, drop⟩ := g.drop
    have t := (continuous_id'.div_const a).tendsto (a*c)
    simp only [ht] at t
    refine ⟨k / a^2, div_pos hk (pow_pos ha _), (t.eventually drop).mono ?_⟩
    intro x hx
    change P.curve (x/a) + k / a^2 * (x-a*c)^2 ≤ 1
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, sub_div, ht]
    exact hx

/-! ### Reciprocal -/

lemma back_div {u l : ℝ} (ha : 0 < a) (hu : 0 < u) :
    MapsTo (a / ·) (Icc (a/u) (a/l)) (Icc l u) := by
  intro x hx
  price only [ha, hu, hx]

lemma change_reciprocal (P : Profile) (ha : 0 < a) (hl : 0 < P.lo) (hu : 0 < P.hi) :
    Change P (P.reciprocal a) (a / ·) (a / ·) where
  maps := fun _ hx =>
    ⟨div_le_div_of_nonneg_left ha.le (hl.trans_le hx.1) hx.2,
      div_le_div_of_nonneg_left ha.le hl hx.1⟩
  back := back_div ha hu
  continuous := continuousOn_const.div continuousOn_id (fun _ hx => (hl.trans_le hx.1).ne')
  continuous_back :=
    continuousOn_const.div continuousOn_id (fun _ hx => ((div_pos ha hu).trans_le hx.1).ne')
  left := fun _ _ => div_div_cancel₀ ha.ne'
  right := fun _ _ => div_div_cancel₀ ha.ne'
  value := fun _ _ => rfl

public lemma Spectrum.reciprocal (h : P.Spectrum D K) (ha : 0 < a) (hl : 0 < P.lo)
    (hu : 0 < P.hi) (tr : ∀ y ∈ D, K' y = (a / ·) '' K y) :
    (P.reciprocal a).Spectrum D K' :=
  h.transport (P.change_reciprocal ha hl hu) tr

public lemma Good.reciprocal (g : P.Good c) (ha : 0 < a) (hl : 0 < P.lo) :
    (P.reciprocal a).Good (a / c) := by
  have hc := hl.trans g.center_mem.1
  have hu := hc.trans g.center_mem.2
  have ch := P.change_reciprocal ha hl hu
  have d := div_pos ha hc
  have p := div_pos ha hu
  refine ⟨⟨div_lt_div_of_pos_left ha hc g.center_mem.2, div_lt_div_of_pos_left ha hl g.center_mem.1⟩,
    g.range.comp ch.back, g.continuous.comp ch.continuous_back ch.back, ?_,
    (congrArg _ (div_div_cancel₀ ha.ne')).trans g.peak,
    fun _ hx _ hy lt => g.falls (back_div ha hu hy) (back_div ha hu hx)
      (div_lt_div_of_pos_left ha (p.trans_le hx.1) lt),
    fun _ hx _ hy lt => g.rises (back_div ha hc hy) (back_div ha hc hx)
      (div_lt_div_of_pos_left ha (d.trans_le hx.1) lt),
    ?_⟩
  · intro x hx
    change x ∈ Ioo (a/P.hi) (a/P.lo) at hx
    have hx0 := p.trans hx.1
    have mem : a/x ∈ Ioo P.lo P.hi := by price only [ha, hx, hl, hu, hx0]
    exact (g.analytic _ mem).comp (analyticAt_const.div analyticAt_id hx0.ne')
  · obtain ⟨k, hk, drop⟩ := g.drop
    let u := a/c + 1
    have lt : a/c < u := lt_add_one _
    have up := d.trans lt
    have t : Tendsto (a / ·) (𝓝 (a/c)) (𝓝 c) := by
      have t : Tendsto (a / ·) (𝓝 (a/c)) (𝓝 (a/(a/c))) :=
        tendsto_const_nhds.div tendsto_id d.ne'
      rwa [div_div_cancel₀ ha.ne'] at t
    refine ⟨_, mul_pos hk (pow_pos (div_pos hc up) 2), ?_⟩
    filter_upwards [t.eventually drop, Ioo_mem_nhds d lt] with x h hx
    refine le_trans (add_le_add_right ?_ _) h
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hk.le
    have e : (x - a/c) * c = -(a/x - c) * x := by price only [hc, hx.1]
    rw [mul_comm, div_pow, ← mul_div_assoc, ← mul_pow, e, mul_pow, neg_sq]
    exact (div_le_iff₀ (pow_pos up _)).mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1.le hx.2.le _) (sq_nonneg _))

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Profile
