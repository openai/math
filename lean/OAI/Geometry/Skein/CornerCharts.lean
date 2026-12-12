import OAI.Geometry.Skein.FramedFamily.LocalDiffeomorphisms

/-!
Planar corner charts describe the collapsed side of a prism near a boundary ray.
-/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open FramedFamily Set Function Filter _root_.Topology

abbrev XY := ℝ × ℝ

abbrev Flat := Manifold.Gluing.OpenManifold.self XY
  (show Module.finrank ℝ XY = 2 by simp [XY])

def strip (d : ℝ) : Set XY := Ico 0 d ×ˢ Icc 0 1

def inside (d : ℝ) : Set XY := Ioo 0 d ×ˢ Ioo 0 1

def square (r : ℝ) : Set XY := Ioo (-r) r ×ˢ Ioo 0 r

structure CornerChart where
  d : ℝ
  pos : 0 < d
  small : d < 1
  f : XY → XY
  continuous : ContinuousOn f (strip d)
  center {t} : t ∈ Icc (0 : ℝ) 1 → f (0, t) = 0
  left {u} (hu : u ∈ Ioo 0 d) : ∀ᶠ p in 𝓝[strip d] (u, 0),
    f p = (-p.1, p.2)
  right {u} (hu : u ∈ Ioo 0 d) : ∀ᶠ p in 𝓝[strip d] (u, 1),
    f p = (p.1, 1-p.2)

  north {p} : p ∈ inside d → 0 < (f p).2
  inj : InjOn f (inside d)
  localDiffeoAt {p} : p ∈ inside d → LocalDiffeoAt Flat Flat f p

lemma inside_open {d} : IsOpen (inside d) := isOpen_Ioo.prod isOpen_Ioo

lemma inside_mono : Monotone inside :=
  fun _ _ h => prod_mono (Ioo_subset_Ioo le_rfl h) Subset.rfl

lemma inside_strip {d} : inside d ⊆ strip d :=
  prod_mono Ioo_subset_Ico_self Ioo_subset_Icc_self

lemma square_open {r} : IsOpen (square r) := isOpen_Ioo.prod isOpen_Ioo

lemma square_mono : Monotone square :=
  fun _ _ h => prod_mono (Ioo_subset_Ioo (neg_le_neg h) h) (Ioo_subset_Ioo le_rfl h)

lemma square_sub_ball {r} : square r ⊆ Metric.ball 0 r := by
  rintro ⟨x, y⟩ ⟨⟨x0, x1⟩, y0, y1⟩
  simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
    abs_lt] using And.intro ⟨x0,x1⟩ ⟨by linarith,y1⟩

lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {p : X × Y → Prop} {y : Y}
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x, y), p z) :
    ∀ᶠ y in 𝓝 y, ∀ x ∈ K, p (x, y) := by
  have sub : K ×ˢ {y} ⊆ interior {z | p z} := by
    rintro ⟨x, y'⟩ ⟨hx, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨_, v, _, V, k, Y, R⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior sub
  filter_upwards [V.mem_nhds (Y rfl)] with z hz x hx using interior_subset (R ⟨k hx, hz⟩)

lemma tube' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {p : X × Y → Prop} {x : X}
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (x, y), p z) :
    ∀ᶠ x in 𝓝 x, ∀ y ∈ K, p (x, y) :=
  tube (p := p ∘ Prod.swap) hK fun y hy => continuous_swap.continuousAt.eventually (h y hy)

namespace CornerChart
variable (F : CornerChart)

lemma bottom {u} (hu : u ∈ Ioo 0 F.d) :
    F.f (u, 0) = (-u, 0) :=
  (eventually_nhdsWithin_iff.mp (F.left hu)).self_of_nhds
    ⟨Ioo_subset_Ico_self hu, by norm_num⟩

lemma top {u} (hu : u ∈ Ioo 0 F.d) :
    F.f (u, 1) = (u, 0) := by
  simpa using (eventually_nhdsWithin_iff.mp (F.right hu)).self_of_nhds
    ⟨Ioo_subset_Ico_self hu, by norm_num⟩

lemma fits {r : ℝ} (hr : 0 < r) :
    ∃ e ∈ Ioo 0 (min r F.d), MapsTo F.f (inside e) (square r) := by
  let W : Set XY := Ioo (-r) r ×ˢ Ioo (-r) r
  have h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (0, t), p ∈ strip F.d → F.f p ∈ W := by
    intro t ht
    apply eventually_nhdsWithin_iff.mp
    refine (F.continuous (x := (0, t)) ⟨⟨le_rfl, F.pos⟩, ht⟩).eventually ?_
    rw [F.center ht]
    exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨neg_lt_zero.mpr hr, hr⟩,
      neg_lt_zero.mpr hr, hr⟩

  obtain ⟨v, hv, V⟩ := Metric.mem_nhds_iff.mp (tube' isCompact_Icc h)
  obtain ⟨e, he, le⟩ := exists_between (lt_min hv (lt_min hr F.pos))
  rw [lt_min_iff, lt_min_iff] at le
  refine ⟨e, ⟨he, lt_min le.2.1 le.2.2⟩, ?_⟩
  rintro ⟨u, t⟩ hp
  have u' : u ∈ Metric.ball 0 v := by
    simpa [abs_of_pos hp.1.1] using hp.1.2.trans le.1
  have i := inside_mono le.2.2.le hp
  have q := inside_strip i
  have z := V u' t q.2 q
  exact ⟨z.1, F.north i, z.2.2⟩

lemma interior_of {p} (hp : p ∈ strip F.d) (hn : 0 < (F.f p).2) : p ∈ inside F.d := by
  rcases p with ⟨u, t⟩
  rcases hp with ⟨⟨u0, u1⟩, t0, t1⟩
  dsimp at u0 u1 t0 t1
  rcases u0.eq_or_lt with rfl|u0
  · simp [F.center ⟨t0, t1⟩] at hn
  rcases t0.eq_or_lt with rfl|t0
  · simp [F.bottom ⟨u0, u1⟩] at hn
  rcases t1.eq_or_lt with rfl|t1
  · simp [F.top ⟨u0, u1⟩] at hn
  exact ⟨⟨u0, u1⟩, t0, t1⟩

private lemma zero_not_image {a} (ha : a ∈ Ioo 0 F.d) :
    0 ∉ F.f '' ({a} ×ˢ Icc 0 1) := by
  rintro ⟨⟨_, t⟩, ⟨rfl, t0, t1⟩, e⟩
  dsimp at t0 t1
  rcases t0.eq_or_lt with rfl | t0
  · rw [F.bottom ha] at e
    have h := congrArg Prod.fst e
    dsimp at h; linarith [ha.1]
  rcases t1.eq_or_lt with rfl|t1
  · rw [F.top ha] at e
    exact ha.1.ne (congrArg Prod.fst e.symm)
  exact (F.north ⟨ha, t0, t1⟩).ne (congrArg Prod.snd e.symm)

/-- Every small enough square lies in the image, with arbitrarily small u control for its
inverse. -/
lemma covers {a} (ha : a ∈ Ioo 0 F.d) :
    ∃ r ∈ Ioo 0 a, square r ⊆ F.f '' inside a := by
  let K : Set XY := Icc 0 a ×ˢ Icc 0 1
  have k : K ⊆ strip F.d := prod_mono (Icc_subset_Ico_right ha.2) Subset.rfl
  let endEdge : Set XY := {a} ×ˢ Icc 0 1
  have e : endEdge ⊆ K := prod_mono (singleton_subset_iff.mpr ⟨ha.1.le, le_rfl⟩) Subset.rfl
  have closed : IsClosed (F.f '' K) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (F.continuous.mono k)).isClosed

  have edge : IsClosed (F.f '' endEdge) :=
    ((isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
      (F.continuous.mono (e.trans k))).isClosed
  obtain ⟨v, hv, V⟩ := Metric.mem_nhds_iff.mp
    (edge.isOpen_compl.mem_nhds (F.zero_not_image ha))
  obtain ⟨r, hr, lt⟩ := exists_between (lt_min hv ha.1)
  obtain ⟨rv, ra⟩ := lt_min_iff.mp lt

  have point : (square r ∩ (F.f '' inside a)).Nonempty := by
    obtain ⟨w, hw, H⟩ := F.fits hr
    obtain ⟨p, hp⟩ : (inside w).Nonempty := (nonempty_Ioo.mpr hw.1).prod
      (nonempty_Ioo.mpr zero_lt_one)
    exact ⟨_, H hp, p, inside_mono ((lt_min_iff.mp hw.2).1.trans ra).le hp, rfl⟩

  have hit {z} (hz : z ∈ square r) (h : z ∈ F.f '' K) : z ∈ F.f '' inside a := by
    obtain ⟨p, hp, rfl⟩ := h
    have q := F.interior_of (k hp) hz.2.1
    have n := V (square_sub_ball (square_mono rv.le hz))
    have lt : p.1 < a := lt_of_le_of_ne hp.1.2 (fun eq => n ⟨p, ⟨eq, hp.2⟩, rfl⟩)
    exact ⟨p, ⟨⟨q.1.1, lt⟩, q.2⟩, rfl⟩

  refine ⟨r, ⟨hr, ra⟩, fun z hz => hit hz ?_⟩

  by_contra n
  have op : IsOpen (F.f '' inside a) :=
    LocalDiffeoAt.isOpen_image _ inside_open (fun _ hp => F.localDiffeoAt (inside_mono ha.2.le hp))
  have connected : IsPreconnected (square r) := isPreconnected_Ioo.prod isPreconnected_Ioo
  obtain ⟨_, _, ⟨p, hp, rfl⟩, no⟩ := connected _ _ op closed.isOpen_compl
    (fun _ h => (em _).imp (hit h) id) point ⟨z, hz, n⟩
  exact no ⟨p, ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩

/-- Inverse on the open strip image. -/
def g : XY → XY := invFunOn F.f (inside F.d)

lemma left_inv {p} (hp : p ∈ inside F.d) : F.g (F.f p) = p :=
  F.inj.leftInvOn_invFunOn hp

lemma localDiffeoAt_g {z} (hz : z ∈ F.f '' inside F.d) :
    LocalDiffeoAt Flat Flat F.g z := by
  obtain ⟨p, hp, rfl⟩ := hz
  exact (F.localDiffeoAt hp).of_left (by
    filter_upwards [inside_open.mem_nhds hp] with q hq using F.left_inv hq)

lemma covers_above_axis {x : ℝ} (hx : |x| ∈ Ioo 0 F.d) :
    ∀ᶠ z : XY in 𝓝 (x, 0), 0 < z.2 →
      z ∈ F.f '' inside F.d ∧ (F.g z).1 = |z.1| := by
  have cx : ∀ᶠ z : XY in 𝓝 (x,0), |z.1| ∈ Ioo 0 F.d :=
    continuous_fst.abs.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)
  have cy : ∀ᶠ z : XY in 𝓝 (x, 0), z.2 < 1 :=
    continuous_snd.continuousAt.eventually (eventually_lt_nhds zero_lt_one)
  rcases lt_or_gt_of_ne (abs_pos.mp hx.1) with h | h
  · have tend : Tendsto (fun z : XY => (|z.1|,z.2)) (𝓝 (x,0)) (𝓝 (|x|,0)) :=
      continuous_fst.abs.prodMk continuous_snd |>.continuousAt
    filter_upwards [cx, cy,
      tend.eventually (eventually_nhdsWithin_iff.mp (F.left hx)),
      continuous_fst.continuousAt.eventually (eventually_lt_nhds h)] with z zz zy eq zx pos
    have i : (|z.1|,z.2) ∈ inside F.d := ⟨zz,pos,zy⟩
    have e : F.f (|z.1|,z.2) = z :=
      (eq (inside_strip i)).trans (Prod.ext ((congrArg Neg.neg (abs_of_neg zx)).trans (neg_neg _)) rfl)
    exact ⟨⟨_, i, e⟩, congrArg Prod.fst ((congrArg F.g e.symm).trans (F.left_inv i))⟩
  · have tend : Tendsto (fun z : XY => (|z.1|,1-z.2)) (𝓝 (x,0)) (𝓝 (|x|,1)) := by
      have c : Continuous (fun z : XY => (|z.1|,1-z.2)) := continuous_fst.abs.prodMk (continuous_const (y := (1:ℝ)) |>.sub continuous_snd)
      simpa using c.tendsto (x, 0)
    filter_upwards [cx, cy,
      tend.eventually (eventually_nhdsWithin_iff.mp (F.right hx)),
      continuous_fst.continuousAt.eventually (eventually_gt_nhds h)] with z zz zy eq zx pos
    have i : (|z.1|,1-z.2) ∈ inside F.d := ⟨zz, sub_pos.mpr zy, sub_lt_self _ pos⟩
    have e : F.f (|z.1|,1-z.2) = z :=
      (eq (inside_strip i)).trans (Prod.ext (abs_of_pos zx) (sub_sub_cancel _ _))
    exact ⟨⟨_, i, e⟩, congrArg Prod.fst ((congrArg F.g e.symm).trans (F.left_inv i))⟩

end CornerChart

end

end OAI.Geometry.Skein.PrismEvaluation
